#!/usr/bin/env python3
"""Offline, stdlib-only generation and audits.

Exhaustive generator: start with every cycle of allowed length; add open ears,
closed ears, and a path to a new cycle. Keep every isomorphism class using exact
individualization/refinement canonicalization (no hashes used for equality).
Completeness: from a proper connected minimum-degree-two subgraph of a target,
follow an unused edge, extending through new vertices until first returning to
the subgraph or revisiting a new vertex. This supplies one of those additions.
If all vertices are already present, add a missing edge. Every intermediate
graph is connected, minimum degree two, and inherits the target girth bound.
"""
import argparse
import collections
import itertools
import json
import pathlib
import subprocess
import time

ROOT = pathlib.Path(__file__).resolve().parent

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def graph(n, edges):
    a = [0]*n
    for u,v in edges:
        assert u != v and not (a[u] >> v & 1)
        a[u] |= 1 << v
        a[v] |= 1 << u
    return tuple(a)

def edges(a):
    return [(u,v) for u in range(len(a)) for v in bits(a[u]) if u<v]

def cycle(n):
    return graph(n, [(i,(i+1)%n) for i in range(n)])

def distances(a, root):
    d = [-1]*len(a)
    d[root] = 0
    q = [root]
    for u in q:
        for v in bits(a[u]):
            if d[v]<0:
                d[v]=d[u]+1
                q.append(v)
    return d

def girth(a):
    best = len(a)+1
    for root in range(len(a)):
        d = [-1]*len(a)
        parent = [-1]*len(a)
        d[root] = 0
        q = [root]
        for u in q:
            for v in bits(a[u]):
                if d[v]<0:
                    d[v]=d[u]+1
                    parent[v]=u
                    q.append(v)
                elif parent[u]!=v and parent[v]!=u:
                    best=min(best,d[u]+d[v]+1)
    return 0 if best>len(a) else best

def canonical(a):
    """Exact canonical adjacency tuple; branch over every unresolved vertex."""
    groups = collections.defaultdict(list)
    for v,row in enumerate(a):
        groups[row.bit_count()].append(v)
    initial = tuple(tuple(groups[k]) for k in sorted(groups))
    def refine(part):
        while True:
            masks=[sum(1<<v for v in cell) for cell in part]
            new=[]
            for cell in part:
                split=collections.defaultdict(list)
                for v in cell:
                    split[tuple((a[v]&m).bit_count() for m in masks)].append(v)
                new.extend(tuple(split[k]) for k in sorted(split))
            new=tuple(new)
            if new==part:
                return part
            part=new
    def search(part):
        part=refine(part)
        cellidx=next((i for i,c in enumerate(part) if len(c)>1),None)
        if cellidx is None:
            order=[c[0] for c in part]
            return tuple(sum(((a[v]>>w)&1)<<j for j,w in enumerate(order)) for v in order)
        cell=part[cellidx]
        return min(search(part[:cellidx]+((v,),tuple(w for w in cell if w!=v))+part[cellidx+1:]) for v in cell)
    return search(initial)

def add_path(a,u,v,length):
    n=len(a)
    new=list(range(n,n+length-1))
    path=[u]+new+[v]
    return graph(n+length-1,edges(a)+list(zip(path,path[1:])))

def add_lollipop(a,u,path_length,cycle_length):
    # path_length=0: closed ear with existing u as the cycle vertex.
    n=len(a)
    path=[u]+list(range(n,n+path_length))
    start=path[-1]
    ring=[start]+list(range(n+path_length,n+path_length+cycle_length-1))
    return graph(n+path_length+cycle_length-1,
                 edges(a)+list(zip(path,path[1:]))+list(zip(ring,ring[1:]+ring[:1])))

def exhaustive(order,mingirth,verbose=True):
    seen={}
    queue=collections.deque()
    attempted=0
    def offer(a):
        nonlocal attempted
        attempted+=1
        c=canonical(a)
        if c not in seen:
            assert girth(c)>=mingirth
            assert min(x.bit_count() for x in c)>=2
            assert -1 not in distances(c,0)
            seen[c]=None
            queue.append(c)
    for n in range(mingirth,order+1):
        offer(cycle(n))
    done=0
    last=time.monotonic()
    while queue:
        a=queue.popleft()
        n=len(a)
        for u in range(n):
            d=distances(a,u)
            for v in range(u+1,n):
                for length in range(max(1,mingirth-d[v]),order-n+2):
                    if length==1 and a[u]>>v&1:
                        continue
                    offer(add_path(a,u,v,length))
            for cyc in range(mingirth,order-n+2):
                for path in range(order-n-cyc+2):
                    offer(add_lollipop(a,u,path,cyc))
        done+=1
        if verbose and time.monotonic()-last>15:
            print(f"generation: processed={done} known={len(seen)} candidates={attempted}",flush=True)
            last=time.monotonic()
    return sorted(seen,key=lambda a:(len(a),sum(x.bit_count() for x in a),a)), attempted

def selftest_generator():
    generated,_=exhaustive(6,3,False)
    direct=set()
    for n in range(3,7):
        es=list(itertools.combinations(range(n),2))
        for mask in range(1<<len(es)):
            a=graph(n,[e for i,e in enumerate(es) if mask>>i&1])
            if min(x.bit_count() for x in a)<2 or -1 in distances(a,0):
                continue
            direct.add(canonical(a))
    assert set(generated)==direct
    return dict(sorted(collections.Counter(map(len,direct)).items()))

def maskset(xs):
    return sum(1<<v for v in xs)

def independent(a,s):
    return all(not (a[v]&s) for v in bits(s))

def coverers(a,u,v,s):
    # Literal vertex-by-vertex version independent of C++ coverage masks.
    return [x for x in bits(s) if x==u or x==v or (a[x]>>u&1) or (a[x]>>v&1)]

def verify_minimal(a,s):
    assert independent(a,s)
    priv={v:[] for v in bits(s)}
    for u,v in edges(a):
        hit=coverers(a,u,v,s)
        assert hit
        if len(hit)==1:
            priv[hit[0]].append((u,v))
    assert all(priv.values())
    return priv

def dominates(a,s):
    return all((s>>v&1) or a[v]&s for v in range(len(a)))

def efficient(a,s):
    return all(((a[v]|(1<<v))&s).bit_count()==1 for v in range(len(a)))

def aligned_cycles(a,D):
    # Enumerate oriented, rooted nine-cycles. Explicitly allow repetitions
    # across orientations; never within a cycle.
    for d in bits(D):
        def walk(path):
            if len(path)==9:
                if a[path[-1]]>>d&1:
                    yield tuple(path)
                return
            for v in bits(a[path[-1]]):
                if v in path or bool(D>>v&1)!=(len(path)%3==0):
                    continue
                yield from walk(path+[v])
        yield from walk([d])

def audit_exchange(a,D,c,t,counters):
    d,aa,x,e,p,q,f,y,b=c
    T=maskset([aa,b,p,t])
    S=(D & ~maskset([d,e,f])) | T
    assert independent(a,S)
    for u,v in edges(a):
        assert coverers(a,u,v,S)
    for selected,uv in [(aa,(aa,x)),(b,(b,y)),(p,(e,p)),(t,(f,t))]:
        assert coverers(a,*uv,S)==[selected]
    B=0
    for h in bits(D & ~maskset([d,e,f])):
        hit=[u for u in bits(a[h]) if a[u]&T]
        assert len(hit)<=2
        if len(hit)==a[h].bit_count():
            assert len(hit)==2
            u,v=hit
            pairs={frozenset((i,j)) for i in bits(a[u]&T) for j in bits(a[v]&T)}
            assert pairs and pairs <= {frozenset((aa,t)),frozenset((b,p))}
            B|=1<<h
        else:
            u=next(u for u in bits(a[h]) if not a[u]&T)
            assert coverers(a,h,u,S)==[h]
    reduced=S & ~B
    verify_minimal(a,reduced)
    assert reduced.bit_count()==D.bit_count()+1-B.bit_count()
    counters['exchanges']+=1
    counters['blocker_counts'][B.bit_count()]+=1

def audit_low_center(a,D,counters):
    if not all(a[v].bit_count()>=3 for v in bits(D)):
        return
    for d in bits(D):
        for aa,b in itertools.combinations(bits(a[d]),2):
            x=next(bits(a[aa]&~D))
            y=next(bits(a[b]&~D))
            e,=bits(a[x]&D)
            f,=bits(a[y]&D)
            assert len({d,e,f})==3
            crossing=[(u,v) for u in bits(a[e]) for v in bits(a[f]) if a[u]>>v&1]
            assert len(crossing)<=1
            for z in bits(a[e]&~(1<<x)):
                for w in bits(a[f]&~(1<<y)):
                    if a[z]>>w&1 or any(not coverers(a,u,v,maskset([z,w])) for u,v in crossing):
                        continue
                    S=(D&~maskset([d,e,f]))|maskset([aa,b,z,w])
                    verify_minimal(a,S)
                    for sel,uv in [(aa,(aa,x)),(b,(b,y)),(z,(e,z)),(w,(f,w))]:
                        assert coverers(a,*uv,S)==[sel]
                    assert S.bit_count()==D.bit_count()+1
                    counters['low_center_exchanges']+=1

def audit_layers(a,D,counters):
    for r in bits(D):
        if a[r].bit_count()!=2:
            continue
        ds=distances(a,r)
        L3=maskset(v for v in range(len(a)) if ds[v]==3)
        L4=maskset(v for v in range(len(a)) if ds[v]==4)
        W=D&L3
        P0=D&L4
        Y=0
        for v in bits(W):
            Y|=a[v]&L4
            assert a[v]&L4
        assert not Y&P0
        assert all(not a[v]&P0 for v in bits(Y))
        assert all(a[v]&P0 for v in bits(L3 & ~W))
        assert all(a[v]&Y for v in bits(W))
        for u,v in edges(a):
            if not (Y>>u&1 and Y>>v&1):
                continue
            x,=bits(a[u]&W)
            xp,=bits(a[v]&W)
            assert x!=xp
            def treepath(z):
                result=[z]
                while result[-1]!=r:
                    z=result[-1]
                    par=[w for w in bits(a[z]) if ds[w]==ds[z]-1]
                    assert len(par)==1
                    result.append(par[0])
                return result
            left,right=treepath(x),treepath(xp)
            assert left[-2]!=right[-2]
            cyc=list(reversed(left))+[u,v]+right[:-1]
            assert len(cyc)==len(set(cyc))==9
            assert all(a[cyc[i]]>>cyc[(i+1)%9]&1 for i in range(9))
            assert all(D>>cyc[i]&1 for i in (0,3,6))
        if independent(a,Y):
            assert independent(a,Y|P0)
            assert all(a[v]&(Y|P0) for v in bits(L3))
        counters['layer_roots']+=1

def audit_layer_repair(a,counters):
    """Check the obstruction's construction when an independent P exists.

    These test graphs need not be well-ve-covered; the construction must then
    provide two certified minimal sets of different sizes.
    """
    if not a or min(row.bit_count() for row in a)<2:
        return
    for r in range(len(a)):
        ds=distances(a,r)
        B3=maskset(v for v in range(len(a)) if 0<=ds[v]<=3)
        L3=maskset(v for v in range(len(a)) if ds[v]==3)
        L4=maskset(v for v in range(len(a)) if ds[v]==4)
        assert sum((a[v]&B3).bit_count() for v in bits(B3))//2==B3.bit_count()-1
        assert all(a[v]&L4 for v in bits(L3))
        def transversal(available,chosen,covered):
            if covered & L3 == L3:
                return chosen
            potential=covered
            for v in bits(available):
                potential|=a[v]
            if potential & L3 != L3:
                return None
            if not available:
                return None
            v=next(bits(available))
            rest=available & ~(1<<v)
            got=transversal(rest & ~a[v],chosen|(1<<v),covered|a[v])
            return got if got is not None else transversal(rest,chosen,covered)
        P=transversal(L4,0,0)
        if P is None:
            counters['roots_without_transversal']+=1
            continue
        outside=((1<<len(a))-1)&~B3
        A=P
        for v in bits(outside):
            if not a[v]&A:
                A|=1<<v
        assert independent(a,A)
        def ve(s):
            return all(coverers(a,u,v,s) for u,v in edges(a))
        assert ve(A|(1<<r))
        Aprime=A
        for v in bits(A):
            if ve((Aprime&~(1<<v))|(1<<r)):
                Aprime &= ~(1<<v)
        old=Aprime|(1<<r)
        T=Aprime|a[r]
        verify_minimal(a,T)
        for q in bits(Aprime):
            private=[(u,v) for u,v in edges(a) if coverers(a,u,v,old)==[q]]
            assert private
            for u,v in private:
                if coverers(a,u,v,T)==[q]:
                    continue
                if ds[u]>ds[v]:
                    u,v=v,u
                assert ds[u]==2 and ds[v]==3 and ds[q]==4 and a[q]>>v&1
                assert coverers(a,q,v,T)==[q]
                counters['private_edge_repairs']+=1
        small=old
        for v in bits(old):
            if ve(small&~(1<<v)):
                small &= ~(1<<v)
        verify_minimal(a,small)
        assert T.bit_count()>small.bit_count()
        counters['layer_obstruction_certificates']+=1

def theta(lengths):
    n=2
    es=[]
    for length in lengths:
        path=[0]+list(range(n,n+length-1))+[1]
        n+=length-1
        es.extend(zip(path,path[1:]))
    return graph(n,es)

def subdivide(a,length):
    n=len(a)
    es=[]
    for u,v in edges(a):
        path=[u]+list(range(n,n+length-1))+[v]
        n+=length-1
        es.extend(zip(path,path[1:]))
    return graph(n,es)

def blocker_fixture(count,kind='at',close=True):
    # d,a,x,e,p,q,f,y,b = 0,...,8; t=9.
    es=edges(cycle(9))+[(6,9)]
    D=[0,3,6]
    n=10
    for i in range(count):
        h,u,v=n,n+1,n+2
        n+=3
        D.append(h)
        es += [(h,u),(h,v),(1 if kind=='at' else 8,u),(9 if kind=='at' else 4,v)]
    # When t has no blocker neighbor, use a path to a new 9-cycle so delta>=2.
    if close and (count==0 or kind=='bp'):
        h=n
        ring=list(range(n,n+9))
        es += [(9,h+1)]+list(zip(ring,ring[1:]+ring[:1]))
        D += [n,n+3,n+6]
        n+=9
    a=graph(n,es)
    assert efficient(a,maskset(D))
    return a,maskset(D)

def named_cases():
    cases={f'cycle_{n}':cycle(n) for n in range(3,31)}
    cases['empty']=graph(0,[])
    cases['isolated']=graph(1,[])
    cases['edge']=graph(2,[(0,1)])
    cases['path_12']=graph(12,[(i,i+1) for i in range(11)])
    cases['C9_disjoint_C9']=graph(18,edges(cycle(9))+[(u+9,v+9) for u,v in edges(cycle(9))])
    for lengths in itertools.combinations_with_replacement(range(2,11),3):
        if sum(lengths)-1<=24 and sum(lengths[:2])>=8:
            cases['theta_'+'_'.join(map(str,lengths))]=theta(lengths)
    for lengths in [(4,4,4,4),(4,4,4,4,4),(3,5,5,5),(2,6,6,6)]:
        cases['theta_'+'_'.join(map(str,lengths))]=theta(lengths)
    for p,q in [(8,8),(8,9),(9,9),(9,10),(10,10)]:
        for path in range(4):
            cases[f'joined_{p}_{q}_path_{path}']=add_lollipop(cycle(p),0,path,q)
    for n in [8,9,10]:
        cases[f'corona_{n}']=graph(2*n,edges(cycle(n))+[(i,i+n) for i in range(n)])
        # Attaching a pendant TWO-edge path at each vertex gives actual
        # well-ve-covered graphs of large girth with degree-one vertices.
        cases[f'pendant_paths_{n}']=graph(3*n,edges(cycle(n))+[(i,i+n) for i in range(n)]+[(i+n,i+2*n) for i in range(n)])
    bases={
        'K4': graph(4,list(itertools.combinations(range(4),2))),
        'K33': graph(6,[(u,v) for u in range(3) for v in range(3,6)]),
        'cube': graph(8,[(v,v^(1<<j)) for v in range(8) for j in range(3) if v<(v^(1<<j))]),
        'petersen': graph(10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)])}
    for name,a in bases.items():
        for length in [2,3]:
            if len(a)+len(edges(a))*(length-1)<=32:
                cases[f'{name}_subdiv_{length}']=subdivide(a,length)
    # W(3,2): nonzero vectors in F_2^4 and totally isotropic 2-spaces.
    vectors=list(range(1,16))
    def symp(v,w):
        return (((v&3)&(w>>2)).bit_count()+((v>>2)&(w&3)).bit_count())%2
    lines=sorted({tuple(sorted((v,w,v^w))) for v in vectors for w in vectors if v<w and symp(v,w)==0})
    assert len(lines)==15
    cases['W32']=graph(30,[(v-1,15+i) for i,line in enumerate(lines) for v in line])
    fixtures={}
    for kind in ['at','bp']:
        for count in [0,1,2,3]:
            a,D=blocker_fixture(count,kind)
            cases[f'blockers_{kind}_{count}']=a
            fixtures[f'blockers_{kind}_{count}']=D
    return cases,fixtures

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--order',type=int,default=16)
    parser.add_argument('--reuse-generation',action='store_true')
    args=parser.parse_args()
    out=ROOT/'independent-results'
    out.mkdir(exist_ok=True)
    started=time.monotonic()
    if args.reuse_generation:
        previous=json.loads((out/'summary.json').read_text())
        assert previous['exhaustive_order']==args.order
        gencheck=previous['generator_selftest_counts']
        attempts=previous['generation_candidates']
        generated=[]
        for line in (out/'graphs.txt').read_text().splitlines():
            fields=line.split()
            if fields[0].startswith('exhaustive_'):
                values=list(map(int,fields[3:]))
                generated.append(graph(int(fields[1]),list(zip(values[::2],values[1::2]))))
        assert len(generated)==previous['exhaustive_classes']
    else:
        gencheck=selftest_generator()
        print('generator cross-check:',gencheck,flush=True)
        generated,attempts=exhaustive(args.order,8)
    counts=collections.Counter((len(a),girth(a)) for a in generated)
    print('exhaustive classes:',dict(sorted(counts.items())),flush=True)
    cases,fixtures=named_cases()
    for i,a in enumerate(generated):
        cases[f'exhaustive_{i}']=a
    input_path=out/'graphs.txt'
    with input_path.open('w') as f:
        for name,a in cases.items():
            es=edges(a)
            f.write(' '.join(map(str,[name,len(a),len(es)]+[v for e in es for v in e]))+'\n')
    with input_path.open() as f,(out/'exact.jsonl').open('w') as log:
        subprocess.run([str(ROOT/'independent_check')],stdin=f,stdout=log,check=True)
    counters={'exchanges':0,'blocker_counts':collections.Counter(),'layer_roots':0,'aligned_cycles':0,
              'roots_without_transversal':0,'private_edge_repairs':0,'layer_obstruction_certificates':0,
              'low_center_exchanges':0,'three_low_replacements':0}
    passed=[]
    targeted={}
    for line in (out/'exact.jsonl').read_text().splitlines():
        result=json.loads(line)
        name=result['name']
        a=cases[name]
        g=girth(a)
        wvc=len(result['histogram'])==1
        for witness in result['witnesses'].values():
            verify_minimal(a,maskset(witness))
        eligible=(bool(a) and -1 not in distances(a,0) and min(x.bit_count() for x in a)>=2 and g>=8)
        if eligible:
            assert wvc==(len(a)==9 and all(x.bit_count()==2 for x in a)),name
            if wvc:
                passed.append(name)
        if not name.startswith('exhaustive_'):
            targeted[name]={'n':len(a),'girth':g,'histogram':result['histogram']}
        if g>=8:
            audit_layer_repair(a,counters)
            for D in result['efficient_sets']:
                assert efficient(a,D)
                verify_minimal(a,D)
                if min(row.bit_count() for row in a)>=2:
                    audit_low_center(a,D,counters)
                audit_layers(a,D,counters)
                for cyc in aligned_cycles(a,D):
                    counters['aligned_cycles']+=1
                    if all(a[cyc[i]].bit_count()==2 for i in (0,3,6)):
                        for inds in [(1,4,7),(2,5,8)]:
                            replaced=(D&~maskset(cyc[i] for i in (0,3,6)))|maskset(cyc[i] for i in inds)
                            assert replaced.bit_count()==D.bit_count()
                            assert independent(a,replaced) and dominates(a,replaced)
                            if efficient(a,replaced):
                                assert sum(a[cyc[i]].bit_count() for i in inds)==6
                            counters['three_low_replacements']+=1
                    for t in bits(a[cyc[6]] & ~maskset([cyc[5],cyc[7]])):
                        audit_exchange(a,D,cyc,t,counters)
        if name in fixtures:
            assert fixtures[name] in result['efficient_sets']
    summary={'generator_selftest_counts':gencheck,'exhaustive_order':args.order,
             'exhaustive_classes':len(generated),'generation_candidates':attempts,
             'counts_by_order_and_girth':{f'{n},{g}':c for (n,g),c in sorted(counts.items())},
             'graphs_checked':len(cases),'eligible_wvc_cases':passed,
             'local_audits':counters,'targeted_cases':targeted,
             'seconds':round(time.monotonic()-started,2),'passed':True}
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps({k:v for k,v in summary.items() if k!='targeted_cases'},indent=2),flush=True)

if __name__=='__main__':
    main()
