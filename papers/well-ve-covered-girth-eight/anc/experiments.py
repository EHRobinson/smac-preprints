"""Offline graph construction/search and independent certificate verification."""
import argparse
import collections
import itertools
import json
import pathlib
import random
import subprocess
import time

ROOT = pathlib.Path(__file__).resolve().parent

class Graph:
    def __init__(self, n=0, edges=()):
        self.n = n
        self.edges = set(tuple(sorted(e)) for e in edges)
    def path(self, u, v, length):
        assert length >= 1
        vertices = [u] + list(range(self.n, self.n + length - 1)) + [v]
        self.n += length - 1
        for a, b in zip(vertices, vertices[1:]):
            assert a != b and tuple(sorted((a,b))) not in self.edges
            self.edges.add(tuple(sorted((a,b))))
        return vertices
    def copy(self):
        return Graph(self.n, self.edges)
    def adj(self):
        a = [set() for _ in range(self.n)]
        for u,v in self.edges:
            a[u].add(v); a[v].add(u)
        return a
    def line(self):
        return f'{self.n} {len(self.edges)} ' + ' '.join(f'{u} {v}' for u,v in sorted(self.edges))
    def distances(self, root):
        a=self.adj(); d={root:0}; q=collections.deque([root])
        while q:
            u=q.popleft()
            for v in a[u]:
                if v not in d:
                    d[v]=d[u]+1; q.append(v)
        return d
    def girth(self):
        ans=self.n+1; a=self.adj()
        for r in range(self.n):
            d={r:0}; p={r:-1}; q=collections.deque([r])
            while q:
                u=q.popleft()
                for v in a[u]:
                    if v not in d:
                        d[v]=d[u]+1;p[v]=u;q.append(v)
                    elif v!=p[u]:
                        ans=min(ans,d[u]+d[v]+1)
        return 0 if ans==self.n+1 else ans

def cycle(n):
    return Graph(n, [(i,(i+1)%n) for i in range(n)])

def theta(lengths):
    g=Graph(2)
    for k in lengths:g.path(0,1,k)
    return g

def dumbbell(a,b,bridge):
    g=Graph(1);g.path(0,0,a)
    if bridge:
        v=g.n;g.n+=1;g.path(0,v,bridge)
    else:v=0
    g.path(v,v,b)
    return g

def subdivide(n,edges,lengths):
    g=Graph(n)
    for (u,v),k in zip(edges,lengths):g.path(u,v,k)
    return g

def verify(g,s):
    s=set(s);a=g.adj()
    assert all(not (a[v]&s) for v in s), 'not independent'
    private={}
    for u,v in sorted(g.edges):
        hit=s&({u,v}|a[u]|a[v])
        assert hit, f'uncovered edge {u,v}'
        if len(hit)==1:private[next(iter(hit))]=(u,v)
    assert private.keys()==s, f'no private edge for {s-private.keys()}'
    return {str(k):list(v) for k,v in private.items()}

def families(seed=1729):
    rng=random.Random(seed)
    for n in range(3,41):yield f'cycle_{n}',cycle(n)
    for k in range(3,7):
        for ls in itertools.combinations_with_replacement(range(1,13),k):
            if ls[0]+ls[1]==8 and sum(ls)-k+2<=45:
                yield 'theta_'+'_'.join(map(str,ls)),theta(ls)
    for b in range(8,25):
        for bridge in range(0,9):
            yield f'dumbbell_8_{b}_{bridge}',dumbbell(8,b,bridge)
    # Cycles with one ear, including a returning ear; all choices by dihedral symmetry.
    for n in range(8,21):
        for d in range(n//2+1):
            for length in range(2,13):
                if (d==0 and min(n,length)==8) or (d>0 and min(n,d+length)==8):
                    g=cycle(n);g.path(0,d,length)
                    yield f'ear_C{n}_{d}_{length}',g
    bases=[('K4',4,list(itertools.combinations(range(4),2))),
           ('K5',5,list(itertools.combinations(range(5),2))),
           ('K33',6,[(i,j) for i in range(3) for j in range(3,6)]),
           ('cube',8,[(i,i^(1<<j)) for i in range(8) for j in range(3) if i<i^(1<<j)]),
           ('Petersen',10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)])]
    for name,n,es in bases:
        for it in range(2500):
            ls=[rng.randrange(1,6) for e in es]
            g=subdivide(n,es,ls)
            if g.n<=90 and g.girth()==8:
                yield f'subdiv_{name}_{it}',g
    # Multi-ear additions, always retaining the original 8-cycle and delta>=2.
    for it in range(4000):
        g=cycle(8)
        for j in range(rng.randrange(1,7)):
            u=rng.randrange(g.n);v=rng.randrange(g.n)
            dist=g.distances(u)[v]
            length=rng.randrange(max(2,8-dist),max(3,8-dist)+5)
            if u==v:length=max(length,8)
            if g.n+length-1>110:break
            g.path(u,v,length)
        yield f'random_ears_{it}',g

def run_search(out,full=False,limit=1000000):
    cmd=[str(ROOT/'vecheck')]+([] if full else ['--witness'])+['--limit',str(limit)]
    proc=subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    totals=collections.Counter();start=time.monotonic()
    with open(out,'w') as f:
        for name,g in families():
            proc.stdin.write(g.line()+'\n');proc.stdin.flush()
            r=json.loads(proc.stdout.readline());r['name']=name
            if r['min_found']>=0:r['min_private']=verify(g,r['min_set'])
            if r['max_found']>=0:r['max_private']=verify(g,r['max_set'])
            r['edges']=[list(e) for e in sorted(g.edges)]
            status='unequal' if r['min_found']<r['max_found'] else ('uniform' if r['complete'] else 'unknown')
            r['status']=status;totals[status]+=1
            f.write(json.dumps(r)+'\n');f.flush()
            if r['girth']==8 and status!='unequal':print('ATTENTION',name,status,r['n'],flush=True)
            if sum(totals.values())%500==0:print(sum(totals.values()),dict(totals),round(time.monotonic()-start,2),flush=True)
    proc.stdin.close();proc.wait()
    print('DONE',dict(totals),round(time.monotonic()-start,2),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',default='search.jsonl');p.add_argument('--full',action='store_true');p.add_argument('--limit',type=int,default=1000000);args=p.parse_args()
    run_search(args.out,args.full,args.limit)
