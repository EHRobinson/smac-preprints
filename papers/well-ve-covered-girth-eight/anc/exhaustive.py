"""All connected min-degree-two girth-eight graphs by generalized ears.

Canonical labels use exact individualization/refinement, not a hash heuristic.
Open ears, closed ears, and a path leading to a new cycle cover the block tree.
"""
import argparse
import collections
import json
import pathlib
import subprocess
import time
from experiments import Graph, cycle, verify

def canonical(g):
    a=g.adj()
    bydeg=collections.defaultdict(list)
    for v in range(g.n):bydeg[len(a[v])].append(v)
    initial=[tuple(bydeg[d]) for d in sorted(bydeg)]
    def rec(part):
        while True:
            idx={v:i for i,cell in enumerate(part) for v in cell}
            nxt=[]
            for cell in part:
                groups=collections.defaultdict(list)
                for v in cell:
                    sig=[0]*len(part)
                    for w in a[v]:sig[idx[w]]+=1
                    groups[tuple(sig)].append(v)
                nxt.extend(tuple(groups[s]) for s in sorted(groups))
            if len(nxt)==len(part):break
            part=nxt
        if len(part)==g.n:
            order=[cell[0] for cell in part]
            return ''.join('1' if order[j] in a[order[i]] else '0' for j in range(g.n) for i in range(j))
        k=min((len(c),i) for i,c in enumerate(part) if len(c)>1)[1]
        cell=part[k]
        return min(rec(part[:k]+[(v,),tuple(w for w in cell if w!=v)]+part[k+1:]) for v in cell)
    return rec(initial)

def fromkey(n,key):
    pairs=[(i,j) for j in range(n) for i in range(j)]
    return Graph(n,[e for e,b in zip(pairs,key) if b=='1'])

def main(N):
    seen=[set() for i in range(N+1)];q=collections.deque([cycle(8)])
    seen[8].add(canonical(q[0]));start=time.monotonic();trials=0
    proc=subprocess.Popen(['./vecheck'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    out=open(f'exhaustive_{N}.jsonl','w')
    while q:
        g=q.popleft();a=g.adj();proc.stdin.write(g.line()+'\n');proc.stdin.flush()
        r=json.loads(proc.stdout.readline());r['edges']=sorted(g.edges)
        r['min_private']=verify(g,r['min_set']);r['max_private']=verify(g,r['max_set'])
        assert r['girth']==8 and r['delta']>=2 and r['complete']
        out.write(json.dumps(r)+'\n');out.flush()
        if r['min_found']==r['max_found']:print('COUNTEREXAMPLE?',r,flush=True)
        candidates=[]
        for u in range(g.n):
            ds=g.distances(u)
            for v in range(u+1,g.n):
                for length in range(max(1,8-ds[v]),N-g.n+2):
                    h=g.copy();h.path(u,v,length);candidates.append(h)
            for length in range(8,N-g.n+2):
                h=g.copy();h.path(u,u,length);candidates.append(h)
            for bridge in range(1,N-g.n-6):
                for length in range(8,N-g.n-bridge+2):
                    h=g.copy();v=h.n;h.n+=1;h.path(u,v,bridge);h.path(v,v,length);candidates.append(h)
        for h in candidates:
            trials+=1;key=canonical(h)
            if key not in seen[h.n]:
                seen[h.n].add(key);q.append(fromkey(h.n,key))
        if sum(map(len,seen))%100==0:print('seen',sum(map(len,seen)),'queue',len(q),'trials',trials,flush=True)
    proc.stdin.close();proc.wait();out.close()
    summary={'N':N,'counts':{i:len(s) for i,s in enumerate(seen) if s},'ear_trials':trials,'seconds':time.monotonic()-start}
    print(json.dumps(summary),flush=True)
    pathlib.Path(f'exhaustive_{N}_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('N',type=int,nargs='?',default=14);args=p.parse_args();main(args.N)
