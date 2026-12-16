#!/usr/bin/env python3
"""Standalone exact checker. Usage: python3 check.py [witness.txt]."""
import argparse
import math
from collections import Counter


def check(path,minimum_degrees=5):
    lines=open(path).read().splitlines()
    assert lines, 'Empty input'
    n=int(lines[0])
    assert n>=3 and len(lines)==n+1, 'Wrong number of rows'
    assert all(len(s)==n and set(s)<=set('01') for s in lines[1:]), 'Not square 0/1'
    N=[[int(v) for v in s] for s in lines[1:]]
    G=[[sum(a*b for a,b in zip(r,s)) for s in N] for r in N]
    rd=[G[i][i] for i in range(n)]
    cd=[sum(N[i][j] for i in range(n)) for j in range(n)]
    ts=[]
    for t in range(1,min(rd)):
        if all(G[i][j]>0 and G[i][j]**2==(rd[i]-t)*(rd[j]-t)
               for i in range(n) for j in range(i)):
            ts.append(t)
    assert len(ts)==1, f'Expected unique positive integral b^2, found {ts}'
    t=ts[0]
    H=[[G[i][j]-(t if i==j else 0) for j in range(n)] for i in range(n)]
    assert all(v>0 for row in H for v in row)
    # Explicit vanishing 2x2 minors, as well as the squared-entry test above.
    assert all(H[i][j]*H[0][0]==H[i][0]*H[0][j] for i in range(n) for j in range(n))
    ds=sorted(set(rd+cd))
    L=t+sum(H[i][i] for i in range(n))
    print('n =',n,'; b^2 =',t,'; theta_1^2 =',L)
    print('Row degrees:',dict(sorted(Counter(rd).items())))
    print('Column degrees:',dict(sorted(Counter(cd).items())))
    print('Distinct valencies:',ds,'; count =',len(ds))
    assert len(ds)>=minimum_degrees, f'Need at least {minimum_degrees} distinct degrees'
    if n<=60:
        import sympy as sp
        z=sp.Symbol('z')
        gram=sp.Matrix(G)
        expected=sp.Poly((z-L)*(z-t)**(n-1),z)
        assert gram.charpoly(z).as_poly()==expected
        adjacency=sp.zeros(2*n)
        adjacency[:n,n:]=sp.Matrix(N)
        adjacency[n:,:n]=sp.Matrix(N).T
        expected_a=sp.Poly((z*z-L)*(z*z-t)**(n-1),z)
        assert adjacency.charpoly(z).as_poly()==expected_a
        print('Exact SymPy adjacency characteristic polynomial:',sp.factor(expected_a.as_expr()))
        print('Exact spectrum:',{str(sp.sqrt(L)):1,str(-sp.sqrt(L)):1,
                                 str(sp.sqrt(t)):n-1,str(-sp.sqrt(t)):n-1})
    print('PASS: positive rank-one Gram update, nonsingular, connected, four eigenvalues.')
    return N,t,L


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('path',nargs='?',default='witness.txt')
    p.add_argument('--minimum-degrees',type=int,default=5,
                   help='Default 5; lower only for explicit regression examples.')
    a=p.parse_args()
    check(a.path,a.minimum_degrees)
