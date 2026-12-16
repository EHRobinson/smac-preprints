#!/usr/bin/env python3
"""Deterministic 46 x 46 witness; standard-library-only construction."""
from itertools import product
from pathlib import Path


def construct():
    # G = Z_5 x F_3^2, ordered lexicographically.
    points=list(product(range(5),range(3),range(3)))
    lines=[{(a,0) for a in range(3)},
           {(0,a) for a in range(3)},
           {(a,a) for a in range(3)},
           {(a,2*a%3) for a in range(3)}]
    D={(i+1,a,b) for i,line in enumerate(lines) for a,b in line}
    B=[[int(((h-g)%5,(c-a)%3,(d-b)%3) in D)
        for h,c,d in points] for g,a,b in points]
    assert all(sum(row)==12 for row in B)
    assert all(sum(B[i][k]*B[j][k] for k in range(45))==(12 if i==j else 3)
               for i in range(45) for j in range(45))
    T={(0,0),(0,1)}
    u=[int((a,b) in T) for g,a,b in points]
    assert sum(u)==10
    assert all(sum(B[i][j]*u[j] for j in range(45))==2+3*u[i] for i in range(45))
    assert all(sum(B[i][j]*u[i] for i in range(45))==2+3*u[j] for j in range(45))
    N=[u+[0]]+[[1-v if u[i] else v for v in B[i]]+[1] for i in range(45)]
    w=[1]+[2+3*v for v in u]
    assert all(sum(N[i][k]*N[j][k] for k in range(46))==9*int(i==j)+w[i]*w[j]
               for i in range(46) for j in range(46))
    return N


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('output',nargs='?',default='witness.txt')
    a=p.parse_args()
    N=construct()
    Path(a.output).write_text(str(len(N))+'\n'+'\n'.join(''.join(map(str,row)) for row in N)+'\n')
    print('Wrote',a.output)
