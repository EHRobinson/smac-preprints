"""Exact linear algebra over the rationals (fractions.Fraction)."""
from fractions import Fraction as F
def rank(M):
    M=[list(map(F,r)) for r in M]; rk=0; cols=len(M[0])
    for c in range(cols):
        piv=next((i for i in range(rk,len(M)) if M[i][c]!=0),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]
        for i in range(len(M)):
            if i!=rk and M[i][c]!=0:
                f=M[i][c]/M[rk][c]; M[i]=[x-f*y for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk
def det(M):
    M=[list(map(F,r)) for r in M]; n=len(M); d=F(1)
    for c in range(n):
        piv=next((i for i in range(c,n) if M[i][c]!=0),None)
        if piv is None: return F(0)
        if piv!=c: M[c],M[piv]=M[piv],M[c]; d=-d
        d*=M[c][c]
        for i in range(c+1,n):
            f=M[i][c]/M[c][c]; M[i]=[x-f*y for x,y in zip(M[i],M[c])]
    return d
def is_pos_def(M):   # Sylvester's criterion, exact
    return all(det([r[:k] for r in M[:k]])>0 for k in range(1,len(M)+1))
def matmul(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def T(A): return [list(c) for c in zip(*A)]
