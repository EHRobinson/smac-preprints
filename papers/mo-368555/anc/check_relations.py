"""Exact check of the primitive relations of the toric surface S (mori-cone-lattice article).
Rays v0..v7 = (1,0),(1,1),(1,2),(0,1) and their negatives, cones between consecutive rays."""
from fractions import Fraction as F
from collections import Counter
V=[(1,0),(1,1),(1,2),(0,1),(-1,0),(-1,-1),(-1,-2),(0,-1)]
n=8
for i in range(n):
    a,b=V[i],V[(i+1)%n]; assert a[0]*b[1]-a[1]*b[0]==1   # smooth, counterclockwise
def relation(i,j):
    s=(V[i][0]+V[j][0],V[i][1]+V[j][1])
    for k in range(n):
        a,b=V[k],V[(k+1)%n]
        # solve s = x a + y b
        x=F(s[0]*b[1]-s[1]*b[0]); y=F(a[0]*s[1]-a[1]*s[0])
        if x>=0 and y>=0:
            r=[0]*n; r[i]+=1; r[j]+=1; r[k]-=x; r[(k+1)%n]-=y
            assert all(c.denominator==1 for c in map(F,r))
            return [int(c) for c in r]
rels={}
for i in range(n):
    for j in range(i+2,n):
        if (j-i)%n in (1,n-1): continue
        rels[(i,j)]=relation(i,j)
print(len(rels),"nonadjacent pairs")
print("coordinate sums:",sorted(Counter(sum(r) for r in rels.values()).items()))
for p,r in rels.items(): print(p,r,sum(r))
h=[1,-1]*4
assert sum(h[i]*V[i][0] for i in range(n))==0 and sum(h[i]*V[i][1] for i in range(n))==0
R=[rels[(0,2)],rels[(2,4)],rels[(4,6)],rels[(0,6)]]
assert [sum(r[k] for r in R) for k in range(n)]==[2*c for c in h]
print("h = (r0+r1+r2+r3)/2 =",h,"; sum h_i v_i = 0")
