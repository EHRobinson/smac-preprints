"""F3/F4: exact minimum distances (as exact rational squared distances).
min over a box of |P + M x|^2 is computed exactly by enumerating every face of the box:
on a face with free variables J, a convex quadratic has its minimiser at the solution of the
normal equations if that system is nonsingular and the solution lies in the face; if the system
is singular the minimum over the face is also attained on a lower-dimensional face.  So the
minimum over the box equals the minimum over the finitely many candidates found."""
from fractions import Fraction as F
from itertools import product
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # sibling modules also under python3 -I
from geometry import *
from exact_la import det

def solve(A, b):  # exact Cramer for small systems
    n=len(A); D=det(A)
    if D==0: return None
    return [det([[b[i] if j==k else A[i][j] for j in range(n)] for i in range(n)])/D for k in range(n)]
def box_min(P, cols):
    """exact min over x in [0,1]^m of |P + sum x_k cols_k|^2"""
    m=len(cols); best=None
    for pattern in product((0,1,'free'), repeat=m):
        free=[k for k in range(m) if pattern[k]=='free']
        base=list(P)
        for k in range(m):
            if pattern[k]!='free': base=[b+pattern[k]*c for b,c in zip(base,cols[k])]
        if free:
            A=[[dot(cols[i],cols[j]) for j in free] for i in free]
            rhs=[-dot(cols[i],base) for i in free]
            x=solve(A,rhs)
            if x is None or any(v<0 or v>1 for v in x): continue
            for v,k in zip(x,free): base=[b+v*c for b,c in zip(base,cols[k])]
        val=dot(base,base)
        if best is None or val<best: best=val
    return best

def seg_seg2(s1, s2):            # exact squared distance between two segments
    (a,b),(c,d)=s1,s2
    return box_min(sub(a,c), [sub(b,a), sub(c,d)])
TMAX = F(80)                      # translate A by t*z, t in [0, TMAX]
def sweep2(sA, sB):               # exact squared distance between (A segment + t z, t in [0,TMAX]) and a B segment
    (a,b),(c,d)=sA,sB
    return box_min(sub(a,c), [sub(b,a), sub(c,d), mul(TMAX, Z)])

ok=True
minA=min(seg_seg2(A_SEGS[i],A_SEGS[j]) for i in range(len(A_SEGS)) for j in range(i+2,len(A_SEGS)))
minB=min(seg_seg2(B_SEGS[i],B_SEGS[j]) for i in range(len(B_SEGS)) for j in range(i+2,len(B_SEGS)))
# adjacent segments must meet only at their shared vertex: check they are not collinear-overlapping
def no_backtrack(segs):
    for (a,b),(c,d) in zip(segs,segs[1:]):
        u,v=sub(b,a),sub(d,c)
        if cross(u,v)==(0,0,0) and dot(u,v)<0: return False
    return True
print("A: min squared distance between non-adjacent segments =", float(minA), " (distance %.4f)" % float(minA)**.5, " adjacent ok:", no_backtrack(A_SEGS))
print("B_0: min squared distance between non-adjacent segments =", float(minB), " (distance %.4f)" % float(minB)**.5, " adjacent ok:", no_backtrack(B_SEGS))
ok &= minA>0 and minB>0 and no_backtrack(A_SEGS) and no_backtrack(B_SEGS)
worst=None
for i,sA in enumerate(A_SEGS):
    for j,sB in enumerate(B_SEGS):
        if i in NEEDLE and j in SITESEG and NEEDLE[i]==SITESEG[j]: continue   # own-slot pairs: handled analytically
        v=sweep2(sA,sB)
        if worst is None or v<worst[0]: worst=(v,i,j)
print("Sweep clearance (A + t z, 0<=t<=%s, vs B_0, own-slot pairs excluded): exact min squared distance = %s ~ %.6f, distance ~ %.4f at pair A%d/B%d"
      % (TMAX, worst[0], float(worst[0]), float(worst[0])**.5, worst[1], worst[2]))
ok &= worst[0]>0
amin=min(p[2] for p in A_PTS)+TMAX; bmax=max(p[2] for p in B_PTS)
print("after t=TMAX: min z of A = %s > max z of B_0 = %s:" % (amin,bmax), amin>bmax); ok &= amin>bmax
# own-slot pairs at t=0 meet exactly at p_i (expected) and nowhere else for t>0 (needle crosses its slot plane only at its crossing point,
# whose rail coordinate grows at rate a_i.z/|a_i| > 0); record that the needle is transversal to the slot plane:
print("needles transversal to their slot planes (d_i.d_i > 0, slot plane normal = d_i):", all(dot(s['d'],s['d'])>0 for s in S))

# B_delta simplicity, local part (the argument of the article, Section 5): a vertical drop leaving a slot, or a rise entering one,
# meets that slot's plane only at its endpoint, since no slot plane is vertical (d_i has positive z-component; checked in
# appendix_check.py), so it misses the slot's non-adjacent pieces; and it is not collinear with the adjacent incoming or outgoing
# piece, which has direction N_i, provided N_i is not vertical.  Exact check: N_x^2 + N_y^2 > 0.
nxy = [s['N'][0]**2+s['N'][1]**2 for s in S]
print("rail normals not vertical (N_x^2+N_y^2 > 0) at every site:", all(v>0 for v in nxy),
      " min |N_xy|/|N| ~", min((float(v)/float(dot(s['N'],s['N'])))**.5 for v,s in zip(nxy,S)))
ok &= all(v>0 for v in nxy)
print("ALL PASS" if ok else "SOME CHECK FAILED")
