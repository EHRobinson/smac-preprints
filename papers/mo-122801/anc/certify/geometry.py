"""Rational construction of the limit chains A and B_0 (delta -> 0) for mo-122801.
Every coordinate is a fractions.Fraction.  Floating point is used only to choose some design
parameters, which are then rounded to explicit rationals by q(): the sites (decimal literals in SITES),
the multipliers s_i, v_i of the unnormalised vectors d_i, N_i (math.sqrt in approx_inv_norm) and the x- and y-coordinates of the swing path
(atan2, cos, sin in low_route).  Everything computed from those rationals is exact."""
from fractions import Fraction as F

def v3(*c): return tuple(F(x) for x in c)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(s,a): return tuple(F(s)*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def q(x, den=1000): return F(x).limit_denominator(den)   # rational rounding of a design constant

Z, X = v3(0,0,1), v3(1,0,0)
# the two screws, pitch h = 1:  xi about the z-axis, eta about the x-axis.  Twist = (omega, v).
XI, ETA = (Z, Z), (X, X)
def vel(tw, p): return add(cross(tw[0], p), tw[1])    # velocity of point p under twist tw

SITES = [v3(q(3.6),q(-1.9),q(-3.1)), v3(q(0.3),q(1.6),q(2.2)), v3(q(3.8),q(1.0),q(2.8)), v3(q(0.3),q(-3.5),q(1.6))]

def site(p):
    a = vel(XI, p)                       # rail direction (unnormalised)
    N = cross(vel(XI,p), vel(ETA,p))     # rail normal inside the slot plane (unnormalised)
    d = cross(N, a)                      # needle direction = normal of the slot plane
    if d[2] < 0: d = mul(-1, d)
    return dict(p=p, a=a, N=N, d=d)
S = [site(p) for p in SITES]

def approx_inv_norm(v, scale):           # rational close to scale/|v|; only the multipliers s_i, v_i depend on it
    import math
    return q(scale / math.sqrt(float(dot(v,v))), 10**6)

ELL, V, H1, H2, RF, DEPTH = 1, F(3,2), 30, 35, 15, -30
U = [add(s['p'], mul(approx_inv_norm(s['d'],ELL), s['d'])) for s in S]   # upper needle ends
L = [sub(s['p'], mul(approx_inv_norm(s['d'],ELL), s['d'])) for s in S]   # lower needle ends
E = [(sub(s['p'], mul(approx_inv_norm(s['N'],V), s['N'])), add(s['p'], mul(approx_inv_norm(s['N'],V), s['N']))) for s in S]

def up_route(a, b, hh): return [v3(a[0],a[1],hh), v3(b[0],b[1],hh)]
def low_route(a, b):
    import math
    fa=[float(x) for x in a]; fb=[float(x) for x in b]
    ang_a=math.atan2(fa[1],fa[0]); ang_b=math.atan2(fb[1],fb[0])
    da=(ang_b-ang_a+math.pi)%(2*math.pi)-math.pi
    pts=[v3(q(RF*math.cos(ang_a)),q(RF*math.sin(ang_a)),a[2])]
    for k in (1,2,3):
        an=ang_a+da*k/4
        pts.append(v3(q(1.1*RF*math.cos(an)),q(1.1*RF*math.sin(an)), a[2]+(b[2]-a[2])*F(k,4)))
    pts.append(v3(q(RF*math.cos(ang_b)),q(RF*math.sin(ang_b)),b[2]))
    return pts

A_PTS = [L[0],U[0]] + up_route(U[0],U[1],H1) + [U[1],L[1]] + low_route(L[1],L[2]) + [L[2],U[2]] + up_route(U[2],U[3],H2) + [U[3],L[3]]
B_PTS = []
for i in range(4):
    if i>0: B_PTS.append(v3(E[i][0][0],E[i][0][1],DEPTH))
    B_PTS += [E[i][0], E[i][1]]
    if i<3: B_PTS.append(v3(E[i][1][0],E[i][1][1],DEPTH))
A_SEGS = [(A_PTS[k],A_PTS[k+1]) for k in range(len(A_PTS)-1)]
B_SEGS = [(B_PTS[k],B_PTS[k+1]) for k in range(len(B_PTS)-1)]
NEEDLE = {0:0, 4:1, 11:2, 15:3}        # A segment index -> site
SITESEG = {0:0, 4:1, 8:2, 12:3}        # B_0 segment index -> site (limit of the slot at that site)
assert all({A_SEGS[k][0],A_SEGS[k][1]}=={L[i],U[i]} for k,i in NEEDLE.items())
assert all({B_SEGS[k][0],B_SEGS[k][1]}=={E[i][0],E[i][1]} for k,i in SITESEG.items())
