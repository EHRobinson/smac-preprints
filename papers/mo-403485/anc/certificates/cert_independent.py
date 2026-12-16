"""Independent second check (mpmath interval arithmetic), sharing no code with cert_exact.py
and NOT using the mixed-area / Steiner formula.

It builds the boundary of L = (1-t) D + t R pointwise (support points add under Minkowski sums),
takes N boundary points, and computes the shoelace area of the inscribed polygon in interval
arithmetic. That polygon lies inside the convex body L, so its area is a rigorous LOWER bound
for area(L). It then checks this lower bound exceeds an interval UPPER bound for (pi - sqrt3)/2,
the area of a regular Reuleaux triangle of width 1. Containment L in T is checked with the
support function of L at the three outward side normals (a convex body lies in T iff
h_L(u_i) <= h_i for the three sides).
"""
from mpmath import iv, mpf
iv.dps = 40

s3 = iv.sqrt(3)
pi = iv.pi
t = iv.mpf(2) / 3
r = 2 * s3 - 3                      # inradius (independently: area sqrt3 / semiperimeter (2+sqrt3))
r_check = s3 / (2 + s3)
assert abs(float((r - r_check).mid)) < 1e-30
I = (iv.mpf(0), r)
V = [(iv.mpf(0), iv.mpf(1)), (iv.mpf(-0.5), 1 - s3 / 2), (iv.mpf(0.5), 1 - s3 / 2)]

def dot(p, q): return p[0] * q[0] + p[1] * q[1]

def support_point_R(u):
    """support point of R = cap of unit disks about V in direction u (u exact-ish interval unit vector).
    Candidates: the vertices, and V_k + u when that point is within distance 1 of the other vertices."""
    best = None
    cands = list(V)
    for k in range(3):
        p = (V[k][0] + u[0], V[k][1] + u[1])
        ok = True
        for j in range(3):
            if j == k: continue
            d2 = (p[0] - V[j][0])**2 + (p[1] - V[j][1])**2
            if float(d2.a) > 1 + 1e-25: ok = False      # clearly outside
        if ok: cands.append(p)
    vals = [dot(p, u) for p in cands]
    k = max(range(len(cands)), key=lambda i: float(vals[i].mid))
    return cands[k]

# containment of L in T via support function at side normals
sides = [((iv.mpf(0), iv.mpf(-1)), iv.mpf(0)),
         ((iv.mpf(0.5), s3 / 2), s3 / 2),
         ((iv.mpf(-0.5), s3 / 2), s3 / 2)]
for u, h in sides:
    hR = max((dot(p, u) for p in [V[0], V[1], V[2]] + [(V[k][0] + u[0], V[k][1] + u[1]) for k in range(3)]
              if all(float(((p[0]-V[j][0])**2 + (p[1]-V[j][1])**2).a) <= 1 + 1e-25 for j in range(3))),
             key=lambda z: float(z.mid))
    hD = dot(I, u) + r
    hL = (1 - t) * hD + t * hR
    print('side normal', [float(x.mid) for x in u], ' h_L =', hL, ' h_T =', h, ' slack =', h - hL)
    assert float((h - hL).a) >= -1e-30
print('L subset T (up to 1e-30 rounding; exact tangency is proved in cert_exact.py)')

N = 20000
pts = []
for k in range(N):
    th = 2 * pi * k / N
    u = (iv.cos(th), iv.sin(th))
    pR = support_point_R(u)
    x = ((1 - t) * (I[0] + r * u[0]) + t * pR[0], (1 - t) * (I[1] + r * u[1]) + t * pR[1])
    pts.append(x)
area = iv.mpf(0)
for k in range(N):
    p, q = pts[k], pts[(k + 1) % N]
    area += p[0] * q[1] - p[1] * q[0]
area = area / 2
bound = (pi - s3) / 2
print('inscribed-polygon area of L (lower bound for area(L)):', area)
print('(pi - sqrt3)/2  (area of any Reuleaux triangle of width <= 1):', bound)
print('certified margin >=', area.a - bound.b)
assert area.a > bound.b
print('INDEPENDENT CHECK PASSED: area(L) > (pi - sqrt3)/2')
