"""Exact certificate (sympy) for the numerical part of the mo-403485 disproof.

Triangle T: A=(0,1), B=(-sqrt3,0), C=(sqrt3,0)  (angles 120, 30, 30; altitude from A = 1).
Checks:
 1. T has altitude 1 from A, so every body in T has width <= 1 (width in direction (0,1)).
 2. Incircle radius r = 2*sqrt3 - 3, incenter (0, r).
 3. Regular Reuleaux triangle R of width 1 with vertices A, (+-1/2, 1-sqrt3/2) lies in T:
    each of its three defining disks of radius 1 lies in one side half-plane of T.
 4. Area of L = (1/3) D + (2/3) R  =  (4a + 4b + c)/9 with a=(pi-sqrt3)/2, b=r*pi/2, c=pi r^2,
    and (4a+4b+c)/9 > a  <=>  pi < (240+125 sqrt3)/143, which holds.
"""
import sympy as sp

s3 = sp.sqrt(3)
A = sp.Matrix([0, 1]); B = sp.Matrix([-s3, 0]); C = sp.Matrix([s3, 0])
P = [A, B, C]

def side(p, q, opp):
    """outward unit normal u and offset h of the side pq (so T subset {x: u.x <= h})."""
    d = q - p
    n = sp.Matrix([d[1], -d[0]])
    n = n / sp.sqrt(n.dot(n))
    if (n.dot(opp - p)).simplify() > 0:
        n = -n
    return sp.simplify(n), sp.simplify(n.dot(p))

sides = {'BC': side(B, C, A), 'CA': side(C, A, B), 'AB': side(A, B, C)}
for k, (u, h) in sides.items():
    print(k, 'u =', list(u), 'h =', h)

# 1. altitude from A to BC
alt = sp.simplify(A[1] - 0)
assert alt == 1
area_T = sp.Rational(1, 2) * (2 * s3) * 1
print('area(T) =', area_T, '; altitude from A =', alt)

# 2. incircle
la, lb, lc = (B - C).norm(), (C - A).norm(), (A - B).norm()
semi = sp.simplify((la + lb + lc) / 2)
r = sp.simplify(area_T / semi)
r = sp.nsimplify(sp.radsimp(r))
print('inradius r =', r)
assert sp.simplify(r - (2 * s3 - 3)) == 0
I = sp.Matrix([0, r])
for k, (u, h) in sides.items():
    assert sp.simplify(u.dot(I) + r - h) == 0   # incircle tangent to each side
print('incircle centre (0,r) tangent to all three sides: OK')

# 3. Reuleaux triangle R, width 1
V1 = A; V2 = sp.Matrix([-sp.Rational(1, 2), 1 - s3 / 2]); V3 = sp.Matrix([sp.Rational(1, 2), 1 - s3 / 2])
for X, Y in [(V1, V2), (V2, V3), (V3, V1)]:
    assert sp.simplify((X - Y).dot(X - Y) - 1) == 0
print('R vertices pairwise at distance 1: OK')
# R = B(V1,1) cap B(V2,1) cap B(V3,1). A disk B(c,1) lies in {u.x<=h} iff u.c + 1 <= h.
uBC, hBC = sides['BC']; uCA, hCA = sides['CA']; uAB, hAB = sides['AB']
checks = [('B(V1,1) in half-plane BC', sp.simplify(hBC - (uBC.dot(V1) + 1))),
          ('B(V3,1) in half-plane AB', sp.simplify(hAB - (uAB.dot(V3) + 1))),
          ('B(V2,1) in half-plane CA', sp.simplify(hCA - (uCA.dot(V2) + 1)))]
for name, slack in checks:
    print(name, ': slack =', slack)
    assert slack >= 0
print('R subset T: OK (each defining disk lies in one side half-plane; all slacks are 0, i.e. tangent)')

# 4. area inequality
pi = sp.pi
a = (pi - s3) / 2               # area of R  (regular Reuleaux triangle of width 1)
b = r * pi / 2                  # mixed area V(D,R) = r*per(R)/2, per(R) = pi
c = pi * r**2                   # area of D
t = sp.Rational(2, 3)
areaL = sp.expand((1 - t)**2 * c + 2 * t * (1 - t) * b + t**2 * a)
diff = sp.simplify(areaL - a)
print('area(L) - (pi-sqrt3)/2 =', diff, '~', sp.N(diff, 15))
# diff = [pi(15 - 8 sqrt3 - 5/2) + (5/2) sqrt3]/9 ; show positive with rational bounds
lhs = sp.simplify(9 * diff)
print('9*(area(L) - a) =', sp.expand(lhs))
bound = (240 + 125 * s3) / 143
assert sp.simplify(sp.expand(lhs) - sp.expand((8 * s3 - sp.Rational(25, 2)) * (bound - pi))) == 0
print('9*(area(L)-a) = (8 sqrt3 - 25/2) * ((240+125 sqrt3)/143 - pi)')
# 8 sqrt3 > 25/2 since 192 > 156.25; (240+125 sqrt3)/143 > (240+125*17/10)/143 = 452.5/143 > 3.16 > 22/7 > pi
assert 192 > sp.Rational(625, 4)
assert sp.Rational(17, 10)**2 < 3
assert (240 + 125 * sp.Rational(17, 10)) / 143 > sp.Rational(22, 7)
print('8 sqrt3 > 25/2, and (240+125 sqrt3)/143 > 905/286 > 22/7 > pi  =>  area(L) > (pi-sqrt3)/2')
print('area(L) =', sp.N(areaL, 15), ' Reuleaux bound =', sp.N(a, 15), ' margin =', sp.N(diff, 6))
print('ALL EXACT CHECKS PASSED')
