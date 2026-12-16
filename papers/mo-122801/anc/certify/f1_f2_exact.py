"""F1: condition (D) at the start pose, exactly.  F2: the rank-6 coordinate facts, exactly.
F1': a certified lower bound for the confinement constant at the start pose."""
from fractions import Fraction as F
import math
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # sibling modules also under python3 -I
from geometry import *
from exact_la import rank, is_pos_def, matmul, T

def form(p, c): return list(cross(p, c)) + list(c)     # zeta=(w,v) |-> c.(w x p + v) = (p x c).w + c.v
xi  = list(XI[0])+list(XI[1]); eta = list(ETA[0])+list(ETA[1])
Lrows = [form(s['p'], s['N']) for s in S]   # dpsi_i, up to the positive factor 1/|N_i|
Urows = [form(s['p'], s['a']) for s in S]   # du_i,   up to the positive factor 1/|a_i|
ok = True
def check(name, cond):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ")+name)

check("each lambda_i is reciprocal to xi and to eta (exact zeros)",
      all(sum(x*y for x,y in zip(r,xi))==0 and sum(x*y for x,y in zip(r,eta))==0 for r in Lrows))
check("rank of the four lambda_i = 4 (so the reciprocal space K is exactly span(xi, eta))", rank(Lrows)==4)
def Qf(z): return sum(z[k]*z[k+3] for k in range(3))
def Bf(x,y): return (Qf([a+b for a,b in zip(x,y)])-Qf(x)-Qf(y))/2
check("Q(xi)=1, Q(eta)=1, B(xi,eta)=0, so Q(a xi + b eta) = a^2+b^2 > 0: K contains no null twist  =>  (D)",
      Qf(xi)==1 and Qf(eta)==1 and Bf(xi,eta)==0)
check("rank of the 8 forms (psi_1..4, u_1..4) = 6", rank(Lrows+Urows)==6)
check("rank of (psi_1..4, u_1, u_2) = 6  (local coordinates at the start pose)", rank(Lrows+Urows[:2])==6)
check("a_i . z = 1 > 0 at every site (crossings move toward the open end under upward translation)", all(s['a'][2]==1 for s in S))
check("needle direction d_i is perpendicular to a_i and N_i (needle normal to slot plane)", all(dot(s['d'],s['a'])==0 and dot(s['d'],s['N'])==0 for s in S))
check("a_i is perpendicular to N_i (screw velocity at p_i lies along the rails: trace tangent to rail line)", all(dot(s['a'],s['N'])==0 for s in S))

# F1': certified bound.  For a unit null zeta: max_i |dpsi_i(zeta)| >= sqrt(s) * m0 / (2 * Nmax)
# per-row rational upper bounds n_i >= |N_i|; then |dpsi_i(zeta)| = |L_i zeta|/|N_i| >= |(L_i/n_i) zeta|
nup = [F(math.sqrt(float(dot(s['N'],s['N'])))*1.000001).limit_denominator(10**6) for s in S]
check("n_i^2 >= |N_i|^2 for every site (rational upper bounds on the normal lengths)", all(n*n >= dot(s['N'],s['N']) for n,s in zip(nup,S)))
Ls = [[x/n for x in r] for r,n in zip(Lrows,nup)]
G = matmul(Ls, T(Ls))                             # exact 4x4 rational
lam_float = min(__import__('numpy').linalg.eigvalsh([[float(x) for x in r] for r in G]))
s_cert = F(lam_float*0.999).limit_denominator(10**6)
while not is_pos_def([[G[i][j]-(s_cert if i==j else 0) for j in range(4)] for i in range(4)]):
    s_cert *= F(99,100)
check("(DL)(DL)^T - s I is positive definite (exact Sylvester), s = %s ~ %.6g" % (s_cert, float(s_cert)), True)
m0 = F(38268,100000)       # claim m0 <= sin(pi/8):  m0^2 <= (2-sqrt2)/4  <=>  2 <= (2-4 m0^2)^2 with 2-4m0^2 > 0
check("m0 = 0.38268 <= sin(pi/8)", 2-4*m0*m0 > 0 and (2-4*m0*m0)**2 >= 2)
rs = F(math.sqrt(float(s_cert))*0.9999).limit_denominator(10**6); assert rs*rs <= s_cert
cD = rs*m0/2
print("CERTIFIED: for every null twist zeta at the start pose, max_i |dpsi_i(zeta)| >= %s * |zeta|  (~ %.5f)" % (cD, float(cD)))
amax = F(max(math.sqrt(sum(float(x)**2 for x in r)/float(dot(s['a'],s['a']))) for r,s in zip(Urows,S))*1.0001).limit_denominator(10**4)
check("|du_i(zeta)| <= Kmax |zeta| with Kmax = %s (row norms of the unit-rail u-forms)" % amax,
      all(amax*amax*dot(s['a'],s['a']) >= sum(x*x for x in r) for r,s in zip(Urows,S)))
print("ALL PASS" if ok else "SOME CHECK FAILED")
