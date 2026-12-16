"""Generate MO122801/ChainBData.lean: chain B_x (29 segments), every coordinate c0 + c1 x + c2 x^2,
with simplicity certificates valid for all 0 < x <= X0.  Slot i has rails p_i -+ x a_i +- (x^2/2) N_i with the unnormalised
vectors a_i, N_i, so its rail half-length is x|a_i| and its width x^2|N_i|."""
import sys
sys.path.insert(0, '../certify')
from fractions import Fraction as F
import geometry as g

X0 = F(1, 1000)
DEPTH = F(-30)
def P(c0=0, c1=0, c2=0): return (F(c0), F(c1), F(c2))
def padd(p, q): return tuple(a+b for a, b in zip(p, q))
def pscale(s, p): return tuple(F(s)*a for a in p)
# a point is a triple of polys; site i vertex p + S a + W N with S, W polys
def site_pt(s, S, W):
    return tuple(padd(padd(P(s['p'][k]), pscale(s['a'][k], S)), pscale(s['N'][k], W)) for k in range(3))
VP = [g.approx_inv_norm(s['N'], g.V) for s in g.S]     # V' per site (W-coordinate of the far ends)
R_ = P(0, 1, 0)                                         # multiplier x of a_i (rail half-length x|a_i|)
HD = P(0, 0, F(1, 2))                                   # multiplier x^2/2 of N_i (half-width x^2|N_i|/2)
def neg(p): return pscale(-1, p)
pts = []
for i, s in enumerate(g.S):
    H = [site_pt(s, R_, P(-VP[i])), site_pt(s, R_, neg(HD)), site_pt(s, neg(R_), neg(HD)),
         site_pt(s, neg(R_), HD), site_pt(s, R_, HD), site_pt(s, R_, P(VP[i]))]
    if i > 0: pts.append((H[0][0], H[0][1], P(DEPTH)))
    pts += H
    if i < 3: pts.append((H[5][0], H[5][1], P(DEPTH)))
n = len(pts) - 1
assert n == 29, n

def ev(p, x): return p[0] + p[1]*x + p[2]*x*x
def dotp(w, v): return tuple(sum(F(w[k])*v[k][j] for k in range(3)) for j in range(3))
def psub(p, q): return tuple(a-b for a, b in zip(p, q))
def posOn(q):
    c0, c1, c2 = q
    if c0 > 0: return abs(c1)*X0 + abs(c2)*X0*X0 < c0
    if c0 == 0 and c1 > 0: return abs(c2)*X0 < c1
    return c0 == 0 and c1 == 0 and c2 > 0
def limit(v): return tuple(c[0] for c in v)
def sub(x, y): return tuple(a-b for a, b in zip(x, y))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def candidates(P0, P1, Q0, Q1):
    c = []
    for s in g.S:
        c += [s['N'], s['a'], s['d'], (s['N'][0], s['N'][1], 0)]
    l = [limit(v) for v in (P0, P1, Q0, Q1)]
    for X in (l[0], l[1], tuple((a+b)/2 for a, b in zip(l[0], l[1]))):
        for Y in (l[2], l[3], tuple((a+b)/2 for a, b in zip(l[2], l[3]))):
            c.append(sub(Y, X))
    cr = cross(sub(l[1], l[0]), sub(l[3], l[2])); c.append(cr)
    c += [(1,0,0),(0,1,0),(0,0,1)]
    # closest-point direction of the limit segments (float QP, rounded)
    import numpy as np
    from scipy.optimize import minimize
    A0, d1, B0, d2 = [np.array([float(t) for t in v]) for v in (l[0], sub(l[1], l[0]), l[2], sub(l[3], l[2]))]
    f = lambda z: np.sum((A0 + z[0]*d1 - B0 - z[1]*d2)**2)
    best = min((minimize(f, z0, bounds=[(0,1),(0,1)]) for z0 in ([0,0],[1,1],[.5,.5],[0,1],[1,0])), key=lambda r: r.fun)
    s_, t_ = best.x
    cp = B0 + t_*d2 - A0 - s_*d1
    c.insert(0, tuple(F(float(t)).limit_denominator(1000) for t in cp))
    out = []
    for w in c:
        w = tuple(F(t).limit_denominator(1000) for t in w)
        if any(t != 0 for t in w): out += [w, tuple(-t for t in w)]
    return out

def sep_plane(P0, P1, Q0, Q1):
    for w in candidates(P0, P1, Q0, Q1):
        dp = [dotp(w, P0), dotp(w, P1)]; dq = [dotp(w, Q0), dotp(w, Q1)]
        # b = average of the largest-at-small-x P value and the smallest Q value; try all 4 combos
        for a_ in dp:
            for b_ in dq:
                b = tuple((u+v)/2 for u, v in zip(a_, b_))
                b = tuple(F(t).limit_denominator(10**9) if posOn(psub(b, a_)) and posOn(psub(b_, b)) else t for t in b)
                if all(posOn(psub(b, q)) for q in dp) and all(posOn(psub(q, b)) for q in dq):
                    return w, b
    raise Exception("no plane")

far = {}
for i in range(n):
    for j in range(i+2, n):
        far[(i, j)] = sep_plane(pts[i], pts[i+1], pts[j], pts[j+1])
adj = {}
for i in range(n-1):
    d1, d2 = tuple(psub(pts[i+1][k], pts[i][k]) for k in range(3)), tuple(psub(pts[i+2][k], pts[i+1][k]) for k in range(3))
    l1 = [ev(c, F(1,10**6)) for c in d1]; l2 = [ev(c, F(1,10**6)) for c in d2]
    cands = [l1, l2, [a+b for a, b in zip(l1, l2)]]
    for s in g.S: cands += [s['N'], s['a'], tuple(a-b for a,b in zip(s['N'], s['a'])), tuple(a+b for a,b in zip(s['N'], s['a'])),
                            tuple(-a-b for a,b in zip(s['N'], s['a'])), tuple(b-a for a,b in zip(s['N'], s['a'])), (0,0,1), (0,0,-1)]
    for w in cands:
        w = tuple(F(t).limit_denominator(10**6) for t in w)
        if posOn(dotp(w, d1)) and posOn(dotp(w, d2)): adj[i] = w; break
    else: raise Exception(f"no adjacency witness at {i}")

def chunks():
    items = [f"({i}, {j}, {vecq(w)}, {lp(b)})" for (i, j), (w, b) in far.items()]
    out = []; names = []
    for c in range(0, len(items), 24):
        nm = f"farB{c//24}"; names.append(nm)
        out.append(f"def {nm} : List (ℕ × ℕ × List QP × (QP × QP × QP)) := [\n  " + ",\n  ".join(items[c:c+24]) + "]\n")
    out.append("def farBraw : List (ℕ × ℕ × List QP × (QP × QP × QP)) := " + " ++ ".join(names) + "\n")
    return "\n".join(out)
def lq(x): x = F(x); return f"({x.numerator}, {x.denominator})"
def lp(p): return "(" + ", ".join(lq(c) for c in p) + ")"
def vecq(w): return "[" + ", ".join(lq(t) for t in w) + "]"
def vecp(v): return "[" + ", ".join(lp(c) for c in v) + "]"
out = ["import MO122801.Poly\n\n/-! # Chain B_x data (generated by gen_chainB.py from certify/geometry.py) -/\n",
       "namespace OMA.D_mo_122801\nopen OMA.S_mo_122801\n", "set_option maxHeartbeats 4000000\n",
       "def vBraw : List (List (QP × QP × QP)) := [\n  " + ",\n  ".join(vecp(v) for v in pts) + "]\n",
       chunks(),
       "def adjBraw : List (List QP) := [\n  " + ",\n  ".join(vecq(adj[i]) for i in range(n-1)) + "]\n",
       "def vBq : List (List P2) := vBraw.map (·.map P2.ofQP)\n"
       "def farB : List (ℕ × ℕ × List ℚ × P2) := farBraw.map fun (i, j, w, b) => (i, j, w.map QP.val, P2.ofQP b)\n"
       "def adjB : List (List ℚ) := adjBraw.map (·.map QP.val)\n",
       "end OMA.D_mo_122801\n"]
open('MO122801/ChainBData.lean', 'w').write("\n".join(out))
print("pairs", len(far), "adj", len(adj), "V'", [float(v) for v in VP])
