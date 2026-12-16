"""Appendix A check for mo-122801 (exact rational arithmetic, Python 3 standard library only).

Usage (from this folder):  python3 -I appendix_check.py [path/to/mo-122801.lean] [tables_out.tex]

1. Writes the LaTeX of Tables 2-4 of Appendix A (site data, the 17 vertices of the 16-segment
   chain A, the 14 vertices of the limit chain B_0) from geometry.py.
2. Checks the structural description of A and B_0 given in Appendix A against geometry.py.
3. Parses the Lean file and checks that its site data spQ, saQ, sNQ, sdQ, lamQ, vpQ equal
   p_i, a_i, N_i, d_i, s_i, v_i; that vAraw is alpha_0, alpha_1, alpha_2 + (k/14)(alpha_3 - alpha_2)
   for k = 0..14, alpha_4, ..., alpha_16; that vBraw equals the b_{i,j} formulas of Appendix A
   coefficient by coefficient (as quadratics in x); and that needleSeg is 0, 17, 24, 28.
4. Checks that no slot plane is vertical (each d_i has positive z-component).
Prints PASS/FAIL per check and exits with status 1 if any check fails.
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from geometry import S, A_PTS, B_PTS, ELL, V, approx_inv_norm, add, sub, mul

here = os.path.dirname(os.path.abspath(__file__))
lean_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, '..', 'mo-122801.lean')
tex_out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, 'appendix_tables.tex')
src = open(lean_path, encoding='utf-8').read()
results = []
def check(name, ok):
    results.append(ok); print(("PASS " if ok else "FAIL ") + name)

lam = [approx_inv_norm(s['d'], ELL) for s in S]   # s_i
vp = [approx_inv_norm(s['N'], V) for s in S]      # v_i

# ---- 1. tables -------------------------------------------------------------------------------
def fr(x):
    x = F(x)
    return "%d" % x.numerator if x.denominator == 1 else "%s%d/%d" % ("-" if x < 0 else "", abs(x.numerator), x.denominator)
def vec(v): return "$(" + ",\\,".join(fr(c) for c in v) + ")$"
out = [r"\begin{tabular}{@{}clll@{}}\toprule", r"$i$ & $p_i$ & $a_i$ & $N_i$\\\midrule"]
out += ["%d & %s & %s & %s\\\\" % (i + 1, vec(s['p']), vec(s['a']), vec(s['N'])) for i, s in enumerate(S)]
out += [r"\midrule", r"$i$ & $d_i$ & $s_i$ & $v_i$\\\midrule"]
out += ["%d & %s & $%s$ & $%s$\\\\" % (i + 1, vec(s['d']), fr(lam[i]), fr(vp[i])) for i, s in enumerate(S)]
out += [r"\bottomrule\end{tabular}", ""]
for name, pts in (("alpha", A_PTS), ("beta", B_PTS)):
    out += ["%% %s_0 ... %s_%d" % (name, name, len(pts) - 1), r"\begin{tabular}{@{}rlll@{}}\toprule", r"$k$ & $x$ & $y$ & $z$\\\midrule"]
    out += ["%d & $%s$ & $%s$ & $%s$\\\\" % (k, fr(P[0]), fr(P[1]), fr(P[2])) for k, P in enumerate(pts)]
    out += [r"\bottomrule\end{tabular}", ""]
open(tex_out, 'w').write("\n".join(out))
print("wrote", os.path.basename(tex_out))

# ---- 2. structural description of A and B_0 --------------------------------------------------
U = [add(s['p'], mul(lam[i], s['d'])) for i, s in enumerate(S)]
Lo = [sub(s['p'], mul(lam[i], s['d'])) for i, s in enumerate(S)]
up = lambda P, h: (P[0], P[1], F(h))
ok = (len(A_PTS) == 17 and A_PTS[0] == Lo[0] and A_PTS[1] == U[0] and A_PTS[2] == up(U[0], 30)
      and A_PTS[3] == up(U[1], 30) and A_PTS[4] == U[1] and A_PTS[5] == Lo[1] and A_PTS[11] == Lo[2]
      and A_PTS[12] == U[2] and A_PTS[13] == up(U[2], 35) and A_PTS[14] == up(U[3], 35)
      and A_PTS[15] == U[3] and A_PTS[16] == Lo[3]
      and all(A_PTS[6 + k][2] == (1 - F(k, 4)) * A_PTS[5][2] + F(k, 4) * A_PTS[11][2] for k in range(5)))
check("A (16 segments): needles p_i -+ s_i d_i, joins at z=30 and z=35, swing heights", ok)
import math
radii = [math.hypot(float(P[0]), float(P[1])) for P in A_PTS[6:11]]
print("     horizontal radii of alpha_6..alpha_10:", [round(r, 3) for r in radii])
E = [(sub(s['p'], mul(vp[i], s['N'])), add(s['p'], mul(vp[i], s['N']))) for i, s in enumerate(S)]
exp = []
for i in range(4):
    if i > 0: exp.append(up(E[i][0], -30))
    exp += [E[i][0], E[i][1]]
    if i < 3: exp.append(up(E[i][1], -30))
check("B_0 (13 segments): slot segments p_i -+ v_i N_i joined by drops and rises to z=-30", exp == B_PTS)

# ---- 3. the Lean file -----------------------------------------------------------------------
def qp(s): return [F(int(a), int(b)) for a, b in re.findall(r'\((-?\d+), (\d+)\)', s)]
def block(name):
    m = re.search(r'def ' + name + r' [^\n]*:= \[\n(.*?)\]\n', src, re.S)
    return m.group(1)
VA = [tuple(qp(r)) for r in re.findall(r'\[(\(.*?\))\]', block('vAraw'))]
VB = []
for r in re.findall(r'\[(\(\(.*?\)\))\]', block('vBraw')):
    c = qp(r); VB.append([tuple(c[3 * k:3 * k + 3]) for k in range(3)])
def table2(name):
    body = re.search(r'def ' + name + r' : ℕ → ℕ → ℚ\n(.*?)\n\n', src, re.S).group(1)
    d = {}
    for i, j, num, den in re.findall(r'\| (\d), (\d) => \((-?\d+) : ℚ\)(?: / (\d+))?', body):
        d[(int(i), int(j))] = F(int(num), int(den) if den else 1)
    return [tuple(d[(i, j)] for j in range(3)) for i in range(4)]
def table1(name):
    body = re.search(r'def ' + name + r' : ℕ → ℚ\n(.*?)\n\n', src, re.S).group(1)
    d = {int(i): F(int(n), int(den) if den else 1) for i, n, den in re.findall(r'\| (\d) => \((-?\d+) : ℚ\)(?: / (\d+))?', body)}
    return [d[i] for i in range(4)]
for lname, key in (('spQ', 'p'), ('saQ', 'a'), ('sNQ', 'N'), ('sdQ', 'd')):
    check("Lean %s = %s_i" % (lname, key), table2(lname) == [s[key] for s in S])
check("Lean lamQ = s_i", table1('lamQ') == lam)
check("Lean vpQ = v_i", table1('vpQ') == vp)
pad = [A_PTS[0], A_PTS[1]] + [add(A_PTS[2], mul(F(k, 14), sub(A_PTS[3], A_PTS[2]))) for k in range(15)] + list(A_PTS[4:])
check("Lean vAraw (30 vertices) = alpha_0, alpha_1, alpha_2+(k/14)(alpha_3-alpha_2) k=0..14, alpha_4..alpha_16",
      len(VA) == 30 and VA == pad)
# b_{i,j} as quadratics c0 + c1 x + c2 x^2 in each coordinate
formula = []
for i, s in enumerate(S):
    p, a, N = s['p'], s['a'], s['N']
    def pt(ca, cN):     # ca, cN: coefficient triples (const, x, x^2) multiplying a and N
        return [tuple(F(p[k]) * (j == 0) + ca[j] * a[k] + cN[j] * N[k] for j in range(3)) for k in range(3)]
    z, one, half = F(0), F(1), F(1, 2)
    slot = [pt((z, one, z), (-vp[i], z, z)), pt((z, one, z), (z, z, -half)), pt((z, -one, z), (z, z, -half)),
            pt((z, -one, z), (z, z, half)), pt((z, one, z), (z, z, half)), pt((z, one, z), (vp[i], z, z))]
    drop = lambda P: [P[0], P[1], (F(-30), z, z)]
    if i > 0: formula.append(drop(slot[0]))
    formula += slot
    if i < 3: formula.append(drop(slot[5]))
check("Lean vBraw (30 vertices) = the b_{i,j} formulas of Appendix A, coefficient by coefficient in x",
      len(VB) == 30 and VB == formula)
ns = re.search(r'def needleSeg : ℕ → ℕ\n(.*?)\n\n', src, re.S).group(1)
check("Lean needleSeg = 0, 17, 24, 28", [int(v) for k, v in re.findall(r'\| (\d) => (\d+)', ns)] == [0, 17, 24, 28])

# ---- 4. slot planes ----------------------------------------------------------------------------
check("no slot plane is vertical: z-components of d_i = %s, all > 0" % [round(float(s['d'][2]), 3) for s in S],
      all(s['d'][2] > 0 for s in S))

print("ALL PASS" if all(results) else "SOME CHECK FAILED")
sys.exit(0 if all(results) else 1)
