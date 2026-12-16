#!/usr/bin/env python3
"""Independent numerical test of the Reuleaux-polygon perturbation lemma in triangle T.

T: A=(0,1), B=(-sqrt3,0), C=(sqrt3,0).  Side normals at 60, 120, 270 degrees.
Conventions: h(theta)=max x.u(theta), rho=h''+h, V(K,M)=1/2 int h_K rho_M.
"""
import numpy as np
from scipy.optimize import fsolve

S3 = np.sqrt(3.0)
TV = np.array([[0.0, 1.0], [-S3, 0.0], [S3, 0.0]])          # triangle vertices
NORM_ANG = np.array([np.pi/3, 2*np.pi/3, 3*np.pi/2])         # outward side normals
NORM_H = np.array([S3/2, S3/2, 0.0])                         # h_T at normals
NORM_L = np.array([2.0, 2.0, 2*S3])                          # side lengths
AT = 0.5*np.sum(NORM_L*NORM_H)                               # = sqrt3
TWO_PI = 2*np.pi

NG = 12*4096                     # grid divisible by 12 so normals are grid points
TH = TWO_PI*np.arange(NG)/NG
DTH = TWO_PI/NG
KF = np.fft.fftfreq(NG, 1.0/NG)  # integer wavenumbers
IDX_N = [NG//6, NG//3, 3*NG//4]  # grid indices of side normals


def u(t):
    return np.stack([np.cos(t), np.sin(t)], axis=-1)


def up(t):
    return np.stack([-np.sin(t), np.cos(t)], axis=-1)


def hT(t):
    return np.max(u(np.asarray(t)) @ TV.T, axis=-1)


# ---------------------------------------------------------------- Reuleaux polygons
def arcs_from_breaks(beta, phi0=0.0):
    """beta: 0=b0<...<bm=pi, m odd.  Arcs [b_j,b_{j+1}] (j even), [b_j+pi,b_{j+1}+pi] (j odd), rotated by phi0."""
    m = len(beta)-1
    assert m % 2 == 1
    arcs = []
    for j in range(m):
        a, b = beta[j], beta[j+1]
        if j % 2 == 1:
            a, b = a+np.pi, b+np.pi
        a, b = a+phi0, b+phi0
        sh = np.floor(a/TWO_PI)*TWO_PI
        arcs.append((a-sh, b-sh))
    return sorted(arcs)


def closure_vec(arcs):
    v = np.zeros(2)
    for a, b in arcs:
        v += [np.sin(b)-np.sin(a), -np.cos(b)+np.cos(a)]
    return v


def irregular_breaks(m, seed, amp=0.35):
    rng = np.random.default_rng(seed)
    base = np.linspace(0, np.pi, m+1)
    d = np.pi/m
    pert = base.copy()
    pert[1:-1] += amp*d*rng.uniform(-1, 1, m-1)

    def f(x):
        bb = pert.copy()
        bb[1], bb[2] = x
        return closure_vec(arcs_from_breaks(bb))
    x = fsolve(f, pert[1:3], xtol=1e-15)
    bb = pert.copy()
    bb[1], bb[2] = x
    assert np.all(np.diff(bb) > 0.02), bb
    assert np.linalg.norm(f(x)) < 1e-13
    return bb


class Body:
    """Reuleaux polygon with width w, arcs list, translation x0 (x(0) value)."""

    def __init__(self, arcs, w=1.0):
        self.arcs = arcs
        self.w = w
        self.x0 = np.zeros(2)

    def x(self, t):
        t = np.mod(np.asarray(t, float), TWO_PI)
        X = np.zeros(t.shape+(2,)) + self.x0
        for a, b in self.arcs:
            pieces = [(a, b)] if b <= TWO_PI else [(a, TWO_PI), (0.0, b-TWO_PI)]
            for p, q in pieces:
                c = np.clip(t, p, q)
                X += self.w*(u(c)-u(np.array(p)))
        return X

    def h(self, t):
        return np.sum(self.x(t)*u(np.asarray(t, float)), -1)

    def hp(self, t):
        return np.sum(self.x(t)*up(np.asarray(t, float)), -1)

    def in_S(self, t):
        t = np.mod(t, TWO_PI)
        r = np.zeros_like(t, dtype=bool)
        for a, b in self.arcs:
            r |= (t >= a) & (t <= b)
            if b > TWO_PI:
                r |= t <= b-TWO_PI
        return r

    def area_exact(self):
        # 1/2 int h rho = w/2 int_S h, Gauss-Legendre per arc
        xg, wg = np.polynomial.legendre.leggauss(80)
        s = 0.0
        for a, b in self.arcs:
            t = 0.5*(b-a)*xg+0.5*(a+b)
            s += 0.5*(b-a)*np.sum(wg*self.h(t))
        return 0.5*self.w*s

    def scale(self, f):
        self.w *= f
        self.x0 = self.x0*f

    def translate(self, t):
        self.x0 = self.x0+t


def shoelace(P):
    x, y = P[:, 0], P[:, 1]
    return 0.5*np.sum(x*np.roll(y, -1)-np.roll(x, -1)*y)


def VKT(hvals_at_normals):
    return 0.5*np.sum(NORM_L*hvals_at_normals)


def fit_translation(hn):
    """t with hn_i + t.u_i = NORM_H_i for sides 0,1 (third follows if V=A(T))."""
    U = u(NORM_ANG[:2])
    return np.linalg.solve(U, NORM_H[:2]-hn[:2])


def place_in_T(K, frac=1.0):
    """Scale so V(K,T)=frac*A(T), then translate to touch sides (all three if frac=1)."""
    hn = K.h(NORM_ANG)
    K.scale(frac*AT/VKT(hn))
    hn = K.h(NORM_ANG)
    t = fit_translation(hn)
    if frac < 1:  # centre it a bit: move inward along bisector-ish so all strict
        t = t + 0.0
    K.translate(t)


def maximal_arcs(K):
    """Merge adjacent arcs (incl. wrap) into maximal closed intervals [a,b] (b may exceed 2pi)."""
    arcs = sorted(K.arcs)
    merged = [list(arcs[0])]
    for a, b in arcs[1:]:
        if abs(a-merged[-1][1]) < 1e-12:
            merged[-1][1] = b
        else:
            merged.append([a, b])
    if len(merged) > 1 and abs(merged[-1][1]-TWO_PI-merged[0][0]) < 1e-12:
        merged[0] = [merged[-1][0], merged[0][1]+TWO_PI]
        merged.pop()
    return [tuple(m) for m in merged]


def contains_normal(a, b):
    for n in NORM_ANG:
        for k in (-1, 0, 1):
            if a-1e-12 <= n+k*TWO_PI <= b+1e-12:
                return True
    return False


def bump(t, lo, hi):
    """C-infinity bump supported on [lo,hi] (periodic)."""
    c, r = 0.5*(lo+hi), 0.5*(hi-lo)
    d = np.mod(t-c+np.pi, TWO_PI)-np.pi
    s = d/r
    out = np.zeros_like(t)
    m = np.abs(s) < 1
    out[m] = np.exp(1.0-1.0/(1.0-s[m]**2))
    return out


def fourier_eval(H, t):
    t = np.atleast_1d(t)
    return np.real(np.exp(1j*np.outer(t, KF)) @ H)


# ---------------------------------------------------------------- the test
def test_arc(K, J, AK, Ap, hK, hpK, xK, rhoK, eps_list, tau_fracs, s_list, log):
    a, b = J
    w = K.w

    def Phi(t):
        FK = (2*K.h(t)-w)/AK               # h_K(t)-h_K(t+pi) = 2h_K - w
        FT = (hT(t)-hT(np.asarray(t)+np.pi))/Ap
        return FK-FT
    # claim 1: p with Phi_p(a)=Phi_p(b)=0
    U = u(np.array([a, b]))
    p = np.linalg.solve(U, Phi(np.array([a, b])))

    def Phip(t):
        return Phi(t)-u(np.asarray(t, float)) @ p
    ti = np.linspace(a, b, 4003)[1:-1]
    v = Phip(ti)
    c1ok = bool(np.max(v) < 0)
    log(f"   arc J=[{np.degrees(a):.3f},{np.degrees(b):.3f}] deg, len {np.degrees(b-a):.3f}; "
        f"|Phi_p(a)|,|Phi_p(b)|={abs(Phip(np.array([a]))[0]):.1e},{abs(Phip(np.array([b]))[0]):.1e}")
    log(f"   claim1: min Phi_p on (a,b) = {v.min():.6e}, max = {v.max():.6e}  -> {'OK' if c1ok else 'FAIL'}")
    # also check S1 near endpoints: maximality => K vertex just outside J
    assert not K.in_S(np.array([a-1e-6]))[0] and not K.in_S(np.array([b+1e-6]))[0]
    allok = c1ok
    PhipG = Phip(TH)
    mid, hw = 0.5*(a+b), 0.25*(b-a)
    for eps in eps_list:
        b0 = bump(TH, mid-hw, mid+hw)
        b1 = bump(TH, a+np.pi-eps, a+np.pi)
        b2 = bump(TH, b+np.pi, b+np.pi+eps)
        inS = K.in_S(TH)
        supp_ok = bool(np.all(inS[(b0+b1+b2) > 0]))
        M0, M1, M2 = [(bb[:, None]*u(TH)).sum(0)*DTH for bb in (b0, b1, b2)]
        c1, c2 = np.linalg.solve(np.stack([M1, M2], 1), -M0)
        phi = b0+c1*b1+c2*b2
        mom = (phi[:, None]*u(TH)).sum(0)*DTH
        I2 = np.sum(phi*PhipG)*DTH
        I2_parts = [np.sum(bb*PhipG)*DTH*c for bb, c in ((b0, 1), (b1, c1), (b2, c2))]
        c2ok = bool(c1 > 0 and c2 > 0 and supp_ok and I2 < 0)
        allok &= c2ok
        log(f"   eps={eps}: c0=1 c1={c1:.4e} c2={c2:.4e} support-in-S={supp_ok} |int phi u|={np.linalg.norm(mom):.1e}")
        log(f"     claim2: int phi Phi_p = {I2:.6e}  (parts c0:{I2_parts[0]:.3e} c1:{I2_parts[1]:.3e} c2:{I2_parts[2]:.3e}) -> {'OK' if c2ok else 'FAIL'}")
        # perturbation g
        g = -phi+bump(TH-np.pi, mid-hw, mid+hw)+c1*bump(TH-np.pi, a+np.pi-eps, a+np.pi)+c2*bump(TH-np.pi, b+np.pi, b+np.pi+eps)
        G = np.fft.fft(g)/NG
        clos = abs(G[1])
        Hc = np.zeros_like(G)
        m = np.abs(KF) != 1
        Hc[m] = G[m]/(1-KF[m]**2)
        hg = np.real(np.fft.ifft(Hc)*NG)
        hpg = np.real(np.fft.ifft(1j*KF*Hc)*NG)
        # second derivative check: hg''+hg = g
        resid = np.max(np.abs(np.real(np.fft.ifft(-KF**2*Hc)*NG)+hg-g))
        VKG = 0.5*np.sum(hK*g)*DTH
        # symmetric version: 1/2 int h_g rho_K = w/2 int_S h_g (Gauss on arcs, Fourier evaluation)
        # exact integral of the Fourier series of h_g over each arc: int_a^b e^{ik t} dt
        VGK = 0.0
        nz = KF != 0
        for (aa, bb) in K.arcs:
            Ik = np.full(NG, bb-aa, dtype=complex)
            Ik[nz] = (np.exp(1j*KF[nz]*bb)-np.exp(1j*KF[nz]*aa))/(1j*KF[nz])
            VGK += np.real(np.sum(Hc*Ik))
        VGK *= 0.5*w
        VGG = 0.5*np.sum(hg*g)*DTH
        VTG = 0.5*np.sum(hT(TH)*g)*DTH
        VTG2 = 0.5*np.sum(NORM_L*hg[IDX_N])
        log(f"     |ghat_1|={clos:.1e}  h''+h-g resid={resid:.1e}  V(K,G): {VKG:.10e} vs {VGK:.10e}  V(T,G): {VTG:.10e} vs {VTG2:.10e}")
        maxphi = phi.max()
        pred = -0.5*(AT/Ap)*AK*I2   # d/dtau [lambda V(K,M)] at tau=0
        for tf in tau_fracs:
            tau = tf*w/maxphi
            rhoM = rhoK+tau*g
            hM = hK+tau*hg
            hpM = hpK+tau*hpg
            cw = np.max(np.abs(hM+np.roll(hM, -NG//2)-w))
            AM = AK+2*tau*VKG+tau**2*VGG
            VKM = AK+tau*VKG
            VMT = 0.5*np.sum(NORM_L*hM[IDX_N])
            lam = AT/VMT
            # N = lam*M translated into T
            xM = hM[:, None]*u(TH)+hpM[:, None]*up(TH)
            tN = fit_translation(lam*hM[IDX_N])
            xN = lam*xM+tN
            hN_n = np.array([np.max(xN @ u(n)) for n in NORM_ANG])
            contN = np.max(hN_n-NORM_H)
            fd = (lam*VKM-AK*AT/Ap)/tau
            log(f"     tau={tau:.3e} (frac {tf}): min rho_M={rhoM.min():.3e} constwidth err={cw:.1e} lambda={lam:.8f} "
                f"V(N,T)-A(T)={lam*VMT-AT:.1e} N in T (max h_N(u_i)-h_i)={contN:.1e}")
            log(f"       d/dtau[lam V(K,M)]: predicted {pred:.6e}, finite-diff {fd:.6e}")
            ok3 = rhoM.min() >= -1e-12 and cw < 1e-9 and contN < 1e-9
            for s in s_list:
                gain = (1-s)**2*AK+2*s*(1-s)*lam*VKM+s**2*lam**2*AM-AK
                xL = (1-s)*xK+s*xN
                gain2 = shoelace(xL)-shoelace(xK)
                hL_n = np.array([np.max(xL @ u(n)) for n in NORM_ANG])
                contL = np.max(hL_n-NORM_H)
                hL = (1-s)*hK+s*lam*hM
                wL = hL+np.roll(hL, -NG//2)
                cwL = np.max(np.abs(wL-wL[0]))
                okg = gain > 0 and gain2 > 0 and contL < 1e-9 and cwL < 1e-9
                ok3 &= okg
                log(f"       s={s:g}: gain(mixed-vol)={gain:.6e} gain(shoelace)={gain2:.6e} diff={gain-gain2:.1e} "
                    f"L in T={contL:.1e} width(L)={wL[0]:.8f} (w={w:.8f}) cw err={cwL:.1e} -> {'OK' if okg else 'FAIL'}")
            allok &= bool(ok3)
    return allok, v.min(), I2


def run_body(name, K, log, frac=1.0, eps_list=(0.05, 0.01), tau_fracs=(0.2, 0.01), s_list=(0.1, 0.01)):
    log(f"\n=== {name} ===  arcs(deg): " + ", ".join(f"[{np.degrees(a):.2f},{np.degrees(b):.2f}]" for a, b in K.arcs))
    log(f"   closure |int_S u| = {np.linalg.norm(closure_vec(K.arcs)):.1e}")
    place_in_T(K, frac)
    hK = K.h(TH)
    hpK = K.hp(TH)
    xK = K.x(TH)
    rhoK = np.where(K.in_S(TH), K.w, 0.0)
    cw = np.max(np.abs(hK+np.roll(hK, -NG//2)-K.w))
    hn = K.h(NORM_ANG)
    Ap = VKT(hn)
    AK = K.area_exact()
    AK2 = shoelace(xK)
    cont = np.max(xK @ u(NORM_ANG).T-NORM_H)
    log(f"   width w={K.w:.8f}  const-width err={cw:.1e}  A(K)={AK:.10f} (shoelace {AK2:.10f})  A'=V(K,T)={Ap:.10f}  A(T)={AT:.10f}")
    log(f"   h_K(u_i)-h_i = {np.array2string(hn-NORM_H, precision=3)}; boundary max x.u_i-h_i = {cont:.1e}  -> K in T: {cont < 1e-9}")
    res = []
    for J in maximal_arcs(K):
        if contains_normal(*J):
            log(f"   arc [{np.degrees(J[0]):.2f},{np.degrees(J[1]):.2f}] contains a side normal: skipped")
            continue
        res.append(test_arc(K, J, AK, Ap, hK, hpK, xK, rhoK, eps_list, tau_fracs, s_list, log))
    if not res:
        log("   no arc avoids all side normals")
    return res


def main():
    out = []

    def log(s):
        print(s, flush=True)
        out.append(s)
    log(f"Grid NG={NG}; A(T)={AT:.12f}; side normals at 60,120,270 deg")
    summary = []

    # Negative control: regular Reuleaux triangle width 1, vertices (0,1),(+-1/2,1-sqrt3/2)
    log("\n=== NEGATIVE CONTROL: Reuleaux triangle w=1, vertices (0,1),(+-1/2,1-sqrt3/2) ===")
    K = Body(arcs_from_breaks(np.linspace(0, np.pi, 4)), 1.0)
    K.translate(np.array([0.0, 1.0])-K.x(np.array([np.pi/2]))[0])
    verts = [K.x(np.array([t]))[0] for t in (np.pi/2, 7*np.pi/6, 11*np.pi/6)]
    log("   vertices (from vertex intervals at 90,210,330 deg): " + "; ".join(f"({p[0]:.6f},{p[1]:.6f})" for p in verts))
    hn = K.h(NORM_ANG)
    log(f"   h_K(u_i)-h_i = {np.array2string(hn-NORM_H, precision=4)}  (K in T: {np.all(hn <= NORM_H+1e-12)})")
    allc = True
    for J in maximal_arcs(K):
        c = contains_normal(*J)
        ns = [round(np.degrees(n)) for n in NORM_ANG if J[0]-1e-12 <= n <= J[1]+1e-12]
        log(f"   arc [{np.degrees(J[0]):.3f},{np.degrees(J[1]):.3f}] contains normal(s) {ns}")
        allc &= c
    log(f"   every arc contains a side normal: {allc}")
    summary.append(("negative control", "every arc contains a normal" if allc else "FAIL", None, None, None))

    bodies = [
        ("Reuleaux triangle rotated 10 deg", Body(arcs_from_breaks(np.linspace(0, np.pi, 4), np.radians(10)))),
        ("Regular Reuleaux pentagon (phi0=0)", Body(arcs_from_breaks(np.linspace(0, np.pi, 6)))),
        ("Regular Reuleaux pentagon rotated 25 deg", Body(arcs_from_breaks(np.linspace(0, np.pi, 6), np.radians(25)))),
        ("Regular Reuleaux heptagon rotated 5 deg", Body(arcs_from_breaks(np.linspace(0, np.pi, 8), np.radians(5)))),
        ("Irregular Reuleaux pentagon (seed 1)", Body(arcs_from_breaks(irregular_breaks(5, 1), 0.3))),
        ("Irregular Reuleaux heptagon (seed 7)", Body(arcs_from_breaks(irregular_breaks(7, 7), 1.1))),
        ("Irregular Reuleaux 9-gon (seed 3)", Body(arcs_from_breaks(irregular_breaks(9, 3), 2.0))),
    ]
    for name, K in bodies:
        res = run_body(name, K, log)
        AK = K.area_exact()
        for ok, mn, I2 in res:
            summary.append((name, "OK" if ok else "FAIL", AK, mn, I2))
    # non-maximal placement (V(K,T)<A(T)): gain then also comes from lambda>1 at tau=0
    name = "Regular Reuleaux pentagon, NOT maximal (V(K,T)=0.9 A(T))"
    K = Body(arcs_from_breaks(np.linspace(0, np.pi, 6)))
    res = run_body(name, K, log, frac=0.9, eps_list=(0.02,), tau_fracs=(0.01,), s_list=(0.01,))
    for ok, mn, I2 in res:
        summary.append((name, "OK" if ok else "FAIL", K.area_exact(), mn, I2))

    log("\n=== SUMMARY (one row per tested arc; I2 = int phi Phi_p at smallest eps) ===")
    for row in summary:
        nm, st, AK, mn, I2 = row
        if AK is None:
            log(f"   {nm}: {st}")
        else:
            log(f"   {nm}: {st}  A(K)={AK:.6f}  min Phi_p={mn:.4e}  int phi Phi_p={I2:.4e}")
    with open(__file__.replace('.py', '.out'), 'w') as f:
        f.write("\n".join(out)+"\n")


if __name__ == "__main__":
    main()
