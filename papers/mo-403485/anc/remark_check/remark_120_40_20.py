"""Check of Remark 'why this triangle': 120-40-20 triangle at inradius 1.
Largest regular Reuleaux triangle (any orientation) via the translation lemma: width w fits iff
w * sum_i l_i k(theta_i - phi) <= 2 A(T), k = support function of the unit-width Reuleaux triangle about its centre.
Competitor (1-t)D + tR with R of that largest width; margin = max_t area - (pi-sqrt3)/2 w^2."""
import numpy as np
def k(t):
    # unit-width regular Reuleaux triangle, vertices at angles 90+120j, circumradius 1/sqrt3
    V = np.array([[np.cos(a), np.sin(a)] for a in np.radians([90, 210, 330])]) / np.sqrt(3)
    u = np.array([np.cos(t), np.sin(t)])
    best = max(V @ u)
    for j in range(3):
        p = V[j] + u
        if all(np.linalg.norm(p - V[i]) <= 1 + 1e-12 for i in range(3)): best = max(best, p @ u)
    return best
for angs in [(120, 30, 30), (120, 40, 20)]:
    A_, B_, C_ = np.radians(angs)
    r = 1.0
    # side lengths for inradius 1: a = r (cot(B/2)+cot(C/2)) etc.
    cot = lambda x: 1 / np.tan(x)
    la = r * (cot(B_/2) + cot(C_/2)); lb = r * (cot(A_/2) + cot(C_/2)); lc = r * (cot(A_/2) + cot(B_/2))
    area = r * (la + lb + lc) / 2
    # outer normal angles: side a (opposite A) normal at 270, going around: exterior angles
    th_a = np.radians(270); th_b = th_a + np.pi - C_; th_c = th_b + np.pi - A_
    best = (0, None)
    for phi in np.linspace(0, 2*np.pi/3, 24001):
        s = la * k(th_a - phi) + lb * k(th_b - phi) + lc * k(th_c - phi)
        w = 2 * area / s
        if w > best[0]: best = (w, phi)
    w = best[0]; AR = (np.pi - np.sqrt(3)) / 2 * w**2
    ts = np.linspace(0, 1, 100001)
    f = (1 - ts)**2 * np.pi * r**2 + ts * (1 - ts) * np.pi * r * w + ts**2 * AR
    i = np.argmax(f)
    print(angs, 'largest Reuleaux-triangle width %.6f at phi=%.3f deg; best t=%.4f; area(L)=%.6f; bound=%.6f; margin at inradius 1 = %.5f' % (w, np.degrees(best[1]), ts[i], f[i], AR, f[i] - AR))
