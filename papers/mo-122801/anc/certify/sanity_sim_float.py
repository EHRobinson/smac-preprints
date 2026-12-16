"""NOT RIGOROUS (floating point, sampled): re-run the explicit separating move sequence on the exact
rational chains, for a concrete delta.  Usage: python3 sanity_sim_float.py 1e-3
Slots have width exactly delta and rail half-length sqrt(delta); the drops and rises of B_delta are vertical,
below the slot endpoints p_i + r*ah_i -/+ V_i*Nh_i (as in Appendix A).  The sequence alternates rotations by
delta/8 about the z-axis with lifts by delta/8 until every crossing has u_i > 1.05 r, then lifts by 80."""
import sys, numpy as np
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # sibling modules also under python3 -I
import geometry as g
delta=float(sys.argv[1]) if len(sys.argv)>1 else 1e-3
r=np.sqrt(delta)
S=[{k:(np.array([float(x) for x in v]) ) for k,v in s.items()} for s in g.S]
for s in S:
    s['ah']=s['a']/np.linalg.norm(s['a']); s['Nh']=s['N']/np.linalg.norm(s['N']); s['dh']=s['d']/np.linalg.norm(s['d'])
A0=np.array([[float(x) for x in p] for p in g.A_PTS])
Ef=[(np.array([float(x) for x in a]),np.array([float(x) for x in b])) for a,b in g.E]
Bd=[]
def P2(s,u,v): return s['p']+u*s['ah']+v*s['Nh']
for i,s in enumerate(S):
    Vm=np.linalg.norm(Ef[i][0]-s['p']); Vp=np.linalg.norm(Ef[i][1]-s['p'])
    if i>0: Bd.append(np.array([*P2(s,r,-Vm)[:2],-30.]))   # drop: vertical below the slot's incoming endpoint
    Bd += [P2(s,r,-Vm),P2(s,r,-delta/2),P2(s,-r,-delta/2),P2(s,-r,delta/2),P2(s,r,delta/2),P2(s,r,Vp)]
    if i<3: Bd.append(np.array([*P2(s,r,Vp)[:2],-30.]))    # rise: vertical below the slot's outgoing endpoint
Bseg=np.array([(Bd[k],Bd[k+1]) for k in range(len(Bd)-1)])
print("segments: A", len(A0)-1, " B_delta", len(Bseg))
def segdist(P0,P1,Q0,Q1):
    d1=P1-P0; d2=Q1-Q0; r_=P0-Q0
    a=np.sum(d1*d1,-1); e=np.sum(d2*d2,-1); f=np.sum(d2*r_,-1); c=np.sum(d1*r_,-1); b=np.sum(d1*d2,-1)
    den=a*e-b*b
    s=np.where(den>1e-14, np.clip((b*f-c*e)/np.where(den>1e-14,den,1),0,1), 0.)
    t=(b*s+f)/e
    s=np.where(t<0, np.clip(-c/a,0,1), np.where(t>1, np.clip((b-c)/a,0,1), s)); t=np.clip(t,0,1)
    return np.linalg.norm(P0+d1*s[...,None]-Q0-d2*t[...,None],axis=-1)
def mind(Apos):
    As=np.stack([Apos[:-1],Apos[1:]],1)
    return segdist(As[:,None,0],As[:,None,1],Bseg[None,:,0],Bseg[None,:,1]).min()
def rotz(t): c,s_=np.cos(t),np.sin(t); return np.array([[c,-s_,0],[s_,c,0],[0,0,1]])
def crossing(R,t):
    out=[]
    for s in S:
        q=R@s['p']+t; dd=R@s['dh']; tau=(s['dh']@(s['p']-q))/(s['dh']@dd); X=q+tau*dd-s['p']; out.append((X@s['ah'],X@s['Nh']))
    return np.array(out)
eps=delta/8; R=np.eye(3); t=np.zeros(3); moves=0; worst=1e9; worstv=0
z=np.array([0,0,1.])
while crossing(R,t)[:,0].min() <= r*1.05:
    for k in range(1,5):
        Rk=rotz(eps*k/4); worst=min(worst,mind(A0@(Rk@R).T+Rk@t))
    R=rotz(eps)@R; t=rotz(eps)@t; moves+=1
    for k in range(1,5): worst=min(worst,mind(A0@R.T+t+eps*k/4*z))
    t=t+eps*z; moves+=1
    c=crossing(R,t); inside=np.abs(c[:,0])<r
    if inside.any(): worstv=max(worstv,np.abs(c[inside,1]).max()/(delta/2))
w2=min(mind(A0@R.T+t+T_*z) for T_ in np.linspace(0,80,4001))
print("delta",delta,": screw-phase moves",moves,", sampled min clearance",worst,", max |v|/(delta/2) inside rails",worstv)
print("final translation: sampled min clearance",w2,"; total moves",moves+1)
