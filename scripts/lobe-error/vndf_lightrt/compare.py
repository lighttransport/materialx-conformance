"""Compare LightRT sample_conductor_vndf (float32 C, extracted verbatim by run.sh) against a
float64 transcription of Lean `vndfHalf`/`Nf`/`Sf` (MtlxSpec/Extension/VndfSampler.lean)."""
import numpy as np, subprocess, math
def run(alpha,mu,n,seed):
    out=subprocess.run(["./h",repr(alpha),repr(mu),str(n),str(seed)],capture_output=True,check=True).stdout
    return np.frombuffer(out,dtype=np.float32).reshape(n,6).astype(np.float64)
def lean_model(alpha,mu,u1,u2):
    sv=math.sqrt(1-mu*mu); nrm=math.sqrt((alpha*sv)**2+mu**2); sx=alpha*sv/nrm; sz=mu/nrm
    hz=(1-u2)*(1+sz); z=hz-sz; rad=np.sqrt(np.maximum(0,1-z*z))
    ph=2*math.pi*u1
    hx=alpha*(rad*np.cos(ph)+sx); hy=alpha*rad*np.sin(ph)           # vndfHalf
    S=hx**2+hy**2+hz**2; N=hx*sv+hz*mu
    # Nf / Sf at (u2, psi=|pi-2 pi u1|), t=-cos psi
    psi=np.abs(math.pi-ph); t=-np.cos(psi)
    Nf=alpha*rad*sv*t+alpha*sx*sv+hz*mu
    Sf=alpha**2*(rad**2+sx**2)+hz**2+2*alpha**2*rad*sx*t
    return hx,hy,hz,S,N,Nf,Sf
worst=dict(h=0,c=0,ident=0,mass_c=0,mass_l=0)
for alpha in [0.15,0.3,0.6,1.0]:
  for mu in [1/16,1/8,1/4,1/2,1.0]:
    n=200000; r=run(alpha,mu,n,12345)
    u1,u2,cx,cy,cz,cc=r.T
    hx,hy,hz,S,N,Nf,Sf=lean_model(alpha,mu,u1,u2)
    nS=np.sqrt(S); ok=nS>0
    d_h=max(np.abs(hx[ok]/nS[ok]-cx[ok]).max(),np.abs(hy[ok]/nS[ok]-cy[ok]).max(),np.abs(hz[ok]/nS[ok]-cz[ok]).max())
    c_lean=N[ok]/nS[ok]; d_c=np.abs(c_lean-cc[ok]).max()
    ident=max(np.abs(N-Nf).max(),np.abs(S-Sf).max())
    ml=(c_lean<1e-3).mean(); mc=(cc<1e-3).mean()
    worst['h']=max(worst['h'],d_h); worst['c']=max(worst['c'],d_c); worst['ident']=max(worst['ident'],ident)
    worst['mass_c']=max(worst['mass_c'],mc); worst['mass_l']=max(worst['mass_l'],ml)
    print(f"a={alpha} mu={mu:.4f} max|dh|={d_h:.2e} max|dc|={d_c:.2e} ident={ident:.1e} mass C={mc:.2e} model={ml:.2e}")
print(worst)

# --- tail region: the grazing sliver, where float rounding matters -------------------------
rng=np.random.default_rng(1)
for alpha,mu in [(0.15,1/16),(0.3,1/8),(1.0,1/2)]:
    n=400000
    u1=(0.5+rng.uniform(-0.03,0.03,n)).astype(np.float32); u2=(1-rng.uniform(0,0.06,n)).astype(np.float32)
    inp=np.stack([u1,u2],1).astype(np.float32).tobytes()
    out=subprocess.run(["./h2",repr(alpha),repr(mu)],input=inp,capture_output=True,check=True).stdout
    r=np.frombuffer(out,dtype=np.float32).reshape(n,6).astype(np.float64)
    hx,hy,hz,S,N,Nf,Sf=lean_model(alpha,mu,r[:,0],r[:,1])
    ok=S>0; c=N[ok]/np.sqrt(S[ok]); cc=r[ok,5]
    bl,bc=c<1e-3,cc<1e-3
    print(f"tail a={alpha} mu={mu:.4f}: model bad={bl.sum()} C bad={bc.sum()} disagree={(bl!=bc).sum()} max|dc|={np.abs(c-cc).max():.2e}")
