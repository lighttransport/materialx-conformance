import numpy as np, subprocess, math
f32=lambda x: float(np.float32(x))
rng=np.random.default_rng(7)
for alpha,mu in [(0.15,1/16),(0.3,1/8),(0.6,1/4),(1.0,1/2),(0.15,1/2)]:
    n=400000
    u1=(0.5+rng.uniform(-0.03,0.03,n)).astype(np.float32); u2=(1-rng.uniform(0,0.06,n)).astype(np.float32)
    out=subprocess.run(["./h2",repr(alpha),repr(mu)],input=np.stack([u1,u2],1).astype(np.float32).tobytes(),capture_output=True,check=True).stdout
    r=np.frombuffer(out,dtype=np.float32).reshape(n,6).astype(np.float64)
    # renderer inputs as floats
    a=f32(alpha); m=f32(mu); sv=f32(math.sqrt(1-m*m))
    # ideal real model with the *float* inputs, view=(sv,0,m) (not exactly unit)
    nrm=math.sqrt((a*sv)**2+m*m); sx=a*sv/nrm; sz=m/nrm
    U1,U2=r[:,0],r[:,1]
    hz=(1-U2)*(1+sz); z=hz-sz; rad=np.sqrt(np.maximum(0,1-z*z))
    hx=a*(rad*np.cos(2*math.pi*U1)+sx); hy=a*rad*np.sin(2*math.pi*U1)
    raw=np.sqrt(hx**2+hy**2+hz**2); c_ideal=(hx*sv+hz*m)/raw
    obs=np.abs(r[:,5]-c_ideal)
    Er=np.minimum(1/256,(29/4194304)/np.maximum(rad,1e-30))
    Esq=2*(a*(Er+52/2**24)+9/2**24)**2+(49/2**24)**2
    L=raw-np.sqrt(Esq)
    ok=L>0
    bound=np.sqrt(2)*(1/65536+2*np.sqrt(Esq[ok])/L[ok])+2**-22
    ratio=obs[ok]/bound
    print(f"a={alpha} mu={mu:.4f}: max obs {obs[ok].max():.2e}  max bound {bound.max():.2e}  max obs/bound {ratio.max():.3f}  violations {int((ratio>1).sum())}  (samples with L<=0: {int((~ok).sum())})")
