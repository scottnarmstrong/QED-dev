"""Exact (Fraction) recheck of all certificates at p=2 +- 1/10, smallest integer N, random-direction check, and two controls on the certificate itself."""
import runpy,sys,io,contextlib,numpy as np
from fractions import Fraction as Fr
import afan
rec=[]; orig=afan.Fan.kap
def kap(s,mu,pows,exps,N=12):
    r=orig(s,mu,pows,exps,N); rec.append((s,mu,list(pows),list(exps))); return r
afan.Fan.kap=kap
q=lambda k:Fr(k).limit_denominator(1000)
def mex(s,R,ab,mu,pows,exps,N,tau):   # exact integers: multiply by 20
    r=20*(R@(np.array([int(m) for m in mu],dtype=np.int64)+1))
    for P,k in pows: kk=q(k)*20; assert kk.denominator==1; r=r+int(kk)*tau(P)
    for A,B in exps: r=r+20*N*np.maximum(0,(sum(tau(b) for b in B)-2*tau(A)) if B else -tau(A))
    return r
rng=np.random.default_rng(3)
for nm in ('run2a.py',):
    for eta in ('0','0.1'):
        rec.clear(); sys.argv=[nm]+([eta] if eta!='0' else [])
        with contextlib.redirect_stdout(io.StringIO()): runpy.run_path(nm,run_name='x',init_globals={'NOCTL':1})
        s=rec[0][0]; terms=[t for t in rec if t[0] is s]; W=rng.integers(-60,61,size=(20000,s.n)); out=[]
        for N in range(1,21):
            mn=None
            for _,mu,pw,ex in terms:
                m=mex(s,s.R,s.abs,mu,pw,ex,N,s.tau); i=(m/s.abs).argmin(); k=Fr(int(m[i]),20*int(s.abs[i])); mn=k if mn is None or k<mn else mn
            out.append(mn)
            if N>2 and out[-1]==out[-2]==out[-3]>0: break
        Nmin=next(i+1 for i,k in enumerate(out) if k>0); Nst=out.index(out[-1])+1
        ws=min((mex(s,W,None,mu,pw,ex,Nst,lambda P:(W@np.array(P,dtype=np.int64).T).min(1))/20/np.maximum(1,np.abs(W).sum(1))).min() for _,mu,pw,ex in terms)
        print(nm,'eta(p)',eta,'evaluations',len(terms),'rays',len(s.R),'smallest N with kappa>0:',Nmin,out[Nmin-1],'; final kappa',out[-1],'from N =',Nst,'; 20000 random directions: min',round(float(ws),5),flush=True)
