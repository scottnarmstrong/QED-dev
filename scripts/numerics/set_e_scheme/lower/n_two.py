"""(N) at two loops, d symbolic: own numerators against the Lean targets SetECertF1a*, F2a*, F2b* plus labels in zero sectors."""
import os,sys; os.environ['QED_ROOT']='QED-he6/wt/verify'; sys.path.insert(0,'QED-he6/plans/scheme/study/residual')
from num2l import *; from data import R as LR,family
import re,glob
from data import lit,block
def tgt(name):
    out=[]
    for f in sorted(glob.glob(LR+f'ThreeLoopE/SetECert{name}*.lean')):
        t=open(f).read(); n=name[0].lower()+name[1:]
        for m in re.finditer(r'def '+n+r'Target(?:_\d+)?\s*:[^=]*:=',t):
            try: out+=lit(block(t,m.end()))
            except Exception as e: pass
    return out
G=[K0,K1,D3,D4,D5]
def fam(nm): 
    q,c,z=family(LR+f'ThreeLoopE/SetECertF{nm}Family.lean','f'+nm); return q,c,z
if __name__=='__main__':
    for nm in('1a','2a','2b'): print(nm,fam(nm))
    for g,k,i,name in [('1a','t',0,'F1aV0t'),('1a','p',0,'F1aV0p'),('1a','S',0,'F1aS0'),('1a','t',1,'F1aV1t'),('1a','p',1,'F1aV1p'),('1a','S',1,'F1aS1'),('1a','t',2,'F1aV2t'),('1a','p',2,'F1aV2p')]+[(g,k,i,f'F{g}'+s) for g in('2a','2b') for k,i,s in(('t',0,'V0t'),('p',0,'V0p'),('S',0,'S0'),('t',1,'V1t'),('p',1,'V1p'))]:
        T=tgt(name); 
        if not T: print(name,'no target'); continue
        hi,N=common(numer(g,k,i)); z=fam(g)[2]; nv=len(T[0][0])
        # target as polynomial over the common denominator top=max(hi,labels)
        ix=[0,2] if g=='1a' else [0,1,2,3,4]
        extra=(K0+K1+D4-D3-D5) if g=='2b' else None      # f2b: 5th form is (k0+k1)^2
        top=[max([hi[ix[a]] ]+[l[a] for l,c in T]+[0]) for a in range(nv)]
        def full(L):
            r=Z
            for l,c in L:
                v=sum((d**n*x for n,x in enumerate(c)),Z)*(-1)**(sum(l)%2)
                for a in range(nv):
                    f=extra if (extra is not None and a==4) else G[ix[a]]; e=top[a]-l[a]; v=v*f**e
                r+=v
            return r
        Tn=full(T); Nn=N
        for a in range(nv):
            f=extra if (extra is not None and a==4) else G[ix[a]]; Nn=Nn*f**(top[a]-hi[ix[a]]) if not(extra is not None and a==4) else Nn
        if extra is not None: assert top[4]==0 and hi[4]==0,(top,hi)
        for fac in (1,h,-1,-h,2):
            D=Nn*fac-Tn
            # expand in labels; for f2b write D5 through the 5th form
            if extra is not None: # variable D5 -> K0+K1+D4-D3-X ; X stored in slot D5
                D=D.compose(d,K0,K1,D3,D4,K0+K1+D4-D3-D5)
            bad=0;nz=0
            for e,c in D.to_dict().items():
                l=[top[a]-int(e[1+ix[a]]) for a in range(nv)]; nz+=1
                if not any(all(l[a]<=0 for a in s) for s in z): bad+=1
            if not bad: print(f'{name:8s} parent {hi} terms {len(N)}  factor {fac}: numerator - target = {nz} terms, all in zero sectors',flush=True); break
        else: print(name,'MISMATCH',hi,top,bad,nz)
