from leandef import *
import basis, itertools
from basis import *
line=[k1,k2,k3,k1,k12,k13,k12,k13,k23]; ext=[0,0,0,1,1,1,0,0,0]; nu=[1,1,1,4,2,2,0,0,0]
lab=table(['SetECertF3hData0.lean'],'f3hTarget')+table(['SetETraceCompletionHIJ.lean'],'f3hScalelessCompletion'); print('labels',len(lab))
fam=dict(V=[l+[-e] for l,e in zip(line,ext)],m2=[e*e for e in ext],nu=nu,T=[(tuple(n-t for n,t in zip(nu,l)),[Fr(x)*(-1)**(sum(l)%2) for x in c]) for l,c in lab],tads=[])
pickle.dump(dict(f=fam,L=list(range(6))),open('fam_h_lean.pkl','wb')); basis.FX=lambda x:pickle.load(open('fam_h_lean.pkl','rb'))
F=Fam('h'); res=[]
for tr in itertools.combinations(range(6),3):
    V=F.rebase([F.V[t][:3] for t in tr],[F.V[t][3] for t in tr])
    if V is None: continue
    E,k,bad=F.test(V); res.append((len(bad),sum(b[1] for b in bad),k,tr,sorted(bad)[:9]))
for r in sorted(res)[:5]: print(r)
