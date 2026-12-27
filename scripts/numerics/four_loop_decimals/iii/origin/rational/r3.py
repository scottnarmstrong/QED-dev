import pickle,sys
from asm import X,INF
from recon import *
import recon
from fractions import Fraction as Fr
Z=X(0,INF,INF); MS=[1,2,3,4,5,6]; TS=list(range(1001,1025))
P={(T,m):pickle.load(open('pt/x%d.%d'%(T,m),'rb')) for T in TS for m in MS}
print('digits',min(x[2] for x in P.values()))
A3,_=pickle.load(open('sysQ.pkl','rb')); out={}
row=int(sys.argv[1]) if len(sys.argv)>1 else 9; O=int(sys.argv[2]) if len(sys.argv)>2 else 3
for k in sorted(set().union(*[set(p[0]) for p in P.values()])):
    if k[0]!=row: continue
    dg=[digits([X(*P[T,m][0][k]) if k in P[T,m][0] else Z for m in MS],0,MS) for T in TS]
    for o in range(O+1):
        e=min(x[o][1] for x in dg); ys=[x[o][0]%q**e for x in dg]
        if not any(ys): r=None
        else:
            try: st=[]; r=ratT(TS,ys,e,st)
            except AssertionError as ex: print(k,o,'fails',ex,e); r='bad'
        if o<3:
            r0=A3[o].get(k); assert (r0 is None)==(r is None) and (r is None or ([x for x in r0[0]],{a:b for a,b in r0[1].items() if b})==(r[0],r[1])),(k,o,r0,r)
        elif r is not None: out[k,o]=r; print(k,o,'mod digits',e,r if r=='bad' else ([str(x) for x in r[0]],r[1]),max(st)[0] if r!='bad' else '')
pickle.dump(out,open('r3_%d.pkl'%row,'wb'))
