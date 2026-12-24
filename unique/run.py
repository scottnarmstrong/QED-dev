import subprocess,sys
from uf import *
REF='../fans/ref'
def w(fn,n,ps):
    open(fn,'w').write(f'{n} {len(ps)}\n'+''.join(f'{len(p)} '+' '.join(str(x) for e in p for x in e)+'\n' for p in ps))
for x in PH:
    n,L,U,F,m=fam(x); assert all(max(e)<=1 and sum(e)==L for e in U) and set(U.values())=={1} and min(F.values())>0 and not set(U)&set(F)
    UF=sorted(set(U)|set(F)); cut=[[(0,)*n,tuple(int(i==l) for i in range(n))] for l in range(L)]
    for nm,ps in(('unc',[sorted(U),UF]),('cut',cut+[sorted(U),UF])):
        fn=f'{x}_{nm}.txt'; w(fn,n,ps); r=subprocess.run([REF,fn,'0','1','0','150'],capture_output=True,text=True); open(f'{x}_{nm}.rays','w').write(r.stdout); print(x,nm,'mult',m,r.stderr.strip()[-230:],flush=True)
