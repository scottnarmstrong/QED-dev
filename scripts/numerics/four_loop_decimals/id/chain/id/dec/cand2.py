"""Further candidate labels and their reductions (cand2)."""
import store
import sys; exec(open('@W@/id/dec/cand.py').read().split("used=json")[0])
cand=[]; mn={}
for k in (8,9,24,36,22,23,12,16,19):
    t=len(sec[k]['A']); Fk=Fm(k); na=len(sec[k]['aux'])
    for U in (1,2):
        for D in range({5:5,6:4,7:3}[t]):
            for v in basisrem(t,D):
                for u in basisrem(na,U):
                    e=tuple(1+x for x in v)+tuple(-x for x in u); SS,te=Fk.terms(e)
                    if not te: continue
                    rows,inc,E,BB,_=Fk.sector(SS); m=min(sum(p*q for p,q in zip(mu,nu))-m_*(2+kk) for mu,m_ in rows for nu,kk in te)
                    if m>=1: cand.append((k,e))
print('candidates with numerators',Counter((k,sum(x for x in e if x>0)-len(sec[k]['A']),-sum(x for x in e if x<0)) for k,e in cand),flush=True)
cand=[c for c in cand if c[0] in (8,9,24,36)]
M=Model(3); Z=make(M)
for k in [1,6,43,15]:
    for D in range(4): Z.gen(k,D,3-D)
for k in range(0,10): 
    for D in range(4): Z.gen(k,D,3-D)
for k in range(0,10): Z.gen(k,4,0); 
for k in (8,9): Z.gen(k,3,1)
for k in (24,): Z.gen(k,3,0); Z.gen(k,2,1)
ms=set(store.load(open('de3a.json','r'))[1]); out=[]; miss=[]
for i in cand:
    r,h=Z.reduce({i:one},1)
    if not set(r)<=ms: miss.append(desc(i)); continue
    out.append((i,dump((r,h))))
store.dump(out,open(B+'cand2.json','w')); info('reduced',[desc(i) for i,_ in out],'not reduced',len(miss),miss[:10])
