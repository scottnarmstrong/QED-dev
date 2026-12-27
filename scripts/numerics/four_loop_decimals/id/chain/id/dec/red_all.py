"""Reductions of all labels of the relations with few lines and dots (redall)."""
import store
import sys,time; exec(open('@W@/id/dec/cand.py').read().split("used=json")[0])
Pp={}
for i in (0,1): Pp.update(store.load(open(B+'poles/p_%d.json'%i,'r'))[0])
M=Model(3); Z=make(M)
for k in range(0,44):
    t=sum(b>0 for b in M.sec[k].b) if k in M.sec else 9
    for D in range(4):
        if k in (1,6,43,15) or t<=5: Z.gen(k,D,3-D)
    if t<=4: Z.gen(k,4,0)
ms=set(store.load(open('de3a.json','r'))[1]); out=[]; miss=0; t0=time.time()
L=sorted(((k,e) for k,e in Pp if len(sec[k]['A'])<=7 and sum(a-1 for a in e if a>0)<=3 and sum(-a for a in e if a<0)<=1),key=lambda x:(len(sec[x[0]]['A']),sum(abs(a) for a in x[1])))
print('labels',len(L),flush=True)
for i in L:
    try: r,h=Z.reduce({i:one},1)
    except Exception as ex: miss+=1; continue
    if not set(r)<=ms: miss+=1; continue
    out.append((i,Pp[i],dump((r,h))))
store.dump(out,open(B+'redall.json','w')); print('reduced',len(out),'missing',miss,Counter(len(sec[i[0]]['A']) for i,_,_ in out))
