"""Check certA.jsonl without searching: sum of rows == A+S1+S2+C3+C4' (words in Awords.json) - 43/4 z5 + 3 z2 z3. Exact rationals; uses cert.py only."""
import json
from pathlib import Path
from cert import *
HERE=Path(__file__).resolve().parent
from math import prod as _p
tot={}
for name,L in json.load(open(HERE/'Awords.json')).items():
    for w,d in L:
        for m,c in d:
            T=subst(tuple(w),K)
            for g,e in zip(GEN,m):
                for _ in range(e): T=prod(T,g)
            for x,y in T.items(): acc(tot,x,y*Fr(c))
for w,c in ZE(5).items(): acc(tot,w,-c*Fr(43,4))
for w,c in prod(ZE(2),ZE(3)).items(): acc(tot,w,c*3)
tot=reg(tot); s={}; ct=Counter()
for l in open(HERE/'certA.jsonl'):
    op,u,v,r,c=json.loads(l); u,v,r=map(tuple,(u,v,r)); ct[op]+=1
    assert op in 'DSP' and all(map(conv,(u,v,r))) and set(u+v+r)<={0,1,-1}
    R=relD(u) if op=='D' else relS(u) if op=='S' else relP(u,v); assert all(map(conv,R))
    for w,d in (prod(R,{r:Fr(1)}) if r else R).items(): acc(s,w,Fr(c)*d)
print('goal words',len(tot),'rows',dict(ct),'CERT_A == GOAL_A:',s==tot, 'max letters in S rows',{abs(x) for l in open(HERE/'certA.jsonl') for x in json.loads(l)[1] if json.loads(l)[0]=='S'})
