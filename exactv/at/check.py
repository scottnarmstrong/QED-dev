"""independent checker: transcription of SetEThmRChk (wfOK, masksOK, ordsOK, repOK, classOK, rayV, margOK) on the JSON; no code shared with the builder"""
import json,sys,collections
from fractions import Fraction as Fr
J=json.load(open(sys.argv[1])); PP,AA,NU,TT,RR=[J[k] for k in ('P','atoms','nu','terms','rays')]; n=len(NU)
dt=lambda e,v:sum(a*b for a,b in zip(e,v))
def pm(p,q):
    r=collections.Counter()
    for a,c in p:
        for b,d in q: r[tuple(x+y for x,y in zip(a,b))]+=c*d
    return [(k,v) for k,v in r.items() if v]
def eq(p,q):
    r=collections.Counter()
    for a,c in p: r[tuple(a)]+=c
    for a,c in q: r[tuple(a)]-=c
    return not any(r.values())
wf=all(a>=1 for a in NU) and all(c>0 for p in PP for _,c in p) and all(a[1]<len(PP) for a in AA) and all(X['u']<len(PP) and all(a<len(PP) and b<len(PP) for a,b in X['ex']) and all(a<len(AA) for m in X['num'] for a,_ in m[1]) for X in TT)
bad=[]; r5=Fr(10**9); kmax=0; ncrit=0; crays=0; dl=Fr(10**9); exact=Fr(10**9); nonfl=0; ops=0; mxc=0
for R in RR:
    v=R['v']; oP=R['oP']; lP=[[m for m in p if dt(m[0],v)==o] for p,o in zip(PP,oP)]; lN=[[m for m in a[0] if dt(m[0],v)==o] for a,o in zip(AA,R['oN'])]
    ok=all(min(dt(e,v) for e,_ in p)==o and sum(1<<i for i,(e,_) in enumerate(p) if dt(e,v)==o)==k for p,o,k in zip(PP,oP,R['ms'])) and all(min(dt(e,v) for e,_ in a[0])>=o for a,o in zip(AA,R['oN']))
    for a,r in enumerate(R['rep']): ok&=eq(lN[a],lP[AA[a][1]]) if r==0 else (r-1==a or eq(pm(lN[a],lP[AA[r-1][1]]),pm(lN[r-1],lP[AA[a][1]])))
    if not ok: bad.append((v,'F/rep'))
    oA=[o-oP[a[1]] for a,o in zip(AA,R['oN'])]; fl=[any(oP[a]<oP[b] for a,b in X['ex']) for X in TT]
    if sorted(i for c in R['cls'] for i in c)!=[i for i,f in enumerate(fl) if not f]: bad.append((v,'cls'))
    crit={}; om={}
    for i,X in enumerate(TT):
        if fl[i]: continue
        nonfl+=1; b=dt(NU,v)-2*oP[X['u']]; o=[b+sum(k*oA[a] for a,k in m[1]) for m in X['num']]; ops+=len(o)
        if min(o)<0: bad.append((v,X['name'],'order',min(o)))
        crit[i]=[m for m,z in zip(X['num'],o) if z==0]; om[i]=min([z for z in o if z>0],default=99); kmax=max(kmax,abs(oP[X['u']]))
    here=0
    for c in R['cls']:
        if any(crit[i] for i in c):
            here+=1; ncrit+=1; ref=None; S={}
            for i in c:
                X=TT[i]; p,q=[],[((0,)*n,1)]
                for a,b in X['ex']:
                    if oP[a]==oP[b]: p=pm(p,lP[b])+pm(lP[a],q); q=pm(q,lP[b])
                if ref is None: ref=(p,q,lP[X['u']])
                elif not(eq(ref[2],lP[X['u']]) and eq(pm(p,ref[1]),pm(ref[0],q))): bad.append((v,c,'sameExp'))
                for co,m in crit[i]:
                    k=collections.Counter()
                    for a,e in m:
                        if R['rep'][a]: k[R['rep'][a]]+=e
                    k=tuple(sorted(k.items())); s=S.setdefault(k,[0]*24)
                    for t,z in enumerate(co): s[t]+=z
            mxc=max(mxc,sum(len(crit[i]) for i in c))
            if any(any(s) for s in S.values()): bad.append((v,[TT[i]['name'] for i in c],'V',sum(any(s) for s in S.values())))
        for i in c:
            k=abs(oP[TT[i]['u']]); m=1 if any(crit[j] for j in c) else min(om[j] for j in c)
            if k: r5=min(r5,Fr(2,k)); exact=min(exact,Fr(2*m,k))
    crays+=here>0
print(J['family'],'wf',wf,'| rays',len(RR),'with order-0 terms',crays,'classes cancelling',ncrit,'largest number of order-0 monomials in a class',mxc,'| max |kappa|',kmax,'radius from m=1:',r5,' with proved orders:',exact,'| monomials',sum(len(X['num']) for X in TT),'non-flat (term,ray)',nonfl,'monomial orders to evaluate',ops)
print('ALL CHECKS PASS' if wf and not bad else ('FAILS',len(bad),bad[:4]))
