"""All certificates of the factors: stage 1 (factor -> terminals), stage 2 (terminal -> 13 masters), one loop, massless. Writes
certificates.pkl:
name -> dict(P='one'|'two', target=[(label,poly)] or factor name, q, v={label:poly}, steps=[(tag,rel,mult)])."""
import pickle
from exact import *
STORE=paths.WORK/'counterterms'; STORE.mkdir(parents=True,exist_ok=True)
def terminals(M,kind,ks=(1,)):
    o=[]
    for k in ks:
        N=5
        for r in range(2,6):
            for I in itertools.combinations(range(N),r):
                n=tuple(int(i in I) for i in range(N))
                if iszero(M,k,n): continue
                o.append((k,n))
                if kind>=1:
                    for i in I: m=list(n); m[i]+=1; o.append((k,tuple(m)))
                if kind>=2:
                    for i,j in itertools.combinations_with_replacement(I,2): m=list(n); m[i]+=1; m[j]+=1; o.append((k,tuple(m)))
    return o
K13=PM; P1=[(1,(3,0)),(1,(1,2)),(1,(0,3)),(0,(0,3))]
def elim_with(M,rl,key,ts):
    E=Elim(M,[],key); E.rels=rl
    for n,(tag,r) in enumerate(rl):
        v={l:ev(q) for l,q in r.items() if not iszero(M,*l)}; v,dep=E.red({l:x for l,x in v.items() if x})
        c=[l for l in v if l not in ts]
        if not c: continue
        l=max(c,key=key); x=v.pop(l); i=pow(-x,-1,p); E.piv[l]={m:y*i%p for m,y in v.items()}; E.src[l]=(n,dep)
    return E
def pack(M,E,t,c,P,**kw):
    v,lam,q=c; assert E.check(t,v,lam,q); lc=1
    # sign of q: leading value positive at d=4+0, T=100 is not needed; keep
    return dict(P=P,target=t,q=q.to_dict(),v={l:x.to_dict() for l,x in v.items()},mult=[(E.rels[n][0],x.to_dict()) for n,x in sorted(lam.items())],**kw)
def main():
    out={}; M=Model(TWO); one,two=targets(); k0=order(M); side,secs,links,pm=SIDES[0]
    rl0=relations(M,secs,2,1,links)
    tm=sorted(set(terminals(M,1))-set(pm),key=k0); key=pkey(M,pm+tm); rl=sorted(rl0,key=lambda r:(max(map(key,r[1])),len(r[1])))
    E1=elim_with(M,rl,key,set(pm+tm)); E2=Elim(M,rl,key); need=set()
    for f in ('S0','V0t','V0p','V1p'):
        t=two[f,'M']; out['M'+f]=pack(M,E1,t,E1.cert(t),'two',kind='F'); need|=set(out['M'+f]['v'])
    for n in ('dV','dM8'): need.add(DER[n])
    # larger seeds for the derivatives
    for l in sorted(need-set(pm),key=key): t={l:{(0,0):1}}; out['L%d_%s'%(l[0],''.join(map(str,l[1])))]=pack(M,E2,t,E2.cert(t),'two',kind='L')
    side,secs,links,pm=SIDES[1]; E=prepare(M,'0',2,1,None)
    for f in ('S0','V0t','V0p','V1p'): t=two[f,'0']; out['N'+f]=pack(M,E,t,E.cert(t),'two',kind='F')
    M1=Model(ONE); key=pkey(M1,P1)
    for f in ('S0','S1','V0t','V1t','V0p','V1p','V2p','J40','J22'):
        for s,k in (('0',0),('M',1)):
            if f[0]=='J' and k==0: continue
            t=one[f,s] if f[0]!='J' else {(1,(int(f[1]),int(f[2]))):{(0,0):1}}
            rl=relations(M1,(k,),4,2,()); rl.sort(key=lambda r:(max(map(key,r[1])),len(r[1]))); E=Elim(M1,rl,key)
            out[('M' if k else 'N')+'1'+f]=pack(M1,E,t,E.cert(t),'one',kind='F' if f[0]!='J' else 'L')
    for n,c in out.items():
        assert c['kind']=='F' and n[0]=='M' and n[1]!='1' or set(c['v'])<=(set(P1) if c['P']=='one' else set(PM)|set(P0)),(n,set(c['v']))
        if c['kind']=='L' and n[0]=='L': continue
        print(n,len(c['target']),'mult',len(c['mult']),'masters',[(k,''.join(map(str,x))) for k,x in c['v']][:14] if len(c['v'])<14 else len(c['v']),pol(c['q']).factor())
    pickle.dump(out,open(STORE/'certificates.pkl','wb')); return out
if __name__=='__main__': main()
