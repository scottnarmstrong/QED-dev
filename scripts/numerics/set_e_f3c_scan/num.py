"""Numerator P(u,v,w,X,r,q,y,g,z) of f3c. Order of integration k2,k3,k1.
u=1/V, V=a1+a4+a5+a6, x_i=a_i/V, r=x4+x5, q=x5+x6, X=x4+x5+x6; c2=a2+V x4 q, c7=a7+V x1 q, W=c2+c7, v=1/W,
y=c7/W, g=V(x4 x6-x1 x5)/W; T=b0+b3, b0=a0+al, b3=a3+be, z=b3/T, w=1/T. p^2=-1 Euclid."""
import re,pickle,time,sys,os
from flint import fmpq_mpoly_ctx, Ordering
HERE=os.path.dirname(os.path.abspath(__file__))
B=os.path.join(HERE,'..','..','..','QED','ThreeLoopE','')
def target():
    s=''.join(open(B+'SetECertF3cTarget%d.lean'%i).read() for i in range(5)); out=[]
    for k in range(50):
        i=s.index('def f3cTarget_%d '%k); i=s.index(':=',i)+2
        j=s.find('/--',i); e=s.find('end QED',i); j=min(x for x in(j,e) if x>0); b=s[i:j]
        b=re.sub(r'\.negSucc (\d+)',lambda m:str(-int(m[1])-1),b); b=re.sub(r'\.ofNat (\d+)',r'\1',b)
        out+=eval(b.strip())
    return out
def rem4():
    s=open(B+'SetETraceRemainderABC.lean').read(); i=s.index('def f3cScalelessRemainder'); i=s.index(':=',i)+2; j=s.index('/--',i)
    return eval(s[i:j].strip())
NU=(1,1,1,2,2,2,2,2,0)
names=['d','u','v','w','X','r','q','y','g','z','s11','s22','s33','s21','s31','s32','s1p','s2p','s3p']
R=fmpq_mpoly_ctx.get(names,Ordering.lex); G=dict(zip(names,R.gens())); d=G['d']; one=R.from_dict({(0,)*19:1})
def lap(f,s,ts,gr):
    fs=f.derivative(s); r=2*d*fs+4*G[s]*fs.derivative(s)
    for i,t in enumerate(ts):
        r+=4*G[t]*fs.derivative(t); ft=f.derivative(t)
        for j,t2 in enumerate(ts): r+=gr[i][j]*ft.derivative(t2)
    return r
def gauss(f,var,s,ts,gr):
    res=f;t=f;n=1
    while True:
        t=lap(t,s,ts,gr)*var/4/n
        if t==0: return res
        res+=t;n+=1
def sub(f,m): return f.compose(*[m.get(n,G[n]) for n in names],ctx=R)
def build(tg,dval=None):
    s11,s22,s33,s21,s31,s32,s1p,s2p,s3p=[G[n] for n in names[10:]]
    D=[s11,s22,s33, s11-2*s1p, s11+s22+2*s21-2*s1p-2*s2p, s11+s22+s33+2*s21+2*s31+2*s32-2*s1p-2*s2p-2*s3p,
       s22+s33+2*s32-2*s2p-2*s3p, s33-2*s3p, s11+s22+2*s21]
    N={}
    acc=R.from_dict({}); pw=[[one] for _ in D]
    for q,l in zip(D,pw):
        for _ in range(8): l.append(l[-1]*q)
    for t,c in tg:
        e=[a-b for a,b in zip(NU,t)]
        m=(sum((ci*d**i for i,ci in enumerate(c)),R.from_dict({})) if dval is None else one*sum(ci*dval**i for i,ci in enumerate(c)))*(-1)**(sum(t)%2)
        if m==0: continue
        assert min(e)>=0,t
        for i in range(9):
            if e[i]: m=m*pw[i][e[i]]
        acc+=m
    f=acc if dval is None else acc
    u,v,w,X,r,q,y,g,z=[G[n] for n in names[1:10]]
    S=(lambda h:h) if dval is None else (lambda h:sub(h,{'d':one*dval}))
    f=S(gauss(f,u,'s22',['s21','s32','s2p'],[[s11,s31,s1p],[s31,s33,s3p],[s1p,s3p,-one]]))
    A=[(X,'p'),(-r,'1'),(-q,'3')]
    dot={('p','p'):-one,('p','1'):s1p,('p','3'):s3p,('1','1'):s11,('1','3'):s31,('3','3'):s33}
    dt=lambda a,b:dot.get((a,b)) if (a,b) in dot else dot[(b,a)]
    lin=lambda L,b:sum((c*dt(a,b) for c,a in L),R.from_dict({}))
    f=sub(f,{'s22':sum((c*lin(A,a) for c,a in A),R.from_dict({})),'s21':lin(A,'1'),'s32':lin(A,'3'),'s2p':lin(A,'p')}); print('k2',len(f),flush=True)
    f=S(gauss(f,v,'s33',['s31','s3p'],[[s11,s1p],[s1p,-one]]))
    A=[(y,'p'),(g,'1')]
    f=sub(f,{'s33':sum((c*lin(A,a) for c,a in A),R.from_dict({})),'s31':lin(A,'1'),'s3p':lin(A,'p')}); print('k3',len(f),flush=True)
    F1=f
    f=S(gauss(f,w,'s11',['s1p'],[[-one]]))
    f=sub(f,{'s11':-z*z,'s1p':-z}); return F1,f
if __name__=='__main__':
    t0=time.time(); tg=target(); m=[(a,[sum(ci*4**i for i,ci in enumerate(c))]) for a,c in tg]+rem4()
    dd={}
    for a,c in m: dd[tuple(a)]=dd.get(tuple(a),0)+c[0]
    m=[(a,[c]) for a,c in dd.items() if c]; print(len(tg),'merged',len(m),'order',max(sum(NU)-sum(a) for a,_ in m))
    F1,P=build(m,4); print('terms',len(P),time.time()-t0)
    pickle.dump({k:int(c.p) if c.q==1 else (int(c.p),int(c.q)) for k,c in P.to_dict().items()},open('P4.pkl','wb'))
    pickle.dump({k:int(c.p) if c.q==1 else (int(c.p),int(c.q)) for k,c in F1.to_dict().items()},open('F4.pkl','wb'))
    from collections import Counter
    print(sorted(Counter(k[1]+k[2] for k in P.to_dict()).items()),sorted(Counter(k[1:4] for k in P.to_dict()).items()))
    print('max',[max(k[i] for k in P.to_dict()) for i in range(10)])
