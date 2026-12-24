"""f3g data, second presentation: loop basis (k0,k1,q5); T_S (S=P,Q,A,PA,QA) = order-0 part of the presentation along u_S with leading atoms (checked = first presentation mod p)"""
exec(open('build_g.py').read().split("N1,ats=full_term()")[0])
from van import lead
Px=fmpq_mpoly_ctx.get(['a%d'%i for i in range(n)],Ordering.degrevlex)
def cancel(N_,D_):
    A1,B1=Px.from_dict({k:fmpq(v) for k,v in N_.items()}),Px.from_dict({k:fmpq(v) for k,v in D_.items()}); g=A1.gcd(B1); A1,B1=A1/g,B1/g
    f=lambda X:{tuple(map(int,e)):c for e,c in X.to_dict().items()}; a,b=f(A1),f(B1); import math
    m=math.lcm(*[int(c.q) for c in list(a.values())+list(b.values())]); a={k:int(c.p*(m//c.q)) for k,c in a.items()}; b={k:int(c.p*(m//c.q)) for k,c in b.items()}; h=math.gcd(*a.values(),*b.values())*(1 if next(iter(b.values()))>0 else -1)
    return {k:v//h for k,v in a.items()},{k:v//h for k,v in b.items()}
def pname(p,hint):
    for k,v in P.items():
        if v==p: return k
    P[hint]=p; return hint
SIGN={}        # atoms replaced by their negatives
def neg(N_,ats,names):
    for z in names: ats[z]=(psc(ats[z][0],-1),ats[z][1])
    out={}
    for m,c in N_.items():
        s=(-1)**sum(k for a,k in m if a in names); out[m]={k:v*s for k,v in c.items()}
    return out
def derive(tag,N_,ats,U,u):
    """order-0 part along u (weights on 7 lines) with leading atoms"""
    oU,LU=lead(P[U],u); base=sum(a*b for a,b in zip(NU,u))-2*oU; oA={}; new={}
    for z,(num_,den) in ats.items():
        on,ln=lead(num_,u); od,ld=lead(P[den],u); oA[z]=on-od; a,b=cancel(ln,ld); new[z]=(a,b)
    out={}; used=set()
    for m,c in N_.items():
        o=base+sum(k*oA[a] for a,k in m); assert o>=0,(tag,m,o)
        if o==0:
            mm=tuple(sorted((tag+'.'+a,k) for a,k in m if new[a][0]!=new[a][1])); used|={a for a,k in m}; t=out.setdefault(mm,{})
            for k,v in c.items(): t[k]=t.get(k,0)+v
    A2={tag+'.'+z:(new[z][0],pname(new[z][1],'den:'+tag+'.'+z)) for z in used if new[z][0]!=new[z][1]}
    return {m:{k:v for k,v in c.items() if v} for m,c in out.items() if any(c.values())},A2
uS={k:tuple(v[2][:7]) for k,v in FD['els'].items()}
NEG1=['r01','m1','m2']; NEG2=['e01','f1']
if 1:
    N1,ats=full_term(); OLD={t[0]:(t[3],dict(AT_)) for t in TERMS}
    for z in list(AT_):
        if AT_[z][1]=='UG': del AT_[z]
    OLD['1']=({m:dict(c) for m,c in N1.items()},dict(ats))
    N1=neg(N1,ats,NEG1)                      # sign normalisation
    ALL=dict(AT_); ALL.update(ats)
    NEW={'1':(N1,ats,'U:G')}
    for s in 'PQA':
        U={'P':'U:P*03','Q':'U:Q*16','A':'U:A*2'}[s]; assert lead(P['U:G'],uS[s])[1]==P[U]; X,a2=derive(s,N1,ats,'U:G',uS[s]); NEW[s]=(X,a2,U)
    for s in 'PQ':
        U={'P':'U:A*146*03','Q':'U:A*034*16'}[s]; assert lead(P['U:A*2'],uS[s])[1]==P[U]; X,a2=derive(s+'A',NEW['A'][0],NEW['A'][1],'U:A*2',uS[s]); NEW[s+'A']=(X,a2,U)
    T0=list(TERMS); TERMS=[]
    for nm,U,ex,N_,s in T0:
        if nm in NEW: N_=NEW[nm][0]; ALL.update(NEW[nm][1])
        else:
            # letters of the insertion and soft terms: x -> 1-y, y = a2/UA ; signs of e01, f1
            D={}
            L=AT.constant(0)
            for m,c in N_.items():
                t=AT.constant(1)
                for a,k in m: t=t*a_[a]**k
                L=L+t*sum((fmpq(v.numerator,v.denominator)*a_['d']**k for k,v in c.items()),Z)
            g=list(AT.gens()); g[AN.index('x')]=1-a_['x']; L=L.compose(*g); N_=num(ATd(L),dict(x='y')); a2={z:AT_[z] for z in ('e00','e01','e11','f0','f1','q')}; a2['y']=(var(2),'UA'); N_=neg(N_,a2,NEG2); ALL.update({z:v for z,v in a2.items()}); NEW[nm]=(N_,a2,U)
        TERMS.append((nm,U,ex,N_,s))
    # value check mod p against the first (scan-checked) presentation
    PR=(1<<61)-1; import random
    def val(N_,ats_,al,dd,PP=P):
        ev=lambda p:sum(c*__import__('math').prod(pow(a,e,PR) for a,e in zip(al,m)) for m,c in p.items())%PR
        at={z:ev(a)*pow(ev(PP[u]),PR-2,PR)%PR for z,(a,u) in ats_.items()}; t=0
        for m,c in N_.items():
            v=sum(x.numerator*pow(x.denominator,PR-2,PR)*pow(dd,k,PR) for k,x in c.items())
            for a,k in m: v=v*pow(at[a],k,PR)%PR
            t+=v
        return t%PR
    CHK={}
    for t in range(2):
        al=[random.randrange(1,PR) for _ in range(7)]; dd=random.randrange(PR)
        for nm,(X,a2,U) in NEW.items(): CHK[nm]=CHK.get(nm,True) and val(X,a2,al,dd)==val(OLD[nm][0],OLD[nm][1],al,dd)
    USED={a for t in TERMS for m in t[3] for a,k in m}; AT_={z:v for z,v in ALL.items() if z in USED}
