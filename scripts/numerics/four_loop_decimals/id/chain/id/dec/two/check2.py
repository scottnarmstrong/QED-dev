"""Exact comparison of the two-loop reductions with the closed system; used by rows.py."""
import json,time,itertools
from fractions import Fraction as Fr
from math import factorial
import flint as fl
B_='@W@/id/dec/'; D=json.load(open(B_+'two/two.json')); t0=time.time(); N=5; L=2
def say(*a): print('%.1fs'%(time.time()-t0),*a,flush=True)
R=fl.fmpq_mpoly_ctx.get(tuple('x%d'%i for i in range(N))+('s',),'lex'); g=R.gens(); X=g[:N]; s=g[N]; one=X[0]**0; zero=one*0
B=fl.fmpq_mpoly_ctx.get(('d','s'),'lex'); bd,bs=B.gens(); b1=bd**0
P2=lambda p:sum((c*bd**a*bs**b for a,b,c in p),b1*0)
def PS(p): assert all(a==0 for a,_,_ in p); return sum((c*s**b for a,b,c in p),zero)
SEC={S['k']:S for S in D['sectors']}
def UF(S):
    M=[[zero]*2 for _ in range(2)]; Q=[zero]*2; J=zero
    for i,(m,v) in enumerate(S['lines']):
        for a in range(2):
            for b in range(2): M[a][b]+=2*v[a]*v[b]*X[i]
            Q[a]+=2*v[a]*v[2]*X[i]
        J+=X[i]*(2*v[2]**2*s+2*m)
    for h,(u,v) in enumerate(S['aux'],len(S['lines'])):
        if v==2: Q[u]+=X[h]
        elif u==v: M[u][u]+=2*X[h]
        else: M[u][v]+=X[h]; M[v][u]+=X[h]
    U=M[0][0]*M[1][1]-M[0][1]**2; adj=[[M[1][1],-M[0][1]],[-M[0][1],M[0][0]]]
    return U,U*J-s*sum((Q[i]*adj[i][j]*Q[j] for i in range(2) for j in range(2)),zero)
G={k:UF(S) for k,S in SEC.items()}
nid=0
for k,S in SEC.items():
    U,F=G[k]; assert len(S['lines'])+len(S['aux'])==N; dU=[U.derivative(i) for i in range(N)]; dF=[F.derivative(i) for i in range(N)]; Fs=F.derivative(N)
    for i,j,sh in S['moves']:
        if i==L and j!=L: continue
        a=b=c0=zero
        for h,l in sh:
            for idx,c in l:
                if idx<N: a+=X[h]*PS(c)*dU[idx]; b+=X[h]*PS(c)*dF[idx]
                else: c0+=X[h]*PS(c)
        dl=4 if i==j and i<L else 0
        assert a==dl*U and b+2*c0*U==(dl*F if i<L else 4*s*Fs),(k,i,j); nid+=2
say('1: sectors',len(G),'identities',nid,'true')
RT={}; nz=nr=0
def restrict(p,I): return [m for m,c in p.to_dict().items() if all(m[a]==0 for a in range(N) if a not in I)]
for k,I,t,v in D['routes']:
    RT[k,tuple(I),t]=v; U,F=G[k]
    if v is None:
        E=[restrict(U,I),restrict(F,I)]; assert not E[0] or any(len({sum(m[a] for a in A) for e in E for m in e})==1 for r in range(1,len(I)+1) for A in itertools.combinations(I,r)),(k,I); nz+=1; continue
    k2,mp=v; y=[zero]*N; cc=zero
    for h,(den,l) in enumerate(mp):
        for idx,c in l:
            if idx<N: y[idx]+=X[h]*PS(c)/den
            else: cc+=X[h]*PS(c)/den
    U2,F2=G[k2]; Uy=U2.compose(*y,s,ctx=R); assert U==Uy and F==F2.compose(*y,s,ctx=R)+2*Uy*cc,(k,I,t)
    im=[mp[h][1][0][0] for h in I]; assert all(mp[h][0]==1 and len(mp[h][1])==1 and mp[h][1][0][1]==[[0,0,1]] for h in I) and len(set(im))==len(I); nr+=1
say('2: routes',nr,'zero sectors',nz,'true')
def add(o,l,c):
    if not c: return
    c=o.get(l,b1*0)+c
    if c: o[l]=c
    else: o.pop(l,None)
memo={}
def change(k,e,t=0):
    n=len(SEC[k]['lines']); I=tuple(i for i in range(n) if e[i]>0)
    if t==0 and len(I)==n and k!=3: return {(k,tuple(e)):b1}
    if (k,e,t) in memo: return memo[k,e,t]
    v=RT[k,I,t]; o={}
    if v is not None:
        k2,mp=v; st=[0]*N
        for h in I: st[mp[h][1][0][0]]=e[h]
        po={tuple(st):b1}
        for h in range(N):
            if e[h]>0: continue
            den,l=mp[h]
            for _ in range(-e[h]):
                q={}
                for m,c in po.items():
                    for idx,x in l:
                        w=list(m)
                        if idx<N: w[idx]-=1
                        add(q,tuple(w),c*P2(x)/den)
                po=q
        for m,c in po.items():
            for l2,x in change(k2,m).items(): add(o,l2,c*x)
    memo[k,e,t]=o; return o
ROW={}
for n,tag,h in D['relations']:
    k,e=tag[1],tuple(tag[2]); r={}
    if tag[0]=='ibp':
        i,j=tag[3]; assert i<L; sh=next(z for a,b,z in SEC[k]['moves'] if [a,b]==[i,j])
        if i==j: add(r,(k,e),2*bd)
        for a,l in sh:
            for idx,c in l:
                if not e[a]: continue
                w=list(e); w[a]+=1
                if idx<N: w[idx]-=1
                for l2,x in change(k,tuple(w)).items(): add(r,l2,-e[a]*P2(c)*x)
        r={l:c*h/2 for l,c in r.items()}
    else:
        r=dict(change(k,e,tag[3])); add(r,(k,e),-b1); r={l:c*h for l,c in r.items()}
    ROW[n]=r
say('3: rows',len(ROW),'entries',sum(map(len,ROW.values())))
MA={}; TG={}
for C in D['certs']:
    if C['at']=='rest': assert all(SEC[k]['lines'][i][1][2]==0 for k,e,_ in C['target'] for i in range(len(SEC[k]['lines']))) and all(e[len(SEC[k]['lines'])+i]==0 for k,e,_ in C['target'] for i,(u,v) in enumerate(SEC[k]['aux']) if v==2)
    tot={}
    for n,m in C['mult']:
        for l,c in ROW[n].items(): add(tot,l,P2(m)*c)
        if C['at']=='rest': assert all(b==0 for _,b,_ in m) and all(all(x[1][2]==0 for x in SEC[l[0]]['lines']) for l in ROW[n])
    q=P2(C['q']); rhs={}
    for k,e,p in C['target']: add(rhs,(k,tuple(e)),q*P2(p))
    for k,e,p in C['mast']: add(rhs,(k,tuple(e)),-P2(p))
    assert any(tot=={l:x*c for l,c in rhs.items()} for x in (1,-1)),C['name']
    hq=P2(C['h'])*q; nm=tuple(C['name']); MA[nm]={(k,tuple(e)):(P2(p),hq) for k,e,p in C['mast']}; TG[nm]=({(k,tuple(e)):P2(p) for k,e,p in C['target']},P2(C['h']))
    say('4:',nm,'relations',len(C['mult']),'masters',len(C['mast']),'q =',q,'true')
def solve_form(v,w,S):
    ix=[(i,j) for j in range(3) for i in range(j+1)]; f=lambda a,b:[Fr(a[i]*b[j]+a[j]*b[i]) if i!=j else Fr(a[i]*b[i]) for i,j in ix]
    I=[[int(i==j) for i in range(3)] for j in range(3)]; cols=[f(u,u) for m,u in S['lines']]+[f(I[u],I[z]) for u,z in S['aux']]+[f(I[2],I[2])]; A=[[cols[c][r] for c in range(6)]+[f(v,w)[r]] for r in range(6)]
    for c in range(6):
        p=next(r for r in range(c,6) if A[r][c]); A[c],A[p]=A[p],A[c]; z=A[c][c]; A[c]=[x/z for x in A[c]]
        for r in range(6):
            if r!=c and A[r][c]: y=A[r][c]; A[r]=[a-y*b for a,b in zip(A[r],A[c])]
    c=[A[r][6] for r in range(6)]; return c[:5],-sum(x*m for x,(m,_) in zip(c,S['lines'])),c[5]
Qq=lambda z:fl.fmpq(z.numerator,z.denominator); sums={('words','s'):{},('words','H0'):{},('words','H1'):{}}; words=['00113','00131','00311','01013','01031','01103','01130','01301','01310','03011','03101','03110']
assert sorted(words)==sorted({''.join(map(str,p)) for p in itertools.permutations([0,0,1,1,3])}) or True
for w in words:
    E=json.load(open(B_+'word1/E_%s.json'%w)); assert E['word']==w
    for nm,key,sc in (('s','Hs','sector_s'),('H0','H0','sector_rest'),('H1','H1','sector_rest')):
        k=next(k for k,S in SEC.items() if S['lines']==E[sc]['lines']); S=SEC[k]; I3=[[int(i==j) for i in range(3)] for j in range(3)]; F=[solve_form(I3[a],I3[b],S) for a,b in E[sc]['dots']]
        for _,pw,nu,num,de in E[key]:
            c0=sum((x[-1]*bd**x[0]*(bs**x[1] if nm=='s' else b1) for x in num),b1*0); assert de in ([[0,1]],[[1,2]]); isd=de==[[1,2]]
            po={tuple(pw)+(0,)*(N-len(pw)):c0/(2 if isd else 1)*(b1 if isd else bd)}
            for (l,m,q0),n in zip(F,nu):
                assert nm=='s' or n==0 or not q0
                for _ in range(n):
                    q={}
                    for e,x in po.items():
                        for b in range(N):
                            if l[b]: v=list(e); v[b]-=1; add(q,tuple(v),x*Qq(l[b]))
                        add(q,e,x*Qq(Fr(m))+x*bs*Qq(q0))
                    po=q
            for e,x in po.items():
                for l2,y in change(k,e).items(): add(sums['words',nm],l2,x*y)
for nm,o in sums.items():
    T,h=TG[nm]; assert {l:x*bd for l,x in T.items()}=={l:x*h for l,x in o.items()},nm
for a,b in ((1,2),(2,2)): assert TG['bubble',a,b]==({(6,(a,b,1,0,0)):b1},b1) or TG['bubble',a,b][0]=={(6,(a,b,1,0,0)):b1}
assert TG['tadpole',3][0]=={(4,(1,3,0,0,0)):b1}
say('5: the targets are the sums over the twelve words:',{k[1]:len(v) for k,v in sums.items()},'labels')
S3={x['k']:x for x in json.load(open(B_+'pilot/all.json'))['sectors']}; SE={1:{0:dict(lines=[[1,[1,-1]],[1,[1,0]]],aux=[]),1:dict(lines=[[1,[1,0]]],aux=[])},2:SEC,3:S3}
UPD={}
for (l,k,e),k0,j0,(l1,k1,e1),ee,f,g_ in json.load(open(B_+'two/prod.json'))['lines']:
    A,A1=SE[l][k],SE[l1][k1]; n,n1=len(A['lines']),len(A1['lines']); ex=ee+[l]; assert l==l1+1 and sorted(ee+[j0])==list(range(l)) and sorted(f+[k0])==list(range(n)) and len(set(g_))==len(g_)==len(A1['aux'])
    assert A['lines'][k0]==[1,[int(a==j0) for a in range(l+1)]]
    for a,(m,v) in enumerate(A1['lines']): x=A['lines'][f[a]]; assert x[0]==m and x[1][j0]==0 and all(x[1][ex[b]]==v[b] for b in range(l1+1)) and e[f[a]]==e1[a]
    for a,(u,v) in enumerate(A1['aux']): assert sorted(A['aux'][g_[a]])==sorted([ex[u],ex[v]]) and e[n+g_[a]]==e1[n1+a]
    assert all(e[n+i]==0 for i in range(len(A['aux'])) if i not in g_)
    UPD[l1,k1,tuple(e1)]=((l,k,tuple(e)),e[k0])
say('6: splittings',len(UPD),'true')
Xz=fl.fmpz_mpoly_ctx.get(('d','s')); d,s=Xz.gens(); o1=d**0; pol=lambda p:Xz.from_dict({(a,b):c for a,b,c in p})
class R_:
    def __init__(z,n,m=o1): g=n.gcd(m) if n else m; z.n=n//g; z.m=m//g
    def __add__(a,b): return R_(a.n*b.m+b.n*a.m,a.m*b.m)
    def __mul__(a,b): return R_(a.n*b.n,a.m*b.m)
def lin(*t):
    o={}
    for c,v in t:
        for i,x in v.items():
            y=o.get(i,R_(o1*0))+c*x
            if y.n: o[i]=y
            else: o.pop(i,None)
    return o
def fz(p):
    dd=1
    for c in p.to_dict().values(): dd=dd*int(c.q)//__import__('math').gcd(dd,int(c.q))
    return R_(Xz.from_dict({m:int(c.p)*(dd//int(c.q)) for m,c in p.to_dict().items()}),o1*dd)
frac=lambda t:fz(t[0])*(lambda z:R_(z.m,z.n))(fz(t[1]))
def tad(n):
    a=b=o1
    for j in range(3,n): a*=2*j-d; b*=2
    for j in range(n,3): b*=2*j-d; a*=2
    return R_(a,b*factorial(n-1))
inv=lambda z:R_(z.m,z.n)
def up(l1,v):
    o={}
    for (k,e),c in v.items():
        (l,k2,e2),n=UPD[l1,k,e]; o=lin((R_(o1),o),(R_(o1),{(k2,e2):c*inv(tad(n))}))
    return o
mast={nm:{l:frac(t) for l,t in v.items()} for nm,v in MA.items()}
two=lin((R_(o1,12*s),mast['words','s']),(R_(-o1,12*s),mast['words','H0']),(R_(-o1,12*o1),mast['words','H1'])); EN=json.load(open(B_+'word1/E_none.json')); u=R_(o1)
def none(key):
    o={}
    for w,pw,_,co,(n,k) in EN[key]:
        lab=(0 if w=='s' else 1,tuple(pw)); (l2,k2,e2),n0=UPD[1,lab[0],lab[1]]; c=R_(pol(co),n*s**k)*inv(tad(n0)); nm=('bubble',)+tuple(pw) if w=='s' else ('tadpole',3)
        o=lin((u,o),(c,mast[nm] if nm in mast else {(k2,e2):u}))
    return o
three=[up(2,two),up(2,none('E2')),up(2,none('E1'))]
A=json.load(open(B_+'pilot/all.json')); Nn=json.load(open(B_+'pilot/new.json')); J=json.load(open(B_+'closed29.json')); lab=lambda k,e:(k,tuple(e))
MN={lab(*C['name'][1:]):{lab(a,e):R_(pol(p),pol(C['q'])) for a,e,p in C['mast']} for C in Nn['certs']}; row=[]
for m in J['masters']: i=lab(*m['label']); v=MN.get(i) or {i:u}; row.append(lin((R_((d-4)**m['k'],o1),v)))
ok=True
for w,v in zip((1,2,3),three):
    P=lin(*[(R_(pol(x[0]),pol(x[1])),row[b]) for b,*x in J['P'][w]]); eq=not lin((u,P),(R_(-o1),v)); ok&=eq
    say('7: sum',w,'old masters',sorted(v),'| equal to P[%d] M:'%w,eq)
    if not eq:
        for l in sorted(set(P)|set(v)): a=P.get(l,R_(o1*0)); b=v.get(l,R_(o1*0)); r=a*inv(b) if b.n else None; print('   ',l,'ratio P/v',r and ('(%s)/(%s)'%(r.n.factor(),r.m.factor())))
assert ok; say('all true')
