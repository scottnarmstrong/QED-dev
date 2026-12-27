"""Exact check of the identity of densities behind one word (environment variable QEDWORD)."""
import os,sys,json,random,itertools,math
WORD=os.environ.get('QEDWORD','011022')
from fractions import Fraction as Fr
from collections import defaultdict
P='@W@/id/dec/'
D=json.load(open(P+'pilot/all.json')); W=[w for w in D['words'] if ''.join(map(str,w['word']))==WORD][0]; SEC=[x for x in D['sectors'] if x['k']==W['sector']][0]
L=3; Q3=3; LINES=SEC['lines']; n=len(LINES); DEN=W['powers'][:n]; vec=W['vec']
DOTS=[(a,b) for a in range(L) for b in range(a,L)]+[(a,Q3) for a in range(L)]
dot=lambda a,b:(min(a,b),max(a,b))
def pair(v,w):
    o=defaultdict(Fr)
    for a in range(4):
        for b in range(4):
            if v[a]*w[b]: o[dot(a,b)]+=v[a]*w[b]
    return {k:c for k,c in o.items() if c}
H=defaultdict(lambda:defaultdict(Fr))
for c,PP in W['trace']:
    po={((),0):Fr(1)}
    for i,j in PP:
        r=defaultdict(Fr)
        for (m,k),x in po.items():
            for g,y in pair(vec[i],vec[j]).items():
                r[(m,k+1) if g==(3,3) else (tuple(sorted(m+(g,))),k)]+=x*y
        po=r
    for key,x in po.items():
        for a,b,q in c: H[key[0],key[1]+b][a]+=x*q
H={k:{a:x for a,x in v.items() if x} for k,v in H.items()}; H={k:v for k,v in H.items() if v}
lv=[l[1] for l in LINES]
def rest1(m):
    """the s^1 coefficient of <m> as [(factor 1 or 1/(2d), powers of x, dots, coef)]"""
    ext=[g[0] for g in m if g[1]==3]; M=tuple(g for g in m if g[1]!=3); z=[0]*n; o=[]
    def x(*I):
        r=list(z)
        for i in I: r[i]+=1
        return tuple(r)
    kl=lambda i:[(a,lv[i][a]) for a in range(L) if lv[i][a]]
    if len(ext)==0:
        for i in range(n):
            if lv[i][3]: o.append((0,x(i),M,Fr(-lv[i][3]**2)))
            for j in range(n):
                if lv[i][3]*lv[j][3]:
                    for a,u in kl(i):
                        for b,v in kl(j): o.append((1,x(i,j),tuple(sorted(M+(dot(a,b),))),Fr(4*lv[i][3]*lv[j][3]*u*v)))
    elif len(ext)==1:
        for i in range(n):
            if lv[i][3]:
                for a,u in kl(i): o.append((1,x(i),tuple(sorted(M+(dot(ext[0],a),))),Fr(-4*lv[i][3]*u)))
    elif len(ext)==2: o.append((1,x(),tuple(sorted(M+(dot(*ext),))),Fr(2)))
    return o
R0=defaultdict(lambda:defaultdict(Fr)); R1=defaultdict(lambda:defaultdict(Fr))
z0=(0,)*n
for (m,k),c in H.items():
    ex=any(g[1]==3 for g in m)
    if k==0 and not ex:
        for a,x in c.items(): R0[z0,m][a]+=x
    if k==0:
        for lap,r,mm,y in rest1(m):
            for a,x in c.items(): R1[r,mm][a-lap]+=x*y*(Fr(1,2) if lap else 1)
    if k==1 and not ex:
        for a,x in c.items(): R1[z0,m][a]+=x
cl=lambda R:{k:v for k,v in ((k,{a:x for a,x in v.items() if x}) for k,v in R.items()) if v}
R0,R1=cl(R0),cl(R1)
RING=1
NE=4; N=(1<<NE)*3
def rm(a,b):
    r=[Fr(0)]*N
    A=[(i,x) for i,x in enumerate(a) if x]; B=[(i,x) for i,x in enumerate(b) if x]
    for i,x in A:
        for j,y in B:
            if not (i//3)&(j//3) and i%3+j%3<3: r[((i//3)|(j//3))*3+i%3+j%3]+=x*y
    return r
con=lambda c:[Fr(c)]+[Fr(0)]*(N-1)
ad=lambda a,b:[x+y for x,y in zip(a,b)]; sc=lambda c,a:[c*x for x in a]
def series(nil,co):
    r=con(co[0]); p=con(1)
    for c in co[1:]: p=rm(p,nil); r=ad(r,sc(c,p))
    return r
DEG=NE+2
def inv(a): n_=sc(1/a[0],a); n_[0]=Fr(0); return sc(1/a[0],series(n_,[(-1)**k for k in range(DEG+1)]))
def moments(x,d,s,m):
    """prod (-d/dy) of gauss at the parameters x of the lines, as the jet in s (value, 1st, 2nd Taylor coefficient), divided by U^(-d/2)exp(-E) at s"""
    F=[[con(0) for _ in range(4)] for _ in range(4)]
    for t,(ms,v) in zip(x,LINES):
        for i in range(4):
            for j in range(4): F[i][j][0]+=t*v[i]*v[j]
    for q,(a,b) in enumerate(m):
        F[a][b][3<<q]-=Fr(1,2); F[b][a][3<<q]-=Fr(1,2)
    co=lambda i,j:ad(rm(F[(i+1)%3][(j+1)%3],F[(i+2)%3][(j+2)%3]),sc(-1,rm(F[(i+1)%3][(j+2)%3],F[(i+2)%3][(j+1)%3])))
    C=[[co(i,j) for j in range(3)] for i in range(3)]
    U=con(0)
    for j in range(3): U=ad(U,rm(F[0][j],C[0][j]))
    Ui=inv(U); sch=F[3][3]
    for i in range(3):
        for j in range(3): sch=ad(sch,sc(-1,rm(rm(F[i][3],F[j][3]),rm(C[j][i],Ui))))
    S=con(s); S[1]=Fr(1)
    nl=sc(1/U[0],U); nl[0]=Fr(0); lg=series(nl,[0]+[Fr((-1)**(k+1),k) for k in range(1,DEG+1)])
    ex=ad(sc(-d/2,lg),sc(-1,rm(S,sch))); E0=ex[0]; ex[0]=Fr(0)
    r=series(ex,[Fr(1,math.factorial(k)) for k in range(DEG+1)]); top=((1<<len(m))-1)*3
    return r[top:top+3],U[0],-E0+sum(t*ms for t,(ms,_) in zip(x,LINES)),sch[0]
pv=lambda c,d:sum((x*d**a for a,x in c.items()),Fr(0))
def main(trials):
    src=open(P+'gate/gend2.py').read().split("def pval(")[0]; old=sys.argv; sys.argv=['x','4']; ns={}; exec(src,ns); sys.argv=old
    Pt,At,nu,Te=ns['load'](ns['S']+'ElectronTable%s.lean'%WORD); ev=lambda p,z:sum(c*math.prod(x**e for x,e in zip(z,m)) for m,c in p)
    rnd=random.Random(5); sgn=lambda v:list(v) if next(c for c in v if c)>0 else [-c for c in v]
    idx=[LINES.index([m,sgn(v)]) for v,m in zip(vec,[1]*6+[0]*2)]; print('line of each parameter (6 electrons, 2 photons)',idx)
    for t in range(trials):
        al=[Fr(rnd.randint(1,9),rnd.randint(1,9)) for _ in range(8)]; y=Fr(rnd.randint(1,9),rnd.randint(1,5)); s=y*y
        d=[Fr(23,6)+Fr(1,rnd.randint(7,40)),Fr(rnd.randint(5,30),7)][t%2]
        z=al+[y]; p=[ev(q,z) for q in Pt]; av=[ev(q,z)/p[b] for q,b in At]; u,exn,num=Te[0]
        lhs=sum(sum(c*d**a for a,c in enumerate(cc))*math.prod(av[a]**k for a,k in m) for cc,m in num)
        x=[Fr(0)]*n
        for i,a in zip(idx,al[2:]+al[:2]): x[i]+=a
        mom=lambda s_:(lambda c:(lambda m:c.setdefault(m,moments(x,d,s_,m))))({})
        Ms,M0=mom(s),mom(Fr(0))
        jet=[Fr(0)]*3; U0=E0=sch=None
        for (m,k),c in H.items():
            v,U0,E0,sch=Ms(m); q=pv(c,d); w=[math.comb(k,i)*s**(k-i) if i<=k else 0 for i in range(3)]
            for a in range(3): jet[a]+=q*sum(w[i]*v[a-i] for i in range(a+1))
        assert U0==p[u] and E0==sum(p[a]/p[b] for a,b in exn),'U or exponent'
        ok1=lhs==8*2*jet[2]
        j0=[Fr(0)]*2
        for (m,k),c in H.items():
            v=M0(m)[0]
            if k<2:
                for a in range(k,2): j0[a]+=pv(c,d)*v[a-k]
        xr=lambda r:math.prod(a**b for a,b in zip(x,r))
        r0=sum(pv(c,d)*xr(r)*M0(m)[0][0] for (r,m),c in R0.items()); r1=sum(pv(c,d)*xr(r)*M0(m)[0][0] for (r,m),c in R1.items())
        print('point',t,'d =',d,'| term 0 = 8 h\'\':',ok1,'| h(0):',r0==j0[0],"| h'(0):",r1==j0[1],'' if ok1 else 'ratio %s'%(lhs/(16*jet[2])),flush=True)
        if not (ok1 and r0==j0[0] and r1==j0[1]): return False
    return True
if __name__=='__main__':
    print('lines',LINES,'powers',DEN); print('labels at s:',len({m for m,k in H}),'terms',len(H),'| at rest:',len({k for k in list(R0)+list(R1)}),'terms',len(R0),len(R1),'| numerators up to degree',max(len(m) for r,m in list(R1)),'| raised by up to',max(sum(r) for r,m in R1))
    print('ALL TRUE' if main(int(sys.argv[1]) if len(sys.argv)>1 else 6) else 'FALSE')
