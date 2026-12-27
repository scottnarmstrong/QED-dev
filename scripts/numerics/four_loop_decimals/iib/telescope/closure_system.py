"""The system which closes under the s-derivative (library)."""
from telescope_base import *
MASS={**{n:4+i for i,n in enumerate(F)}}
tot=pickle.load(open('../angular/tot.pkl','rb'))
FAC=['0','4','q','l','s']  # t, t+4, t+s+4, lambda, t-s
def facs(s):return {'0':P(0,1),'4':P(4,1),'q':P(s+4,1),'l':P((s*s+8*s+16)%p,(8-2*s)%p,1),'s':P(-s,1)}
def pf(r,fs):
    """partial fractions -> {(kind,k,e):c}; ('oo',k,0): t^k"""
    out={};q,rem=divmod(r.n,r.d) if r.n.degree()>=r.d.degree() else (nmod_poly([],p),r.n)
    for k in range(q.degree()+1):
        if int(q[k]):out['oo',k,0]=int(q[k])
    n=rem
    if not n:return out
    d=r.d;lc=int(d[d.degree()]);
    chk=d
    for nm,f in fs.items():
        m=0;c=d
        while not c%f:c=c//f;m+=1
        if not m:continue
        while not chk%f:chk=chk//f
        fm=f**m;g,a,b=c.xgcd(fm) # a*c=g mod fm
        h=(n*a*pow(int(g[0]),-1,p))%fm
        for i in range(m):
            h,dig=divmod(h,f)
            for e in range(dig.degree()+1):
                if int(dig[e]):out[nm,m-i,e]=int(dig[e])
    assert chk.degree()==0,'unknown factor'
    return out
def vec(om,fs):
    v={}
    for c,r in om.items():
        if not r.n:continue
        for k,x in pf(r,fs).items():v[c,k]=x
    return v
def ssystem(s,sg):
    """d phi_i/ds"""
    al=(sg-s)*pow(2*s,-1,p)%p;half=pow(2,-1,p);T=P(0,1);iss=Rat(P(pow(s,-1,p)))
    B=[{} for _ in range(16)]
    def add(i,j,r):B[i][j]=B[i][j]+r if j in B[i] else r
    for i,n in enumerate(F):
        nsw=(n[1],n[0],n[2])
        for (nn,m),e in sy.items():
            if nn!=nsw:continue
            e2=e.subs({S:U,U:S},simultaneous=True);a,b=terms(e2);r=Rat(modt(a,s),modt(b,s))*iss
            m=(m[1],m[0],m[2]);out=[]
            if m in F:out.append((4+F.index(m),r))
            elif m==(-1,0,1):out+=[(6,r),(0,r*Rat(P(s,-1),T))]
            elif m==(0,0,0):out.append((0,r))
            elif m==(1,0,0):out.append((0,r*Rat(P(al))))
            else:
                f=al if m==(1,1,0) else 1
                out+=[(1,r*Rat(P(half*f),T)),(0,r*Rat(P(-half*f)))]
            for j,v in out:
                add(4+i,j,v)
                if j==0:add(10+i,3,v)
                elif j==1:add(10+i,2,v*Rat(T*(T+4)))
                else:add(10+i,j+6,v)
    return B
def integrand(s,sg):
    """R(t) rho(s,t) as 16-vector"""
    al=(sg-s)*pow(2*s,-1,p)%p;half=pow(2,-1,p);T=P(0,1);iv=lambda k:pow(k%p,-1,p)
    rho=[Rat(P(0)) for _ in range(16)]
    def ad(j,r):rho[j]=rho[j]+r
    for m,e in tot.items():
        a,b=terms(e);r=Rat(modt(a,s),modt(b,s))
        if m in F:ad(4+F.index(m),r)
        elif m==(-1,0,1):ad(6,r);ad(0,r*Rat(P(s,-1),T))
        elif m==(0,0,0):ad(0,r)
        elif m==(1,0,0):ad(0,r*Rat(P(al)))
        else:
            f=al if m==(1,1,0) else 1
            ad(1,r*Rat(P(half*f),T));ad(0,r*Rat(P(-half*f)))
    # local
    a1s,a2s,a3s=al,al*iv(sg)%p,pow(iv(sg),3,p);x=s
    ls=[(2*x*(2*x+5)*iv(3)*a2s-2*(4*x+3)*iv(3)*a1s+4*iv(3))%p,(-(x-2)*(x+2)*a2s+2*(x-1)*a1s-1)%p,((x-2)*a1s-1)%p,(-8*x*(2*x+5)*iv(3)*a3s+20*x*iv(3)*a2s-4*iv(3)*a1s)%p]
    X=Rat(T);C=lambda c:Rat(P(c));Q=T*(T+4)
    # pairs (coef of 1, coef of sig)
    a1=(C(-half),Rat(P(half),T));a2=(Rat(P(half),T),Rat(P(-half),Q));a3=(C(0),Rat(P(1),Q*Q))
    lin=lambda *z:(sum((c*v[0] for c,v in z),C(0)),sum((c*v[1] for c,v in z),C(0)))
    one=(C(1),C(0));i3=iv(3)
    lt=[lin((Rat(T*(T*2+5)*(2*i3%p)),a2),(Rat((T*4+3)*(-2*i3%p)),a1),(C(4*i3),one)),
        lin((Rat((T-2)*(T+2)*(p-1)),a2),(Rat((T-1)*2),a1),(C(-1),one)),lin((Rat(T-2),a1),(C(-1),one)),
        lin((Rat(T*(T*2+5)*(-8*i3%p)),a3),(Rat(T*(20*i3%p)),a2),(C(-4*i3),a1))]
    q4=(-iv(4))%p
    for c,k in ((ls[0],1),(ls[1],0),(ls[3],2),(ls[2],3)):
        ad(0,lt[k][0]*C(c*q4));ad(1,lt[k][1]*C(c*q4))
    rho=[r*Rat(T*(s%p)) for r in rho]
    A=Rat(P(4*i3,-5*iv(9)),T*T);Bc=Rat(P(-2,1),T*T*T*3)
    om=[C(0)]*16
    for j,r in enumerate(rho):
        if not r.n:continue
        om[j]=om[j]+r*A;w=r*Bc
        if j==0:om[3]=om[3]+w
        elif j==1:om[2]=om[2]+w*Rat(Q)
        else:om[j+6]=om[j+6]+w
    return {j:r for j,r in enumerate(om) if r.n}
def weight(key):
    c,(kind,k,e)=key
    # complexity: high poles / degrees first
    lev={'oo':k+1,'0':k,'4':k,'q':k,'l':2*k-1+0.4*e,'s':k-0.5}[kind]
    if c in(0,1,2,3):cl=c*0.01
    else:cl=0.05+c*0.01
    return (-round(lev+cl,6),['oo','4','0','q','l','s'].index(kind),c,k,e)
class Red:
    def __init__(R,s,sg,o,K,extra=()):
        R.s,R.sg,R.fs=s,sg,facs(s);R.A=system(s,sg);R.B=ssystem(s,sg)
        rows=[]
        for j in range(16):
            for kind,mx in (('oo',K),('0',o[0]),('4',o[1]),('q',o[2]),('l',o[3]),('s',o[4])):
                for k in range(0 if kind=='oo' else 1,mx+1):
                    for e in (0,1) if kind=='l' else (0,):
                        g=Rat(P(*([0]*k+[1]))) if kind=='oo' else Rat(P(0,1) if e else P(1),R.fs[kind]**k)
                        v={i:g*a for i,a in R.A[j].items()};v[j]=v[j]+g.diff() if j in v else g.diff()
                        rows.append(vec(v,R.fs))
        keys=sorted({k for r in rows for k in r},key=weight);R.ix={k:i for i,k in enumerate(keys)};R.keys=keys
        m=nmod_mat([[r.get(k,0) for k in keys] for r in rows],p);m,rk=m.rref();R.rk=rk
        R.piv={}
        for i in range(rk):
            row=[int(m[i,j]) for j in range(len(keys))]
            j=next(j for j,x in enumerate(row) if x);R.piv[keys[j]]={keys[l]:x for l,x in enumerate(row) if x and l!=j}
    def reduce(R,v):
        out={}
        for k,x in v.items():
            if k in R.piv:
                for l,y in R.piv[k].items():out[l]=(out.get(l,0)-x*y)%p
            else:out[k]=(out.get(k,0)+x)%p
        return {k:x for k,x in out.items() if x}
    def dsel(R,key):
        """d/ds of basis element"""
        c,(kind,k,e)=key;s=R.s;T=P(0,1)
        if kind=='oo':r=Rat(P(*([0]*k+[1])));dr=None
        else:
            f=R.fs[kind];num=T if e else P(1);r=Rat(num,f**k)
            df={'0':None,'4':None,'q':P(1),'l':P((2*s+8)%p,-2),'s':P(-1)}[kind]
            dr=None if df is None else Rat(num*df*(p-k),f**(k+1))
        v={i:r*b for i,b in R.B[c].items()}
        if dr:v[c]=v[c]+dr if c in v else dr
        return vec(v,R.fs)
if __name__=='__main__':
    random.seed(5)
    u=random.randrange(p);iu=pow(u,-1,p);s=(1-u)**2*iu%p;sg=(1-u*u)*iu%p
    R=Red(s,sg,(5,4,3,3,4),6)
    print('keys',len(R.keys),'rank',R.rk,flush=True)
    w=vec(integrand(s,sg),R.fs);print('integrand terms',len(w),'unknown',[k for k in w if k not in R.ix])
    r=R.reduce(w);print('reduced',len(r),sorted(r,key=weight))
    seen=set(r);todo=list(r);C={}
    while todo:
        k=todo.pop();d=R.reduce(R.dsel(k));C[k]=d
        for l in d:
            if l not in seen:seen.add(l);todo.append(l)
        if len(seen)>200:print('too many');break
    print('closure',len(seen));
    for k in sorted(C,key=lambda k:(k[0],k[1])):print(k,'<-',len(C[k]),(' '.join('%d:%s%d%s'%(l[0],l[1][0],l[1][1],"'"*l[1][2]) for l in sorted(C[k],key=lambda k:(k[0],k[1])))))
