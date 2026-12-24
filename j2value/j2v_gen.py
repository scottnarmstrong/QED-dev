"""Generate the scale-integrated signed densities as C++ and python (mpmath). Pieces: (label, sign, prefactor, polynomial in named variables by degree q, exponent E)."""
import sys,re,pickle
from fractions import Fraction as Fr
from collections import defaultdict
P=(1<<61)-1
def rat(z):
    z=int(z)%P
    for b in range(1,2000):
        a=(z*b+P//2)%P-P//2
        if abs(a)<10**9: return Fr(a,b)
    raise Exception(z)
def outer4(i,j):     # own code: <D0^i D3^j>, d=4, k = y p + z, p^2=-1, <z z>=r/2 : {(n,yy):c}
    def mul(a,b):
        t=defaultdict(int)
        for k,v in a.items():
            for l,u in b.items(): t[tuple(p+q for p,q in zip(k,l))]+=v*u
        return t
    a={(1,0,0):1,(0,1,1):2,(0,0,2):-1}; b={(1,0,0):1,(0,1,1):2,(0,0,2):-1,(0,1,0):-2,(0,0,1):2}; t={(0,0,0):1}   # (zz, zp, y)
    for _ in range(i): t=mul(t,a)
    for _ in range(j): t=mul(t,b)
    def mean(n,l):    # <(z.z)^n (z.p)^l> in units r^(n+l/2): radial and angular averages in 4 dimensions
        if l%2: return Fr(0)
        N=n+l//2; rad=Fr(1)
        for m in range(N): rad*=(2+m)                 # <(z^2)^N> = (2)_N r^N for <z_i z_j>=r/2 delta
        ang=Fr(1)
        for m in range(l//2): ang*=Fr(2*m+1,4+2*m)     # <cos^l>
        return rad*ang*(-1)**(l//2)
    r=defaultdict(Fr)
    for (n,l,y),v in t.items():
        if l%2==0: r[(n+l//2,y)]+=v*mean(n,l)
    return {k:v for k,v in r.items() if v}
def f2b(kind):
    s=open('j2_letters.py').read().split("if __name__")[0]
    if kind=='p': s=s.replace("numer('t'","numer('p'")
    g={}; av=sys.argv; sys.argv=['j2_letters.py','4']; exec(s,g); sys.argv=av; assert g['idA']
    cv=lambda o:{m[0]:{k:rat(v.v) for k,v in p.items()} for m,p in o.items()}
    BX,BA,Cb,Db,DC=[cv(g[n]) for n in ('BX','BA','C_b','D_b','DC_b')]
    T=[('1',1,BX,0),('A',-1,BA,0),('C',-1,Cb,0)]+([('D',-1,Db,0),('DC',1,DC,0),('P',-1,BX,1),('PA',1,BA,1)] if kind=='t' else []); out=[]
    for nm,sg,o,crit in T:
        for md,p in o.items():
            deg=defaultdict(lambda:defaultdict(Fr))
            for k,c in p.items():
                for (n,yy),c2 in outer4(k[4],k[5]).items():
                    q=3-n-k[0]+k[6]
                    if crit and ((nm=='P' and q) or (nm=='PA' and n!=2)): continue
                    deg[q][(n,yy,k[0],k[1],k[6])]+=c*c2*sg/2
            deg={q:{k:c for k,c in v.items() if c} for q,v in deg.items()}; deg={q:v for q,v in deg.items() if v}; assert not deg or min(deg)>=0,(nm,md,deg)
            sfx='K' if md=='K' else '0'; E={0:f'b{sfx}*y{sfx}+'+('a1' if md=='S' else 'en'),1:'a0+'+('a1' if md in 'SK' else 'en')}[crit]
            out.append((nm+md,f'a0*a1*a3*a3*a3*a4*a4*r{sfx}*r{sfx}*w*w',(f'r{sfx}',f'y{sfx}','w','x','dl'),{q:{k:c for k,c in v.items() if c} for q,v in deg.items()},E))
    pre=['v=a1+a4','w=1/v','x=a4*w','dl=a1*x','en=a4*x','r0=1/(a0+a3)','b0=a3','y0=b0*r0','bK=a3+dl','rK=1/(a0+bK)','yK=bK*rK']
    return ['a0','a1','a3','a4'],pre,out
import functools
@functools.lru_cache(None)
def wick(m):    # m=(z0z0,z0z1,z1z1,z0p,z1p) powers -> {(n00,n01,n11):c}, <z_i^mu z_j^nu>=r_ij/2 delta, d=4, p^2=-1 (Stein recursion)
    if not any(m): return {(0,0,0):Fr(1)}
    F=[('0','0'),('0','1'),('1','1'),('0','p'),('1','p')]; ix={('0','0'):0,('0','1'):1,('1','0'):1,('1','1'):2,('0','p'):3,('p','0'):3,('1','p'):4,('p','1'):4}
    k=next(q for q in range(5) if m[q]); i,w=F[k]; rest=list(m); rest[k]-=1; out=defaultdict(Fr); rr={('0','0'):0,('0','1'):1,('1','0'):1,('1','1'):2}
    def acc(mm,c,r):
        for e,v in wick(tuple(mm)).items(): e=list(e); e[r]+=1; out[tuple(e)]+=v*c
    for jj in '01':
        r=rr[i,jj]
        if w==jj: acc(rest,Fr(4,2),r)
        for q in range(5):          # w . d/dz_j of the scalar F[q]
            if rest[q]:
                a,b=F[q]; q2=rest[:]; q2[q]-=1
                for x,o in ((a,b),(b,a)):
                    if x==jj:
                        c=Fr(rest[q],2)
                        if w=='p' and o=='p': acc(q2,-c,r)
                        else: q3=q2[:]; q3[ix[w,o]]+=1; acc(q3,c,r)
    return {k:v for k,v in out.items() if v}
def mom2(T):
    """{(n00,n01,n11,y0,y1):c} of sum_l c_l (-1)^sum(l) <D^(par-l)>, par (1,1,2,2,2), k_i = z_i - y_i p"""
    from sympy import ZZ; from sympy.polys.rings import ring
    R,s00,s01,s11,p0,p1,y0,y1=ring('s00,s01,s11,p0,p1,y0,y1',ZZ)
    K0=s00-2*y0*p0-y0**2; K1=s11-2*y1*p1-y1**2; K01=s01-y1*p0-y0*p1-y0*y1; q0,q1=p0+y0,p1+y1
    D=(K0,K1,K0+2*q0,K0+K1+2*K01+2*q0+2*q1,K1+2*q1); tot=R(0); mm={(0,)*5:R(1)}
    def pr(k):
        if k in mm: return mm[k]
        i=next(i for i in range(5) if k[i]); mm[k]=pr(k[:i]+(k[i]-1,)+k[i+1:])*D[i]; return mm[k]
    for l,c in T.items(): tot+=pr(tuple(a-b for a,b in zip((1,1,2,2,2),l)))*(c*(-1)**(sum(l)%2))
    r=defaultdict(Fr)
    for e,c in tot.items():
        for n,v in wick(e[:5]).items(): r[n+(e[5],e[6])]+=int(c)*v
    return {k:v for k,v in r.items() if v}
def f2a(kind):
    from objs import geo,tokens,numer
    V,m2=geo('2a'); N=numer(kind,tokens('2a'),V,m2); assert not any(any(l[6:]) or l[2] for l,_ in N)
    lb=lambda l:(l[0],l[1],l[3],l[4],l[5]); ev=lambda c:sum(z*4**i for i,z in enumerate(c)); T={lb(l):ev(c) for l,c in N if ev(c)}
    out=[]; nm5=['a0','a1','a3','a4','a5']; M='a0*a1*a3*a3*a4*a4*a5*a5'; G2=mom2(T)
    pre=['A0=a0+a3+a4','A1=a1+a4+a5','iU=1/(a4*(a0+a3+a1+a5)+(a0+a3)*(a1+a5))','r00=A1*iU','r11=A0*iU','r01=-a4*iU','u0=a3+a4','u1=a4+a5','y0=(a3*(a1+a4+a5)+a4*a1)*iU','y1=(a5*(a0+a3+a4)+a4*a0)*iU',
         # exponent F/U = sum of positive terms: u0 y0 + u1 y1
         'E0=u0*y0+u1*y1','s0=1/(a0+a3)','z0=a3*s0','s1=1/(a1+a4+a5)','t0=1/(a0+a3+a4)','t1=1/(a1+a5)','z1=a5*t1']
    vs=('r00','r01','r11','y0','y1')
    def bydeg(G,sg):
        d=defaultdict(dict)
        for k,c in G.items(): d[4-k[0]-k[1]-k[2]][k]=c*sg
        assert min(d)>=0; return dict(d)
    crit=lambda dg:{0:dg.get(0,{})}
    assert max(k[2] for k in G2)<=3 and max(k[0] for k in G2)<=3,('power',max(k[2] for k in G2))
    GA={k:c for k,c in G2.items() if k[2]==3 and k[1]==0 and k[4]==0}; GB={k:c for k,c in G2.items() if k[0]==3 and k[1]==0 and k[3]==0}
    vA=('s0','T(0)','s1','z0','T(0)'); vB=('t0','T(0)','t1','T(0)','z1'); mA=M+'*s0*s0*s1*s1'; mB=M+'*t0*t0*t1*t1'; m0=M+'*iU*iU'
    out+=[('1',m0,vs,bydeg(G2,1),'E0'),('A',mA,vA,bydeg(GA,-1),'a1+a3*z0'),('B',mB,vB,bydeg(GB,-1),'a0+a5*z1')]
    if kind=='t':
        out+=[('P',m0,vs,crit(bydeg(G2,-1)),'a0+a1'),('PA',mA,vA,crit(bydeg(GA,1)),'a0+a1'),('PB',mB,vB,crit(bydeg(GB,1)),'a0+a1')]
        out.append(('D',m0,vs,bydeg(mom2({l:128 for l in ((1,1,2,1,1),(1,1,1,2,1),(1,1,1,1,2))}),-1),'E0'))
        for nm,(s0,s3,h1,e1,e2,i0,i3,i1,j1,j2) in (('C',('a0','a3','a1','a4','a5',0,2,1,3,4)),('E',('a1','a5','a0','a4','a3',1,4,0,3,2))):
            H=defaultdict(lambda:defaultdict(Fr)); HU=defaultdict(lambda:defaultdict(Fr)); HD=defaultdict(lambda:defaultdict(Fr))
            for l,c in T.items():
                if 2*l[i0]+l[i3]==4:
                    assert l[i0]==1
                    for (n,yy),c2 in outer4(1-l[i1],4-l[j1]-l[j2]).items():
                        z=Fr(c)*(-1)**(sum(l)%2)*c2; H[4-n][(n,yy)]-=z
            H={q:{k:v for k,v in p.items() if v} for q,p in H.items()}; H={q:p for q,p in H.items() if p}; assert min(H)>=1,H   # UV-critical: r1^3, i.e. q=1
            HU[1]={k:-v for k,v in H[1].items()}; assert all(k==(3,0) for k in HU[1]),HU[1]
            for (n,yy),c2 in outer4(0,2).items(): HD[4-n][(n,yy)]+=128*c2
            pf=f'{M}*ipow(1/({s0}+{s3}),2)*ipow(1/({h1}+{e1}+{e2}),2)'; vs=(f'(1/({h1}+{e1}+{e2}))',f'(({e1}+{e2})/({h1}+{e1}+{e2}))'); sE=f'{s3}*{s3}/({s0}+{s3})'; hE=f'({e1}+{e2})*({e1}+{e2})/({h1}+{e1}+{e2})'
            c0=lambda Q:{q:{k:v for k,v in p.items() if v} for q,p in Q.items()}
            out.append((nm,pf,vs,c0(H),sE+'+'+hE)); out.append((nm+'uv',pf,vs,c0(HU),sE+'+'+h1)); out.append(('D'+nm,pf,vs,c0(HD),sE+'+'+hE))
    return nm5,pre,out
def emit(name,ang,pre,out):
    c=[f'template<class T> void dens(const T*a,T&S,T&c0,T&mag){{ using std::log; '+' '.join(f'T {v}=a[{i}];' for i,v in enumerate(ang))]
    c+=[f'T {p};' for p in pre]; c.append('S=0;c0=0;mag=0;'); nt=0
    for nm,pf,vs,deg,E in out:
        if not any(deg.values()): continue
        mx=[max((k[i] for p in deg.values() for k in p),default=0) for i in range(len(vs))]
        c.append(f'{{ // {nm}'); c+= [f'T p{i}[{m+1}];p{i}[0]=T(1);for(int j=1;j<={m};j++)p{i}[j]=p{i}[j-1]*({v});' for i,(v,m) in enumerate(zip(vs,mx))]
        c.append(f'T pf={pf}; T E={E};')
        for q,p in sorted(deg.items()):
            if not p: continue
            nt+=len(p); c.append('T s%d=%s;'%(q,'+'.join(f'T({v.numerator}.0)'+(f'/T({v.denominator}.0)' if v.denominator>1 else '')+''.join(f'*p{i}[{z}]' for i,z in enumerate(k) if z) for k,v in p.items())))
            f=1
            for z in range(1,q): f*=z
            c.append(f'{{T z=pf*s{q};'+(f'T u=-z*log(E);c0=c0+z;' if q==0 else f'T u=z*T({f}.0)*ipow(T(1)/E,{q});')+'S=S+u;mag=mag+fab_(u);}')
        c.append('}')
    c.append('}'); open(f'dens_{name}.h','w').write(f'#define DIM {len(ang)}\n'+'\n'.join(c)+'\n'); pickle.dump((ang,pre,[(n,p,v,dict(d),e) for n,p,v,d,e in out]),open(f'dens_{name}.pkl','wb')); print(name,'pieces',len(out),'terms',nt,{o[0]:{q:len(p) for q,p in o[3].items()} for o in out})
if __name__=='__main__':
    # normalisation: tree trace of the kind-t projection, 4*[...]/... computed with 2 F (1+gamma^0)/.. as in tr.evalpt
    import numpy as np; I2=np.eye(2); sx=np.array([[0,1],[1,0]]);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1]); Z=np.zeros((2,2)); G=[np.block([[I2,Z],[Z,-I2]])]+[np.block([[Z,s],[-s,Z]]) for s in (sx,sy,sz)]; me=[1,-1,-1,-1]; Hh=np.eye(4)+G[0]
    print('tree value of the t trace  sum_mu tr(H g_mu H g^mu) =',sum(np.trace(Hh@(me[m]*G[m])@Hh@G[m]) for m in range(4)).real)
    for k in 'pt': emit('2b'+k,*f2b(k)); emit('2a'+k,*f2a(k))
