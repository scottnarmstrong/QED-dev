"""Reconstructs the relations of the s-integrals over Q(K, L) and verifies them symbolically; writes s_relations.json."""
import sys
from s_certificates import *
from rational_fit import ratrec
import sympy as sp, json
from fractions import Fraction
Ks,Ls,s=sp.symbols('K L s')
def rr(c):
    a,b,u,v=p,c%p,0,1
    while b*b*2>p: q=a//b; a,b,u,v=b,a-q*b,v,u-q*v
    if v<0: b,v=-b,-v
    assert v*v*2<p; return Fraction(b,v)
DF=[('K',Ks,lambda K,L:K),('L',Ls,lambda K,L:L),('K+4',Ks+4,lambda K,L:K+4),('L+4',Ls+4,lambda K,L:L+4),('K-L',Ks-Ls,lambda K,L:K-L),('lam',(Ks-Ls)**2+8*(Ks+Ls)+16,lambda K,L:(K-L)**2+8*(K+L)+16),('S4',Ks+Ls+4,lambda K,L:K+L+4)]
def valuation(f):
    """f: univariate coefficient data function(K,L)->value ; exponents of the known factors via ratrec at L=L0 and K=K0"""
def recon(data,xs,ys):
    """data[(K,L)] on a grid; returns sympy expression"""
    if not any(data.values()): return sp.Integer(0)
    n,d,g=ratrec(xs,[data[x,ys[0]] for x in xs]); n2,d2,g2=ratrec(ys,[data[xs[0],y] for y in ys]); assert max(g,g2)<min(len(xs),len(ys))-3
    ex=[]
    for nmx_,_,f in DF:
        def mult(poly,var):
            m=0
            from flint import nmod_poly
            y0=ys[0]; x0=xs[0]
            lin={('K','K'):[0,1],('K','L'):None,('K','K+4'):[4,1],('K','L+4'):None,('K','K-L'):[-y0,1],('K','lam'):[y0*y0+8*y0+16,8-2*y0,1],('K','S4'):[y0+4,1],
                 ('L','L'):[0,1],('L','K'):None,('L','L+4'):[4,1],('L','K+4'):None,('L','K-L'):[-x0,1],('L','lam'):[x0*x0+8*x0+16,8-2*x0,1],('L','S4'):[x0+4,1]}[var,nmx_]
            if lin is None: return 0
            q=nmod_poly([c%p for c in lin],p)
            while poly.degree()>=q.degree() and (poly%q).degree()<0: poly=poly//q; m+=1
            return m
        ex.append(max(mult(d,'K'),mult(d2,'L')))
    dx=n.degree()+sum(e for (a,_,_),e in zip(DF,ex) if a in('K','K+4','K-L','S4'))+2*ex[5]-d.degree(); dy=n2.degree()+sum(e for (a,_,_),e in zip(DF,ex) if a in('L','L+4','K-L','S4'))+2*ex[5]-d2.degree()
    mons=[(i,j) for i in range(dx+1) for j in range(dy+1)]; X=xs[:dx+2]; Y=ys[:dy+2]; M=[]
    for x in X:
        for y in Y:
            D=1
            for (a,_,f),e in zip(DF,ex): D=D*pow(f(x,y)%p,e,p)%p
            M.append([pow(x,i,p)*pow(y,j,p)%p for i,j in mons]+[data[x,y]*D%p])
    m=nmod_mat(len(M),len(mons)+1,[z for r in M for z in r],p); E,rk=m.rref(); assert rk==len(mons),(rk,len(mons))
    num=sum(sp.Rational(*(lambda f:(f.numerator,f.denominator))(rr(int(E[i,len(mons)]))))*Ks**a*Ls**b for i,(a,b) in enumerate(mons))
    den=sp.prod([g**e for (_,g,_),e in zip(DF,ex)]); return sp.factor(num)/den
# symbolic check
n=s+Ks+Ls; r2=n**2-4*Ks*Ls; q=r2+s*Ks*Ls; w2=s*(s-4)
SY={'n':n,'r':r2,'q':q,'s':s,'t':s-4,'a':s+Ks,'b':s+Ls}
mon=lambda e:sp.prod([SY[c]**k for c,k in e])
def dcolS(comp,e,var):
    a=mon(e); da=sp.diff(a,var); lx={s:(n*r2+2*Ks*Ls*w2)/q,Ks:-Ls*w2*(s+Ls-Ks)/q,Ls:-Ks*w2*(s+Ks-Ls)/q}[var]; dr=sp.diff(r2,var)/(2*r2); dw=sp.diff(w2,var)/(2*w2); v=[0]*4
    if comp==0: v[0]=da; v[1]=a*lx
    elif comp==1: v[1]=da-a*(dr+dw)
    elif comp==2: v[2]=da-a*dr; v[3]=a*lx/r2
    else: v[3]=da-a*dw
    return v
class SC:  # symbolic context for forms
    K,L=Ks,Ls
def termsS(f): 
    v=[0]*4
    for c,comp,e in f: v[comp]+=c*mon(e)
    return v
if __name__=='__main__':
    sup=pickle.load(open('s_certificates.pkl','rb')); R=random.Random(9); xs=[R.randrange(p) for _ in range(18)]; ys=[R.randrange(p) for _ in range(18)]; out={}
    Fs={'E':[(1,1,())],'N':[(1,1,(('n',1),)),(-1,3,())],'F':[(1,3,(('n',1),)),(-1,1,(('r',1),))],'Q':[(1,1,(('q',-1),('s',1)))],'A':[(1,2,()),(-1,0,(('n',-1),))],'1':[(2,3,(('s',-1),))],'JK':[(2,3,(('a',-1),))],'JL':[(2,3,(('b',-1),))]}
    S=Ks+Ls; Zs=[[(1,3,(('q',-1),('s',1))),(-2/(S+4),3,(('a',-1),)),(-2/(S+4),3,(('b',-1),))],[(1,3,(('q',-1),)),(-(Ks+2)/(S+4)/(Ks-Ls),3,(('a',-1),)),((Ls+2)/(S+4)/(Ks-Ls),3,(('b',-1),))],
       [(1,1,(('n',1),)),(-1,3,()),(Ks*Ls,1,()),(-Ks*Ls*(Ks-Ls)**2,1,(('q',-1),)),(-Ks*Ls*(3*S+Ks*Ls+8),1,(('q',-1),('s',1)))]]
    for x in ELS+['T']:
        D={}
        for i,K in enumerate(xs):
            for j,L in enumerate(ys):
                if i>1 and j>1 and (i>9 or j>9): continue
                D[K,L]=red1(Ctx(K,L,N=14,seed=i*100+j),sup[x],x)
        keys=set().union(*[d.keys() for d in D.values()]); rel={}
        for k in sorted(keys,key=str): rel[k]=recon({z:d.get(k,0) for z,d in D.items()},xs,ys)
        out[NM.get(x,'T')]={str(k):str(v) for k,v in rel.items()}
        print('==',('d_K '+NM[x]) if x!='T' else 'T',flush=True)
        for k,v in rel.items(): print('   ',lab(k),':',v)
        if x=='T': continue
        ds=[0]*4
        for c,comp,e in Fs[NM[x]]: ds=[a+c*b for a,b in zip(ds,dcolS(comp,e,Ks))]
        for k,v in rel.items():
            t=dcolS(k[1],k[2],s) if k[0]=='c' else termsS(Zs[k[1]]) if k[0]=='z' else termsS(Fs[k[1]])
            ds=[a-v*b for a,b in zip(ds,t)]
        chk=[sp.cancel(sp.together(z)) for z in ds]; assert all(z==0 for z in chk),(x,chk); print('   exact check:',chk,flush=True)
    json.dump(out,open('s_relations.json','w'),indent=1)
