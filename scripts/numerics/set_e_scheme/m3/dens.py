"""M3: all forest terms of j2 (F1 of f2a,f2b) and y2 (S of f2a,f2b), d symbolic.
A term = dict(sign, pre=exponents nu-1 with factor c, M=polynomial in the names below, vars={name:(num,den)} rational functions of alpha,
 Us=[polys] (weight prod U^(-d/2)), E=[(num,den)] exponent = sum num/den )"""
from inner import *
AN=['a0','a1','a3','a4','a5','d']; R=fmpq_mpoly_ctx.get(AN,Ordering.degrevlex); a0,a1,a3,a4,a5,dR=R.gens(); one=R.constant(1); zero=R.constant(0)
def rpow(P,sel):  # part of P selected by predicate on (n00,n01,n11,m0,m1)
    ix=[names.index(n) for n in('r00','r01','r11','y0','y1')]
    return C.from_dict({e:c for e,c in P.to_dict().items() if sel(*[int(e[i]) for i in ix])})
def T(name,sign,nu,c,M,v,Us,E): return dict(name=name,sign=sign,nu=nu,c=c,M=M,v=v,Us=Us,E=E)
def two_loop_vars(a5v=a5):
    A0=a0+a3+a4; A1=a1+a4+a5v; U=A0*A1-a4*a4
    F=(a3+a4)*(a3*A1+a4*a1)+(a4+a5v)*(a5v*A0+a4*a0)
    return U,F,{'r00':(A1,U),'r01':(-a4,U),'r11':(A0,U),'y0':(a3*A1+a4*a1,U),'y1':(a5v*A0+a4*a0,U)}
def f2a(kind):
    U,F,v=two_loop_vars()
    N=F1_2a() if kind=='t' else S_2a(); nu=dict(a0=1,a1=1,a3=2,a4=2,a5=2) if kind=='t' else dict(a0=1,a1=1,a3=1,a4=1,a5=1)
    nA=3 if kind=='t' else 1; nP=4 if kind=='t' else 1
    M=mean(N); W3=a0+a3; W1=a1+a4+a5; X3=a0+a3+a4; X1=a1+a5
    mx=lambda i:max(int(e[names.index(i)]) for e in M.to_dict())
    MA=rpow(M,lambda n00,n01,n11,m0,m1:n11==nA and n01==0 and m1==0); MB=rpow(M,lambda n00,n01,n11,m0,m1:n00==nA and n01==0 and m0==0)
    crit=lambda P:rpow(P,lambda a,b,c,e,f:a+b+c==nP); deg=max(sum(int(e[names.index(i)]) for i in('r00','r01','r11')) for e in M.to_dict())
    print(kind,'2a: max r11',mx('r11'),'max r00',mx('r00'),'max r-degree',deg,'crit',nP,'max k1-degree of leading',)
    assert mx('r11')<=nA and mx('r00')<=nA and deg<=nP
    vA={'r00':(one,W3),'r11':(one,W1),'y0':(a3,W3)}; vB={'r11':(one,X1),'r00':(one,X3),'y1':(a5,X1)}
    t=[T('1',1,nu,1,M,v,[U],[(F,U)]),T('A',-1,nu,1,MA,vA,[W3,W1],[(a1,one),(a3*a3,W3)]),T('B',-1,nu,1,MB,vB,[X3,X1],[(a0,one),(a5*a5,X1)]),
       T('P',-1,nu,1,crit(M),v,[U],[(a0+a1,one)]),T('PA',1,nu,1,crit(MA),vA,[W3,W1],[(a0+a1,one)]),T('PB',1,nu,1,crit(MB),vB,[X3,X1],[(a0+a1,one)])]
    if kind=='t':
        K0,K1,D3,D4,D5=(G[n] for n in names[:5])
        ND=128*(D4*D5+D3*D5+D3*D4); t.append(T('D',-1,nu,1,mean(ND),v,[U],[(F,U)]))
        z={'K0':ZERO,'D3':ZERO,'D4':D5}; HC=N.compose(*[z.get(n,G[n]) for n in names],ctx=C)       # polynomial in K1,D5, one-loop k1
        z={'K1':ZERO,'D5':ZERO,'D4':D3}; HE=N.compose(*[z.get(n,G[n]) for n in names],ctx=C)       # K0,D3
        one1=lambda P:mean(P,True)
        MC=one1(HC); ME=one1(HE); hC=[(a3*a3,W3),((a4+a5)**2,W1)]; hE=[(a5*a5,X1),((a3+a4)**2,X3)]
        vC={'r11':(one,W1),'y1':(a4+a5,W1)}; vE={'r00':(one,X3),'y0':(a3+a4,X3)}
        MCA=rpow(MC,lambda a,b,c,e,f:c==3); MEB=rpow(ME,lambda a,b,c,e,f:a==3)
        t+=[T('C',-1,nu,1,MC,vC,[W3,W1],hC),T('CA',1,nu,1,MCA,vC,[W3,W1],[(a3*a3,W3),(a1,one)]),T('E',-1,nu,1,ME,vE,[X3,X1],hE),T('EB',1,nu,1,MEB,vE,[X3,X1],[(a5*a5,X1),(a0,one)]),
            T('DC',1,nu,1,one1(128*D5*D5),vC,[W3,W1],hC),T('DE',1,nu,1,one1(128*D3*D3),vE,[X3,X1],hE)]
    return t
def outer(P):
    """mean over k0 of a polynomial in K0,D3 (names s11.. free): result in r00,y0 with u=r11,x=y1,delta=K1 kept"""
    c=coeffs(P,['r11','y1','K1']); r=ZERO
    for k,v in c.items(): r+=mean(v,False)*u**k[0]*x**k[1]*G['K1']**k[2]
    return r
def f2b(kind):
    N=F1_2b() if kind=='t' else S_2b(); I=F1_ins() if kind=='t' else S_ins()
    nu=dict(a0=1,a1=1,a3=3 if kind=='t' else 2,a4=2); c=fmpq(1,2) if kind=='t' else 1; nP=3 if kind=='t' else 2; nO=nP-1
    V=a1+a4; W=a0+a3; U=(a0+a3)*V+a1*a4; X=inner(N); L=coeffs(X,['r11']); assert max(k[0] for k in L)==1; L=L[(1,)]
    vK={'r00':(V,U),'y0':(a3*V+a1*a4,U),'r11':(one,V),'y1':(a4,V),'K1':(a1*a4,V)}; vF={'r00':(one,W),'y0':(a3,W),'r11':(one,V),'y1':(a4,V),'K1':(a1*a4,V)}
    Fn=(a3+a4)*(a3*V+a4*a1)+a4*(a4*a0)
    EK=[(Fn,U)]; EF=[(a3*a3,W),(a4*a4,V)]; ES=[(a3*a3,W),(a1,one)]
    rn=lambda P,n:rpow(P,lambda a,b,cc,e,f:a==n); Xo=outer(X); os_=u*fd+rhod
    crit=rpow(Xo,lambda a,b,cc,e,f:a+cc==nP); deg=max(int(e[names.index('r00')])+int(e[names.index('r11')]) for e in Xo.to_dict()); print(kind,'2b max r-degree',deg,'crit',nP); assert deg<=nP
    AF=I*os_; AS=u*(L-I*fd)
    t=[T('1',1,nu,c,Xo,vK,[U],EK),T('AF',-1,nu,c,outer(AF),vF,[W,V],EF),T('AS',-1,nu,c,outer(AS),vF,[W,V],ES),T('P',-1,nu,c,crit,vK,[U],[(a0+a1,one)]),
       T('PAF',1,nu,c,rn(outer(AF),nO),vF,[W,V],[(a0,one),(a4*a4,V)]),T('PAS',1,nu,c,rn(outer(AS),nO),vF,[W,V],[(a0+a1,one)])]
    if kind=='t':
        K0,D3,D4=G['K0'],G['D3'],G['D4']; de=G['K1']
        def cut(P): # canonical one-soft truncation of outer labels: 2i+j<=1
            i,j=names.index('K0'),names.index('D3'); return C.from_dict({e:cc for e,cc in P.to_dict().items() if 2*int(e[i])+int(e[j])<=1})
        face=lambda P:cut(P)-cut(P*D3)*de      # exp(-delta D3) expanded
        XD=inner(128*D3+256*D4); Drow=inner(256*D4).compose(*[ZERO if n=='D3' else G[n] for n in names],ctx=C)
        t+=[T('C',-1,nu,c,outer(face(X)),vF,[W,V],EF),T('CAF',1,nu,c,outer(cut(AF)),vF,[W,V],EF),T('CAS',1,nu,c,outer(cut(AS)),vF,[W,V],ES),
            T('D',-1,nu,c,outer(XD),vK,[U],EK),T('DA',1,nu,c,outer(Drow),vF,[W,V],EF),T('DC',1,nu,c,outer(face(XD)),vF,[W,V],EF),T('DAC',-1,nu,c,outer(cut(Drow)),vF,[W,V],EF)]
    return [z for z in t if z['M']!=0]
if __name__=='__main__':
    import pickle
    for k in 'tS':
        for f in (f2a,f2b):
            for z in f(k): print('  ',f.__name__,k,z['name'],z['sign'],len(z['M']),z['M'] if len(z['M'])<9 else '')
