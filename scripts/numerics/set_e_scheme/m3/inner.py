"""f2b: inner mean over k1 at fixed k0; block variables u=1/(a1+a4), x=a4/(a1+a4). Uses names r11->u, y1->x."""
from mean import *
u,x=r11,y1
def inner(N):
    # P=p+k0, P^2=D3-1, p^2=-1, p.P=(D3-2-K0)/2 ; k1=z-xP ; variables s11=z.z, p0=z.p, p1=z.P
    K0,D3=G['K0'],G['D3']; PP=D3-1; pP=(D3-2-K0)*H2
    zz,zp,zP=s11,p0,p1
    k1=zz-2*x*zP+x*x*PP; d4=k1+2*(zP-x*PP)+PP+1; d5=k1+2*(zp-x*pP)
    Pn=N.compose(*[{'K1':k1,'D4':d4,'D5':d5}.get(n,G[n]) for n in names],ctx=C)
    def lapl(F):
        v=['s11','p0','p1']; gr={'s11':{'z':2},'p0':{'p':1},'p1':{'P':1}}
        ip={('z','z'):zz,('z','p'):zp,('p','z'):zp,('z','P'):zP,('P','z'):zP,('p','p'):C.constant(-1),('p','P'):pP,('P','p'):pP,('P','P'):PP}
        r=ZERO
        for a in v:
            Fa=F.derivative(names.index(a))
            for b in v:
                Fab=Fa.derivative(names.index(b))
                if Fab!=0: r+=Fab*sum((ip[s,t]*(cs*ct) for s,cs in gr[a].items() for t,ct in gr[b].items()),ZERO)
        return r+F.derivative(names.index('s11'))*2*d
    tot=at0(Pn); n=0; F=Pn
    while F!=0:
        n+=1; F=lapl(F)*u*fmpq(1,4*n); tot+=at0(F)
    return tot
def coeffs(P,vs):
    """dict exponent tuple in vs -> polynomial in the other variables"""
    ix=[names.index(v) for v in vs]; r={}
    for e,c in P.to_dict().items():
        e=list(map(int,e)); k=tuple(e[i] for i in ix)
        for i in ix: e[i]=0
        r.setdefault(k,{})[tuple(e)]=c
    return {k:C.from_dict(v) for k,v in r.items()}
fd=2+(d*d-4)*x*H2; rhod=x*(2-x)*(2+(d-2)*x)
if __name__=='__main__':
    X=inner(F1_2b()); c=coeffs(X,['r11']); print('F1 inner: powers of u',{k:len(v) for k,v in c.items()})
    L=c[(1,)]; cx=coeffs(L,['y1']); print('L by x-degree',{k:str(v) for k,v in cx.items()})
    c0,c1=cx.get((0,),ZERO),cx.get((1,),ZERO)
    Ml=((d+2)*c0+4*c1); # M = Ml/((d+2)(d-1))
    I=F1_ins(); Gr=F1_G()*G['D3']
    # Ins = M/2 + (d-2)^2/(4(d-1)) G  <=> 4(d-1)(d+2) Ins = 2 Ml + (d-2)^2 (d+2) G
    for s1 in (1,-1):
        for s2 in (1,-1): 
            q=2*Ml+(d-2)**2*(d+2)*Gr*s2; print('sign G',s2,'Ins ratio test',s1,(q-4*(d-1)*(d+2)*I*s1)==0)
    XS=inner(S_2b()); c=coeffs(XS,['r11']); print('S inner powers',{k:len(v) for k,v in c.items()}); L=c[(1,)]; cx=coeffs(L,['y1']); print({k:str(v) for k,v in cx.items()})
    c0,c1=cx.get((0,),ZERO),cx.get((1,),ZERO); Ml=((d+2)*c0+4*c1); I=S_ins(); Gr=S_G()*G['D3']
    for s2 in (1,-1): q=2*Ml+(d-2)**2*(d+2)*Gr*s2; print('S sign G',s2,[(q-4*(d-1)*(d+2)*I*s1)==0 for s1 in (1,-1)])
    # on-shell one-loop mass density with parent (1,2): S_G * D3, one-loop mean
    m=mean(S_G()*G['D3'],False); m=m.compose(*[{'r00':u,'y0':x}.get(n,G[n]) for n in names],ctx=C); print('on-shell mass lifted',m); print('u f+rho       ',u*fd+rhod)
