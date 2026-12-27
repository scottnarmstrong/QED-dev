"""Value of the words without photon (E_none.json)."""
import json,sys
import mpmath as mp
BUB={'lines':[[1,[1,-1]],[1,[1,0]]],'dots':[]}; TAD={'lines':[[1,[1,0]]],'dots':[]}
E1=[['s',[1,1],[],[[1,0,10-0],[2,0,-2],[0,0,-8]],[3,1]],['s',[1,2],[],[[1,0,-8],[0,0,8]],[3,1]],['rest',[3],[],[[1,0,-4],[0,0,4]],[9,0]]]
E2=[['s',[1,1],[],[[1,0,5],[2,0,-1],[0,0,-4]],[3,1]],['s',[1,2],[],[[1,0,-4],[0,0,4]],[3,1]],['s',[2,2],[],[[1,0,-4],[0,0,4]],[3,0]],['rest',[3],[],[[1,0,12],[2,0,-2],[0,0,-10]],[9,0]]]
J=dict(about=__doc__,loops=1,sector_s=BUB,sector_rest=TAD,E1=E1,E2=E2)
mp.mp.dps=20
def label(den,d,s):
    """definition: parameters x_i > 0, density prod x_i^(a_i-1)/(a_i-1)! * U^(-d/2) exp(-sum x - s * schur); direct quadrature"""
    import numpy as np
    d=float(d); s=float(s); N,G=np.polynomial.legendre.leggauss(500); f=[1,1,2,6]
    k=max(8,int(2.2/(2-d/2))+1); top=60**(1/k); u=(N+1)/2*top; gu=G/2*top
    A=u**k; pw=lambda c:k*u**(k*c-1)*gu
    g=float(mp.gamma(3-d/2))
    if len(den)==1: return float(np.sum(pw(den[0]-d/2)/f[den[0]-1]*np.exp(-A)))/g
    v=(N+1)/2; gv=G/2
    w=v**(den[0]-1)*(1-v)**(den[1]-1)/f[den[0]-1]/f[den[1]-1]*np.exp(-A[:,None]*(1+s*v*(1-v)))
    return float(pw(sum(den)-d/2)@w@gv)/g
def val(E,d,s): return mp.fsum(mp.fsum(c*mp.mpf(d)**a*mp.mpf(s)**b for a,b,c in co)/(n*mp.mpf(s)**k)*label(den,d,0 if w=='rest' else s) for w,den,_,co,(n,k) in E)
def one(d,s): return 4*(d-1)/3*mp.quad(lambda x:x*(1-x)*((1+x*(1-x)*s)**(d/2-3)-1),[0,1])
def two(d,s): return -(4*(d-1)/3)*mp.quad(lambda x:x*(1-x)*((3-d/2)*(1+x*(1-x)*s)**(d/2-4)-(1+x*(1-x)*s)**(d/2-3)/2-(5-d)/2),[0,1])
ok=True
for d,s in ((mp.mpf('3.87'),mp.mpf('1.7')),(mp.mpf('3.93'),mp.mpf('0.31')),(mp.mpf('3.85'),mp.mpf(23))):
    r=[val(E1,d,s)-one(d,s),val(E2,d,s)-two(d,s)]; ok&=max(map(abs,r))<1e-8; print('d,s',d,s,'insertOne',mp.nstr(one(d,s),12),'differences',[mp.nstr(x,3) for x in r],flush=True)
print('numerical agreement:',ok)
if ok: json.dump(J,open('@W@/id/dec/word1/E_none.json','w'))
