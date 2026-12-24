"""Insertions and reduced graphs over Q[d] in the variables (w2,x2,D0,D3) of the remaining block, lifted to the parent powers (line 3: 4, block: photon 1, electron 2).
Traces of the reduced words with a unit matrix ('m') on the electron line; all positions of the external vertex; projector P2 = that of the family."""
from base import *
P1K=D3-D0; P2K=B-C-D3+D0; K1K2=C-A-D0          # 2 k1.p, 2 l.p, 2 k1.l
def sq(v,m2):
    a,b,c,g=v; assert c==0
    return a*a*D0+b*b*A-g*g*one+a*b*K1K2+a*g*P1K+b*g*P2K+m2*one
def polyof(tk,line):
    keep={0:([1,0,0,0],0),3:([1,0,0,1],1)}; used=(0,); nu=[1,0,0,4,0,0,0,0,0]
    if line: keep[1]=([0,1,0,0],0); keep[4]=([1,1,0,1],1); used=(0,1); nu[1]=1; nu[4]=2
    V,m2,N=toks(tk,keep,used); t=zero; S=Block(w2,x2,g1)
    for l,c in N:
        s=cf(c)*(-1)**(sum(l)%2)
        for i in range(9):
            n=nu[i]-l[i]; assert n>=0,(l,nu)
            if n:
                assert not V[i][2],(l,i,V[i]); s*=sq(V[i],m2[i])**n
        t+=s
    r=zero
    for e,c in t.terms():
        e=tuple(map(int,e)); m=ctx.from_dict({e[:7]+(0,0,0):c}); r+=m*(S.M(e[7],(e[8],e[9])) if line else one); assert line or not any(e[7:])
    return r
W={'D_A':(['a0',3,'m',3,'a1',4,'a1',3,'a0'],1),'D_A2':(['a0',3,'a1',4,'a1',3,'m',3,'a0'],1),'G_A':(['a0',3,'a1',4,'a1',3,'a0'],1),'D_AB':(['a0',3,'m',3,'m',3,'a0'],0),'G_AB':(['a0',3,'a0'],0),'D1':(['a0',3,'m',3,'a0'],0)}
if __name__=='__main__':
    for nme,(tk,line) in W.items():
        p=polyof(tk,line); save(nme,p); print(nme,len(p),len({tuple(e)[1:] for e,_ in p.terms()}),'deg w2',max(int(e[3]) for e,_ in p.terms()),str(p)[:400] if len(p)<30 else '')
