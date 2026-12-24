from alg import *
s00,s01,s11,p0,p1,y0,y1,r00,r01,r11=(G[n] for n in names[5:15])
# D's in Gaussian variables k_i=z_i-y_i p (Euclid, p^2=-1)
kk0=s00-2*y0*p0-y0**2; kk1=s11-2*y1*p1-y1**2; k01=s01-y1*p0-y0*p1-y0*y1; q0=p0+y0; q1=p1+y1
def subs(P):
    rep={'K0':kk0,'K1':kk1,'D3':kk0+2*q0,'D5':kk1+2*q1,'D4':kk0+kk1+2*k01+2*q0+2*q1}
    return P.compose(*[rep.get(n,G[n]) for n in names],ctx=C)
grad={('0','0'):None}
def lap(P,i,j):
    """ d/dz_i . d/dz_j on a function of s00,s01,s11,p0,p1 (dimension d, p.p=-1)"""
    v=['s00','s01','s11','p0','p1']
    # gradient of each variable wrt z_i as combination of vectors (z0,z1,p)
    gr={'0':{'s00':{'0':2},'s01':{'1':1},'p0':{'p':1}},'1':{'s11':{'1':2},'s01':{'0':1},'p1':{'p':1}}}
    ip={('0','0'):s00,('0','1'):s01,('1','0'):s01,('1','1'):s11,('0','p'):p0,('p','0'):p0,('1','p'):p1,('p','1'):p1,('p','p'):C.constant(-1)}
    r=ZERO
    for a,ga in gr[i].items():
        Pa=P.derivative(names.index(a))
        if Pa==0: continue
        for b,gb in gr[j].items():
            Pab=Pa.derivative(names.index(b))
            if Pab==0: continue
            r+=Pab*sum((ip[x,y]*(cx*cy) for x,cx in ga.items() for y,cy in gb.items()),ZERO)
    sec={('0','0'):('s00',2),('1','1'):('s11',2),('0','1'):('s01',1),('1','0'):('s01',1)}[i,j]
    return r+P.derivative(names.index(sec[0]))*sec[1]*d
def at0(P): return P.compose(*[ZERO if n in('s00','s01','s11','p0','p1') else G[n] for n in names],ctx=C)
def mean(N,two=True):
    """Gaussian mean of a polynomial in K0,K1,D3,D4,D5 : polynomial in r_ij,y_i,d ( <z_i z_j>=r_ij/2 delta )"""
    P=subs(N); tot=at0(P); n=0
    while P!=0:
        n+=1; Q=lap(P,'0','0')*r00
        if two: Q+=lap(P,'0','1')*r01*2+lap(P,'1','1')*r11
        P=Q*fmpq(1,4*n); tot+=at0(P)
    return tot
if __name__=='__main__':
    # one loop: j1, F1 one-loop numerator, tree
    print('tree',chain(['H','m','H','m']))
    N=F1_G(); print('one-loop F1 numerator',N); print(mean(N,False))
    for nm,f in (('F1_2a',F1_2a),('F1_2b',F1_2b),('S_2a',S_2a),('S_2b',S_2b),('F1_ins',F1_ins),('S_ins',S_ins),('S_G',S_G)):
        P=f(); print(nm,len(P),'mean terms',len(mean(P)), P if len(P)<12 else '')
