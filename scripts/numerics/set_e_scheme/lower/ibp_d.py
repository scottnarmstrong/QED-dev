"""j2(d), y2(d) in DR from IBP (own dr_red reduction + masters) at finite d; polynomial of the lower functions; no Gamma removed at the end."""
import sys; sys.path.insert(0,'QED-he6/plans/scheme/work/asm')
import j2_dr as J; from mpmath import *; from fractions import Fraction as Q
mp.dps=30
def vals(e_):
    w=J.work(e_); e=J.fl(Q(e_)); d=4-2*e; g=gamma(1+e)
    F12=(w[0]+w[1])/8; S2=(w[4]+w[5])/2; J22,J31,J121,J112,J211=w[6:]
    one=lambda nm:sum(sum(mpf(v)*d**i for i,v in enumerate(c))*(-1)**(sum(l)%2)*J.J1(l[0],l[1],d) for l,c in J.lab(nm) if l[1]>0)/g
    F11,F11p,m1,S1p=one('F1aV0t')/8,one('F1aV1t')/8,one('F1aS0')/2,one('F1aS1')/2; h1=-m1; h2=-S2-h1*S1p
    gA=gamma(d/2)*gamma(2-d/2)*gamma(4-d)/g**2; gB=gamma(2-d/2)**2/g**2; V1=2*(d-2)/d/e; Q1=2*d/(d-2)/e
    V2=(4*(d**2-5*d+10)*gA+2*(d**3-11*d**2+40*d-52)*gB)/(d*(d-2)*(d-3)); Q2=4*(d**2-5*d+2)/((d-2)*(d-3))*gA+2*(d**3-5*d**2+14*d-20)/((d-2)**2*(d-3))*gB
    J12=J.J1(1,2,d)/g; J13B=J.J1(1,3,d)*J.J1(1,1,d)/g**2; S1=-4*J12; Bp=-J12+1/(1-2*e)
    L=16*(J22+J121+J112+J211)+32*(J31-J13B); S2s=L+S1**2-48*J12**2-32*J12*Bp
    j2=F12+h1*F11p-V2-V1*F11+V1**2-S1*(F11-V1-S1)-S2s; y2=h2+h1*Q1+Q2-V2-(h1+Q1-V1)*V1
    dB=J.J1(1,1,d) # B' closed form check: -int delta J11 
    return dict(d=d,j2=j2*g**2,y2=y2*g**2,V2=V2*g**2,Q2=Q2*g**2,Z=F12+0)
if __name__=='__main__':
    import multiprocessing as MP
    with MP.Pool(4) as p:
        for r in p.map(vals,['1/20','-1/20','1/10','-1/10']): print({k:nstr(v,12) for k,v in r.items()})
