"""j2* in massless DR: exact reduction at rational eps, masters to 30 digits, Richardson. Checks: a2, F11=m1, Z2 two loops, y2, pole cancellation."""
import sys,os; sys.path.insert(0,'QED-he6/plans/scheme/work/asm')
from dr_red import reduce,Q
S='QED-he6/plans/scheme/study/residual'; sys.path.insert(0,S); os.chdir(S); os.environ.setdefault('QED_ROOT','QED-he6/wt/e6glue')
from tr import tgt,geom
from mpmath import *
import multiprocessing as MP
mp.dps=34
def lab(name): return [(tuple(l),c) for l,c in tgt(name)]
def conv(l):   # f2a order (k1,k2,D1,D12,D2) ; f2b: line 4=(k1+k2)^2 = k1^2+k2^2+D12-D1-D2 (numerator only)
    return l
def to5(name,d):
    out={}
    if name.startswith('F2a'):
        for l,c in lab(name): out[l]=out.get(l,Q(0))+sum(Q(v)*d**i for i,v in enumerate(c))*(-1)**(sum(l)%2)
    else:   # Euclid: X = P0+P1+P3-P2-P4
        for l,c in lab(name):
            f=sum(Q(v)*d**i for i,v in enumerate(c))*(-1)**(sum(l)%2); poly={(l[0],l[1],l[2],l[3],0):f}; assert l[4]<=0
            for _ in range(-l[4]):
                q={}
                for m,x in poly.items():
                    for j,s in ((0,1),(1,1),(3,1),(2,-1),(4,-1)):
                        k=list(m); k[j]-=1; k=tuple(k); q[k]=q.get(k,Q(0))+s*x
                poly=q
            for m,x in poly.items(): out[m]=out.get(m,Q(0))+x
    return {l:v for l,v in out.items() if v}
fl=lambda q:mpf(int(q.p))/mpf(int(q.q)) if hasattr(q,'p') else mpf(q.numerator)/q.denominator
def J1(a,b,d): return gamma(a+b-d/2)*gamma(d-2*a-b)/(gamma(b)*gamma(d-a-b))
def G1(d): return gamma(d/2-1)**2*gamma(2-d/2)/gamma(d-2)
def F221(d):   # (0,0,2,2,1): D1^2 D12^2 D2, finite
    def f(x,y):   # a2=1-x.. on simplex a3=x*y.. : a2=x(1-y), a3=x y, a4=1-x
        a2=x*(1-y);a3=x*y;a4=1-x; U=a2*a3+a2*a4+a3*a4; P=(a2+a3)*(a3+a4)*(a2+a4)/U; return x*a2*a3*U**(-d/2)*P**(d-5)
    return gamma(5-d)*quad(f,[0,0.5,1],[0,0.5,1])
NM=['F2aV0t','F2bV0t','F2aV0p','F2bV0p','F2aS0','F2bS0']
def work(e):
    e=Q(e); d=4-2*e; T={n:to5(n,d) for n in NM}
    LB={'J22':{(1,1,2,2,0):Q(1)},'J31':{(1,1,3,1,0):Q(1)},'J121':{(1,1,1,2,1):Q(1)},'J112':{(1,1,1,1,2):Q(1)},'J211':{(1,1,2,1,1):Q(1)},'F':{(0,0,2,2,1):Q(1)}}
    T.update(LB); R=reduce(sorted({l for t in T.values() for l in t}),d); D=mpf(d.numerator)/d.denominator
    T2=gamma(1-D/2)**2; SS=G1(D)*J1(2-D/2,2,D); FF=F221(D); ms={}
    for t in R.values():
        for m in t: ms[m]=None
    cls=lambda m:'T2' if m[:2]==(0,0) and sorted(m[2:])==[0,1,1] else 'S' if m==(1,1,0,2,0) else 'S1' if m==(1,1,0,1,0) else 'M' if m[:2]==(0,0) and sorted(m[2:])==[1,1,2] else 'N' if m==(0,0,1,1,1) else m
    def comb(t):
        r={}
        for l,x in t.items():
            for m,y in R[l].items(): c=cls(m); r[c]=r.get(c,mpf(0))+fl(x)*fl(y)
        return r
    f=comb(T['F']); mk=[k for k in f if k!='T2']; assert len(mk)==1,f; mk=mk[0]; M=(FF-f['T2']*T2)/f[mk]; g=gamma(3-D/2)**2
    def val(n):
        r=comb(T[n]); bad=[k for k in r if k not in('T2','S','S1',mk) and abs(r[k])>1e-25]; assert not bad,(n,bad)
        return sum(r.get(k,0)*v for k,v in (('T2',T2),('S',SS),('S1',G1(D)*J1(2-D/2,1,D)),(mk,M)))/g
    return [val(n) for n in list(NM)+list(LB)[:5]]
if __name__=='__main__':
    n=9; es=[Q(k,1024) for k in range(1,n+1)]
    with MP.Pool(9) as p: W=p.map(work,es)
    import pickle; pickle.dump((es,[[nstr(x,34) for x in w] for w in W]),open('QED-he6/plans/scheme/work/asm/dr_vals.pkl','wb'))
    ex=lambda v:fsum(v[i]*fprod(fl(es[j])/(fl(es[j])-fl(es[i])) for j in range(n) if j!=i) for i in range(n))
    ex1=lambda v:fsum(v[i]*fprod(fl(es[j])/(fl(es[j])-fl(es[i])) for j in range(n-1) if j!=i) for i in range(n-1))
    out={k:[] for k in ('a2','Z2 rest','y2','j1','j2','j2 (J31 no row)','m2 rest')}
    for e_,w in zip(es,W):
        e=fl(e_); d=4-2*e; g=gamma(1+e); N=8*(d-1)*(d-2)
        F12=(w[0]+w[1])/8; F22=(w[2]+w[3])/N; S2=(w[4]+w[5])/2; J22,J31,J121,J112,J211=w[6:]
        one=lambda nm:sum(sum(mpf(v)*d**i for i,v in enumerate(c))*(-1)**(sum(l)%2)*J1(l[0],l[1],d) for l,c in lab(nm) if l[1]>0)/g
        F11,F11p,F21,F21p,m1,S1=one('F1aV0t')/8,one('F1aV1t')/8,one('F1aV0p')/N,one('F1aV1p')/N,one('F1aS0')/2,one('F1aS1')/2
        if e_==es[0]: print('eps',e_,'F11,m1,closed',nstr(F11,15),nstr(m1,15),nstr((3-2*e)/(e*(1-2*e)),15),'F21',nstr(F21,12),"F21'",nstr(F21p,12))
        h1=-m1; phi2=F12+h1*F11p; h2=-S2-h1*S1
        gA=gamma(d/2)*gamma(2-d/2)*gamma(4-d)/g**2; gB=gamma(2-d/2)**2/g**2; V1=2*(d-2)/d/e; Q1=2*d/(d-2)/e
        V2=(4*(d**2-5*d+10)*gA+2*(d**3-11*d**2+40*d-52)*gB)/(d*(d-2)*(d-3)); Q2=4*(d**2-5*d+2)/((d-2)*(d-3))*gA+2*(d**3-5*d**2+14*d-20)/((d-2)**2*(d-3))*gB
        S1s=2/e; j1=F11-V1-S1s; K12=phi2-V2-V1*F11+V1**2
        Bos=J1(1,1,d)/g; J13=J1(1,3,d)/g
        s2=16*(J22+J121+J112+J211)+32*(J31-J13*Bos); s2n=s2+32*J13*Bos
        z2=F11**2-phi2
        out['a2'].append(F22+h1*F21p-F11*F21); out['Z2 rest'].append(z2-(mpf(9)/2/e**2+mpf(51)/4/e)); out['m2 rest'].append(-h2+mpf(9)/2/e**2+mpf(45)/4/e)
        out['y2'].append(h2-V2+Q2+h1*Q1-V1*(h1+Q1-V1)); out['j1'].append(j1); out['j2'].append(K12-S1s*j1-s2); out['j2 (J31 no row)'].append(K12-S1s*j1-s2n)
        if e_ in (es[0],es[1]): print(' eps',e_,'S2 = S1^2*',nstr(s2/S1s**2,12),'j2',nstr(out['j2'][-1],15))
    for k,v in out.items(): print(k,nstr(ex(v),18),' (one point fewer)',nstr(ex1(v),18))
    print('known a2',nstr(-31+20*pi**2/3-8*pi**2*log(2)+12*zeta(3),18)); print('recalled Z2 const',nstr(mpf(433)/8-24*zeta(3)+16*pi**2*log(2)-13*pi**2,18)); print('m2 const',nstr(-(mpf(199)/8-5*pi**2+8*pi**2*log(2)-12*zeta(3)),18))
