"""C face of f3h after on-shell mass subtraction; block integrals in the model; comparison with F1[f2b]."""
from h3 import *
import mpmath as mp
mp.mp.dps=25
wt=lambda k:2*k[4]+k[5]
def e8(p,a=0,b=0): return {k+(a,b):v for k,v in p.items()}
def lin(*t):
    r={}
    for p,s in t:
        for k,v in p.items(): r[k]=r.get(k,0)+s*v
    return {k:v for k,v in r.items() if v}
def Cface(p,ds,J=2):   # terms of C-weight J in p*exp(-sum delta D3); returns weights 0..J
    r={}
    q=e8(p); f=Q(1)
    for n in range(J+1):
        r=lin((r,1),({k:v for k,v in q.items() if wt(k)<=J},f)); f=f*Q(-1,n+1); t={}
        for d in ds:
            for k,v in q.items(): z=k[:5]+(k[5]+1,)+((k[6]+1,k[7]) if d==0 else (k[6],k[7]+1)); t[z]=t.get(z,0)+v
        q=t
    return r
A_=Aos(c);B_=Bos(c);AB_=Aos(B_); assert AB_==Bos(A_)
CC=lin((Cface(c,(0,1)),1),(Cface(A_,(1,)),-1),(Cface(B_,(0,)),-1),(Cface(AB_,()),1))
# delta w = x(1-x)
def red(p):
    r={}
    for k,v in p.items():
        k=list(k); L=[(k,v)]; out=[]
        def go(k,v):
            for wi,xi,di in ((0,1,6),(2,3,7)):
                if k[wi] and k[di]:
                    a=k[:]; a[wi]-=1;a[di]-=1;a[xi]+=1; go(a,v); b=a[:]; b[xi]+=1; go(b,-v); return
            t=tuple(k); r[t]=r.get(t,0)+v
        go(k,v)
    return {k:v for k,v in r.items() if v}
CC=red(CC)
if __name__=='__main__':
    print('C weights present',{k[4:6] for k in CC},len(CC))
    def EVm(l,L):    # int da1 da4 a4 W^-2 w^n x^m delta^q e^{-x^2 W}(PV photon, mass l); returns function
        memo={}
        def f(n,m,q):
            if (n,m,q) not in memo:
                # a1=W(1-x),a4=Wx, da=W dW dx; W^{1+1-2-n+q}; int dW W^{q-n} e^{-W D}, D=x^2+(1-x)M^2
                def g(x):
                    D=x*x+(1-x)*l*l; E=x*x+(1-x)*L*L; pre=x**(1+m)*(x*(1-x))**q*(1 if True else 0)/x**0
                    s=q-n
                    v=mp.log(E/D) if s==-1 else mp.gamma(s+1)*(D**(-s-1)-E**(-s-1)); return pre*v
                # delta=a1 x=W x(1-x)
                memo[n,m,q]=mp.quad(g,[0,l,10*l,.1,.5,.9,1])
            return memo[n,m,q]
        return f
    import pickle
    from f1b_new import C2,Aos as A1,c as c1,tadd
    k1=red(tadd((C2(c1,True),1),(C2(A1,False),-1))); print('F1[f2b] C2 weights',{k[4:6] for k in k1}); print('  closed form:',{(k[0],k[1],k[6]):str(v) for k,v in k1.items()})
    for l,L in ((mp.mpf('.3'),mp.mpf(7)),(mp.mpf('.01'),mp.mpf(1000)),(mp.mpf('.1'),mp.mpf(30))):
        I=EVm(l,L); Kf=sum(mp.mpf(v.numerator)/v.denominator*I(k[0],k[1],k[6]) for k,v in k1.items())
        r={}
        for k,v in CC.items(): r[k[4:6]]=r.get(k[4:6],0)+mp.mpf(v.numerator)/v.denominator*I(k[0],k[1],k[6])*I(k[2],k[3],k[7])
        F2=I(0,1,0)*2-I(0,3,0)      # x(2-x^2)
        print('reg',l,L,'h C face:',{k:mp.nstr(v,15) for k,v in r.items()},'F1[f2b] C2',mp.nstr(Kf,15),'F2 inner',mp.nstr(F2,15),'ratio h/F2',mp.nstr(r.get((0,2),0)/F2,15))
