"""mpmath evaluation of the generated densities, from the pickles (independent of the C++ emission)"""
import pickle,mpmath as mp
class D:
    def __init__(s,k):
        s.ang,s.pre,s.out=pickle.load(open(f'dens_{k}.pkl','rb')); c=lambda e:compile(e,'e','eval'); s.p=[(l.split('=',1)[0],c(l.split('=',1)[1])) for l in s.pre]; s.o=[(n,c(pf),[c(v) for v in vs],dg,c(E)) for n,pf,vs,dg,E in s.out]
    def __call__(s,a):
        e=dict(zip(s.ang,a)); e.update(T=mp.mpf,ipow=lambda x,n:x**n); r={}; c0=mp.mpf(0)
        for n,x in s.p: e[n]=eval(x,e)
        for n,pf,vs,dg,E in s.o:
            pf=eval(pf,e); E=eval(E,e); v=[eval(x,e) for x in vs]; t=mp.mpf(0)
            for q,p in dg.items():
                z=mp.mpf(0)
                for k,c in p.items():
                    m=mp.mpf(c.numerator)/c.denominator
                    for i,j in enumerate(k): m*=v[i]**j
                    z+=m
                z*=pf
                if q==0: t-=z*mp.log(E); c0+=z
                else: t+=z*mp.gamma(q)/E**q
            r[n]=t
        return r,c0
