"""P letters of densities.txt at fixed (a0,a1), electrons integrated, against own natural massless block constants (wick.py): -8 V#2 (j2), 4(Q#2-W#2) (y2).
Signs: wick drops -1 per propagator: V has 4 lines (+), W,Q have 3 (-): V#=V_w, W#=-(-W_w)..., fixed by the one-loop signs; both skeletons separately."""
from wick import *; from dparse import *
def Qs(g):
    v=['S'+t if t in '345' else t for t in CH[g]]; r=Z; li=[i for i,t in enumerate(v) if t[0]=='S']
    for i in li: r+=wick([t if j!=i else '' for j,t in enumerate(v)] if False else [t for j,t in enumerate(v) if j!=i],('z',))
    return r*fmpq(1,4)
D_=parse(); h=.35; x=np.arange(-26,42,h)
for D in(3.7,4.2371):
  for a0,a1 in((1.,1.),(.05,2.)):
    for g in('2a','2b'):
        n=3 if g=='2a' else 2; G=[np.exp(t) for t in np.meshgrid(*[x]*n,indexing='ij')]; w=h**n
        for t in G: w=w*t
        l3,l4,l5=G if n==3 else (*G,0*G[0]); U,R0,R1,R2,y0,y1,E=geom(a0,a1,l3,l4,l5); v=(D,1.,R0,R1,R2,1-y0,1-y0-y1,1-y1); nat=w*U**(-D/2)*(1 if n==3 else l3); lift=dict(zip('345',(l3,l4,l5) if n==3 else (l3/2,l4,None)))
        V=sum(np.sum(num(P)(*v)*nat*lift[k]) for k,P in Vs(g).items())/D; W=np.sum(nat*num(Ws(g))(*v)); Q=np.sum(nat*num(Qs(g))(*v))
        for f in('j2','y2'):
            t={z['name']:z for z in D_[f,'f'+g]}['P']; env=dict(a0=a0,a1=a1,a3=l3,a4=l4,a5=l5,d=D,fmpq=lambda p,q:p/q); vv={k:eval(ex(s),env) for k,s in t['vars'].items()}; M=eval(ex(t['M']),dict(env,**vv))
            fac=1.
            from math import factorial
            for k,q in t['nu'].items(): fac=fac*{'a3':l3,'a4':l4,'a5':l5}.get(k,1.)**(q-1)
            s=t['sign']*(.5 if t['c']=='1/2' else 1)*np.sum(w*U**(-D/2)*fac*M)
            tgt=-8*V if f=='j2' else None
            print(f'd={D} a=({a0},{a1}) {g} {f}: P {s:+.9f}', f'-8V {tgt:+.9f}' if tgt is not None else f'4(Q-W) with Q=-Q_w, W=V: {4*(-Q-V):+.9f} | +: {4*(Q-V):+.9f}',flush=True)
