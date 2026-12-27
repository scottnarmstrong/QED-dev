"""First Taylor coefficients at x = 0 and the system for the remainder, exactly; writes origin.pkl."""
import sys
from gauged_system import *
A,_=pickle.load(open('gauged.pkl','rb')); G0={k:(1 if k in('n2','n1','nl','v0','v1','f','s','b0','e') else 0) for k in Fn}
T0={(f,f):sp.Integer(1) for f in FF}; sh={}
for f in Fn:
    if G0[f]: T0[f,f]=1/Kx
sh['e','j']=-q(1,2)/Kx
A0=gauge(A,T0,sh); print('entries',len(A0),'poles at 0 of the 15 rows',max(pole(c,0) for (a,b),c in A0.items() if a in Fn),' of V,W',max(pole(c,0) for (a,b),c in A0.items() if a not in Fn),flush=True)
NS=5; n=15; ser={}   # series of x*A
def tay(c,m):
    nu,d=[sp.Poly(sp.expand(z),x).all_coeffs()[::-1] for z in sp.fraction(sp.cancel(c))]; r=[]
    for i in range(m):
        s=(nu[i] if i<len(nu) else 0)-sum(d[l]*r[i-l] for l in range(1,min(i,len(d)-1)+1)); r.append(sp.Rational(s)/d[0])
    return r
for (a,b),c in A0.items():
    if a in Fn: ser[a,b]=tay(c*x,NS)
# i Y_i = sum_m (xA)_m Y_{i-m} + f_i ;  coefficients as vectors over (1,j,z)
Y=[]
for i in range(NS):
    M=sp.Matrix(n,n,lambda r,s:(i if r==s else 0)-(ser[Fn[r],Fn[s]][0] if (Fn[r],Fn[s]) in ser else 0)); rh=sp.zeros(n,3)
    for (a,b),l in ser.items():
        r=Fn.index(a)
        if b in CF: rh[r,CF.index(b)]+=l[i]
        else:
            for m in range(1,i+1): rh[r,:]+=l[m]*Y[i-m][Fn.index(b),:]
    if i==0:
        u=Fn.index('u0'); assert all(M[u,s]==0 for s in range(n)) and rh[u,:]==sp.zeros(1,3); M[u,u]=1; rh[u,2]=q(1,2)
    Y.append(M.LUsolve(rh))
S={(Fn[r],CF[c]):sum(Y[i][r,c]*x**i for i in range(NS)) for r in range(n) for c in range(3)}; S={k:v for k,v in S.items() if v!=0}
T4={(f,f):(1/x**4 if f in Fn else sp.Integer(1)) for f in FF}; sh4={k:-v/x**4 for k,v in S.items()}
B=gauge(A0,T4,sh4); D=lcmden(B); print('system for Yh: entries',len(B),'poles',{p_:sum(pole(c,0)==p_ for c in B.values()) for p_ in range(-6,3)},'denominator',D)
print('inhomogeneity: smallest order at x=0:',min(-pole(c,0) for (a,b),c in B.items() if b in CF and a in Fn),' V,W:',min(-pole(c,0) for (a,b),c in B.items() if b in CF and a not in Fn))
print('residue',{f'{a}<-{b}':str(sp.cancel(c*x).subs(x,0)) for (a,b),c in B.items() if sp.cancel(c*x).subs(x,0)!=0}); print('S =',{str(k):str(v) for k,v in S.items()})
pickle.dump((B,S,A0),open('origin.pkl','wb'))
