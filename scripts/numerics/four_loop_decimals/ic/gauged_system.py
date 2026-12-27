"""The system in x, K = x^2/(1-x), with the gauges used on the panels, exactly; writes gauged.pkl."""
import sys
from first_order_system import *   # K,x,R,P,Fn  (R: d/dK of the original functions; inhomogeneities '1','j')
Kx=x**2/(1-x); dKx=x*(2-x)/(1-x)**2; t=1-x; q=sp.Rational
CF=['1','j','z']; FF=Fn+['V','W']
G={'jk':q(2,3)/K,'1':q(1,9)-q(2,3)/K}
def base():
    """matrix in x for the original functions: dict (row,col)->rational function; col may be '1','j','z'"""
    A={}
    for k in Fn:
        for a,c in R[k].items(): A[k,a]=sp.cancel(c.subs(K,Kx)*dKx)
    for a,c in P.items(): A['V',a]=sp.cancel(sp.sympify(c).subs(K,Kx)*(1-x))
    for a,c in G.items(): A['W',a]=sp.cancel(c.subs(K,Kx)*(1-x))
    return A
def gauge(A,T,shift={}):
    """new functions Y_i = sum_j T[i][j] y_j + sum_c shift[i][c] c.   returns the matrix for Y"""
    n=len(FF); TM=sp.Matrix(n,n,lambda i,j:T.get((FF[i],FF[j]),0)); Ti=TM.inv().applyfunc(sp.cancel); AM=sp.Matrix(n,n,lambda i,j:A.get((FF[i],FF[j]),0)); C=sp.Matrix(n,3,lambda i,j:A.get((FF[i],CF[j]),0)); S=sp.Matrix(n,3,lambda i,j:shift.get((FF[i],CF[j]),0))
    B=((TM.diff(x)+TM*AM)*Ti).applyfunc(sp.cancel); F=(S.diff(x)+TM*C-B*S).applyfunc(sp.cancel)
    r={(FF[i],FF[j]):B[i,j] for i in range(n) for j in range(n) if B[i,j]!=0}; r.update({(FF[i],CF[j]):F[i,j] for i in range(n) for j in range(3) if F[i,j]!=0}); return r
# gauge for x in [1/2,1]
T1={(f,f):sp.Integer(1) for f in FF}
for f in ('n1','nl','v0','f','b0','s'): T1[f,f]=t
T1['q0','q0']=1/t; T1['f','v1']=sp.Integer(1); T1['n2','e']=sp.Integer(-2)
def pole(c,pt):
    n,d=sp.fraction(sp.cancel(c)); f=lambda p_:sp.Poly(sp.expand(p_.subs(x,x+pt)),x).monoms()[-1][0]
    return f(d)-f(n)
def lcmden(A,cols=None):
    d=sp.Integer(1)
    for (a,b),c in A.items(): d=sp.lcm(d,sp.fraction(sp.cancel(c))[1])
    return sp.factor(d)
if __name__=='__main__':
    A=base(); A1=gauge(A,T1); D1=lcmden(A1); print('entries',len(A1),'common denominator',D1); print('pole orders at x=1',{k:pole(c,1) for k,c in A1.items() if pole(c,1)>1})
    N={(a,b):sp.cancel(-c*t).subs(x,1) for (a,b),c in A1.items() if b in FF}; N={k:v for k,v in N.items() if v!=0}; print('residue in t:',{f'{a}<-{b}':str(v) for (a,b),v in N.items()}); print('constants:',{f'{a}<-{b}':str(sp.cancel(-c*t).subs(x,1)) for (a,b),c in A1.items() if b in CF and sp.cancel(-c*t).subs(x,1)!=0})
    # x=0: first five coefficients S(x) of the gauged functions of first_order_system.py, y = K*Y
    print('denominator of the 15 rows',lcmden({k:c for k,c in A1.items() if k[0] in Fn}))
    pickle.dump((A,A1),open('gauged.pkl','wb'))
