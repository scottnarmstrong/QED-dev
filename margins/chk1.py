# (i) engine moments vs Taylor coefficients of U^{-d/2}exp(-Phi) computed independently (series in t mod P)
import random,subprocess
from math import factorial
from drv import *
inv=lambda a:pow(a%P,P-2,P)
def ser_mul(a,b,n): 
    r=[0]*(n+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j<=n: r[i+j]=(r[i+j]+x*y)%P
    return r
def ser_inv(a,n):
    i0=inv(a[0]); r=[i0]
    for k in range(1,n+1): r.append(-i0*sum(a[j]*r[k-j] for j in range(1,k+1) if j<len(a))%P)
    return r
def ser_exp(a,n): # a[0]=0
    r=[1]
    for k in range(1,n+1): r.append(sum(j*a[j]*r[k-j] for j in range(1,k+1))*inv(k)%P)
    return r
def evs(Pol,xs,n):
    r=[0]*(n+1)
    for m,c in Pol.items():
        t=[c]
        for x,e in zip(xs,m):
            for _ in range(e): t=ser_mul(t,x,n)
        for i,v in enumerate(t): r[i]=(r[i]+v)%P
    return r
for x,n in (('j',4),('c',3),('h',5)):
    F=setE(x); V,m2=geom(F); d=4
    M=merged(F); nu=[max(0,max(l[i] for l in M)) for i in range(9)]
    be=[random.randrange(1,99) for _ in range(9)]
    T=[]
    for a in itertools.product(range(n+1),repeat=9) if n<4 else ():
        pass
    def comps(k,left):
        if k==1: yield (left,); return
        for q in range(left+1):
            for r in comps(k-1,left-q): yield (q,)+r
    for a in comps(9,n):
        c=factorial(n)
        for q,b in zip(a,be): c=c//factorial(q)*b**q
        T.append((list(a),c%P))
    s=' '.join(str(z) for r in V for z in r)+'\n'+' '.join(map(str,m2))+'\n'+' '.join(map(str,nu))+'\n%d %d\n'%(d,len(T))
    s+='\n'.join(' '.join(map(str,a))+' '+str(c) for a,c in T)+'\n40 5 '+' '.join(['0']*9)+'\n'
    o=subprocess.run(['./eng2','1'],input=s,capture_output=True,text=True).stdout.split('\n')
    tk=o[1].split(); val=int(tk[1]); A=list(map(int,tk[tk.index('A')+1:]))
    U,Fp=UF(V,m2,range(9))
    xs=[[A[i] if nu[i] else 0,be[i]] for i in range(9)]
    u=evs(U,xs,n); f=evs(Fp,xs,n)
    ui=ser_inv(u,n); phi=ser_mul(f,ui,n)
    g=ser_exp([0]+[-q%P for q in phi[1:]],n)
    u2=ser_mul(ui,ui,n); g=ser_mul(g,[q*u[0]*u[0]%P for q in u2],n)
    print(F['name'],n,val==g[n]*factorial(n)*(-1)**n%P)
