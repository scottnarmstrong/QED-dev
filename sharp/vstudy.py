"""critical coefficient of the one-loop vertex block of f2a as a function of the block parameters (V=1), d=4; its sharp and study finite parts"""
import os,sys; os.environ['DIMD']='4'
from sh import *; from uv import UVel; import sympy as sp, itertools, random
V,m2=geo('2a'); N=numer('p',tokens('2a'),V,m2); f=lift('2a',N,V,m2,nuof(N)); print('nu',f.nu,'tads',f.tads)
rg=random.Random(3); x,t=sp.symbols('x t')
for blk in ((1,4,5),(0,3,4)):
    el=UVel(f,blk); al=f.eng([0]*9,1)[3]; ph=[i for i in blk if i<3][0]; e1,e2=[i for i in blk if i>2]; ms=[(a,b) for a in range(5) for b in range(5-a)]; rows=[]
    for _ in range(len(ms)+4):
        u,v=rg.randrange(1,P),rg.randrange(1,P); mu=[1]*9
        for i,z in ((ph,(1-u-v)%P),(e1,u),(e2,v)): mu[i]=z*inv(al[i])%P
        r,_,_=forest.raw(f,(el,),[0]*9,1,2,mu); rows.append([pow(u,a,P)*pow(v,b,P)%P for a,b in ms]+[r[1][0]*1%P])
    n=len(ms); r0=0
    for c in range(n):
        q=next(i for i in range(r0,len(rows)) if rows[i][c]); rows[r0],rows[q]=rows[q],rows[r0]; w=inv(rows[r0][c]); rows[r0]=[z*w%P for z in rows[r0]]
        for i in range(len(rows)):
            if i!=r0 and rows[i][c]: z=rows[i][c]; rows[i]=[(p_-z*q_)%P for p_,q_ in zip(rows[i],rows[r0])]
        r0+=1
    assert not any(any(r) for r in rows[r0:]),'not polynomial of degree 4'
    co={m:rows[i][n] for i,m in enumerate(ms) if rows[i][n]}; k0=co[min(co)]; 
    def rat(z):
        for b in range(1,2000):
            a=(z*b+P//2)%P-P//2
            if abs(a)<10**7: return sp.Rational(a,b)
    print(blk,{m:str(rat(z*inv(k0)%P)) for m,z in co.items()})
    g=sum(rat(z*inv(k0)%P)*(x*t)**a*(x*(1-t))**b for (a,b),z in co.items())
    G=sp.expand(sp.integrate(sp.expand(g*x),(t,0,1)))        # raw() already contains alpha^nu: divide by the three alphas
    G=sp.expand(sp.integrate(sp.expand(sp.cancel(g/((x*t)*(x*(1-t))))*x),(t,0,1))) if all(a and b for a,b in co) else None
    G1=sp.cancel(G/(1-x)) if G is not None and sp.rem(G,1-x,x)==0 else G
    nrm=sp.integrate(G1,(x,0,1)); fin=sp.integrate(sp.expand(G1)*(sp.log(1-x)-2*sp.log(x)),(x,0,1))/nrm
    print(blk,'coef/lowest',{m:str(rat(z*inv(k0)%P)) for m,z in co.items()},'density in x:',sp.factor(G1/nrm),'study - sharp constant:',sp.nsimplify(sp.simplify(fin)),'needed -19/12')
