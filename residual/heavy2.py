import sympy as sp, mpmath as mp, random
from heavy import tr,d
mp.mp.dps=60
I=sp.I
DOT={('a','a'):{'a':1},('b','b'):{'b':1},('c','c'):{'c':1},('a','b'):{'a':.5,'b':.5,'c':-.5},('a','c'):{'b':.5,'a':-.5,'c':-.5},('b','c'):{'b':.5,'c':.5,'a':-.5}}
H=sp.Rational(1,2)
def poly(dots):
    out={(0,0,0):sp.Integer(1)}
    for p in dots:
        n={}
        for e,v in out.items():
            for q,w in DOT[p].items():
                f=tuple(e[i]+(q=='abc'[i]) for i in range(3)); n[f]=n.get(f,0)+v*sp.nsimplify(w)
        out=n
    return out
def contract(coef,toks,den,out):
    """den=(a0,am,b0,c0,cm)"""
    for k,v in tr(tuple(toks)).items():
        for e,w in poly(k).items():
            key=(den[0]-e[0],den[1],den[2]-e[1],den[3]-e[2],den[4]); out[key]=sp.expand(out.get(key,0)+coef*v*w)
# term=(coef,tokens,den); photon heavy flags (h1,h2)
def D(v,h,n):   # photon power n on momentum v ('a' or 'c')
    r=[0]*5; r[{('a',0):0,('a',1):1,('c',0):3,('c',1):4}[(v,h)]]=n; return r
def E(v,n):
    r=[0]*5; r[{'a':0,'b':2,'c':3}[v]]=n; return r
ad=lambda *x:tuple(map(sum,zip(*x)))
def prod(parts):   # parts: list of alternatives [(coef,toks,den)]
    out=[(sp.Integer(1),[],(0,)*5)]
    for P in parts: out=[(c*c2,t+t2,ad(e,e2)) for c,t,e in out for c2,t2,e2 in P]
    return out
g=lambda n:[(1,[n],(0,)*5)]
S=lambda v:[(-I,[v],E(v,1))]
M=lambda v:[(1,[],E(v,1))]
R=99
def dS(v): return [(-I,[R],E(v,1)),(2*I,[v,('dot',v)],E(v,2))]   # d/dp_rho S(v+p); contracted with gamma^rho in front
def graph(kind):
    if kind=='1': return ['a'],[1,1],[1]
    if kind=='R': return ['a','b','a'],[1,2,2,1],2
    if kind=='X': return ['a','b','c'],[1,2,1,2],2
def build(kind,hs,what):
    el,vs,_=graph(kind); n=1 if kind=='1' else 2; sg=(-1)**n
    ph=[(1,[],D('a',hs[0],1))]+([(1,[],D('c',hs[1],1))] if n==2 else [])
    den0=ad(*[x[2] for x in ph]); out={}
    def string(ls):
        P=[]
        for i,v in enumerate(vs):
            P.append(g(v))
            if i<len(ls): P.append(ls[i])
        return prod(P)
    def acc(ls,pref,front,dn): 
        for c,t,e in string(ls): contract(pref*c,front+t,ad(e,dn),out)
    if what=='Q':
        for j in range(len(el)): acc([M(v) if i==j else S(v) for i,v in enumerate(el)],-sg,[],den0)
    if what[0]=='V':
        js=range(len(el)) if what=='V' else [int(what[1])]
        for j in js:
            ls=[S(v) if i!=j else [(-1,[v,R,v],E(v,2))] for i,v in enumerate(el)]
            acc(ls,sp.Integer(sg)/d,[R],den0)
    if what=='W':
        pf=-sp.Integer(sg)/(I*d)
        # photon 1 = p-a : d_rho D = 2 a_rho/(..)^2 -> gamma^rho -> aslash
        acc([S(v) for v in el],2*pf,['a'],ad(den0,D('a',hs[0],1)))
        if kind=='X':   # c = b+p-a
            acc([S('a'),S('b'),[(-I,[R],E('c',1))]],pf,[R],den0)
            acc([S('a'),S('b'),[(2*I,['c'],E('c',2))]],pf,['c'],den0)
    return {k:v for k,v in out.items() if sp.expand(v)!=0}
# ---- integrals, numeric d (mp)
from functools import lru_cache
def pf1(x0,xm):  # 1/(x^x0 (x+1)^xm) -> list (c,massive?,power)
    if xm<=0: return [(mp.mpf(1),0,x0)] if xm==0 else None
    if x0<=0:
        return [(mp.binomial(-x0,j)*(-1)**(-x0-j),1,xm-j) for j in range(-x0+1)]
    out=[]
    for i in range(x0): out.append(((-1)**i*mp.binomial(xm+i-1,i),0,x0-i))
    for i in range(xm): out.append(((-1)**x0*mp.binomial(x0+i-1,i),1,xm-i))
    return out
G=mp.gamma; rG=mp.rgamma
def I1(a0,am,dv):
    return G(dv/2-a0)*G(a0+am-dv/2)*rG(dv/2)*rG(am) if am>0 else mp.mpf(0)
def one(a,b,c,dv): # a massive
    if a<=0 or b<=0 or c<=0: return mp.mpf(0)
    return G(dv/2-b)*G(dv/2-c)*G(b+c-dv/2)*G(a+b+c-dv)*rG(a)*rG(b)*rG(c)*rG(dv/2)
def two(a,c,b,dv): # a,c massive, b massless
    if a<=0 or c<=0: # polynomial in the massive line -> scaleless unless other
        return mp.mpf(0)
    return G(a+b-dv/2)*G(c+b-dv/2)*G(dv/2-b)*G(a+b+c-dv)*rG(a)*rG(c)*rG(dv/2)*rG(a+c+2*b-dv)
def val(ex,dv,n):
    s=mp.mpc(0)
    for (a0,am,b0,c0,cm),v in ex.items():
        cv=complex(0); vv=sp.lambdify(d,v,'mpmath')(dv)
        if n==1: s+=vv*I1(a0,am,dv); continue
        t=mp.mpf(0)
        for x,ma,pa in pf1(a0,am):
            for y,mc,pc in pf1(c0,cm):
                if ma and mc: t+=x*y*two(pa,pc,b0,dv)
                elif ma: t+=x*y*one(pa,b0,pc,dv)
                elif mc: t+=x*y*one(pc,b0,pa,dv)
        s+=vv*t
    return s
EX={}
for w in ('V','W','Q'):
    EX['1',(1,),w]=build('1',(1,),w)
    for k in 'RX':
        for h in ((1,1),(1,0),(0,1)): EX[k,h,w]=build(k,h,w)
def heavy(dv):
    o={}
    for w in 'VWQ':
        o[w+'1']=-val(EX['1',(1,),w],dv,1)
        for h in ((1,1),(1,0),(0,1)):
            o[w+'2',h]=sum(val(EX[k,h,w],dv,2) for k in 'RX')*(1 if h==(1,1) else -1)
        o[w+'2']=sum(o[w+'2',h] for h in ((1,1),(1,0),(0,1)))
    return o
if __name__=='__main__':
    for dv in (mp.mpf('3.7183'),mp.mpf('4.3141')+mp.mpf('.2')*1j,mp.mpf('5.137')):
        o=heavy(dv); print('d=',mp.nstr(dv,8))
        print('  V1',mp.nstr(o['V1'],15),'V1-W1',mp.nstr(o['V1']-o['W1'],3),'Q1',mp.nstr(o['Q1'],12))
        for h in ((1,1),(1,0),(0,1)): print('  ',h,'V2',mp.nstr(o['V2',h],15),'W2',mp.nstr(o['W2',h],15),'diff',mp.nstr(o['V2',h]-o['W2',h],3))
        print('   per graph R,X V-W (sum of photon weights)',[mp.nstr(sum((1 if h==(1,1) else -1)*(val(EX[k,h,'V'],dv,2)-val(EX[k,h,'W'],dv,2)) for h in ((1,1),(1,0),(0,1))),3) for k in 'RX'])
