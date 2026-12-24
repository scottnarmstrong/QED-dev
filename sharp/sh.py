"""Core for the sharp-damping study: engine families from label tables, exact U^(-d/2) series, block data."""
import os,sys,random,itertools,subprocess
import forest
from forest import *
from objs import *
DIMD=int(os.environ.get('DIMD','987654321')); DD=DIMD%P; HD=(DIMD-4)*inv(2)%P
SEGNU={}
def npow(x,q):
    i0=inv(x[0]); a=[z*i0%P for z in x]; r=[1]+[0]*(K-1)
    for n in range(1,K): r[n]=inv(n)*sum((q*j-(n-j))*a[j]*r[n-j] for j in range(1,n+1))%P
    return r
forest.npow=npow; forest.HD=HD
import inspect
_s=inspect.getsource(forest.raw); assert 'smul(c,spow(dd,-2))' in _s
exec(_s.replace('smul(c,spow(dd,-2))','smul(smul(c,spow(dd,-2)),npow(dd,-HD))'),forest.__dict__); raw=forest.raw
class LFam(Fam):
    """engine family from an exact label table, given parent powers; tad: tadpole line g (nu 3)"""
    def __init__(s,name,N,V,m2,nu,tad=None):
        s.x=name; s.d=DIMD; s.V=[list(v) for v in V]; s.V=[[-z for z in v] if v[3]==-1 else v for v in s.V]; s.m2=list(m2); nu=list(nu); T=[]
        if tad is not None: nu[tad]=3
        for l,c in N:
            v=ev(c,DIMD)*(-1)**(sum(l)%2)%P; l=list(l)
            if tad is not None: assert l[tad]==0; l[tad]=3
            a=[nu[i]-l[i] for i in range(9)]; assert min(a)>=0,(name,l,nu)
            if v: T.append((a,v))
        s.nu=nu; s.pr=(s.V,s.m2,nu,T); s.F=dict(name=name); s.L=[i for i in range(9) if nu[i]>0]; s.memo={}; s.cache={}
        s.p=subprocess.Popen(['./eng4','1'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        q=' '.join(str(z) for r in s.V for z in r)+'\n'+' '.join(map(str,s.m2))+'\n'+' '.join(map(str,nu))+'\n%d %d\n'%(DD,len(T))
        q+='\n'.join(' '.join(map(str,a))+' '+str(c) for a,c in T)+'\n'; s.p.stdin.write(q)
SE=dict(j=dict(A=(2,5)),g=dict(A=(2,5)),b=dict(A=(2,6)),e=dict(B=(1,4)),h=dict(A=(1,4),B=(2,5))); SE['2b']=dict(A=(1,4))
def nuof(N): return [max(0,max(l[i] for l,_ in N)) for i in range(9)]
def reduced(x,A,kind='p',shift=0):
    """tables of the insertion and of the graph for block A of x, geometry with a tadpole on the photon of A"""
    V,m2=geo(x); tk=tokens(x); g,e=A; ins,gr=contract(tk,A); el={t for t in gr if not isinstance(t,str)}; ph={int(t[1:]) for t in gr if isinstance(t,str)}
    V2,mm2=geom9({l:(V[l] if V[l][3]>=0 else [-z for z in V[l]],m2[l]) for l in sorted(el|ph)},tuple(sorted(ph))); return numer(kind,ins,V2,mm2),numer(kind,gr,V2,mm2),V2,mm2
def lift(nm,N,V,mm,nu):
    """LFam with tadpoles (nu 3) on all loops absent from nu; t-factor: multiply by prod al_t^2"""
    nu=list(nu); tads=[i for i in range(3) if nu[i]==0]; N=[(tuple(3 if i in tads else z for i,z in enumerate(l)),[z*(-1)**(len(tads)%2) for z in cc]) for l,cc in N]
    for t in tads: nu[t]=3
    f=LFam(nm,N,V,mm,nu); f.tads=tads; return f
def triple(x,A,kind='p',nu=None):
    V,m2=geo(x); N=numer(kind,tokens(x),V,m2); nu=nu or nuof(N); I,G,V2,mm=reduced(x,A,kind); n2=[0 if i in A else v for i,v in enumerate(nu)]
    return lift(x,N,V,m2,nu),lift(x+'I',I,V2,mm,n2),lift(x+'G',G,V2,mm,n2)
