"""Lean targets (extracted text of the he6 branch) against my own trace projection, pointwise at random real momenta."""
import re,subprocess,sys,numpy as np
from eng import *
def show(f): return subprocess.run(['git','-C',__import__('os').environ['QED_ROOT'],'show','origin/he6:QED/ThreeLoopE/'+f],capture_output=True,text=True,check=True).stdout
def lst(txt,name):
    m=re.search(r'def '+name+r' *:[^\n]*:=\s*(\[.*?\])\s*\n\s*\n',txt,re.S); s=m.group(1)
    s=re.sub(r'\.ofNat (\d+)',r'\1',s); s=re.sub(r'\.negSucc (\d+)',lambda q:str(-int(q.group(1))-1),s)
    return eval(s,{'__builtins__':{}})
def target(p):
    t=show('SetECert%sp.lean'%p); n=p[0].lower()+p[1:]
    L=[]; i=0
    while 'def %spTarget_%d '%(n,i) in t: L+=lst(t,'%spTarget_%d'%(n,i)); i+=1
    rem=None
    for f in ('SetECtNum%s.lean'%p,'SetECtNum%sData.lean'%p):
        try: x=show(f)
        except Exception: continue
        if 'def ct%sRem '%p in x: rem=lst(x,'ct%sRem'%p)
    assert rem is not None and i>0
    return i,L,rem
ev=lambda T,D:sum(np.polyval(c[::-1],4.)*np.prod([(-D[i])**(-(l[i] if i<len(l) else 0)) for i in range(len(D))],axis=0) for l,c in T)
def mine(sk,ins,ks,M=1.):
    qs=[sl(P0+sum(r[i]*ks[i] for i in range(len(ks)))) for r in ROWS[sk]]; qd=[dot(q,q)-M*M for q in [P0+sum(r[i]*ks[i] for i in range(len(ks))) for r in ROWS[sk]]]
    L=len(ks); tot=0
    for m in 'VT':
        for c,t in words(sk,m,ins):
            v=0
            for idx in itertools.product(L4,repeat=L):
                pv=lambda:{'seen':set(),**dict(enumerate(idx))}
                if m=='V':
                    V=[chain(t,qs,pv(),mu,0,M) for mu in L4]; v=v+Tzero(V)/be-al/be*np.einsum('ab,nba->n',PP,V[0])/4
                else:
                    for mu in L4:
                        for n in (1,2,3):
                            if mu!=n: v=v+np.einsum('ab,nba->n',Tone(mu,n),chain(t,qs,pv(),mu,n,M))/be
            tot=tot+c*v/np.prod([qd[i]**e for i,e in enumerate(denpow(t,len(qd)))],axis=0)
    return tot.real
if __name__=='__main__':
    r=np.random.default_rng(1); ks=r.normal(size=(2,6,4)); ksq=lambda k:-dot(k,k)   # mostly plus square
    p=P0
    for sk,nm in (('a','F2a'),('b','F2b')):
        D=[ksq(ks[0]),ksq(ks[1]),ksq(p-ks[0])+1,ksq(p-ks[0]-ks[1])+1,(ksq(p-ks[1])+1 if sk=='a' else ksq(ks[0]+ks[1]))]
        for n,ins in ((0,()),(1,('1',))):
            i,T,rem=target(nm+'V%d'%n); le=(ev(T,D)+ev(rem,D))/48*D[0]*D[1]; me=mine(sk,ins,ks)
            print(nm,'V%d'%n,'blocks',i,'Lean*k1^2k2^2/48 / mine:',le/me, ' without Rem:',(ev(T,D)/48*D[0]*D[1]/me)[:2])
    k=ks[:1]; x=ksq(k[0]); y=ksq(p-k[0])+1; u=x-y
    c0=y*y*(-64*u*u+96*y-160*x); c1=y*(192*x*u+64*u*u+640*x); c2=128*y*u*u-192*y*y+1088*x*y-384*y-768*x*x-1920*x
    for c,ins in ((c0,()),(c1,('1',)),(c2,('1','1'))): print('one loop',ins,(c/y**4/48)/mine(1,ins,k))
