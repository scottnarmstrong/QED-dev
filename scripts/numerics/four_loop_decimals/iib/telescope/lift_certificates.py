"""Certificates over Q(u) from the samples. Writes cert40.pkl."""
import sys; sys.dont_write_bytecode=True
import glob
import os
from ratrec import *
import pickle, time
from exact_forms import *
load=lambda tg:[x for f in sorted(glob.glob('samp_%s_[1-9].pkl'%tg)) for x in pickle.load(open(f,'rb'))]
sa=load('a');sb=load('b');keys=pickle.load(open('tele4.pkl','rb'))[0];P2=2305843009213693921
R=RR([x[0] for x in sa]);DR=(0,('oo',0,0));cert={};big=0;mxd=0;den=set()
def pol(c):
    r=Fr(0);v=Fr(1)
    for a in c:r=r+fr(a)*v;v=v*u
    return r
def one(get):
    global big,mxd
    x=R([get(r) for _,r in sa])
    if x is None:
        assert not any(get(r) for _,r in sb);return None
    n,d,m=liftpair(*x);big=max(big,m);mxd=max(mxd,x[0].degree(),x[1].degree())
    for uu,r in sb:                              # independent prime
        N=sum(int(c.numerator)*pow(int(c.denominator),-1,P2)*pow(uu,i,P2) for i,c in enumerate(n))%P2;D=sum(int(c)*pow(uu,i,P2) for i,c in enumerate(d))%P2
        assert (N-get(r)*D)%P2==0,'second prime'
    return pol(n)/pol(d)
t0=time.time()
for k in keys+['I']:
    cs={l:one(lambda r:r[k][0].get(l,0)) for l in keys};gs={g:one(lambda r:r[k][1].get(g,0)) for g in sorted({g for _,r in sa for g in r[k][1]}) if g!=DR}
    cert[k]=({l:x for l,x in cs.items() if x},{g:x for g,x in gs.items() if x})
print('lifted: C entries',sum(len(cert[k][0]) for k in keys),'g entries',sum(len(cert[k][1]) for k in keys),'integrand',len(cert['I'][0]),len(cert['I'][1]),'max degree',mxd,'largest integer',big,'both primes agree',round(time.time()-t0),'s',flush=True)
def defect(k):
    v=[Fr(0)]*16;c,g=cert[k]
    if k=='I':
        for i,x in enumerate(INT):v[i]=v[i]+x
    else:
        m=mon(k[1]);v[k[0]]=v[k[0]]+ds(m)
        for j,x in B[k[0]].items():v[j]=v[j]+m*x
    for l,x in c.items():v[l[0]]=v[l[0]]-x*mon(l[1])
    for (j,mk),x in g.items():
        m=mon(mk);v[j]=v[j]-x*m.diff('t')
        for i,a in A[j].items():v[i]=v[i]-x*m*a
    return v
INT=integrand();fac={}
for k in keys+['I']:
    assert not any(defect(k)),('identity fails',k)
print('all',len(keys),'relations and the read-out relation hold exactly over Q(u,t)',round(time.time()-t0),'s')
fc=lambda k:{str(f):e for f,e in k.factor()[1]}
for nm,ks in (('C',keys),('readout',['I'])):
    for q in (0,1):
        D={}
        for k in ks:
            for x in cert[k][q].values():
                for f,e in fc(x.d).items():D[f]=max(D.get(f,0),e)
        print(nm,('matrix','certificate')[q],'denominators',D)
pickle.dump({k:tuple({l:(str(x.n),str(x.d)) for l,x in y.items()} for y in v) for k,v in cert.items()},open('cert40.pkl','wb'))
