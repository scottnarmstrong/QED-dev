"""fhSharp against the scan representation hs.py, exact objects hx/hobj_true.pkl (Q(d) symbolic), class by class, before the outer mean, modulo w e = x(1-x)"""
from lean_h import *; import pickle; from flint import fmpq_poly
HP='../hx/hobj_%s.pkl'
def load(key,ins='true',mul=None):
    mul=mul or fmpq_poly([1])
    r={}
    for o,sn,sm in pickle.load(open(HP%ins,'rb'))[key]:
        sc=(fmpq_poly([fmpq(*map(int,(z.split('/')+['1'])[:2])) for z in sn]),fmpq_poly([fmpq(*map(int,(z.split('/')+['1'])[:2])) for z in sm]))
        for m,p in o.items():
            q={}
            for k,(n,dd) in p.items():
                f=lambda L:fmpq_poly([fmpq(*map(int,(z.split('/')+['1'])[:2])) for z in L]); a,b=f(n)*sc[0]*mul,f(dd)*sc[1]; g=a.gcd(b); a,b=a//g,b//g; assert b.degree()==0,('denominator in d',b)
                for i,c in enumerate((a/b[0]).coeffs()):
                    if c!=0: e=(k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7],i); q[e]=q.get(e,fmpq(0))+c
            r[m]=r.get(m,o0)+O.from_dict({e:c for e,c in q.items() if c!=0})
    return {m:red(P) for m,P in r.items() if red(P)!=0}
def cmp_(nm,H,L):
    ks=sorted(set(H)|set(L)); res={}
    for m in ks:
        a,b=H.get(m,o0),L.get(m,o0); res[''.join(m)]='equal' if a==b else 'DIFFERENT (%d of %d terms)'%(len(a-b),len(b))
    print('%-46s'%nm,'ALL EQUAL %d classes'%len(ks) if set(res.values())=={'equal'} else res,flush=True)
if __name__=='__main__':
    T=lean_terms(); A=total(T)
    cmp_('fhSharp = hs all',load('all'),A)
    cmp_('1 = hs bare',load('bare'),total(T,('1',)))
    cmp_('1 - A - B + AB = hs uv',load('uv'),total(T,('1','A','B','AB')))
    cmp_('without D, CD, AD, CAD = hs noD',load('noD'),total(T,[n for n in T if n not in('D','CD','AD','CAD')]))
    X_=load('noCD'); L_=total(T,[n for n in T if n not in ('CD','CE','CAD','CBE')]); cmp_('without CD, CAD, CE, CBE against hs noCD',X_,L_)
    df={m:X_.get(m,o0)-L_.get(m,o0) for m in X_}; print('   the difference (nested soft terms split differently):',{''.join(m):sorted({(int(e[4]),int(e[5])) for e in P.to_dict()}) for m,P in df.items() if P!=0})
    print('controls (must differ):'); m1_=fmpq_poly([-1,1])**2; cmp_('fhSharp against hs with wrong insertion, times (d-1)^2',load('all','half',m1_),{m:P*(d-1)**2 for m,P in A.items()}); cmp_('fhSharp against hs noC',load('noC'),A); cmp_('fhSharp without BE against hs all',load('all'),total(T,[n for n in T if n!='BE'])); cmp_('fhSharp against hs altA (A scaled by 8/7)',load('altA'),A)
