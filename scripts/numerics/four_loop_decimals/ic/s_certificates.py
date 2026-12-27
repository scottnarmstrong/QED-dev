"""Finds small certificates for the derivatives in K of the s-integrals; writes s_certificates.pkl."""
import sys
from kernel_closure import *
import kernel_relations as ker,itertools,pickle
from flint import nmod_mat,fmpq
NM={'1/y':'E','e6':'F','(n/r-1)/w':'N','s/yq':'Q','l(1/r-1/n)':'A','1':'1','JK':'JK','JL':'JL'}
BN=[n for n in names if n in NM]; ELS=['1/y','(n/r-1)/w','e6','s/yq','l(1/r-1/n)']
def red1(C,cs,x,full=False):
    """returns (coeffs on basis incl. zero-forms, certs)"""
    fl=[F[n] for n in BN]; zf=ker.ZERO(C); M=[]
    for pt in C.P:
        cols=[C.dcol(pt,c,e,'s') for c,e in cs]+[evalterms(C,pt,f) for f in zf]+[evalterms(C,pt,f) for f in fl]+[dterms(C,pt,F[x],'K') if x!='T' else evalterms(C,pt,Tterms(C))]
        for k in range(4): M.append([c[k] for c in cols])
    acc={}
    for i,(c,e) in enumerate(cs):
        for k,v in bad(C,[(1,c,e)],1).items(): acc.setdefault(k,{})[i]=v
    W=len(cs)+len(zf)+len(fl)+1
    for d in acc.values(): r=[0]*W; [r.__setitem__(i,v) for i,v in d.items()]; M.append(r)
    m=nmod_mat(len(M),W,[y for r in M for y in r],p); E,rk=m.rref(); c=0; o={}; lab=[('c',)+x_ for x_ in cs]+[('z',i) for i in range(len(zf))]+[('f',NM[n]) for n in BN]+['T']
    for i in range(rk):
        while int(E[i,c])==0: c+=1
        if c==W-1: return None
        if int(E[i,W-1]): o[lab[c]]=int(E[i,W-1])
        c+=1
    return o
def lab(t): 
    if t[0]=='c': return ['l','1/y','l/r','1/w'][t[1]]+'['+''.join(a+(str(b) if b!=1 else '') for a,b in t[2] if b)+']'
    return str(t[1]) if t[0]=='f' else 'Z%d'%t[1]
CF={}
def minimal(C,x,cs):
    """greedy removal of certificate columns"""
    o=red1(C,cs,x)
    if o is None: return None
    best=None; R=random.Random(1)
    for tr in range(25):
        cur=[c for c in cs if ('c',)+c in o] if tr==0 else list(cs)
        R.shuffle(cur); oo=red1(C,cur,x)
        cur=[c for c in cur if ('c',)+c in oo]
        i=0
        while i<len(cur):
            t=cur[:i]+cur[i+1:]; q=red1(C,t,x)
            if q is not None: cur=[c for c in t if ('c',)+c in q]; i=0
            else: i+=1
        if best is None or len(cur)<len(best): best=cur
    return best
if __name__=='__main__':
    C=Ctx(123456789123,987654321987,N=30); res={}
    for x in ELS+['T']:
        cand=[]
        for a in ((5,1,1,0),(6,1,2,0),(7,1,2,0),(3,1,1,1),(4,1,1,1),(6,1,1,1),(3,1,2,1),(4,1,2,1),(6,1,2,1),(4,2,1,1),(4,1,1,2),(4,1,2,2),(3,2,2,1)):
            cs=[(c,tuple(z for z in e if z[1])) for c,e in certs(*a)]
            # certificates without n-denominator too
            cs2=[(c,tuple(z for z in e if z[0]!='n')) for c,e in cs]
            for w in (cs2,cs):
                b=minimal(C,x,w) if red1(C,w,x) is not None else None
                if b is not None: cand.append(b)
        if not cand: print(x,'none'); continue
        b=min(cand,key=lambda b:(len(b),sum(abs(z[1]) for c,e in b for z in e))); res[x]=b; o=red1(C,b,x); print(x,len(b),' '.join(lab(t) for t in o),flush=True)
    pickle.dump(res,open('s_certificates.pkl','wb'))
