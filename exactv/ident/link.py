"""small terms shared between the families: f3g / f3b / f3i data, up to renaming of atoms, a sign character and a constant"""
import json,itertools
from fractions import Fraction as Fr
J={f:json.load(open('../at/%s.json'%f)) for f in ('f3g','f3b','f3i')}
def term(f,n):
    j=J[f]; t=next(t for t in j['terms'] if t['name']==n); return [(tuple(j['atomnames'][i] for i,k in m),tuple(k for i,k in m),tuple(c)) for c,m in t['num']]
def dic(T,mp): return {tuple(sorted((mp[a],k) for a,k in zip(n,e))):c for n,e,c in T}
def link(fa,na,fb,nb):
    A,B=term(fa,na),term(fb,nb); xa=sorted({a for n,_,_ in A for a in n}); xb=sorted({a for n,_,_ in B for a in n}); hits=[]
    if len(xa)!=len(xb) or len(A)!=len(B): return print(fa,na,fb,nb,'sizes differ',len(A),len(B),len(xa),len(xb))
    DB=dic(B,{b:b for b in xb})
    sig=lambda T,a:sorted(tuple(e for m,e in zip(n,k) if m==a) for n,k,_ in T)
    cand=[[b for b in xb if sig(B,b)==sig(A,a)] for a in xa]
    for pm in itertools.product(*cand):
        if len(set(pm))<len(pm): continue
        DA=dic(A,dict(zip(xa,pm)))
        if DA.keys()!=DB.keys(): continue
        k0=next(iter(DB)); i=next(i for i,c in enumerate(DA[k0]) if c); lam=Fr(DB[k0][i],DA[k0][i]) if i<len(DB[k0]) else Fr(0)
        for sg in itertools.product((0,1),repeat=len(xb)):
            sd=dict(zip(xb,sg))
            for l in (lam,-lam):
                if all(tuple(l*(-1)**sum(sd[a]*e for a,e in k)*c for c in DA[k])==DB[k] for k in DB): hits.append((dict(zip(xa,pm)),[b for b in xb if sd[b]],str(l))); break
            else: continue
            break
        if hits: break
    print(fa,na,'=',fb,nb,':',hits[:1] or 'NO',flush=True)
for a in (('f3g','D','f3b','D'),('f3g','AD','f3b','AD'),('f3g','P','f3b','P'),('f3g','PA','f3b','PA'),('f3g','A:os','f3b','A:os'),('f3g','A:fw','f3b','A:fw'),('f3g','A','f3b','A'),('f3i','P','f3b','P'),('f3i','PA','f3b','BA'),('f3i','A','f3b','B')): link(*a)
