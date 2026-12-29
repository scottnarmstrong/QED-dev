"""rownum.py: Numbers.lean, PathBounds.lean and Bounds.lean of both rows (from gennum.py, genrepo_num.py and the last part of genrepo_end.py).
Reads changes.json, leg_*.pkl, sys_*.json and the bounds of the path functions (list of [number, description, class, bound, ...])."""
import re,textwrap
from math import ceil,gcd
from conf import *; from legs import system; import joint as jt
E,Z,DIG=C['error_exponent'],C['bound_exponent'],C['digits_of_the_sum']; ch=json.load(open(V+'changes.json')); B={}; up=lambda x:ceil(x)
for a in json.load(open(C['bounds'])): B[a[0]]=(a[3],int(a[2]=='edge'),{'shell':0,'edge':0,'num':1,'square':2}[a[2]])      # power of t in the bound for t > 1; an unknown class stops here
assert sorted(B)==list(range(NF))
def rows(sub):
    out=[]
    for r in ch[sub]['S']:
        w=[]
        for i,c in sorted(r.items(),key=lambda x:int(x[0])):
            c=[Fr(x) for x in c]; d=1
            for x in c: d=d*x.denominator//gcd(d,x.denominator)
            w.append((int(i),d,[int(x*d) for x in c]))
        out.append(w)
    return out
def hom(u,v,p):
    s=0
    for k in range(len(p)-1,-1,-1): s=abs(p[k])*v**(len(p)-k)+u*s
    return s
def term(g,u,v,m,e):
    b=B[e[0]][0]; n=B[e[0]][g]; return m*hom(u,v,e[2])*b*u**n//(e[1]*v**len(e[2])*v**n)+1
def errQ(b): return Fr(1,2**b['P'])*Fr(b['n'],b['h']*b['Q']**b['D']*b['R'])*sum((Fr(2*t,b['s0']+2*k-2*b['a0']-2)**t if t else 1)*2**e for t,(k,e) in enumerate(b['es']))
def farErrQ(b,A=0): return Fr(1,2**b['P'])*Fr(b['n'],b['h']*b['Q']**b['D'])*Fr(b['Q'],b['R'])**(1-A)*sum((Fr(2*t,b['s0']+2*(k+A)-2*b['a0']-2)**t if t else 1)*2**e for t,(k,e) in enumerate(b['es']))
def row(k):
    r=ROWS[k]; sub,legs,P=r['sub'],r['legs'],r['P']; far=k=='above'; S0=system(sub); N=S0['N']; L=[pickle.load(open(V+'leg_%s.pkl'%x,'rb')) for x in legs]; S=rows(sub); m=2**Z; K=len(legs)
    as_=list(L[-1]['blocks'][0]['a']) if far else []; bs=[]; eps=[]; dl=[0]
    if not far: assert all(x[2][0]==0 for q in S for x in q if B[x[0]][1]); S1=[[(i,d,c[1:] if B[i][1] else c) for i,d,c in q] for q in S]
    else: S1=S; assert all(B[x[0]][2]<=as_[j] and len(x[2])==1 for j,q in enumerate(S) for x in q)
    ends=[]
    for a in range(K):
        last=far and a==K-1; bl=[rl.leg_data(S0,b,last) for b in L[a]['blocks']]; eps.append(up(sum(map(farErrQ if last else errQ,bl))*2**E))
        u,v=(1,1) if last else (P[a+1].numerator,P[a+1].denominator); ends.append((u,v))
        if not far: bs.append([sum(m*hom(u,v,x[2])*B[x[0]][0]//(x[1]*v**len(x[2]))+1 for x in q) for q in S1])      # the power of t is in the bound
        else: bs.append([sum(term(2,u,v,m,x) for x in q) for q in S1])
    for a in range(1,K):
        e=jt.ends(S0,L[a-1],L[a]); h=[int(b) for _,b in e['hs']]; bn=[Fr(b,m)*(P[a]**as_[j] if far and a==K-1 else 1) for j,b in enumerate(bs[a])]; dl.append(up(sum(x*y for x,y in zip(h,bn))*Fr(2**E,2**e['P'])))
    tot=sum((Fr(eps[a],2**E)*Fr(sum(bs[a]),m)*(P[a+1]-P[a]) for a in range(K-1 if far else K)),Fr(0))
    if far: tot+=Fr(eps[-1],2**E)*Fr(sum(bs[-1]),m)/P[-1]
    tot+=Fr(sum(dl),2**E); print(r['dir'],'legs',K,'all errors %.2e'%tot)
    return dict(r=r,far=far,N=N,K=K,bs=bs,as_=as_,eps=eps,dl=dl,pts=[(p.numerator,p.denominator) if p else (0,Q0(L)) for p in P],ends=ends,tot=tot)
def Q0(L): return L[0]['blocks'][0]['Q']      # zero is stored with the denominator of its leg
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
def wrap(l): return '['+'\n'.join(textwrap.wrap(', '.join(map(str,l)),width=96,break_long_words=False,subsequent_indent='  '))+']'
def gen(x):
    sub=x['r']['dir']; name='t > 1' if x['far'] else '0 < t < 1'; n,L,bss,pts,eps,dl,as_=x['N'],x['K'],x['bs'],x['pts'],x['eps'],x['dl'],x['as_']
    o=HEAD+'''public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# The numbers of the row for `%s`

This row computes %d functions along %d legs. The file contains its points, the bounds of the
functions on every leg, the exponents in the bounds of the functions on a leg to infinity, the
bounds of the residuals and the bounds of the errors at the points. A program has computed these
numbers; the tests of the legs, of the ends and of the sum of the errors check them. The theorem
on the row takes them from here.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.%s.%s

'''%(name,n,L,NS,sub)
    for i,l in enumerate(bss):
        assert len(l)==n,(i,len(l),n)
        o+='/-- The bounds of the functions on leg %d, times `2 ^ boundExponent`. -/\ndef functionBounds%d : List ℕ :=\n  %s\n\n'%(i,i,wrap(l))
    o+='/-- The bounds of the functions on every leg, times `2 ^ boundExponent`. -/\ndef functionBounds : List (List ℕ) :=\n  %s\n\n'%wrap(['functionBounds%d'%i for i in range(L)])
    far=len(as_)
    o+=('/-- The exponents in the bounds of the functions on the last leg. -/' if far else '/-- The exponents in the bounds of the functions on a leg to infinity. This row has no such\nleg, so the list is empty. -/')+'\ndef farExponents : List ℤ :=\n  %s\n\n'%wrap(as_)
    o+='/-- The bounds of the residuals on every leg, times `2 ^ errorExponent`. -/\ndef residualBounds : List ℕ :=\n  %s\n\n'%wrap(eps)
    o+='/-- The bounds of the errors at the points, times `2 ^ errorExponent`. -/\ndef pointErrors : List ℕ :=\n  %s\n\n'%wrap(dl)
    o+='/-- The binary exponent of the errors. -/\ndef errorExponent : ℕ := %s\n\n/-- The binary exponent of the bounds of the functions. -/\ndef boundExponent : ℕ := %s\n\n'%(E,Z)
    o+='/-- The points where the legs begin%s, as pairs of a numerator\nand a denominator. -/\ndef points : List (ℕ × ℕ) :=\n  %s\n\nend QED.FourLoop.GroupV.%s.%s\n'%('' if far else ', and the end of the last leg',wrap(pts),NS,sub)
    open(T+sub+'/Numbers.lean','w').write(o); print(sub,n,L,len(pts),max(map(len,o.split('\n'))))
if __name__=='__main__':
    for k in ('above','below'): gen(row(k))
