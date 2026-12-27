"""The linear system in integers (SysD of QED/Quadrature/ColumnEnd.lean). solve(rows, form) with rows = [(M, b, beta, delta)], M and delta over the unknowns, all
integers; form = (l, beta0, delta0): gives g, R, X, y, G, e and tests them exactly like boundRow and formTest. The inverse is only a proposal, the tests decide."""
import math
from flint import fmpz_mat,fmpq_mat,fmpq,fmpz
def comb(Ms,Ds,g,y,l):
    K=len(Ms); C=len(Ms[0]); return [abs((l[c]<<g)-sum(y[k]*Ms[k][c] for k in range(K)))+sum(abs(y[k])*Ds[k][c] for k in range(K)) for c in range(C)]
def bounds_(Ms,b,be,Ds,g,R):
    """fixed point of the bounds, as integers with a small reserve; None if it does not close"""
    K=len(Ms); C=len(Ms[0]); T=[comb(Ms,Ds,g,R[c],[int(d==c) for d in range(C)]) for c in range(C)]
    v=[abs(sum(R[c][k]*b[k] for k in range(K)))+sum(abs(R[c][k])*be[k] for k in range(K)) for c in range(C)]; X=[(x>>g)+1 for x in v]
    for _ in range(200):
        Y=[((v[c]+sum(T[c][d]*X[d] for d in range(C)))>>g)+1 for c in range(C)]
        if Y==X: break
        X=[y+(y>>10)+1 if y>x else x for x,y in zip(X,Y)]
        if max(X)>1<<2000: return None
    ok=all(v[c]+sum(T[c][d]*X[d] for d in range(C))<=X[c]<<g and sum(T[c][d]*X[d] for d in range(C))<X[c]<<g for c in range(C)); return X if ok else None
def rnd(x,g): n,d=int(x.p)<<g,int(x.q); return (2*n+d)//(2*d)
def solve(rows,form,g,G):
    Ms=[r[0] for r in rows]; b=[r[1] for r in rows]; be=[r[2] for r in rows]; Ds=[r[3] for r in rows]; C=len(Ms[0]); K=len(Ms); assert K==C
    inv=fmpq_mat(fmpz_mat(Ms)).inv(); R=[[rnd(inv[c,k],g) for k in range(K)] for c in range(C)]; X=bounds_(Ms,b,be,Ds,g,R)
    if X is None: return None
    l,b0,d0=form; yq=fmpq_mat(1,C,[fmpq(x) for x in l])*inv; y=[rnd(yq[0,k],G) for k in range(K)]; T=comb(Ms,Ds,G,y,l)
    e=sum(abs(y[k])*be[k] for k in range(K))+(b0<<G)+sum((T[c]+(d0[c]<<G))*X[c] for c in range(C)); return dict(g=g,R=R,X=X,G=G,y=y,e=e,val=sum(y[k]*b[k] for k in range(K)))
HD="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ColumnEnd

/-!
# The linear system for the coefficients of the columns

`sysData` are the equations for the coefficients, with an approximate inverse and the bounds. The
kernel tests the bounds, and the value of the linear form for the integral.
-/

@[expose] public section

open QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num

"""
def lean(rows,form,S):
    """text of the Lean file; the lists M and delta have one list for each unknown"""
    import textwrap
    C=len(rows[0][0]); w=lambda s,i='  ': '\n'.join(textwrap.wrap(s,98,initial_indent=i,subsequent_indent=i,break_long_words=False,break_on_hyphens=False))
    def num(x):   # numbers with more than 90 digits in two parts, for the length of the lines
        a,b=divmod(abs(x),10**60); return str(x) if abs(x)<10**90 else ('(' if x>0 else '-(')+'%d * 10 ^ 60 + %d)'%(a,b)
    L=lambda x: '['+', '.join(map(num,x))+']'; LL=lambda x: '['+', '.join(L(y) for y in x)+']'
    tr=lambda j: [[r[j][c] for r in rows] for c in range(C)]
    s=HD; s+='/-- The equations, the approximate inverse and the bounds. -/\ndef sysData : SysD where\n  K := %d\n  C := %d\n'%(len(rows),C)
    for nm,v in (('M',LL(tr(0))),('b',L([r[1] for r in rows])),('β',L([r[2] for r in rows])),('δ',LL(tr(3))),('g',str(S['g'])),('R',LL(S['R'])),('X',L(S['X']))): s+='  %s :=\n%s\n'%(nm,w(v,'    '))
    for nm,ty,doc,v in (('formRow','List ℤ','The combination of the equations for the integral.',L(S['y'])),('formCoef','List ℤ','The coefficients of the integral.',L(form[0])),
        ('formDelta','List ℕ','The errors of the coefficients of the integral.',L(form[2])),('formErr','ℕ','The error of the integral.',num(S['e']))): s+='\n/-- %s -/\ndef %s : %s :=\n%s\n'%(doc,nm,ty,w(v))
    s+='\ntheorem sysData_bound : QED.Quadrature.ComplexPanel.allN sysData.C sysData.boundRow = true := by\n  decide +kernel\n'
    s+='\ntheorem sysData_form :\n    sysData.formTest %d formRow formCoef %d formDelta formErr = true := by\n  decide +kernel\n'%(S['G'],form[1])
    return s+'\nend QED.FourLoop.SetThree.Num\nend\n'
