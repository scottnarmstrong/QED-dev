#!/usr/bin/env python3
"""matrix.py: writes FunctionMatrix.lean of both rows from work/ASmat.lean, BSmat.lean; compares the text with row/trial/changes.json"""
import json,re
from fractions import Fraction as Fr
from conf import *; W=T; T=WORK
J=json.load(open(V+'changes.json'))
HD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCore
meta import QED.FourLoop.GroupV.Rows.MatrixText

/-!
# The functions of the row for `%s`: numbers

The %d functions `H j` of this row are combinations `H j = ∑ i, S j i * G i` of the 358 functions
`G i` of the path (`pathFunctionList`), with polynomials `S j i` in `t` over the rational numbers.
The text contains one word for each `j`. Its entries `i/d:p` say that `S j i` is the polynomial with
the coefficients `p`, the lowest power first, divided by `d` (`stored_matrix`, in
`QED.FourLoop.GroupV.Rows.MatrixText`). %s

`functionMatrix` is the list of the rows; `storedMatrix %d 358 functionMatrix` is the matrix `S`
(`QED.FourLoop.GroupV.Rows.StoredMatrix`). `isChange` proves that the system of the row follows from
the equations along the path by this change of functions.
-/

@[expose] public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.%s

stored_matrix functionMatrix columns 358 "%s"

end QED.FourLoop.GroupV.SetThree.%s
'''
HD=HD.replace('SetThree',NS).replace('358',str(NF))
for A,ns,N,rg in (('A','RowBelow',ROWS['below']['N'],'0 < t < 1'),('B','RowAbove',ROWS['above']['N'],'t > 1')):
    s=re.search(r'theta_mat l columns %d "([^"]*)"'%NF,open(T+A+'Smat.lean').read())[1]; rows=s.split('\n'); S=J[ROWS['below' if A=='A' else 'above']['sub']]['S']; assert len(rows)==N==len(S); n1=n2=0
    for r,q in zip(rows,S):
        es=[re.fullmatch(r'(\d+)/(\d+):([-\d,]+)',e).groups() for e in r.split(';')]; one=len(es)==1; n1+=one; n2+=len(es)
        a={int(i):[Fr(int(x),int(d)) for x in p.split(',')] for i,d,p in es}; b={int(i):[Fr(x) for x in p] for i,p in q.items()}; assert a==b and list(a)==sorted(a)
    print(ns,N,'rows',n1,'with one entry',n2,'entries, equal to changes.json; degree',max(e.split(':')[1].count(',') for r in rows for e in r.split(';')))
    note='In %d rows there is only one entry.'%n1
    open(W+ns+'/FunctionMatrix.lean','w').write(HD%(rg,N,note,N,ns,s,ns))
