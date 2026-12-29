#!/usr/bin/env python3
"""system.py: writes '''+NS+'''/PathSystem.lean of wt/fl-v3-change from row/trial/sys_F.json"""
from conf import *; W=T
F=read_system('F'); nent=sum(len(c['ent']) for c in F['cols'])
t='\n'.join(';'.join([','.join(c['e'][0])]+['%d:%s'%(i,','.join(p[0])) for i,p in c['ent']]) for c in F['cols'])
HD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCore
meta import QED.FourLoop.GroupV.Rows.StoredText

/-!
# The equations along the path of '''+NAME+''': numbers

The '''+str(NF)+''' functions `G i` of the path, `i` counted from zero in the order of `pathFunctionList`,
satisfy `e i * dG i/dt = ∑ j, m i j * G j` with polynomials `e i` and `m i j` in `t = 1 - z` with
integer coefficients. The column `j` of the text contains `e j` and then, for each `i` for which
`m i j` is not zero, the number `i` with the coefficients of `m i j`. All '''+str(nent)+''' entries are written
in decimal digits, the coefficient of the lowest power first, and `stored_columns`
(`QED.FourLoop.GroupV.Rows.StoredText`) reads them.

`pathSystem.all` is the list of the columns, `pathSystem.tree` is the same as a tree, for a fast
access to one column. `QED.FourLoop.GroupV.'''+NS+'''.PathEquations` defines `e` and `m` from it. That
the functions satisfy the equations is proved from the tables of the path; the rows of the value use
the same equations.
-/

@[expose] public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.'''+NS+'''

'''
open(W+'PathSystem.lean','w').write(HD+'stored_columns pathSystem "'+t+'"\n\nend QED.FourLoop.GroupV.'+NS+'\n')
