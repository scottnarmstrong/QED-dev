"""Writes NumSystem.lean (the first-order system).  Usage: write_system.py OUTFILE."""
import sys
from first_order_system import *
import textwrap,re
NM={'jk':'loopJ','e':'outE','n2':'outN2','n1':'outN1','nl':'outNl','u0':'outU0','u1':'outU1','v0':'outV0','v1':'outV1','f':'outF','ql':'outQl','xx':'outXx','q0':'outQ0','b0':'outB0','s':'outSg'}
I={f:i for i,f in enumerate(Fn)}
def L(e):
    s=str(sp.factor(e)).replace('**','^'); return re.sub(r'(?<=[\w)])([*/])(?=[\w(-])',r' \1 ',s).replace('^',' ^ ')
def wrap(s,ind): return '\n'.join(textwrap.wrap(s,98,initial_indent=' '*ind,subsequent_indent=' '*(ind+2),break_long_words=False,break_on_hyphens=False)).replace('~',' ')
CS={'1':'','j':' * (2 * log 2)','z':' * (7 * zeta3)'}
def inh(r): return ' + '.join(L(r[c])+CS[c] for c in ('1','j','z') if c in r) or '0'
def comb(r): return ' + '.join([L(r[f])+f' * y~{I[f]}' for f in Fn if f in r]+[L(r[c])+CS[c] for c in ('1','j','z') if c in r])
rows=',\n'.join(wrap(comb(R[f]),4) for f in Fn); mat=',\n'.join('    ![\n'+wrap(', '.join(L(R[f].get(g,sp.Integer(0))) for g in Fn),6)+']' for f in Fn).replace('![\n      ','![')
t=f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumBoundDefs
public import QED.Polylog.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Group I(c), decimals: the first-order system

The function `loopJ` and the fourteen outer functions satisfy a linear system of first order in `K`
with rational coefficients, and the dressed polarization is a combination of them with rational
coefficients. This file contains the statements, as definitions, and the matrix form of the system.
The statements are not proved here.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real QED.Polylog

namespace QED.FourLoop.DressedLoop.Num

noncomputable section

/-- The fifteen functions of the system, in the order `J, e, n2, n1, nl, u0, u1, v0, v1, f, ql, xx,
q0, b0, sg`. -/
def outer (K : ℝ) : Fin 15 → ℝ :=
{wrap('!['+', '.join(NM[f]+'~K' for f in Fn)+']',2)}

/-- The right side of the system, for the values `y` of the functions at `K`. -/
def sysRow (K : ℝ) (y : Fin 15 → ℝ) : Fin 15 → ℝ :=
  ![{rows.lstrip()}]

/-- The matrix of the system. -/
def sysMat (K : ℝ) : Fin 15 → Fin 15 → ℝ :=
  ![{mat.lstrip()}]

/-- The inhomogeneous term of the system. -/
def sysInh (K : ℝ) : Fin 15 → ℝ :=
{wrap('!['+', '.join(inh(R[f]) for f in Fn)+']',2)}

theorem sysRow_eq (K : ℝ) (y : Fin 15 → ℝ) (i : Fin 15) :
    sysRow K y i = ∑ j, sysMat K i j * y j + sysInh K i := by
  fin_cases i <;> simp [sysRow, sysMat, sysInh, Fin.sum_univ_succ] <;> ring

/-- **The first-order system** (scaffolding, not proved here). -/
def SystemStatement : Prop :=
  ∀ K : ℝ, 0 < K → ∀ i, HasDerivAt (fun x => outer x i) (sysRow K (outer K) i) K

/-- The combination of the fifteen functions that gives the dressed polarization, without the
multiple of `π ^ 2`. -/
def polRow (K : ℝ) (y : Fin 15 → ℝ) : ℝ :=
{wrap(comb(P),2)}

/-- The coefficient of `π ^ 2` in the dressed polarization. -/
def polPi (K : ℝ) (y : Fin 15 → ℝ) : ℝ := 2 / 3 * (y 0 - 1) / K + 1 / 9

/-- **The dressed polarization in terms of the system** (scaffolding, not proved here). -/
def PolarizationStatement : Prop :=
  ∀ K : ℝ, 0 < K → dressedPol K = polRow K (outer K) + π ^ 2 * polPi K (outer K)

/-- The functions divided by their order at `K = 0`: `(e - log 2) / K`, `y / K` for `n2, n1, nl, v0,
v1, f, b0, sg`, and the other functions unchanged. -/
def scaled (K : ℝ) (y : Fin 15 → ℝ) : Fin 15 → ℝ :=
{wrap('!['+', '.join(('(y~1 - log 2) / K' if f=='e' else f'y~{I[f]} / K' if f in('n2','n1','nl','v0','v1','f','b0','s') else f'y~{I[f]}') for f in Fn)+']',2)}

/-- **The start values** (scaffolding, not proved here): the scaled functions are bounded near
`K = 0`, and `u0` has the limit `7 ζ(3) / 2`. The system determines all other limits. -/
def StartStatement : Prop :=
  (∃ C, ∀ K ∈ Ioc (0 : ℝ) 1, ∀ i, |scaled K (outer K) i| ≤ C) ∧
    Tendsto outU0 (𝓝[>] 0) (𝓝 (7 / 2 * zeta3))

end

end QED.FourLoop.DressedLoop.Num

end
'''
open(sys.argv[1],'w').write(t); print(t.count('\n'),'lines, long:',[i+1 for i,l in enumerate(t.split('\n')) if len(l)>100])
