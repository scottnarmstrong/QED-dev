"""Writes Num/SystemData.lean; argument: output directory."""
import textwrap,sys; from pbase import *
OUT=sys.argv[1]; wrap=lambda s,i=2: '\n'.join(textwrap.wrap(s,98,initial_indent=' '*i,subsequent_indent=' '*(i+2)))
t='''/-
Released under Apache 2.0.
-/
module

public import Mathlib.Data.Int.Notation

/-!
# The system of thirty functions in the variable `y`: the data

The square is `s = y ^ 2 / (1 - y)` with `0 < y < 1`. `systemDen` and `systemNum` are the
coefficients of the linear system for the derivatives in `y`, as integer polynomials over one common
denominator, lowest coefficient first. The functions 0 to 28 are the combinations of the masters,
multiplied by polynomials in `y`; the function 29 is a multiple of the primitive of the integrand.
The lists are written by a script.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-- The common denominator of the system, with zeros up to the length of the numerators. -/
def systemDen : List ℤ :=
'''+wrap(str(pad(Dl,Nl)))+'\n'
for i in range(n): t+=f'\n/-- The numerators of the equation of the function {i}. -/\ndef systemRow{i} : List (List ℤ) :=\n'+wrap('['+', '.join(str(Nl.get((i,j),[])) for j in range(n))+']')+'\n'
t+='\n/-- The numerators of the system. -/\ndef systemNum : List (List (List ℤ)) :=\n'+wrap('['+', '.join(f'systemRow{i}' for i in range(n))+']')+'\n\nend\n\nend QED.FourLoop.QuenchedLoop.Num\n\nend\n'
open(OUT+'/SystemData.lean','w').write(t); print('SystemData',len(t),t.count('\n'),'lines, longest',max(map(len,t.split('\n'))))
