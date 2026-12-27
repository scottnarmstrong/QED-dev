"""Writes SetFourA/Num/TailTable.lean: the twelve numerators `numer` of QED/TotalProof/LblRemNum.lean
as lists of terms in 1 - A, 1 - B, z, w, t, Q1, Q2. Lean checks each list by `ring`.

usage: write_tail_table.py OUTPUT_FILE"""
import sys
import sympy as sp
from repository import ROOT

A, B, z, w, t, x, y, Ab, Bb = sp.symbols('A B z w t x y Ab Bb')
source = (ROOT / 'QED/TotalProof/LblRemNum.lean').read_text()


def numerator(i):
    start = source.index(':=', source.index('def num%d ' % i)) + 2
    text = source[start:source.index('/--', start)].replace('Q₁', 'x').replace('Q₂', 'y').replace('^', '**')
    return sp.Poly(eval(' '.join(text.split())), A, B, z, w, t, x, y)


def table(i):
    p = sp.Poly(numerator(i).as_expr().subs({A: 1 - Ab, B: 1 - Bb}, simultaneous=True).expand(),
                Ab, Bb, z, w, t, x, y)
    return ['(%s)' % ', '.join(map(str, (int(c),) + tuple(m))) for m, c in p.terms()]


o = '''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The numerators of the electron kernels as tables

The twelve numerators `numer` are polynomials in `1 - A`, `1 - B`, `z`, `w`, `t`, `Q₁`, `Q₂`. In
these variables each of them is a list of terms with integer coefficients (`numerTable`), and
`numer_eq_value` says that the list has the right value. The lists were made by a script; Lean
checks them by `ring`. Norms and parities of the numerators can then be computed.
-/

@[expose] public section

open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num.Tail

/-- A term: the coefficient and the exponents of `1 - A`, `1 - B`, `z`, `w`, `t`, `Q₁`, `Q₂`. -/
abbrev Term := ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The value of a list of terms. -/
def value : List Term → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _, _, _, _ => 0
  | (c, i, j, g, h, k, d, e) :: l, a, b, z, w, t, x, y =>
    c * a ^ i * b ^ j * z ^ g * w ^ h * t ^ k * x ^ d * y ^ e + value l a b z w t x y

theorem value_append (l l' : List Term) (a b z w t x y : ℝ) :
    value (l ++ l') a b z w t x y = value l a b z w t x y + value l' a b z w t x y := by
  induction l with
  | nil => simp [value]
  | cons m l ih =>
    obtain ⟨c, i, j, g, h, k, d, e⟩ := m
    rw [List.cons_append, value, value, ih, add_assoc]

'''


def block(name, doc, terms):
    global o
    o += '/-- %s -/\ndef %s : List Term := [\n' % (doc, name)
    line = '  '
    for q, m in enumerate(terms):
        m += ',' if q < len(terms) - 1 else ']'
        if len(line) + len(m) + 1 > 99:
            o += line.rstrip() + '\n'
            line = '  '
        line += m + ' '
    o += line.rstrip() + '\n\n'


for i in range(1, 13):
    terms = table(i)
    if i == 6:  # too long for one list
        block('terms6First', 'The first half of the terms of `num6`.', terms[:84])
        block('terms6Last', 'The second half of the terms of `num6`.', terms[84:])
        o += '/-- The terms of the numerator `num6`. -/\ndef terms6 : List Term := terms6First ++ terms6Last\n\n'
    else:
        block('terms%d' % i, 'The terms of the numerator `num%d`.' % i, terms)
for i in range(1, 13):
    names = '6, value_append, terms6First, terms6Last' if i == 6 else i
    o += '''theorem num%d_eq_value (A B z w t x y : ℝ) :
    num%d A B z w t x y = value terms%d (1 - A) (1 - B) z w t x y := by
  obtain ⟨a, rfl⟩ : ∃ a, A = 1 - a := ⟨1 - A, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = 1 - b := ⟨1 - B, by ring⟩
  simp only [num%d, terms%s, value, sub_sub_cancel,
    pow_zero, pow_one, mul_one]
  push_cast
  ring

''' % (i, i, i, i, names)
o += '''/-- The twelve tables. -/
def numerTable : Fin 12 → List Term :=
  ![terms1, terms2, terms3, terms4, terms5, terms6, terms7, terms8, terms9, terms10, terms11,
    terms12]

/-- **The numerators are the values of the tables.** -/
theorem numer_eq_value (A B z w t x y : ℝ) (i : Fin 12) :
    numer A B z w t x y i = value (numerTable i) (1 - A) (1 - B) z w t x y := by
  fin_cases i
'''
for i in range(1, 13):
    o += '  · exact num%d_eq_value A B z w t x y\n' % i
o += '''
end QED.FourLoop.SetFourA.Num.Tail

end
'''
open(sys.argv[1], 'w').write(o)
