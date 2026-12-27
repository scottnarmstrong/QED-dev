/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracMean
public import QED.DimReg.FormalTraceInner

/-!
# Words over their lines as rational functions

The vectors of the words are integer combinations of the loop momenta and the external momentum.

* `dotV v w`: the scalar product of two combinations;
* `lineV M v = v·v + M²`, `wordQ d M s`: the trace of a word over the lines of its propagators;
* `inserts z s`: the words with the letter `z` inserted in one propagator, `S(v) z S(v)` instead
  of `S(v)`, each with the momentum `v` of this propagator.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.DimReg.Frac

variable {L : ℕ}

/-- The scalar product of two integer combinations of the momenta. -/
noncomputable def dotV (v w : Fin (L + 1) → ℤ) : Fld L :=
  ∑ a, ∑ b, (v a : Fld L) * (w b : Fld L) * dot a b

theorem dotV_comm (v w : Fin (L + 1) → ℤ) : dotV v w = dotV w v := by
  rw [dotV, dotV, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [dot_comm b a, mul_comm (v b : Fld L)]

/-- The line of a propagator with the momentum `v` and the mass `M`. -/
noncomputable def lineV (M : ℝ) (v : Fin (L + 1) → ℤ) : Fld L :=
  dotV v v + algebraMap ℝ (Fld L) M ^ 2

/-- The product of the lines of a word. -/
noncomputable def denom (M : ℝ) (s : List (Factor (Fin (L + 1) → ℤ))) : Fld L :=
  (s.map fun | .prop v => lineV M v | .site _ => 1).prod

@[simp] theorem denom_nil (M : ℝ) : denom (L := L) M [] = 1 := rfl

@[simp] theorem denom_site (M : ℝ) (z : Letter (Fin (L + 1) → ℤ)) (s) :
    denom M (.site z :: s) = denom M s := by simp [denom]

@[simp] theorem denom_prop (M : ℝ) (v : Fin (L + 1) → ℤ) (s) :
    denom M (.prop v :: s) = lineV M v * denom M s := by simp [denom]

theorem denom_append (M : ℝ) (s t : List (Factor (Fin (L + 1) → ℤ))) :
    denom M (s ++ t) = denom M s * denom M t := by simp [denom]

/-- **The trace of a word over the lines of its propagators.** -/
noncomputable def wordQ (d M : ℝ) (s : List (Factor (Fin (L + 1) → ℤ))) : Fld L :=
  (denom M s)⁻¹ * wordTrace (algebraMap ℝ (Fld L) d) dotV (algebraMap ℝ (Fld L) M) s

/-- **The insertions of a letter** in the propagators of a word. -/
def inserts {V : Type*} (z : Letter V) : List (Factor V) → List (V × List (Factor V))
  | [] => []
  | .site y :: s => (inserts z s).map fun t => (t.1, .site y :: t.2)
  | .prop v :: s => (v, .prop v :: .site z :: .prop v :: s) ::
      (inserts z s).map fun t => (t.1, .prop v :: t.2)

end QED.DimReg.Frac

end
