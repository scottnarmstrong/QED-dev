/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3hRb
public import QED.ChainProof.SetELetF3jD
public import QED.ChainProof.SetELetterOk
public import QED.ChainProof.SetELowJ2
import QED.ThreeLoopE.SetEF3jALetter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The soft row of f2b in relation 1

The part f2b of the row `soft` of `RowRel`, for each order of the two photons.

* `softB`: the coefficients of `fFix` in f3j (letter `D`) and in f3h (terms `1` and `3`), with the
  weights `1 / 4` and `1 / 6`, are the part f2b of the letter `D` of `j₂`.
* `relSoftB`: the relation `RelSoftB` of `letterAlg_closed`.

All functions in `softB` are scalar integrals of the massive rainbow: f3j has both electron lines
doubled, f3h has the outer line tripled, and `j₂` has the sum of the two.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetEF3j
open QED.ThreeLoopE.GaussLetter QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

variable {d x y : ℝ}

/-- The numerator of the letter `D` of `j₂`, f2b, in the two scalar integrals. -/
theorem massVal_j2bDV (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    massVal j2bPq LetJ2.j2bDV d x y =
      massVal F3h.t1q [([2], 1)] d x y + LetD.scal d x y := by
  have h := massVal_comb (q := F3h.t1q) (N := LetJ2.j2bDV) (P₁ := [([2], 1)]) (P₂ := [([1, 1], 1)])
    (c₁ := [([], 1)]) (c₂ := [([], 1)]) (by decide)
    (fun v => by simp [LetJ2.j2bDV, CPoly.eval_eq_sum, Mono.eval]) (by decide) (by decide) hd hx hy
  have e : massVal F3h.t1q [([1, 1], 1)] d x y = LetD.scal d x y := by
    refine setIntegral_congr_fun measurableSet_orth fun (z : Fin 2 → ℝ) hz => ?_
    refine congrArg₂ (· * ·) ?_ (LetA.massTwoW_eq hx hy hz)
    obtain ⟨k0, k1, -⟩ := LetA.atoms_eq hx hy hz (d / 2)
    simp only [CPoly.eval_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Mono.eval_cons, Mono.eval_nil]
    rw [show mtAtom F3h.t1q x y (d / 2) 0 z = z 0 from k0,
      show mtAtom F3h.t1q x y (d / 2) (0 + 1) z = z 1 from k1]
    simp
  rw [e] at h
  refine Eq.trans h ?_
  simp [CPoly.eval_eq_sum, Mono.eval]

/-- **The soft row of relation 1, part f2b**, for each order of the photons. -/
theorem softB (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    1 / 4 * closedRows.ej d x y + 1 / 6 * closedRows.eh d x y =
      projP d * (-16 * massC j2bPq LetJ2.j2bDV d x y) := by
  simp only [closedRows, F3j.scalC, F3h.cx₂, massC, projP, Complex.ofReal_re,
    massVal_j2bDV hd hx hy, F3h.hD_eq_scal hd hx hy]
  push_cast
  ring

/-- **The soft rows of f3j and f3h** are the part f2b of the soft term of `j₂`. -/
theorem relSoftB : RelSoftB := fun d h4 _ x y hx hy => by
  have hd : 0 < d := by linarith
  linear_combination softB hd hx hy + softB hd hy hx

end QED.ChainProof.SetECrossMaj
