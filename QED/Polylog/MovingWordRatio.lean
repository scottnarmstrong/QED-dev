/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Families of rational letters

A letter is `y ^ m * P y / (y ^ n * Q y)` with polynomials `P`, `Q` of any degree, given by their
coefficients. `mwordFamily_ratio` proves `MwordFamily` from the relations between the letters.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace QED.Polylog

/-- The polynomial with the given coefficients, constant term first. -/
def listPoly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, y => a + y * listPoly l y

/-- Its derivative. -/
def listPoly' : List ℝ → ℝ → ℝ
  | [], _ => 0
  | _ :: l, y => listPoly l y + y * listPoly' l y

theorem listPoly_hasDerivAt (l : List ℝ) (y : ℝ) : HasDerivAt (listPoly l) (listPoly' l y) y := by
  induction l with
  | nil => exact hasDerivAt_const y 0
  | cons a l ih => exact (((hasDerivAt_id y).mul ih).const_add a).congr_deriv (by simp [listPoly'])

theorem listPoly'_continuous (l : List ℝ) : Continuous (listPoly' l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    exact (continuous_iff_continuousAt.2 fun y => (listPoly_hasDerivAt l y).continuousAt).add
      (continuous_id.mul ih)

/-- A rational letter. -/
structure RatLetter where
  /-- Order of the zero at `0`. -/
  m : ℕ
  /-- Order of the pole at `0`. -/
  n : ℕ
  /-- Coefficients of the numerator. -/
  P : List ℝ
  /-- Coefficients of the denominator. -/
  Q : List ℝ

namespace RatLetter

variable (r : RatLetter)

/-- Numerator. -/
def num (y : ℝ) : ℝ := y ^ r.m * listPoly r.P y

/-- Denominator. -/
def den (y : ℝ) : ℝ := y ^ r.n * listPoly r.Q y

/-- Derivative of the numerator. -/
def num' (y : ℝ) : ℝ := r.m * y ^ (r.m - 1) * listPoly r.P y + y ^ r.m * listPoly' r.P y

/-- Derivative of the denominator. -/
def den' (y : ℝ) : ℝ := r.n * y ^ (r.n - 1) * listPoly r.Q y + y ^ r.n * listPoly' r.Q y

/-- Value. -/
noncomputable def val (y : ℝ) : ℝ := r.num y / r.den y

/-- Derivative. -/
noncomputable def val' (y : ℝ) : ℝ := (r.num' y * r.den y - r.num y * r.den' y) / r.den y ^ 2

variable {r}

theorem num_hasDerivAt (y : ℝ) : HasDerivAt r.num (r.num' y) y :=
  (hasDerivAt_pow r.m y).mul (listPoly_hasDerivAt r.P y)

theorem den_hasDerivAt (y : ℝ) : HasDerivAt r.den (r.den' y) y :=
  (hasDerivAt_pow r.n y).mul (listPoly_hasDerivAt r.Q y)

theorem val_hasDerivAt {y : ℝ} (h : r.den y ≠ 0) : HasDerivAt r.val (r.val' y) y :=
  (num_hasDerivAt y).div (den_hasDerivAt y) h

theorem val'_continuousOn {s : Set ℝ} (h : ∀ y ∈ s, r.den y ≠ 0) : ContinuousOn r.val' s := by
  have hl (l : List ℝ) : Continuous (listPoly l) :=
    continuous_iff_continuousAt.2 fun y => (listPoly_hasDerivAt l y).continuousAt
  have h1 := hl r.P
  have h2 := hl r.Q
  have h3 := listPoly'_continuous r.P
  have h4 := listPoly'_continuous r.Q
  have hd : Continuous r.den := by unfold den; fun_prop
  refine ContinuousOn.div (Continuous.continuousOn ?_) (hd.pow 2).continuousOn
    fun y hy => pow_ne_zero 2 (h y hy)
  unfold num' num den' den
  fun_prop

theorem lead (h : r.Q.headD 0 ≠ 0) {e : ℤ} (he : e = r.m - r.n) {ℓ : ℝ}
    (hℓ : r.P.headD 0 / r.Q.headD 0 = ℓ) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0, |r.val y - y ^ e * ℓ| ≤ C * y ^ (e + 1) := by
  have h0 (l : List ℝ) : listPoly l 0 = l.headD 0 := by cases l <;> simp [listPoly]
  refine mwordFamily_lead (d := fun y => listPoly r.P y / listPoly r.Q y)
    ((listPoly_hasDerivAt r.P 0).div (listPoly_hasDerivAt r.Q 0) (by rwa [h0]))
    (by simp only [h0, hℓ]) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy : 0 < y := hy
  rw [val, num, den, he, zpow_sub₀ hy.ne', zpow_natCast, zpow_natCast, mul_div_mul_comm]

end RatLetter

/-- **Families of rational letters.** -/
theorem mwordFamily_ratio {T : MwordTable} {B s : ℝ} {r : ℕ → RatLetter} {K : ℕ → ℝ → ℝ}
    {Λ : ℕ → ℝ} (h0 : (r 0).P = [])
    (hpos : ∀ i < T.lead.length, 0 < i → ∀ y > 0, 0 < (r i).num y ∧ 0 < (r i).den y)
    (good : ∀ k, MwordGood K 0 B k)
    (gap : ∀ p ∈ T.gaps, ∀ y > 0, (p.2.2.map fun k => (k.2 : ℝ) * K k.1 y).sum *
      ((r p.1).val y - (r p.2.1).val y) = (r p.1).val' y - (r p.2.1).val' y)
    (lim_zero : Λ 0 = 0) (lim_pos : ∀ i < T.lead.length, 0 < i → 0 < Λ (T.leadOf i).2)
    (lead : ∀ i < T.lead.length, 0 < i → (r i).Q.headD 0 ≠ 0 ∧ (T.leadOf i).1 = (r i).m - (r i).n ∧
      (r i).P.headD 0 / (r i).Q.headD 0 = Λ (T.leadOf i).2)
    (atom : ∀ p ∈ T.atoms, mwordInf (p.1.map Λ) = p.2.value s Λ fun _ => 1) :
    MwordFamily T B s (fun i => (r i).val) (fun i => (r i).val') K Λ where
  zero y := by simp [RatLetter.val, RatLetter.num, h0, listPoly]
  zero' y := by simp [RatLetter.val', RatLetter.num, RatLetter.num', h0, listPoly, listPoly']
  pos i hi hl y hy := div_pos (hpos i hl hi y hy.1).1 (hpos i hl hi y hy.1).2
  deriv i hi hl y hy := RatLetter.val_hasDerivAt (hpos i hl hi y hy.1).2.ne'
  cont i hi hl := RatLetter.val'_continuousOn fun y hy => (hpos i hl hi y hy.1).2.ne'
  good := good
  gap p hp y hy := gap p hp y hy.1
  lim_zero := lim_zero
  lim_pos i hi hl := lim_pos i hl hi
  lead i hi hl := RatLetter.lead (lead i hl hi).1 (lead i hl hi).2.1 (lead i hl hi).2.2
  atom := atom

end QED.Polylog
