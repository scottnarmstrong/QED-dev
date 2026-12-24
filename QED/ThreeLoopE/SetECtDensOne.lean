/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtDens
public import QED.ThreeLoopE.SetEOneWard
import all QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The one-loop factors of the counterterm density in the functions of `OneBlock`

At a photon parameter `b > 0`, for real `d > 0`:

* `ctF₁_eq`: `ctF₁ = -zFix`; `ctS₁_eq`: `ctS₁ = m1Fix / 2`; `ctS₁'_eq`: `ctS₁' = s1Fix / 2`;
* `ctV0One_eq`: `ctV0One = 8 (d - 1) (d - 2) fFix`;
* `ctV1One_eq`: `ctV1One = 32 (d - 1) (d - 2) (d - 3) fmFix`;
* `ctF₁'_eq`, `ctV2One_eq`: the other two, multiplied by `d² - 11 d + 12`.

`ctOne_eq` writes a factor as one integral over the electron parameter `s`, with an explicit
numerator in `w = 1 / (b + s)` and `x = s / (b + s)`; the numerator is checked by `nChk`.
-/

public section

open Complex MeasureTheory Set
open QED.Algebra.IBPCert QED.DimReg.DilVal QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum
open QED.ThreeLoopE.SetECert QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom
open QED.ChainProof.SetDModel QED.ThreeLoopE.OneFix QED.ThreeLoopE.OneBlock
open QED.ThreeLoopE.J2aFix (eikFix)

namespace QED.ThreeLoopE

/-! ### One integral -/

/-- The means and half covariances of `ctLine1` in the variables `x, w / 2, 1 / 2`. -/
@[expose] def ctBlk1 : List DomPoly :=
  [[(domVar 0, 1)], [], [], [(domVar 1, 1)], [], [], [(domVar 2, 1)], [], [(domVar 2, 1)]]

/-- The atoms `x, w`. -/
@[expose] def ctAtm1 : List (ℕ × ℤ) := [(0, 1), (1, 2)]

/-- The value of a numerator in the atoms `x, w`. -/
@[expose] noncomputable def ctEv (T : List (List ℤ × List (ℕ × ℕ))) (d w x : ℂ) : ℂ :=
  (T.map fun t => ThmR.evC t.1 d * (t.2.map fun p => (if p.1 = 0 then x else w) ^ p.2).prod).sum

private noncomputable def zpt1 (d : ℂ) (b s : ℝ) : Fin 10 → ℂ :=
  ![s / (b + s), (b + s : ℂ)⁻¹ / 2, 1 / 2, 0, 0, 0, 0, 0, 0, d]

private def par1 (b s : ℝ) : Fin 9 → ℝ := ![b, 1, 1, s, 0, 0, 0, 0, 0]

private theorem gU_par1 (b s : ℝ) : gU ctLine1 (par1 b s) = b + s := by
  simp [gU, gMat, ctLine1, par1, Matrix.det_fin_three, Fin.sum_univ_succ]

private theorem gF_par1 (b s : ℝ) : gF ctLine1 ctExt1 (par1 b s) = s ^ 2 := by
  simp [gF, gVec, gMat, ctLine1, ctExt1, par1, Matrix.adjugate_fin_three, Fin.sum_univ_succ,
    dotProduct, Matrix.mulVec]
  ring

private theorem gGauss_par1 (d : ℝ) {b s : ℝ} (h : 0 < b + s) :
    gGauss ctLine1 ctExt1 d (par1 b s) = (oneW d b s : ℂ) := by
  rw [gGauss, gU_par1, gF_par1, oneW, ofReal_mul, ofReal_cpow h.le]
  push_cast
  ring_nf

private theorem gPt_par1 (d : ℂ) {b s : ℝ} (h : 0 < b + s) (v : Fin 9) :
    gPt ctLine1 ctExt1 d (par1 b s) v.castSucc =
      SetEF3h.hVal (zpt1 d b s) (eVal (ctBlk1.getD v [])) := by
  have h1 : (b + s : ℂ) ≠ 0 := mod_cast h.ne'
  simp only [SetEF3h.hLit, gPt, gS, gC, gU_par1, zpt1]
  fin_cases v <;> simp [ctBlk1, Fin.prod_univ_succ, gMat, gVec, ctLine1, ctExt1, par1,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, domVar] <;> field_simp

private theorem ctEv_eq (T : List (List ℤ × List (ℕ × ℕ)))
    (hT : (T.all fun t => t.2.all fun p => decide (p.1 < 2)) = true) (d : ℂ) (b s : ℝ) :
    (T.map fun t => ThmR.evC t.1 (zpt1 d b s 9) * (t.2.map fun p =>
      (((ctAtm1.getD p.1 (0, 0)).2 : ℂ) *
        zpt1 d b s (Fin.ofNat 10 (ctAtm1.getD p.1 (0, 0)).1)) ^ p.2).prod).sum =
      ctEv T d (b + s : ℂ)⁻¹ (s / (b + s)) := by
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have h9 : zpt1 d b s 9 = d := rfl
  rw [h9]
  refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun p hp => ?_))
  have h := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hT t ht) p hp)
  obtain ⟨j, k⟩ := p
  have hj : j = 0 ∨ j = 1 := by simp only at h; omega
  rcases hj with rfl | rfl
  · simp [ctAtm1, zpt1]
  · change (((2 : ℤ) : ℂ) * ((b + s : ℂ)⁻¹ / 2)) ^ k = _
    rw [Int.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℂ)]
    simp

private theorem extT_par1 (b : ℝ) (y : Fin 1 → ℝ) :
    extT (Fin.append ![b, 1, 1] y) = par1 b (y 0) := by
  funext i; fin_cases i <;> rfl

private theorem mono_par1 (b : ℝ) (y : Fin 1 → ℝ) (k : ℕ) :
    ∏ i : Fin (3 + 1), ((Fin.append ![b, 1, 1] y i : ℝ) : ℂ) ^
      (([1, 0, 0, (k : ℤ) + 1] : List ℤ).getD i 0 - 1).toNat = (y 0 : ℂ) ^ k := by
  have h3 : Fin.append ![b, 1, 1] y 3 = y 0 := rfl
  have h2 : Fin.append ![b, 1, 1] y 2 = 1 := rfl
  have h1 : Fin.append ![b, 1, 1] y 1 = 1 := rfl
  rw [Fin.prod_univ_four, h1, h2, h3]
  simp

private theorem ctNum_par1 (k : ℤ) (T : LinComb) : ctNum ctLine1 ctExt1 [1, 0, 0, k] T =
    ctNum ctLine1 ctExt1 [1, 0, 0, k, 0, 0, 0, 0, 0] T := by
  have h (t : List ℤ) : gPow [1, 0, 0, k] t = gPow [1, 0, 0, k, 0, 0, 0, 0, 0] t := by
    funext i; fin_cases i <;> rfl
  simp only [ctNum, h]

private theorem aeval_par1 {k : ℤ} {T : LinComb} {R : List (List ℤ × List (ℕ × ℕ))}
    (hN : nChk ctLine1 ctExt1 sgT [1, 0, 0, k, 0, 0, 0, 0, 0] T ctBlk1 ctAtm1 1 R = true)
    (hR : (R.all fun t => t.2.all fun p => decide (p.1 < 2)) = true) (d : ℂ) {b s : ℝ}
    (h : 0 < b + s) : MvPolynomial.aeval (gPt ctLine1 ctExt1 d (par1 b s))
      (ctNum ctLine1 ctExt1 [1, 0, 0, k] T) = ctEv R d (b + s : ℂ)⁻¹ (s / (b + s)) := by
  have h9 : gPt ctLine1 ctExt1 d (par1 b s) 9 = d := rfl
  have h9' : zpt1 d b s 9 = d := rfl
  have hc := nChk_sound hN (h9.trans h9'.symm) (gPt_par1 d h)
  rw [ctEv_eq R hR, Int.cast_one, one_mul] at hc
  rw [ctNum_par1, ctNum]
  exact hc

private theorem ctInt_par1 {k : ℕ} {T : LinComb} {R : List (List ℤ × List (ℕ × ℕ))}
    (hN : nChk ctLine1 ctExt1 sgT [1, 0, 0, (k : ℤ) + 1, 0, 0, 0, 0, 0] T ctBlk1 ctAtm1 1 R = true)
    (hR : (R.all fun t => t.2.all fun p => decide (p.1 < 2)) = true) {d b : ℝ} (y : Fin 1 → ℝ)
    (h0 : 0 < b + y 0) : ctInt ctLine1 ctExt1 [1, 0, 0, (k : ℤ) + 1] T d
      (Fin.append ![b, 1, 1] y) = (y 0 : ℂ) ^ k * (oneW d b (y 0) : ℂ) *
        ctEv R d (b + y 0 : ℂ)⁻¹ (y 0 / (b + y 0)) := by
  rw [ctInt, extT_par1, gGauss_par1 d h0, aeval_par1 hN hR d h0, mono_par1]

/-- **A one-loop factor as one integral.** `k + 1` is the power of the electron line. -/
theorem ctOne_eq {k : ℕ} {T : LinComb} {R : List (List ℤ × List (ℕ × ℕ))}
    (hN : nChk ctLine1 ctExt1 sgT [1, 0, 0, (k : ℤ) + 1, 0, 0, 0, 0, 0] (ctPad1 T) ctBlk1 ctAtm1 1 R
      = true)
    (hR : (R.all fun t => t.2.all fun p => decide (p.1 < 2)) = true) {d b : ℝ} (hb : 0 < b)
    {N : ℝ → ℝ} (h : ∀ s : ℝ, 0 < s → ctEv R d (b + s : ℂ)⁻¹ (s / (b + s)) = (N s : ℂ)) :
    ctOne ((k : ℤ) + 1) T d b =
      (((k.factorial : ℝ)⁻¹ * ∫ s in Ioi 0, s ^ k * N s * oneW d b s : ℝ) : ℂ) := by
  have e : ∀ y ∈ orth (Fin 1), ctInt ctLine1 ctExt1 [1, 0, 0, (k : ℤ) + 1] (ctPad1 T) d
      (Fin.append ![b, 1, 1] y) = ((y 0 ^ k * N (y 0) * oneW d b (y 0) : ℝ) : ℂ) := fun y hy => by
    have hs := mem_orth.1 hy 0
    rw [ctInt_par1 hN hR y (add_pos hb hs), h _ hs]
    push_cast; ring
  have e1 : ctFac [(k : ℤ) + 1] = ((k.factorial : ℝ)⁻¹ : ℝ) := by
    rw [ctFac, List.map_singleton, List.prod_singleton, add_sub_cancel_right, Int.toNat_natCast]
    push_cast; rfl
  have e2 : eInt (q := 1) (ctInt ctLine1 ctExt1 [1, 0, 0, (k : ℤ) + 1] (ctPad1 T) d) ![b, 1, 1] =
      ((∫ s in Ioi 0, s ^ k * N s * oneW d b s : ℝ) : ℂ) := by
    rw [← integral_orth_one fun s => s ^ k * N s * oneW d b s, ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_orth e
  rw [ctOne, e1, e2, ofReal_mul]

/-! ### The seven factors -/

/-- Polynomials in `s`, `1/(b+s)`, `s/(b+s)` are tame. -/
local macro "tame" h:term : tactic => `(tactic| repeat' first
  | exact Tame.inv $h | exact Tame.div $h | exact Tame.id | exact Tame.const _
  | apply Tame.pow | apply Tame.mul | apply Tame.sub | apply Tame.add)

/-- The derivative of a polynomial in `s` and `s/(b+s)`. -/
local macro "deriv" h:term : tactic => `(tactic| repeat' first
  | exact $h | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  | apply HasDerivAt.fun_pow | apply HasDerivAt.fun_mul | apply HasDerivAt.fun_sub
  | apply HasDerivAt.fun_add)

/-- Evaluation of a numerator. -/
local macro "evN" : tactic => `(tactic| (intro s _; simp [ctEv, ThmR.evC]; try ring))

variable {d b : ℝ}

private theorem tame_m (hb : 0 < b) : Tame fun s => 2 + (d - 2) * (s / (b + s)) := by tame hb

/-- **The density of the charge renormalization.** -/
theorem ctF₁_eq (hd : 0 < d) (hb : 0 < b) : ctF₁ d b = ((-zFix d b : ℝ) : ℂ) := by
  have e := ctOne_eq (k := 1) (T := f1aV0tTarget ++ ctF1aV0tRem) (d := d)
    (R := [([-16, 8], [(0, 2)]), ([32], [(0, 1)]), ([16, -16, 4], [(1, 1)]), ([-32], [])])
    (by decide +kernel) (by decide) hb (N := fun s => 4 * ((d - 2) ^ 2 * (b + s)⁻¹ +
      2 * (d - 2) * (s / (b + s)) ^ 2 + 8 * (s / (b + s)) - 8)) (by evN)
  have t1 : Tame fun s => s ^ 1 * (4 * ((d - 2) ^ 2 * (b + s)⁻¹ +
    2 * (d - 2) * (s / (b + s)) ^ 2 + 8 * (s / (b + s)) - 8)) := by tame hb
  have tG : Tame fun s => -(8 * (d - 2)) * s := by tame hb
  have h := (integral_primitive hd hb tG (t1.add ((Tame.const 8).mul (tame_z (d := d) hb)))
    fun s hs => ⟨_, by deriv (hasDerivAt_x (add_pos hb hs)), by
      obtain ⟨w, hw⟩ : ∃ w, w = (b + s)⁻¹ := ⟨_, rfl⟩
      simp only [div_eq_mul_inv s, ← hw]
      ring⟩).trans (by simp : _ = (0 : ℝ))
  rw [integral_comb hd hb t1 (tame_z hb), ← zFix] at h
  have h2 : (∫ s in Ioi 0, s ^ 1 * (4 * ((d - 2) ^ 2 * (b + s)⁻¹ + 2 * (d - 2) *
      (s / (b + s)) ^ 2 + 8 * (s / (b + s)) - 8)) * oneW d b s) = -8 * zFix d b := by
    linear_combination h
  rw [h2] at e
  rw [ctF₁, show (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 from rfl, e]
  push_cast [Nat.factorial]; ring

/-- **The density of the mass counterterm.** -/
theorem ctS₁_eq (hd : 0 < d) (hb : 0 < b) : ctS₁ d b = ((m1Fix d b / 2 : ℝ) : ℂ) := by
  have e := ctOne_eq (k := 0) (T := f1aS0Target ++ ctF1aS0Rem) (d := d)
    (R := [([-4, 2], [(0, 1)]), ([4], [])])
    (by decide +kernel) (by decide) hb (N := fun s => 2 * (2 + (d - 2) * (s / (b + s)))) (by evN)
  simp only [pow_zero, one_mul, mul_assoc (2 : ℝ), integral_const_mul] at e
  rw [ctS₁, show (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 from rfl, e, m1Fix_eq hd hb]
  push_cast [Nat.factorial]; ring

/-- **The density of the mass counterterm with one mass insertion.** -/
theorem ctS₁'_eq (hb : 0 < b) : ctS₁' d b = ((s1Fix d b / 2 : ℝ) : ℂ) := by
  have e := ctOne_eq (k := 1) (T := f1aS1Target) (d := d)
    (R := [([0, -2], [(0, 2)]), ([8], [(0, 1)]), ([0, 0, 1], [(1, 1)]), ([-8], [])])
    (by decide +kernel) (by decide) hb (N := fun s => s1Num d (b + s)⁻¹ (s / (b + s)))
    (by unfold s1Num; evN)
  simp only [pow_one] at e
  rw [← s1Fix] at e
  rw [ctS₁', show (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 from rfl, e]
  push_cast [Nat.factorial]; ring

/-- **The density of the one-loop form factor.** -/
theorem ctV0One_eq (hb : 0 < b) :
    ctV0One d b = ((8 * (d - 1) * (d - 2) * fFix d b : ℝ) : ℂ) := by
  have e := ctOne_eq (k := 1) (T := f1aV0pTarget ++ ctF1aV0pRem) (d := d)
    (R := [([64, -128, 80, -16], [(0, 2)]), ([64, -96, 32], [(0, 1)])])
    (by decide +kernel) (by decide) hb (N := fun s => 8 * (d - 1) * (d - 2) *
      (4 * (s / (b + s)) - 2 * (d - 2) * (s / (b + s)) ^ 2)) (by evN)
  have c : ∫ s in Ioi 0, s ^ 1 * (8 * (d - 1) * (d - 2) * (4 * (s / (b + s)) -
      2 * (d - 2) * (s / (b + s)) ^ 2)) * oneW d b s = 8 * (d - 1) * (d - 2) * fFix d b := by
    rw [fFix, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun s => by ring)
  rw [ctV0One, show (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 from rfl, e, c, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul]

/-- **The density of the one-loop form factor with one mass insertion.** -/
theorem ctV1One_eq (hd : 0 < d) (hb : 0 < b) :
    ctV1One d b = ((32 * (d - 1) * (d - 2) * (d - 3) * fmFix d b : ℝ) : ℂ) := by
  have e := ctOne_eq (k := 2) (T := f1aV1pTarget) (d := d)
    (R := [([0, 32, -48, 16], [(0, 3)]), ([-384, 640, -288, 32], [(0, 2)]),
      ([0, -32, 32, 8, -8], [(0, 1), (1, 1)]), ([0, 96, -144, 48], [(1, 1)])])
    (by decide +kernel) (by decide) hb (N := fun s => 8 * (d - 2) * (d - 1) *
      (-d ^ 2 * (b + s)⁻¹ * (s / (b + s)) - 2 * d * (b + s)⁻¹ * (s / (b + s)) +
        6 * d * (b + s)⁻¹ + 2 * d * (s / (b + s)) ^ 3 + (4 * d - 24) * (s / (b + s)) ^ 2)) (by evN)
  have t1 : Tame fun s => s ^ 2 * (8 * (d - 2) * (d - 1) *
      (-d ^ 2 * (b + s)⁻¹ * (s / (b + s)) - 2 * d * (b + s)⁻¹ * (s / (b + s)) +
        6 * d * (b + s)⁻¹ + 2 * d * (s / (b + s)) ^ 3 + (4 * d - 24) * (s / (b + s)) ^ 2)) := by
    tame hb
  have t2 : Tame fun s => s ^ 2 * (s / (b + s)) ^ 2 := by tame hb
  have tG : Tame fun s => 16 * (d - 1) * (d - 2) * d * (s ^ 2 * (s / (b + s))) := by tame hb
  have h := integral_primitive hd hb tG
    (t1.add ((Tame.const (-(64 * (d - 1) * (d - 2) * (d - 3)))).mul t2))
    fun s hs => ⟨_, by deriv (hasDerivAt_x (add_pos hb hs)), by
      obtain ⟨w, hw⟩ : ∃ w, w = (b + s)⁻¹ := ⟨_, rfl⟩
      simp only [div_eq_mul_inv s, ← hw]
      ring⟩
  rw [integral_comb hd hb t1 t2, ← fmFix] at h
  rw [ctV1One, show (3 : ℤ) = ((2 : ℕ) : ℤ) + 1 from rfl, e, Nat.factorial_two]
  congr 1
  push_cast
  linear_combination h / 2

/-- **The density of the charge renormalization with one mass insertion.** -/
theorem ctF₁'_eq (hd : 0 < d) (hb : 0 < b) : 8 * (d ^ 2 - 11 * d + 12 : ℂ) * ctF₁' d b =
    ((32 * (d ^ 3 - 12 * d ^ 2 + 45 * d - 40) * eikFix d b +
      64 * (d ^ 2 - 11 * d + 12) * eik2Fix d b - (d - 2) ^ 2 * (d ^ 2 - 8 * d + 4) * m1Fix d b -
      8 * (d - 1) * (d ^ 2 - 8 * d + 4) * zFix d b +
      2 * (3 * d - 4) * (d ^ 2 - 8 * d + 4) * fFix d b -
      16 * d * (d ^ 2 - 11 * d + 12) * fmFix d b : ℝ) : ℂ) := by
  have e := ctOne_eq (k := 2) (T := f1aV1tTarget) (d := d)
    (R := [([0, -16], [(0, 3)]), ([96], [(0, 2)]), ([0, 16, 8], [(0, 1), (1, 1)]),
      ([-192], [(0, 1)]), ([-64, 32, -16], [(1, 1)]), ([128], [])])
    (by decide +kernel) (by decide) hb (N := fun s => -8 * (-(d ^ 2 + 2 * d) * ((b + s)⁻¹ *
      (s / (b + s))) + (2 * d ^ 2 - 4 * d + 8) * (b + s)⁻¹ + 2 * d * (s / (b + s)) ^ 3 -
      12 * (s / (b + s)) ^ 2 + 24 * (s / (b + s)) - 16)) (by evN)
  have t1 : Tame fun s => s ^ 2 * (-8 * (-(d ^ 2 + 2 * d) * ((b + s)⁻¹ *
      (s / (b + s))) + (2 * d ^ 2 - 4 * d + 8) * (b + s)⁻¹ + 2 * d * (s / (b + s)) ^ 3 -
      12 * (s / (b + s)) ^ 2 + 24 * (s / (b + s)) - 16)) := by tame hb
  have t2 : Tame fun s => s ^ 2 * (s / (b + s)) ^ 2 := by tame hb
  have tG : Tame fun s => -(4 * d * (d - 2) * (d ^ 2 - 8 * d + 4)) * s -
    8 * (d ^ 2 - 11 * d + 12) * (s ^ 2 * (d * (s / (b + s)) - 6)) := by tame hb
  have a1 := (Tame.const 0).add ((Tame.const ((d ^ 2 - 11 * d + 12) / 2)).mul t1)
  have a2 := a1.add ((Tame.const (-(32 * (d ^ 3 - 12 * d ^ 2 + 45 * d - 40)))).mul Tame.id)
  have a3 := a2.add ((Tame.const (-(64 * (d ^ 2 - 11 * d + 12)))).mul (Tame.id.pow 2))
  have a4 := a3.add ((Tame.const (2 * ((d - 2) ^ 2 * (d ^ 2 - 8 * d + 4)))).mul
    (tame_m (d := d) hb))
  have a5 := a4.add ((Tame.const (8 * (d - 1) * (d ^ 2 - 8 * d + 4))).mul (tame_z (d := d) hb))
  have a6 := a5.add ((Tame.const (-(2 * (3 * d - 4) * (d ^ 2 - 8 * d + 4)))).mul
    (tame_f (d := d) hb))
  have a7 := a6.add ((Tame.const (16 * d * (d ^ 2 - 11 * d + 12))).mul t2)
  have h := (integral_primitive hd hb tG a7
    fun s hs => ⟨_, by deriv (hasDerivAt_x (add_pos hb hs)), by
      obtain ⟨w, hw⟩ : ∃ w, w = (b + s)⁻¹ := ⟨_, rfl⟩
      simp only [div_eq_mul_inv s, ← hw]
      ring⟩).trans (by simp : _ = (0 : ℝ))
  rw [integral_comb hd hb a6 t2, integral_comb hd hb a5 (tame_f hb),
    integral_comb hd hb a4 (tame_z hb), integral_comb hd hb a3 (tame_m hb),
    integral_comb hd hb a2 (Tame.id.pow 2), integral_comb hd hb a1 Tame.id,
    integral_comb hd hb (Tame.const 0) t1, ← fmFix, ← fFix, ← zFix, ← eik2Fix, ← eikFix] at h
  simp only [zero_mul, integral_zero, zero_add] at h
  have key := congrArg (fun r : ℝ => (r : ℂ)) h
  rw [ctF₁', show (3 : ℤ) = ((2 : ℕ) : ℤ) + 1 from rfl, e, m1Fix_eq hd hb, Nat.factorial_two]
  push_cast at key ⊢
  linear_combination key

/-- **The density of the one-loop form factor with two mass insertions.** -/
theorem ctV2One_eq (hd : 0 < d) (hb : 0 < b) : 2 * (d ^ 2 - 11 * d + 12 : ℂ) * ctV2One d b =
    (((d - 1) * (d - 2) * (64 * (d - 2) * (d ^ 2 - 6 * d + 6) * eikFix d b -
      64 * (d ^ 2 - 11 * d + 12) * eik2Fix d b - d * (d - 2) ^ 3 * m1Fix d b -
      8 * d * (d - 1) * (d - 2) * zFix d b + 2 * d * (d - 2) * (3 * d - 4) * fFix d b +
      48 * (d - 2) * (d ^ 2 - 11 * d + 12) * fmFix d b -
      64 * (d - 3) * (d ^ 2 - 11 * d + 12) * fmmFix d b) : ℝ) : ℂ) := by
  have e := ctOne_eq (k := 3) (T := f1aV2pTarget) (d := d)
    (R := [([128, -256, 160, -32], [(0, 4)]), ([-128, 192, -64], [(0, 3)]),
      ([-256, 448, -192, -16, 16], [(0, 2), (1, 1)]), ([1024, -1664, 704, -64], [(0, 2)]),
      ([128, -256, 224, -128, 32], [(0, 1), (1, 1)]), ([-256, 384, -128], [(0, 1)]),
      ([128, -576, 640, -192], [(1, 1)])])
    (by decide +kernel) (by decide) hb (N := fun s => (d - 1) * (d - 2) * (-16 *
      ((-d ^ 2 - 2 * d + 8) * ((b + s)⁻¹ * (s / (b + s)) ^ 2) +
        (-2 * d ^ 2 + 2 * d - 4) * ((b + s)⁻¹ * (s / (b + s))) + (12 * d - 4) * (b + s)⁻¹ +
        (2 * d - 4) * (s / (b + s)) ^ 4 + 4 * (s / (b + s)) ^ 3 +
        (4 * d - 32) * (s / (b + s)) ^ 2 + 8 * (s / (b + s))))) (by evN)
  have t0 : Tame fun s => s ^ 3 * (-16 *
      ((-d ^ 2 - 2 * d + 8) * ((b + s)⁻¹ * (s / (b + s)) ^ 2) +
        (-2 * d ^ 2 + 2 * d - 4) * ((b + s)⁻¹ * (s / (b + s))) + (12 * d - 4) * (b + s)⁻¹ +
        (2 * d - 4) * (s / (b + s)) ^ 4 + 4 * (s / (b + s)) ^ 3 +
        (4 * d - 32) * (s / (b + s)) ^ 2 + 8 * (s / (b + s)))) := by tame hb
  have t2 : Tame fun s => s ^ 2 * (s / (b + s)) ^ 2 := by tame hb
  have t3 : Tame fun s => s ^ 3 * (s / (b + s)) ^ 2 := by tame hb
  have tG : Tame fun s => -(4 * d ^ 2 * (d - 2) ^ 2) * s -
    16 * (d - 2) * (d ^ 2 - 11 * d + 12) * s ^ 2 - 32 / 3 * (d ^ 2 - 11 * d + 12) *
      (s ^ 3 * ((d - 2) * (s / (b + s)) ^ 2 + 2 * (d - 1) * (s / (b + s)) - 2)) := by tame hb
  have a1 := (Tame.const 0).add ((Tame.const ((d ^ 2 - 11 * d + 12) / 3)).mul t0)
  have a2 := a1.add ((Tame.const (-(64 * (d - 2) * (d ^ 2 - 6 * d + 6)))).mul Tame.id)
  have a3 := a2.add ((Tame.const (64 * (d ^ 2 - 11 * d + 12))).mul (Tame.id.pow 2))
  have a4 := a3.add ((Tame.const (2 * (d * (d - 2) ^ 3))).mul (tame_m (d := d) hb))
  have a5 := a4.add ((Tame.const (8 * d * (d - 1) * (d - 2))).mul (tame_z (d := d) hb))
  have a6 := a5.add ((Tame.const (-(2 * d * (d - 2) * (3 * d - 4)))).mul (tame_f (d := d) hb))
  have a7 := a6.add ((Tame.const (-(48 * (d - 2) * (d ^ 2 - 11 * d + 12)))).mul t2)
  have a8 := a7.add ((Tame.const (64 * (d - 3) * (d ^ 2 - 11 * d + 12))).mul t3)
  have h := (integral_primitive hd hb tG a8
    fun s hs => ⟨_, by deriv (hasDerivAt_x (add_pos hb hs)), by
      obtain ⟨w, hw⟩ : ∃ w, w = (b + s)⁻¹ := ⟨_, rfl⟩
      simp only [div_eq_mul_inv s, ← hw]
      ring⟩).trans (by simp : _ = (0 : ℝ))
  rw [integral_comb hd hb a7 t3, integral_comb hd hb a6 t2, integral_comb hd hb a5 (tame_f hb),
    integral_comb hd hb a4 (tame_z hb), integral_comb hd hb a3 (tame_m hb),
    integral_comb hd hb a2 (Tame.id.pow 2), integral_comb hd hb a1 Tame.id,
    integral_comb hd hb (Tame.const 0) t0, ← fmmFix, ← fmFix, ← fFix, ← zFix, ← eik2Fix,
    ← eikFix] at h
  simp only [zero_mul, integral_zero, zero_add] at h
  have c (I : ℝ → ℝ) : ∫ s in Ioi 0, s ^ 3 * ((d - 1) * (d - 2) * I s) * oneW d b s =
      (d - 1) * (d - 2) * ∫ s in Ioi 0, s ^ 3 * I s * oneW d b s := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun s => by ring)
  rw [c] at e
  have key := congrArg (fun r : ℝ => (r : ℂ)) h
  rw [ctV2One, show (4 : ℤ) = ((3 : ℕ) : ℤ) + 1 from rfl, e, m1Fix_eq hd hb,
    show Nat.factorial 3 = 6 from rfl]
  push_cast at key ⊢
  linear_combination ((d : ℂ) - 1) * (d - 2) * key

end QED.ThreeLoopE

end
