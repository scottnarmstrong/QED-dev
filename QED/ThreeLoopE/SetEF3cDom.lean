/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomKind
import QED.ThreeLoopE.SetEF3cDomTabA0
import QED.ThreeLoopE.SetEF3cDomTabA1
import QED.ThreeLoopE.SetEF3cDomTabA2
import QED.ThreeLoopE.SetEF3cDomTabA3
import QED.ThreeLoopE.SetEF3cDomTabC
import QED.ThreeLoopE.SetEF3cDomTabE0
import QED.ThreeLoopE.SetEF3cDomTabE1
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integrable majorant for the subtracted density of f3c

`cSub_dominated_of_facts`: under the two sets of facts `CNumFacts` about the numerator and its
mirror image, the density `cSub d` is bounded on the positive orthant by one integrable function,
for all complex `d` with `‖d - 4‖ ≤ 1 / 48`.

On the sector `α₂ + α₇ ≤ α₀ + α₃` the density is written as
* the numerator without its leading part, with the full weight (`cKindA`);
* the leading coefficient times the change of the last block (`cKindE`);
* the subtraction term of the other block (`cKindC`).
The other sector is the mirror image, with the mirror numerator.
-/

public section

open MeasureTheory MvPolynomial

namespace QED.ThreeLoopE.SetEF3c

open SetEOv SetESep

/-! ### The three kinds of terms -/

private theorem tablesA {co : ℕ} (hco : co ≤ 3) (yl zl : Bool) :
    ∃ (TS : List (List ℕ)) (TD : ℕ → List (List ℕ × ℕ × ℕ)),
      ovChkS (ovGates ⟨co, yl, zl⟩ (ovGateT ++ [ovGateTW])) TS
        (ovProbs co (ovAdd ovBase ovWy) (cCls co yl zl) [[]]) = true ∧
      ∀ s ∈ [0, 1, 2, 3], ovChkD s (Nat.blt s 2 || !yl) (ovGates ⟨co, yl, zl⟩ ovGateT) (TD s)
        (ovProbs co ovBase (cCls co yl zl) [[]]) = true := by
  interval_cases co
  exacts [⟨_, _, cTAS0_ok yl zl, cTAD0_ok yl zl⟩, ⟨_, _, cTAS1_ok yl zl, cTAD1_ok yl zl⟩,
    ⟨_, _, cTAS2_ok yl zl, cTAD2_ok yl zl⟩, ⟨_, _, cTAS3_ok yl zl, cTAD3_ok yl zl⟩]

private theorem tablesE {co : ℕ} (hco : co ≤ 3) (yl zl : Bool) :
    ∃ (TS : List (List ℕ)) (TD : ℕ → List (List ℕ × ℕ × ℕ)),
      ovChkS (ovGates ⟨co, yl, zl⟩ ([] ++ [ovGateTW])) TS
        (ovProbs co (ovAdd ovBase ovWy) (cLead co) ovTail) = true ∧
      ∀ s ∈ [0, 1, 2, 3], ovChkD s (Nat.blt s 2 || !yl) (ovGates ⟨co, yl, zl⟩ []) (TD s)
        (ovProbs co ovBase (cLead co) ovTail) = true := by
  interval_cases co
  exacts [⟨_, _, cTES0_ok yl zl, cTED0_ok yl zl⟩, ⟨_, _, cTES1_ok yl zl, cTED1_ok yl zl⟩,
    ⟨_, _, cTES2_ok yl zl, cTED2_ok yl zl⟩, ⟨_, _, cTES3_ok yl zl, cTED3_ok yl zl⟩]

private theorem tablesC {co : ℕ} (hco : co ≤ 3) (yl zl : Bool) :
    ∃ TS : List (List ℕ), ovChkS (ovGates ⟨co, yl, zl⟩ [ovGateWT]) TS
      (ovProbs co (ovAdd ovBase ovWy) (cLead co) [ovZ]) = true := by
  interval_cases co
  exacts [⟨_, cTCS0_ok yl zl⟩, ⟨_, cTCS1_ok yl zl⟩, ⟨_, cTCS2_ok yl zl⟩, ⟨_, cTCS3_ok yl zl⟩]

/-- The sector in which the pair `(α₀, α₃)` is larger. -/
@[expose] def cSecP : Set ((Fin 8 → ℝ) × ℂ) := {i ∈ cBase | i.1 2 + i.1 7 ≤ i.1 0 + i.1 3}

/-- The sector in which the pair `(α₂, α₇)` is larger. -/
@[expose] def cSecQ : Set ((Fin 8 → ℝ) × ℂ) := {i ∈ cBase | i.1 0 + i.1 3 ≤ i.1 2 + i.1 7}

variable {N : MvPolynomial (Fin 10) ℤ}

private theorem norm_dim {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 48) : ‖d‖ ≤ 5 := by
  calc ‖d‖ = ‖(d - 4) + 4‖ := by congr 1; ring
    _ ≤ ‖d - 4‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
    _ ≤ 5 := by rw [Complex.norm_ofNat]; linarith

/-- The norm of the leading coefficient. -/
private noncomputable def nG (i : (Fin 8 → ℝ) × ℂ) : ℝ :=
  ‖cG i.2 (cP22 i.1) (cP23 i.1) (cP33 i.1)‖

/-- **The numerator without its leading part.** -/
theorem cKindA (H : CNumFacts N) :
    OvDom cSecP (cDens bPt (fun i => ‖aeval (cPt i.2 i.1) N - cLeadZ i.2 i.1 (bZ i.1)‖)
      fun _ => 1) := by
  refine cCharts (fun i hi => bPt_ok hi.1.1) fun co hco yl zl => ?_
  obtain ⟨TS, TD, hTS, hTD⟩ := tablesA hco yl zl
  exact cChart_dom bPt_point (fun i hi => hi.1.1) (fun i hi => hi.1.2) (fun i hi => hi.2) hTS hTD
    (cCls_nn hco yl zl) (fun i hi => ovGateT_ge (bPt_ok hi.1.1.1) (bPt_shift hi.1.1.1))
    (cNum_low_le H hco yl zl (fun i hi => hi.1.1.1) fun i hi => norm_dim hi.1.1.2)
    (fun _ _ => norm_nonneg _) (OvLe.of_const zero_le_one fun _ _ => le_rfl)
    fun _ _ => zero_le_one

/-- **The change of the last block**, at one of the two points. -/
private theorem kindE (H : CNumFacts N) {pt : (Fin 8 → ℝ) → OvPt} (P : CPoint pt) :
    OvDom cSecP (cDens pt nG
      fun i => ovGain (bS0 i.1 + bS3 i.1) (pt i.1).T (pt i.1).z) := by
  refine cCharts (fun i hi => P.ok _ hi.1.1) fun co hco yl zl => ?_
  obtain ⟨TS, TD, hTS, hTD⟩ := tablesE hco yl zl
  obtain ⟨C, hC, bC⟩ := ovGain_le
  refine cChart_dom P (fun i hi => hi.1.1) (fun i hi => hi.1.2) (fun i hi => hi.2) hTS hTD
    (cLead_nn hco) (fun i hi g hg => absurd hg List.not_mem_nil)
    (cG_le H hco (fun i hi => hi.1.1.1) (fun i hi => hi.1.1.2) (fun i hi => P.ok _ hi.1.1.1)
      fun i hi k => by rw [P.core i.1]; rcases co with _ | _ | _ | co <;> rfl)
    (fun _ _ => norm_nonneg _) ⟨C, hC, fun i hi => ?_⟩ fun i hi => ?_
  · have pos := hi.1.1.1
    refine bC _ (P.ok _ pos) _ (add_pos (bS0_pos pos) (bS3_pos pos))
      ((bS_le pos).trans (le_of_eq ?_))
    have hV := (bV_pos pos).ne'
    rw [P.core i.1]
    simp only [bPt]
    field_simp
  · have pos := hi.1.1.1
    have o := P.ok _ pos
    have := o.T; have := o.z₀; have := bS0_pos pos; have := bS3_pos pos
    unfold ovGain; positivity

/-- **The subtraction term of the smaller pair.** -/
private theorem kindC (H : CNumFacts N) :
    OvDom cSecQ (cDens bPt₀ nG fun i => (bPt₀ i.1).z) := by
  refine cCharts (fun i hi => bPt₀_ok hi.1.1) fun co hco yl zl => ?_
  obtain ⟨TS, hTS⟩ := tablesC hco yl zl
  refine cShift_dom bPt₀_point (fun i hi => hi.1.1) (fun i hi => hi.2) hTS (cLead_nn hco)
    (fun i hi g hg => ?_)
    (cG_le H hco (fun i hi => hi.1.1.1) (fun i hi => hi.1.1.2) (fun i hi => bPt₀_ok hi.1.1.1)
      fun i hi k => by rcases co with _ | _ | _ | co <;> rfl)
    (fun _ _ => norm_nonneg _) ⟨1, zero_le_one, fun i hi => ?_⟩
    fun i hi => (bPt₀_ok hi.1.1.1).z₀.le
  · have pos := hi.1.1.1
    rw [List.mem_singleton.1 hg]
    refine ovGateWT_ge (bPt₀_ok pos) ?_
    change i.1 0 + i.1 3 ≤ bW i.1
    refine hi.1.2.trans ?_
    have := bV_pos pos; have := pos 1; have := pos 4; have := pos 5; have := pos 6
    have a : 0 < i.1 4 * (i.1 5 + i.1 6) / bV i.1 := by positivity
    have b : 0 < i.1 1 * (i.1 5 + i.1 6) / bV i.1 := by positivity
    unfold bW bC2 bC7; linarith
  · have o := bPt₀_ok hi.1.1.1
    have e : ovMon ovZ (bPt₀ i.1).log = (bPt₀ i.1).z := by
      have : ovDot ovZ (bPt₀ i.1).log = Real.log (bPt₀ i.1).z := by
        simp only [ovZ, ovDot, OvPt.log]; push_cast; ring
      rw [ovMon, this, Real.exp_log o.z₀]
    simp only [ovSum_cons, ovSum_nil, add_zero, one_mul, e, le_refl]

/-! ### The densities in block coordinates -/

/-- The density of f3c with a general numerator. -/
@[expose] noncomputable def cBareN (N : MvPolynomial (Fin 10) ℤ) (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (cNu i - 1)) * (cU α : ℂ) ^ (-d / 2) *
    (Real.exp (-(cF α / cU α)) : ℂ) * aeval (cPt d α) N

private theorem prod_nu (α : Fin 8 → ℝ) : ∏ i, (α i : ℂ) ^ (cNu i - 1) =
    ((α 3 * (α 4 * α 5 * α 6) * α 7 : ℝ) : ℂ) := by
  simp [Fin.prod_univ_succ, cNu]; ring

/-- The weight of the two inner blocks. -/
private noncomputable def exp₁ (α : Fin 8 → ℝ) : ℝ :=
  Real.exp (-(bV α * (α 4 / bV α + (α 5 / bV α + α 6 / bV α)) ^ 2)) *
    Real.exp (-(bW α * bY α ^ 2))

/-- The numerical factor of the leading part. -/
private noncomputable def leadK (d : ℂ) : ℂ := 16 * (d - 1) * (d - 2) ^ 2 * (d + 2) * (d + 4)

section Pos

variable {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i)
include h

private theorem fP_eq : cFP α / cUP α =
    bV α * (α 4 / bV α + (α 5 / bV α + α 6 / bV α)) ^ 2 + bW α * bY α ^ 2 := by
  have hV := (bV_pos h).ne'; have hW := (bW_pos h).ne'; have hU := (cUP_pos h).ne'
  have e1 : bW α * bY α = bC7 α := by unfold bY; field_simp
  have e2 : bV α * bC7 α = bV α * α 7 + α 1 * (α 5 + α 6) := by unfold bC7; field_simp
  have e3 : bV α * cFP α = (α 4 + α 5 + α 6) ^ 2 * cUP α +
      (bV α * α 7 + α 1 * (α 5 + α 6)) ^ 2 := by
    unfold cFP cUP bV; ring
  rw [div_eq_iff hU]
  refine mul_left_cancel₀ hV ?_
  rw [e3, ← e2, ← e1, ← bVW h]
  field_simp
  ring

private theorem termP_eq (d : ℂ) : cTermP d α =
    ((α 3 * (α 4 * α 5 * α 6) * α 7 : ℝ) : ℂ) * ((bV α * bW α : ℝ) : ℂ) ^ (-d / 2) *
      (exp₁ α : ℂ) * (leadK d * cG d (cP22 α) (cP23 α) (cP33 α)) *
        ovLast d (α 0 + α 3) (α 3 / (α 0 + α 3)) := by
  have hA : 0 < α 0 + α 3 := add_pos (h 0) (h 3)
  have hW := mul_pos (bV_pos h) (bW_pos h)
  have e : Real.exp (-(cFP α / cUP α + α 3 ^ 2 / (α 0 + α 3))) =
      exp₁ α * Real.exp (-((α 0 + α 3) * (α 3 / (α 0 + α 3)) ^ 2)) := by
    rw [exp₁, ← Real.exp_add, ← Real.exp_add, fP_eq h]
    congr 1
    have : (α 0 + α 3) * (α 3 / (α 0 + α 3)) ^ 2 = α 3 ^ 2 / (α 0 + α 3) := by field_simp
    rw [this]; ring
  rw [cTermP, prod_nu, e, ← bVW h, Complex.ofReal_mul (bV α * bW α),
    Complex.mul_cpow_ofReal_nonneg hW.le hA.le, cMeanP, cSP, ovLast, leadK]
  push_cast
  ring

private theorem bareN_eq (N : MvPolynomial (Fin 10) ℤ) (d : ℂ) : cBareN N d α =
    ((α 3 * (α 4 * α 5 * α 6) * α 7 : ℝ) : ℂ) * ((bV α * bW α * bT α : ℝ) : ℂ) ^ (-d / 2) *
      ((bPt α).exp : ℂ) * (aeval (cPt d α) N - cLeadZ d α (bZ α)) +
    ((α 3 * (α 4 * α 5 * α 6) * α 7 : ℝ) : ℂ) * ((bV α * bW α : ℝ) : ℂ) ^ (-d / 2) *
      (exp₁ α : ℂ) * (leadK d * cG d (cP22 α) (cP23 α) (cP33 α)) * ovLast d (bT α) (bZ α) := by
  have hW := mul_pos (bV_pos h) (bW_pos h)
  have e : (bPt α).exp = exp₁ α * Real.exp (-(bT α * bZ α ^ 2)) := rfl
  rw [cBareN, prod_nu, bPt_exp h, cU_eq_VWT h, e, Complex.ofReal_mul (bV α * bW α),
    Complex.mul_cpow_ofReal_nonneg hW.le (bT_pos h).le, ovLast, cLeadZ, leadK]
  push_cast
  ring

omit h in
private theorem norm_cpow {x : ℝ} (hx : 0 < x) (d : ℂ) :
    ‖(x : ℂ) ^ (-d / 2)‖ = x ^ (-d.re / 2) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; congr 1; simp

omit h in
private theorem leadK_le {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 48) : ‖leadK d‖ ≤ 100000 := by
  have n : ∀ a : ℝ, ‖d + (a : ℂ)‖ ≤ 1 + |4 + a| := fun a => by
    have e : d + (a : ℂ) = (d - 4) + ((4 + a : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have b1 := n (-1); have b2 := n (-2); have b3 := n 2; have b4 := n 4
  norm_num [← sub_eq_add_neg] at b1 b2 b3 b4
  rw [leadK]
  simp only [norm_mul, norm_pow, Complex.norm_ofNat]
  calc _ ≤ (16 : ℝ) * 4 * 3 ^ 2 * 7 * 9 := by gcongr
    _ ≤ _ := by norm_num

/-- The pointwise bound in the first sector. -/
private theorem bareN_sub_le (N : MvPolynomial (Fin 10) ℤ) {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 48) :
    ‖cBareN N d α - cTermP d α‖ ≤
      cDens bPt (fun i => ‖aeval (cPt i.2 i.1) N - cLeadZ i.2 i.1 (bZ i.1)‖) (fun _ => 1) (α, d) +
      100000 * 30000 *
        (cDens bPt nG (fun i => ovGain (bS0 i.1 + bS3 i.1) (bPt i.1).T (bPt i.1).z) (α, d) +
          cDens bPt₀ nG (fun i => ovGain (bS0 i.1 + bS3 i.1) (bPt₀ i.1).T (bPt₀ i.1).z)
            (α, d)) := by
  have hW := mul_pos (bV_pos h) (bW_pos h)
  have hT := bT_pos h
  have hA : 0 < α 0 + α 3 := add_pos (h 0) (h 3)
  have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have m0 : 0 < α 3 * (α 4 * α 5 * α 6) * α 7 := by positivity
  have x0 : 0 < exp₁ α := by unfold exp₁; positivity
  have x1 : 0 < (bPt α).exp := by unfold OvPt.exp; positivity
  have hch := ov_change (hd.trans (by norm_num)) (h 0) (h 3) (bS0_pos h) (bS3_pos h)
    (A := α 0 + α 3) (T := bT α) (z := bZ α) (w := α 3 / (α 0 + α 3)) rfl rfl rfl rfl
  rw [bareN_eq h, termP_eq h, add_sub_assoc, ← mul_sub]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_mul, norm_mul, norm_mul, norm_cpow (mul_pos hW hT), Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg m0.le, Real.norm_of_nonneg x1.le]
    simp only [cDens, mul_one]; rfl
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow hW, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg m0.le, Real.norm_of_nonneg x0.le]
    have r0 := Real.rpow_nonneg hW.le (-d.re / 2)
    have g0 := norm_nonneg (cG d (cP22 α) (cP23 α) (cP33 α))
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (leadK_le hd) g0)
      (by positivity)) hch (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have e1 : (bV α * bW α * bT α) ^ (-d.re / 2) =
        (bV α * bW α) ^ (-d.re / 2) * bT α ^ (-d.re / 2) := Real.mul_rpow hW.le hT.le
    have e2 : (bV α * bW α * (α 0 + α 3)) ^ (-d.re / 2) =
        (bV α * bW α) ^ (-d.re / 2) * (α 0 + α 3) ^ (-d.re / 2) := Real.mul_rpow hW.le hA.le
    have e3 : (bPt α).exp = exp₁ α * Real.exp (-(bT α * bZ α ^ 2)) := rfl
    have e4 : (bPt₀ α).exp =
        exp₁ α * Real.exp (-((α 0 + α 3) * (α 3 / (α 0 + α 3)) ^ 2)) := rfl
    simp only [cDens, e3, e4, ovLastB, nG]
    simp only [bPt, bPt₀, e1, e2]
    ring

private theorem termP_le {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 48) :
    ‖cTermP d α‖ ≤ 100000 * 5 * cDens bPt₀ nG (fun i => (bPt₀ i.1).z) (α, d) := by
  have hW := mul_pos (bV_pos h) (bW_pos h)
  have hA : 0 < α 0 + α 3 := add_pos (h 0) (h 3)
  have h0 := h 0
  have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have m0 : 0 < α 3 * (α 4 * α 5 * α 6) * α 7 := by positivity
  have x0 : 0 < exp₁ α := by unfold exp₁; positivity
  have hl := ovLast_norm (hd.trans (by norm_num)) hA (z := α 3 / (α 0 + α 3)) (by positivity)
    ((div_le_one hA).2 (by linarith))
  rw [termP_eq h, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow hW,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg m0.le, Real.norm_of_nonneg x0.le]
  have r0 := Real.rpow_nonneg hW.le (-d.re / 2)
  have g0 := norm_nonneg (cG d (cP22 α) (cP23 α) (cP33 α))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (leadK_le hd) g0)
    (by positivity)) hl (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have e2 : (bV α * bW α * (α 0 + α 3)) ^ (-d.re / 2) =
      (bV α * bW α) ^ (-d.re / 2) * (α 0 + α 3) ^ (-d.re / 2) := Real.mul_rpow hW.le hA.le
  have e4 : (bPt₀ α).exp =
      exp₁ α * Real.exp (-((α 0 + α 3) * (α 3 / (α 0 + α 3)) ^ 2)) := rfl
  simp only [cDens, e4, nG]
  simp only [bPt₀, e2]
  ring

end Pos

/-- The first sector. -/
private theorem secP_dom (H : CNumFacts N) :
    OvDom cSecP fun i => ‖cBareN N i.2 i.1 - cTermP i.2 i.1‖ :=
  ((cKindA H).add (((kindE H bPt_point).add (kindE H bPt₀_point)).const_mul
    (by norm_num : (0 : ℝ) ≤ 100000 * 30000))).mono fun _ hi => bareN_sub_le hi.1.1 N hi.1.2

/-- The subtraction term in the sector where its pair is smaller. -/
private theorem secQ_dom (H : CNumFacts N) : OvDom cSecQ fun i => ‖cTermP i.2 i.1‖ :=
  ((kindC H).const_mul (by norm_num : (0 : ℝ) ≤ 100000 * 5)).mono
    fun _ hi => termP_le hi.1.1 hi.1.2

/-! ### The reflection -/

/-- The permutation of the lines under the reflection. -/
private def swapPerm : Equiv.Perm (Fin 8) where
  toFun := ![2, 1, 0, 7, 6, 5, 4, 3]
  invFun := ![2, 1, 0, 7, 6, 5, 4, 3]
  left_inv := by decide
  right_inv := by decide

private theorem swap_preserving : MeasurePreserving cSwap := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin 8 => ℝ) swapPerm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin 8 => ℝ) swapPerm : (Fin 8 → ℝ) → Fin 8 → ℝ) =
      cSwap := by
    funext α i
    rw [MeasurableEquiv.coe_piCongrLeft]
    obtain ⟨j, rfl⟩ := swapPerm.surjective i
    rw [Equiv.piCongrLeft_apply_apply]
    fin_cases j <;> rfl
  rwa [e] at h

/-- Domination is invariant under the reflection. -/
theorem OvDom.swap {S : Set ((Fin 8 → ℝ) × ℂ)} {F : (Fin 8 → ℝ) × ℂ → ℝ} (h : OvDom S F) :
    OvDom {i | (cSwap i.1, i.2) ∈ S} fun i => F (cSwap i.1, i.2) := by
  obtain ⟨g, hg, b⟩ := h
  refine ⟨fun α => g (cSwap α), ?_, fun i hi => b _ hi⟩
  have e : cSwap ⁻¹' ovOrth = ovOrth := by
    ext α
    refine ⟨fun h' => ?_, fun h' => cSwap_pos h'⟩
    have := cSwap_pos h'
    rwa [cSwap_cSwap] at this
  have hm := swap_preserving.restrict_preimage measurableSet_ovOrth
  rw [e] at hm
  exact hm.integrable_comp_of_integrable hg

theorem cS_cSwap (α : Fin 8 → ℝ) : cS (cSwap α) 0 = cS α 2 ∧ cS (cSwap α) 1 = cS α 1 ∧
    cS (cSwap α) 2 = cS α 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cS, cU_cSwap] <;> congr 1 <;>
    simp [cMat, cVec, cSwap, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

theorem cC_cSwap (α : Fin 8 → ℝ) : cC (cSwap α) 0 0 = cC α 2 2 ∧ cC (cSwap α) 0 1 = cC α 1 2 ∧
    cC (cSwap α) 0 2 = cC α 0 2 ∧ cC (cSwap α) 1 1 = cC α 1 1 ∧ cC (cSwap α) 1 2 = cC α 0 1 ∧
      cC (cSwap α) 2 2 = cC α 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cC, cU_cSwap] <;> congr 1 <;>
    simp [cMat, cSwap, Matrix.adjugate_fin_three] <;> ring

/-- **The reflection of the density.** -/
theorem cBareN_cSwap (N : MvPolynomial (Fin 10) ℤ) (d : ℂ) (α : Fin 8 → ℝ) :
    cBareN (cNumSwap N) d (cSwap α) = cBareN N d α := by
  have e1 : aeval (cPt d (cSwap α)) (cNumSwap N) = aeval (cPt d α) N := by
    rw [cNumSwap, aeval_rename]
    congr 2
    obtain ⟨a0, a1, a2⟩ := cS_cSwap α
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := cC_cSwap α
    funext i
    fin_cases i <;> simp [cPt, a0, a1, a2, b0, b1, b2, b3, b4, b5]
  rw [cBareN, cBareN, e1, prod_nu, prod_nu, cU_cSwap, cF_cSwap]
  have : cSwap α 3 * (cSwap α 4 * cSwap α 5 * cSwap α 6) * cSwap α 7 =
      α 3 * (α 4 * α 5 * α 6) * α 7 := by
    change α 7 * (α 6 * α 5 * α 4) * α 3 = _; ring
  rw [this]

/-! ### The domination theorem -/

/-- **An integrable majorant of the subtracted density of f3c**, uniform for `‖d - 4‖ ≤ 1 / 48`,
under the facts about the numerator and its mirror image. -/
theorem cSub_dominated_of_facts (H : CNumFacts cNum) (H' : CNumFacts (cNumSwap cNum)) :
    SepDom volume {α : Fin 8 → ℝ | ∀ i, 0 < α i} (Metric.closedBall 4 (1 / 48)) cSub := by
  have swP : ∀ i ∈ cSecQ, (cSwap i.1, i.2) ∈ cSecP := fun i hi =>
    ⟨⟨cSwap_pos hi.1.1, hi.1.2⟩, hi.2⟩
  have swQ : ∀ i ∈ cSecP, (cSwap i.1, i.2) ∈ cSecQ := fun i hi =>
    ⟨⟨cSwap_pos hi.1.1, hi.1.2⟩, hi.2⟩
  have d1 : OvDom cSecP fun i => ‖cSub i.2 i.1‖ :=
    ((secP_dom H).add ((OvDom.swap (secQ_dom H)).subset swQ)).mono fun i _ => norm_sub_le _ _
  have d2 : OvDom cSecQ fun i => ‖cSub i.2 i.1‖ :=
    (((OvDom.swap (secP_dom H')).subset swP).add (secQ_dom H)).mono fun i _ => by
      have e : cSub i.2 i.1 = (cBareN (cNumSwap cNum) i.2 (cSwap i.1) -
          cTermP i.2 (cSwap i.1)) - cTermP i.2 i.1 := by
        rw [cBareN_cSwap]
        change cBareN cNum i.2 i.1 - cTermP i.2 i.1 - cTermP i.2 (cSwap i.1) = _
        ring
      rw [e]; exact norm_sub_le _ _
  obtain ⟨g, hg, b⟩ := d1.union d2
  refine ⟨g, hg, fun d hd α hα => b (α, d) ?_⟩
  have hb : (α, d) ∈ cBase := ⟨hα, by simpa [dist_eq_norm] using hd⟩
  exact (le_total (α 2 + α 7) (α 0 + α 3)).imp (fun h => ⟨hb, h⟩) fun h => ⟨hb, h⟩

end QED.ThreeLoopE.SetEF3c
