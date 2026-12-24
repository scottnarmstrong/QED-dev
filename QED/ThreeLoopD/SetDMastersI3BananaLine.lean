/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8BananaPoly
public import QED.ThreeLoopD.SetDMastersI3Val8Wire
public import QED.ThreeLoopD.SetDMastersI3Def
public import QED.DimReg.IrrDim
import QED.DimReg.ThreeLoopVal8SectorComparison

/-!
# Continuation of the two banana faces along the physical dimensions

The four-line vacuum and on-shell graphs have the same continuation
order. Their bounds hold on a common strip containing zero and a
region of absolute convergence.
-/

@[expose] public section

open Complex Set QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop
open QED.Algebra.IBPCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopD

open SetDCertFull

/-- The four-line labels for I₁₂ and I₁₃. -/
noncomputable def bananaLabel (vac : Bool) : List ℤ :=
  if vac then SetDCertI3.sdM13.1 else SetDCertI3.sdM12.1

/-- A common physical strip for the four-line sector continuations. -/
def bananaStrip : Set ℂ := {ε | -(1 / 10) < ε.re ∧ ε.re < 1}

/-- The physical Lee–Pomeransky integral continued by the sector subtractions. -/
noncomputable def bananaLP (vac : Bool) (ε : ℂ) : ℂ :=
  (bananaSector vac).lpCont 3 (fun _ _ => 1) i3PhysDim ε

private def bananaLeafForm (vac : Bool) (T : Finset (Fin 4))
    (ps : List (Fin 4 × Fin 4)) (k : Fin 4) : AffForm :=
  leafForm (bananaDegrees vac) (flagsOf T) ps ((bananaSector vac).leafMin T ps) k

private theorem bananaLeafS (vac : Bool) (ε : ℂ) (T : Finset (Fin 4))
    (ps : List (Fin 4 × Fin 4)) (k : Fin 4) :
    let f := bananaLeafForm vac T ps k
    (bananaSector vac).leafS T ps (fun _ _ => 1) i3PhysDim ε k =
      (bananaBase f : ℂ) - (f.2.2 : ℂ) * ε := by
  dsimp only
  unfold bananaLeafForm
  have H := leafExp_eq_eval_leafForm (bananaDegrees vac) (flagsOf T) ps
    ((bananaSector vac).leafMin T ps) (fun _ => 1) (i3PhysDim ε) k
  rw [flagSet_flagsOf] at H
  simp only [LPSectorData.leafS, bananaSector] at H ⊢
  rw [H]
  simp only [AffForm.eval, bananaBase, sum_map_finRange, mul_one, i3PhysDim]
  push_cast
  ring

private theorem bananaFormBounds (vac : Bool) {T : Finset (Fin 4)} {ps : List (Fin 4 × Fin 4)}
    (hp : ps ∈ ((bananaSector vac).tree T).paths) (k : Fin 4) :
    let f := bananaLeafForm vac T ps k
    (-2 ≤ bananaBase f ∧ -2 ≤ bananaBase f - f.2.2 ∧
      (f.2.2 = 0 → 1 ≤ bananaBase f) ∧ -24 ≤ 10 * bananaBase f + f.2.2 ∧
      1 ≤ 4 * bananaBase f - 3 * f.2.2) := by
  have H := (bananaBoxCheck vac T).2 ps hp k
  simpa only [bananaLeafForm, LPSectorData.leafMin, bananaSector, bananaFormOk,
    decide_eq_true_eq, ge_iff_le] using H.2

private theorem bananaBase_reGt (vac : Bool) {ε : ℂ} (hε : ε ∈ bananaStrip) :
    (bananaSector vac).ReGt (fun _ _ => 1) i3PhysDim (-(3 : ℕ)) ε := by
  obtain ⟨hl, hu⟩ := hε
  intro T ps hp k
  rw [bananaLeafS]
  simp only [sub_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, Nat.cast_ofNat]
  let f := bananaLeafForm vac T ps k
  obtain ⟨_, h1, _, h2, _⟩ := bananaFormBounds vac hp k
  have h1' : -2 ≤ (bananaBase f : ℝ) - (f.2.2 : ℝ) := by exact_mod_cast h1
  have h2' : -24 ≤ 10 * (bananaBase f : ℝ) + (f.2.2 : ℝ) := by exact_mod_cast h2
  change -3 < (bananaBase f : ℝ) - (f.2.2 : ℝ) * ε.re
  have hL : 0 ≤ (1 - ε.re) * (10 * (bananaBase f : ℝ) + (f.2.2 : ℝ) + 24) :=
    mul_nonneg (by linarith) (by linarith)
  have hR : 0 ≤ (10 * ε.re + 1) * ((bananaBase f : ℝ) - (f.2.2 : ℝ) + 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private theorem banana_regular_of_irr (vac : Bool) {ε : ℂ} (hd : Irr (4 - 2 * ε))
    (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (hp : ps ∈ ((bananaSector vac).tree T).paths)
    (k : Fin 4) (j : ℕ) :
    (bananaSector vac).leafS T ps (fun _ _ => 1) i3PhysDim ε k + j ≠ 0 := by
  let f := bananaLeafForm vac T ps k
  rw [bananaLeafS]
  change ((bananaBase f : ℂ) - (f.2.2 : ℂ) * ε + (j : ℂ)) ≠ 0
  intro he
  by_cases h : f.2.2 = 0
  · have H : 1 ≤ bananaBase f := (bananaFormBounds vac hp k).2.2.1 h
    have H' : (1 : ℝ) ≤ bananaBase f := by exact_mod_cast H
    have hr := congrArg Complex.re he
    simp only [h, Int.cast_zero, zero_mul, sub_zero, add_re, intCast_re, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact hd.exponent_ne_zero h j he

private theorem banana_regular (vac : Bool) {ε : ℂ} (him : ε.im ≠ 0)
    (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (hp : ps ∈ ((bananaSector vac).tree T).paths)
    (k : Fin 4) (j : ℕ) :
    (bananaSector vac).leafS T ps (fun _ _ => 1) i3PhysDim ε k + j ≠ 0 :=
  banana_regular_of_irr vac (irr_dim him) T ps hp k j

theorem meromorphicOn_bananaLP (vac : Bool) : MeromorphicOn (bananaLP vac) bananaStrip := by
  intro ε hε
  unfold bananaLP
  exact (bananaSector vac).meromorphicAt_lpCont 3 (fun _ => differentiable_const _)
    differentiable_i3PhysDim (bananaBase_reGt vac hε)

theorem analyticAt_bananaLP (vac : Bool) {ε : ℂ} (hε : ε ∈ bananaStrip) (him : ε.im ≠ 0) :
    AnalyticAt ℂ (bananaLP vac) ε := by
  unfold bananaLP
  exact (bananaSector vac).analyticAt_lpCont 3 (fun _ => differentiable_const _)
    differentiable_i3PhysDim (bananaBase_reGt vac hε) (banana_regular vac him)

private theorem banana_reGt_converges (vac : Bool) {ε : ℂ}
    (hε : 3 / 4 < ε.re) (hε' : ε.re < 19 / 25) :
    (bananaSector vac).ReGt (fun _ _ => 1) i3PhysDim 0 ε := by
  intro T ps hp k
  rw [bananaLeafS]
  simp only [sub_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]
  let f := bananaLeafForm vac T ps k
  obtain ⟨_, h1, _, _, h2⟩ := bananaFormBounds vac hp k
  have h1' : -2 ≤ (bananaBase f : ℝ) - (f.2.2 : ℝ) := by exact_mod_cast h1
  have h2' : 1 ≤ 4 * (bananaBase f : ℝ) - 3 * (f.2.2 : ℝ) := by exact_mod_cast h2
  change 0 < (bananaBase f : ℝ) - (f.2.2 : ℝ) * ε.re
  have hL : 0 ≤ (1 - ε.re) * (4 * (bananaBase f : ℝ) - 3 * (f.2.2 : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hR : 0 ≤ (4 * ε.re - 3) * ((bananaBase f : ℝ) - (f.2.2 : ℝ) + 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Agreement with the absolute LP integral on an open convergence strip. -/
theorem bananaLP_eq_integral (vac : Bool) {ε : ℂ}
    (hε : 3 / 4 < ε.re) (hε' : ε.re < 19 / 25) :
    LPConvergent (fun x : Fin 4 → ℝ => (bananaPoly vac).eval x) (fun _ => 1) (i3PhysDim ε) ∧
    bananaLP vac ε = lpIntegral
      (fun x : Fin 4 → ℝ => (bananaPoly vac).eval x) (fun _ => 1) (i3PhysDim ε) := by
  have hp := banana_reGt_converges vac hε hε'
  change LPConvergent (fun x => (bananaSector vac).G.eval x) _ _ ∧
    bananaLP vac ε = lpIntegral (fun x => (bananaSector vac).G.eval x) _ _
  constructor
  · exact (bananaSector vac).lpConvergent_of_re (ν := fun _ _ => 1)
      differentiable_i3PhysDim hp
  · unfold bananaLP
    exact ((bananaSector vac).lpIntegral_eq_lpCont 3 (ν := fun _ _ => 1)
      differentiable_i3PhysDim hp).symm

/-- At irrational dimensions on the strip, val8 is the four-line sector
continuation times its Lee–Pomeransky normalization. -/
theorem val8_bananaLabel_eq_of_irr (vac : Bool) {ε : ℂ} (he : ε ∈ bananaStrip)
    (hd : Irr (4 - 2 * ε)) :
    val8 (toVec 9 (bananaLabel vac)) (i3PhysDim ε) =
      Gamma (i3PhysDim ε / 2) / Gamma (2 * i3PhysDim ε - 4) * bananaLP vac ε := by
  let n := toVec 9 (bananaLabel vac)
  let g := bananaEmb vac
  have hn : ∀ i, 0 ≤ n i := by cases vac <;> decide +kernel
  have h8 : n 8 = 0 := by cases vac <;> decide +kernel
  have ha (j : Fin 9) : j ∈ range g ↔ 0 < n j := by cases vac <;> fin_cases j <;> decide +kernel
  have hν : (fun _ : Fin 4 => (1 : ℂ)) = fun i => (n (g i) : ℂ) := by
    funext i
    have H : n (g i) = 1 := by cases vac <;> fin_cases i <;> decide +kernel
    simp [H]
  have hlast (i : Fin 4) : g i ≠ 8 := by cases vac <;> fin_cases i <;> decide +kernel
  have hlin : face8HasLinearTerms (bananaLabel vac) = true := by cases vac <;> decide +kernel
  have hS (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4))
      (hp : ps ∈ ((bananaSector vac).tree T).paths) (k : Fin 4) :
      1 ≤ slopeZ (fun _ : Fin 4 => 4) 5 (bananaLeafForm vac T ps k) := by
    have H := ((bananaBoxCheck vac T).2 ps hp k).1
    simp only [formOk, Bool.and_eq_true, decide_eq_true_eq] at H
    exact H.1
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 g hlast
  have hval := val8_eq_lpCont_active (bananaSector vac) (fun _ => 4) 5 (by decide)
    g σ hg n hn h8 ha (bananaPoly_eval vac) (bananaPoly_pos vac)
    (face8_linear_witness _ hlin _ ha) hS (ν := fun _ _ => 1) (d := i3PhysDim) (z := ε) 3 hν hd
    (bananaBase_reGt vac he) (banana_regular_of_irr vac hd)
  have hsum : ∑ i : Fin 9, (n i : ℂ) = 4 := by
    exact_mod_cast (show ∑ i : Fin 9, n i = 4 by cases vac <;> decide +kernel)
  have hmax : ∀ i : Fin 9, max 1 (n i) = 1 := by cases vac <;> decide +kernel
  change val8 n _ = _
  rw [hval]
  simp only [mellinActiveFactor8, hsum, hmax, Int.cast_one, Gamma_one, inv_one,
    Finset.prod_const_one, mul_one, div_eq_mul_inv, bananaLP]

/-- At nonreal dimensions on the strip, val8 is the four-line sector
continuation times its Lee–Pomeransky normalization. -/
theorem val8_bananaLabel_eq (vac : Bool) {ε : ℂ} (he : ε ∈ bananaStrip) (him : ε.im ≠ 0) :
    val8 (toVec 9 (bananaLabel vac)) (i3PhysDim ε) =
      Gamma (i3PhysDim ε / 2) / Gamma (2 * i3PhysDim ε - 4) * bananaLP vac ε :=
  val8_bananaLabel_eq_of_irr vac he (irr_dim him)

end QED.ThreeLoopD
