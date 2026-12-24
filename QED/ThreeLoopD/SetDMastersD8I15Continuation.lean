/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I15Poly
public import QED.ThreeLoopD.SetDMastersD8I15Sunrise
public import QED.DimReg.IrrDim
import QED.DimReg.ThreeLoopVal8SectorComparison
import QED.DimReg.ThreeLoopVal8ContPoint

/-!
# Continuation of the tadpole index on the I₁₅ face

The tadpole index can be shifted at fixed dimension to reach absolute
convergence. The sunrise is independent of that index, and its
normalized tadpole factor continues back to index one.
-/

public section

open Complex Filter Set Topology MeasureTheory QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopD

open SetDCertFull

private def i15D (ε : ℂ) : ℂ := 4 - 2 * ε

private theorem differentiable_i15D : Differentiable ℂ i15D := by
  unfold i15D
  fun_prop

private def i15Shift (l : ℂ) : Fin 4 → ℂ := ![1, 1, 1, 1 + l]

private theorem differentiable_i15Shift (i : Fin 4) : Differentiable ℂ (fun l => i15Shift l i) := by
  fin_cases i
  all_goals unfold i15Shift; dsimp; fun_prop

private def i15Form (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (k : Fin 4) : AffForm :=
  leafForm d8I15Degrees (flagsOf T) ps (d8I15Sector.leafMin T ps) k

private theorem i15Bounds {T : Finset (Fin 4)} {ps : List (Fin 4 × Fin 4)}
    (hp : ps ∈ (d8I15Sector.tree T).paths) (k : Fin 4) :
    let f := i15Form T ps k
    let A := d8I15Base f
    let B := f.2.2
    let C := f.2.1.getD 3 0
    1 ≤ slopeZ d8I15Weight 3 f ∧ -1 ≤ A ∧ |B| ≤ 4 ∧ |C| ≤ 1 ∧
      (B = 0 → 1 ≤ A) ∧ 1 ≤ 8 * A - 5 * B + 4 * C := by
  have H := (d8I15BoxCheck T).2 ps (by simpa only [d8I15Sector] using hp) k
  simpa only [i15Form, LPSectorData.leafMin, d8I15Sector] using H

private theorem i15LeafS_eval (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (k : Fin 4)
    (ν : ℂ → Fin 4 → ℂ) (d : ℂ → ℂ) (q : ℂ) :
    d8I15Sector.leafS T ps ν d q k = (i15Form T ps k).eval (ν q) (d q) := by
  have H := leafExp_eq_eval_leafForm d8I15Degrees (flagsOf T) ps
    (d8I15Sector.leafMin T ps) (ν q) (d q) k
  rw [flagSet_flagsOf] at H
  simpa only [i15Form, LPSectorData.leafS, d8I15Sector] using H

private theorem i15LeafS_physical (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (k : Fin 4)
    (ε : ℂ) :
    let f := i15Form T ps k
    d8I15Sector.leafS T ps (fun _ _ => 1) i15D ε k =
      (d8I15Base f : ℂ) - (f.2.2 : ℂ) * ε := by
  dsimp only
  rw [i15LeafS_eval]
  simp only [AffForm.eval, d8I15Base, sum_map_finRange, mul_one, i15D]
  push_cast
  ring

private theorem i15LeafS_shift (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (k : Fin 4)
    (ε l : ℂ) :
    let f := i15Form T ps k
    d8I15Sector.leafS T ps i15Shift (fun _ => i15D ε) l k =
      (d8I15Base f : ℂ) - (f.2.2 : ℂ) * ε + (f.2.1.getD 3 0 : ℂ) * l := by
  dsimp only
  rw [i15LeafS_eval]
  simp only [AffForm.eval, d8I15Base, sum_map_finRange, Fin.sum_univ_four, i15Shift, i15D]
  push_cast
  change _ + (_ * 1 + _ * 1 + _ * 1 + _ * (1 + l)) + _ = _
  simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

private theorem i15LeafS_shift_re (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (k : Fin 4)
    (ε l : ℂ) :
    let f := i15Form T ps k
    (d8I15Sector.leafS T ps i15Shift (fun _ => i15D ε) l k).re =
      (d8I15Base f : ℝ) - (f.2.2 : ℝ) * ε.re + (f.2.1.getD 3 0 : ℝ) * l.re := by
  rw [i15LeafS_shift]
  simp only [add_re, sub_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]

private theorem i15_reGt_physical {ε : ℂ} (hε : |ε.re| < 13 / 20) :
    d8I15Sector.ReGt (fun _ _ => 1) i15D (-(5 : ℕ)) ε := by
  intro T ps hp k
  rw [i15LeafS_physical]
  let f := i15Form T ps k
  obtain ⟨_, hA, hB, _⟩ := i15Bounds hp k
  have hA' : -1 ≤ (d8I15Base f : ℝ) := by exact_mod_cast hA
  have hB' : |(f.2.2 : ℝ)| ≤ 4 := by exact_mod_cast hB
  have h : |(f.2.2 : ℝ) * ε.re| < 3 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hB' (abs_nonneg ε.re)]
  norm_num [sub_re, mul_re]
  linarith [(abs_lt.mp h).2]

private theorem i15_regular_physical_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε))
    (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (hp : ps ∈ (d8I15Sector.tree T).paths)
    (k : Fin 4) (j : ℕ) :
    d8I15Sector.leafS T ps (fun _ _ => 1) i15D ε k + j ≠ 0 := by
  rw [i15LeafS_physical]
  let f := i15Form T ps k
  change ((d8I15Base f : ℂ) - (f.2.2 : ℂ) * ε + (j : ℂ)) ≠ 0
  intro h
  by_cases hb : f.2.2 = 0
  · have H : (1 : ℝ) ≤ d8I15Base f := by
      exact_mod_cast (i15Bounds hp k).2.2.2.2.1 hb
    have H' := congrArg Complex.re h
    simp only [hb, Int.cast_zero, zero_mul, sub_zero, add_re, intCast_re, natCast_re, zero_re] at H'
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact hd.exponent_ne_zero hb j h

private theorem i15_regular_physical {ε : ℂ} (him : ε.im ≠ 0)
    (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (hp : ps ∈ (d8I15Sector.tree T).paths)
    (k : Fin 4) (j : ℕ) : d8I15Sector.leafS T ps (fun _ _ => 1) i15D ε k + j ≠ 0 :=
  i15_regular_physical_of_irr (irr_dim him) T ps hp k j

private theorem i15_reGt_shift {ε l : ℂ} (hε : |ε.re| < 13 / 20) (hl : |l.re| < 7 / 10) :
    d8I15Sector.ReGt i15Shift (fun _ => i15D ε) (-(5 : ℕ)) l := by
  intro T ps hp k
  rw [i15LeafS_shift_re]
  let f := i15Form T ps k
  obtain ⟨_, hA, hB, hC, _⟩ := i15Bounds hp k
  have hA' : -1 ≤ (d8I15Base f : ℝ) := by exact_mod_cast hA
  have hB' : |(f.2.2 : ℝ)| ≤ 4 := by exact_mod_cast hB
  have hC' : |(f.2.1.getD 3 0 : ℝ)| ≤ 1 := by exact_mod_cast hC
  have h₁ : |(f.2.2 : ℝ) * ε.re| < 3 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hB' (abs_nonneg ε.re)]
  have h₂ : |(f.2.1.getD 3 0 : ℝ) * l.re| < 1 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hC' (abs_nonneg l.re)]
  change -5 < (d8I15Base f : ℝ) - (f.2.2 : ℝ) * ε.re + (f.2.1.getD 3 0 : ℝ) * l.re
  linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).1]

private theorem i15_reGt_absolute {ε l : ℂ} (he : |ε.re - 5 / 8| < 1 / 40)
    (hl : |l.re - 1 / 2| < 1 / 100) : d8I15Sector.ReGt i15Shift (fun _ => i15D ε) 0 l := by
  intro T ps hp k
  rw [i15LeafS_shift_re]
  let f := i15Form T ps k
  obtain ⟨_, _, hB, hC, _, hc⟩ := i15Bounds hp k
  have hB' : |(f.2.2 : ℝ)| ≤ 4 := by exact_mod_cast hB
  have hC' : |(f.2.1.getD 3 0 : ℝ)| ≤ 1 := by exact_mod_cast hC
  have hc' : 1 ≤ 8 * (d8I15Base f : ℝ) - 5 * (f.2.2 : ℝ) + 4 * (f.2.1.getD 3 0 : ℝ) := by
    exact_mod_cast hc
  have h₁ : |(f.2.2 : ℝ) * (ε.re - 5 / 8)| < 1 / 10 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hB' (abs_nonneg (ε.re - 5 / 8))]
  have h₂ : |(f.2.1.getD 3 0 : ℝ) * (l.re - 1 / 2)| < 1 / 100 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hC' (abs_nonneg (l.re - 1 / 2))]
  change 0 < (d8I15Base f : ℝ) - (f.2.2 : ℝ) * ε.re + (f.2.1.getD 3 0 : ℝ) * l.re
  linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).1]

private noncomputable def i15LP (ε : ℂ) : ℂ :=
  d8I15Sector.lpCont 5 (fun _ _ => 1) i15D ε

/-- Continuation at the I₁₅ label with the Lee–Pomeransky prefactor. -/
@[expose]
noncomputable def d8I15PhysicalVal (ε : ℂ) : ℂ :=
  Gamma (2 - ε) / Gamma (4 - 4 * ε) * d8I15Sector.lpCont 5 (fun _ _ => 1) (fun z => 4 - 2 * z) ε

theorem meromorphicAt_d8I15PhysicalVal {ε : ℂ} (he : |ε.re| < 13 / 20) :
    MeromorphicAt d8I15PhysicalVal ε := by
  have h := d8I15Sector.meromorphicAt_lpCont 5 (fun _ => differentiable_const _)
    differentiable_i15D (i15_reGt_physical he)
  have g {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) : MeromorphicAt (fun z => Gamma (f z)) ε :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  exact ((g (f := fun z => 2 - z) (by fun_prop)).div
    (g (f := fun z => 4 - 4 * z) (by fun_prop))).mul h

/-- The irrational val8 values agree with the physical sector continuation. -/
theorem d8I15PhysicalVal_eq_val8_of_irr {ε : ℂ} (he : |ε.re| < 13 / 20) (hd : Irr (4 - 2 * ε)) :
    d8I15PhysicalVal ε = val8 (toVec 9 SetDCertFull.sdM15.1) (4 - 2 * ε) := by
  let n := toVec 9 SetDCertFull.sdM15.1
  have hn : ∀ i, 0 ≤ n i := by decide +kernel
  have h8 : n 8 = 0 := by decide +kernel
  have hν : (fun _ : Fin 4 => (1 : ℂ)) = fun i => (n (d8I15Emb i) : ℂ) := by
    funext i
    simp [n, d8I15Label_active]
  have hlin : SetDCertFull.face8HasLinearTerms SetDCertFull.sdM15.1 = true := by decide +kernel
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 d8I15Emb d8I15Emb_ne_last
  have hval := val8_eq_lpCont_active d8I15Sector d8I15Weight 3 (by decide)
    d8I15Emb σ hg n hn h8 d8I15Emb_label (fun x => (d8I15Poly_eval x).symm) d8I15Poly_pos
    (SetDCertFull.face8_linear_witness _ hlin _ d8I15Emb_label)
    (fun _ _ hp k => (i15Bounds hp k).1) (ν := fun _ _ => 1) (d := i15D) (z := ε)
    5 hν hd (i15_reGt_physical he) (i15_regular_physical_of_irr hd)
  have hsum : ∑ i : Fin 9, (n i : ℂ) = 4 := by
    exact_mod_cast (show ∑ i : Fin 9, n i = 4 by decide +kernel)
  have hmax : ∀ i : Fin 9, max 1 (n i) = 1 := by decide +kernel
  change Gamma (2 - ε) / Gamma (4 - 4 * ε) * i15LP ε = val8 n (i15D ε)
  rw [hval]
  simp only [mellinActiveFactor8, hsum, hmax, Int.cast_one, Gamma_one, inv_one,
    Finset.prod_const_one, mul_one, i15LP]
  rw [show i15D ε / 2 = 2 - ε by unfold i15D; ring,
    show 2 * i15D ε - 4 = 4 - 4 * ε by unfold i15D; ring]
  rfl

/-- The nonreal val8 values agree with the physical sector continuation. -/
theorem d8I15PhysicalVal_eq_val8 {ε : ℂ} (he : |ε.re| < 13 / 20) (him : ε.im ≠ 0) :
    d8I15PhysicalVal ε = val8 (toVec 9 SetDCertFull.sdM15.1) (4 - 2 * ε) :=
  d8I15PhysicalVal_eq_val8_of_irr he (irr_dim him)

private noncomputable def i15ShiftVal (ε l : ℂ) : ℂ :=
  d8I15Family.prefactor (i15Shift l) (i15D ε) *
    d8I15Sector.lpCont 5 i15Shift (fun _ => i15D ε) l

private theorem i15Shift_prefactor (ε l : ℂ) :
    d8I15Family.prefactor (i15Shift l) (i15D ε) =
      Gamma (2 - ε) / (Gamma (4 - 4 * ε - l) * Gamma (1 + l)) := by
  unfold FeynmanFamily.prefactor
  simp [Fin.prod_univ_four, Fin.sum_univ_four, i15Shift, d8I15Family, i15D, Gamma_one]
  rw [show (4 - 2 * ε) / 2 = 2 - ε by ring,
    show ((3 : ℂ) + 1) * (4 - 2 * ε) / 2 - (1 + 1 + 1 + (1 + l)) =
    4 - 4 * ε - l by ring]

private noncomputable def i15ShiftSunrise (ε l : ℂ) : ℂ :=
  Gamma (l + ε - 1) / Gamma (1 + l) * (Gamma (2 * ε - 1) * i15Feyn ε)

private theorem i15ShiftVal_eq_sunrise {ε l : ℂ} (he : |ε.re - 5 / 8| < 1 / 40)
    (hl : |l.re - 1 / 2| < 1 / 100) : i15ShiftVal ε l = i15ShiftSunrise ε l := by
  have hRe := i15_reGt_absolute he hl
  have hLP := d8I15Sector.lpConvergent_of_re (ν := i15Shift)
    (differentiable_const (i15D ε)) hRe
  have hEq := d8I15Sector.lpIntegral_eq_lpCont 5 (ν := i15Shift)
    (differentiable_const (i15D ε)) hRe
  change LPConvergent (fun x => d8I15Poly.eval x) (i15Shift l) (i15D ε) at hLP
  change lpIntegral (fun x => d8I15Poly.eval x) (i15Shift l) (i15D ε) = _ at hEq
  rw [← d8I15Family_lpPoly_eq] at hLP hEq
  rw [abs_sub_lt_iff] at he hl
  have hD : i15D ε = 2 * (2 - ε) := by unfold i15D; ring
  have h0 : 0 < ((1 + l) - (2 - ε)).re := by
    norm_num [sub_re, add_re]
    linarith [he.1, he.2, hl.1, hl.2]
  have hA : 0 < (3 + (1 + l) - 3 * (2 - ε)).re := by
    norm_num [sub_re, add_re, mul_re]
    linarith [he.1, he.2, hl.1, hl.2]
  have hB : 0 < (4 * (2 - ε) - 3 - (1 + l)).re := by
    norm_num [sub_re, add_re, mul_re]
    linarith [he.1, he.2, hl.1, hl.2]
  have hF := d8I15Family_factor h0 hA hB (by simpa only [i15Shift, hD] using hLP)
  have hSun := d8I15Sunrise_eq_i15Feyn (by linarith [he.2] : 1 / 2 < ε.re) hF.1
  have H : d8I15Family.integral (i15Shift l) (i15D ε) = i15ShiftSunrise ε l := by
    change d8I15Family.integral ![1, 1, 1, 1 + l] (i15D ε) = _
    rw [hD, hF.2, hSun, i15ShiftSunrise, show 1 + l - (2 - ε) = l + ε - 1 by ring]
  simpa only [FeynmanFamily.integral, hEq, i15ShiftVal] using H

private theorem i15ShiftVal_zero {ε : ℂ} (he : |ε.re - 5 / 8| < 1 / 40)
    (him : ε.im ≠ 0) : i15ShiftVal ε 0 = i15ShiftSunrise ε 0 := by
  let U : Set ℂ := {l | |l.re| < 7 / 10}
  let V : Set ℂ := {l | |l.re - 1 / 2| < 1 / 100}
  have hε : |ε.re| < 13 / 20 := by
    rw [abs_sub_lt_iff] at he
    exact abs_lt.mpr ⟨by linarith [he.2], by linarith [he.1]⟩
  have g {q : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f q) :
      MeromorphicAt (fun l => Gamma (f l)) q :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  have hMv : MeromorphicOn (i15ShiftVal ε) U := by
    intro l hl
    have h := d8I15Sector.meromorphicAt_lpCont 5 differentiable_i15Shift
      (differentiable_const (i15D ε)) (i15_reGt_shift hε hl)
    have hG := (MeromorphicAt.const (Gamma (2 - ε)) l).div
      ((g (f := fun z => 4 - 4 * ε - z) (by fun_prop)).mul
       (g (f := fun z => 1 + z) (by fun_prop)))
    have hh : i15ShiftVal ε = fun q => (Gamma (2 - ε) /
        (Gamma (4 - 4 * ε - q) * Gamma (1 + q))) *
        d8I15Sector.lpCont 5 i15Shift (fun _ => i15D ε) q := by
      funext q
      simp only [i15ShiftVal, i15Shift_prefactor]
    rw [hh]
    exact hG.mul h
  have hMs : MeromorphicOn (i15ShiftSunrise ε) U := fun l _ =>
    ((g (f := fun z => z + ε - 1) (by fun_prop)).div
      (g (f := fun z => 1 + z) (by fun_prop))).mul (MeromorphicAt.const _ _)
  have hU : IsPreconnected U := by
    have heq : U = {l : ℂ | -(7 / 10) < l.re} ∩ {l : ℂ | l.re < 7 / 10} := by
      ext l
      change |l.re| < (7 / 10 : ℝ) ↔ -(7 / 10 : ℝ) < l.re ∧ l.re < 7 / 10
      exact abs_lt
    rw [heq]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hVU : V ⊆ U := by
    intro l hl
    change |l.re - 1 / 2| < 1 / 100 at hl
    rw [abs_sub_lt_iff] at hl
    change |l.re| < (7 / 10 : ℝ)
    exact abs_lt.mpr ⟨by linarith [hl.2], by linarith [hl.1]⟩
  have hVo : IsOpen V := isOpen_lt (continuous_re.sub continuous_const).abs continuous_const
  have hVn : V.Nonempty := ⟨((1 / 2 : ℝ) : ℂ), by norm_num [V]⟩
  have h0 : (0 : ℂ) ∈ U := by norm_num [U]
  have hEq := eventuallyEq_nhdsNE_of_meromorphicOn hMv hMs hU hVU hVo hVn
    (fun _ hl => i15ShiftVal_eq_sunrise he hl) h0
  have hR (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (hp : ps ∈ (d8I15Sector.tree T).paths)
      (k : Fin 4) (j : ℕ) :
      d8I15Sector.leafS T ps i15Shift (fun _ => i15D ε) 0 k + j ≠ 0 := by
    rw [i15LeafS_shift, mul_zero, add_zero, ← i15LeafS_physical]
    exact i15_regular_physical him T ps hp k j
  have hContLP := (d8I15Sector.analyticAt_lpCont 5 differentiable_i15Shift
    (differentiable_const (i15D ε)) (i15_reGt_shift hε h0) hR).continuousAt
  have hg {f : ℂ → ℂ} (hf : ContinuousAt f 0) (hn : ∀ k : ℕ, f 0 ≠ -(k : ℂ)) :
      ContinuousAt (fun l => Gamma (f l)) 0 :=
    (differentiableAt_Gamma _ hn).continuousAt.comp hf
  have hi {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
      ContinuousAt (fun l => (Gamma (f l))⁻¹) 0 :=
    (TwoLoopSESector.analyticAt_inv_Gamma_comp hf).continuousAt
  have hcv : ContinuousAt (i15ShiftVal ε) 0 := by
    unfold i15ShiftVal
    simp_rw [i15Shift_prefactor, div_eq_mul_inv, mul_inv_rev]
    exact (continuousAt_const.fun_mul
      ((hi (by fun_prop)).fun_mul (hi (by fun_prop)))).fun_mul hContLP
  have hcs : ContinuousAt (i15ShiftSunrise ε) 0 := by
    have hG := hg (f := fun q => q + ε - 1) (by fun_prop) (fun k hk => by
      have H := congrArg Complex.im hk
      simp [him] at H)
    unfold i15ShiftSunrise
    simp only [div_eq_mul_inv]
    exact (hG.fun_mul (hi (by fun_prop))).fun_mul continuousAt_const
  exact tendsto_nhds_unique
    ((hcv.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq)
    (hcs.tendsto.mono_left nhdsWithin_le_nhds)

/-- On the common strip, the continued I₁₅ value is the tadpole times the unsubtracted sunrise. -/
theorem d8I15PhysicalVal_eq_sunrise {ε : ℂ} (he : |ε.re - 5 / 8| < 1 / 40)
    (him : ε.im ≠ 0) :
    d8I15PhysicalVal ε = Gamma (ε - 1) * (Gamma (2 * ε - 1) * i15Feyn ε) := by
  have h := i15ShiftVal_zero he him
  have heq : d8I15Sector.lpCont 5 i15Shift (fun _ => i15D ε) 0 = i15LP ε := by
    exact d8I15Sector.lpCont_congr_value 5
      (by funext i; fin_cases i <;> norm_num [i15Shift]) rfl
  rw [i15ShiftVal, i15Shift_prefactor, heq, i15ShiftSunrise] at h
  change Gamma (2 - ε) / Gamma (4 - 4 * ε) * i15LP ε = _
  simpa only [sub_zero, zero_add, add_zero, Gamma_one,
    mul_one, div_one] using h

end QED.ThreeLoopD
