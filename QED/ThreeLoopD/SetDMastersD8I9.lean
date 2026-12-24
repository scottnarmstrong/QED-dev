/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I9Poly
public import QED.ThreeLoopD.SetDMastersI9Def
import QED.ThreeLoopD.SetDMastersD8I9Feyn
import QED.ThreeLoopD.SetDMastersD8I9Subtractions
import QED.ThreeLoopD.SetDMastersI9Analytic

/-!
# Identification of the I₉ master

The sector integral, the convergent Feynman integral, and its subtracted
form have overlapping meromorphic continuations.
-/

public section

open Complex Filter Metric Set Topology QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopD

open SetDCertFull

private theorem i9Bounds {T : Finset (Fin 5)} {ps : List (Fin 5 × Fin 5)}
    (hp : ps ∈ (d8I9Sector.tree T).paths) (k : Fin 5) :
    let f := d8UnitForm d8I9Sector T ps k
    let A := d8UnitBase (N := 5) f
    let B := f.2.2
    1 ≤ slopeZ d8I9Weight 3 f ∧ -1 ≤ A ∧ |B| ≤ 6 ∧
      (B = 0 → 1 ≤ A) ∧ 0 < 25 * A - 9 * B ∧ 0 < 25 * A - 11 * B := by
  have H := (d8I9BoxCheck T).2 ps (by simpa only [d8I9Sector] using hp) k
  simpa only [d8UnitForm, d8UnitBase, d8I9Base, LPSectorData.leafMin, d8I9Sector] using H

private theorem i9_reGt {ε : ℂ} (hε : |ε.re| < 1 / 2) :
    d8I9Sector.ReGt (fun _ _ => 1) d8UnitDim (-(5 : ℕ)) ε :=
  d8Unit_reGt d8I9Sector (fun _ _ hp k => ⟨(i9Bounds hp k).2.1, (i9Bounds hp k).2.2.1⟩) hε

private theorem i9_reGt_abs {ε : ℂ} (hε : ε.re ∈ Ioo (9 / 25) (11 / 25)) :
    d8I9Sector.ReGt (fun _ _ => 1) d8UnitDim 0 ε := by
  intro T ps hp k
  rw [d8UnitLeafS_re]
  let f := d8UnitForm d8I9Sector T ps k
  have h₀ : 0 < 25 * (d8UnitBase (N := 5) f : ℝ) - 9 * (f.2.2 : ℝ) := by
    exact_mod_cast (i9Bounds hp k).2.2.2.2.1
  have h₁ : 0 < 25 * (d8UnitBase (N := 5) f : ℝ) - 11 * (f.2.2 : ℝ) := by
    exact_mod_cast (i9Bounds hp k).2.2.2.2.2
  change 0 < (d8UnitBase (N := 5) f : ℝ) - (f.2.2 : ℝ) * ε.re
  by_cases hb : 0 ≤ (f.2.2 : ℝ)
  · nlinarith [mul_le_mul_of_nonneg_left hε.2.le hb]
  · nlinarith [mul_le_mul_of_nonpos_left hε.1.le (le_of_not_ge hb)]

private theorem i9_eq_val8_of_irr {ε : ℂ} (hε : |ε.re| < 1 / 2) (hd : Irr (4 - 2 * ε)) :
    d8UnitVal d8I9Sector ε = val8 (toVec 9 sdM9.1) (4 - 2 * ε) := by
  let n := toVec 9 sdM9.1
  have hn : ∀ i, 0 ≤ n i := by decide +kernel
  have h8 : n 8 = 0 := by decide +kernel
  have hlin : face8HasLinearTerms sdM9.1 = true := by decide +kernel
  have hsum : ∑ i : Fin 9, (n i : ℂ) = 5 := by
    exact_mod_cast (show ∑ i : Fin 9, n i = 5 by decide +kernel)
  have hmax : ∀ i : Fin 9, max 1 (n i) = 1 := by decide +kernel
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 d8I9Emb d8I9Emb_ne_last
  exact d8UnitVal_eq_val8_of_irr d8I9Sector d8I9Weight 3 (by decide)
    d8I9Emb σ hg n hn h8 d8I9Emb_label d8I9Label_active hsum hmax
    (fun x => (d8I9Poly_eval x).symm) d8I9Poly_pos (face8_linear_witness _ hlin _ d8I9Emb_label)
    (fun _ _ hp k => (i9Bounds hp k).1) hd (i9_reGt hε)
    (d8Unit_regular_of_irr d8I9Sector (fun _ _ hp k => (i9Bounds hp k).2.2.2.1) hd)

private theorem i9_eq_val8 {ε : ℂ} (hε : |ε.re| < 1 / 2) (him : ε.im ≠ 0) :
    d8UnitVal d8I9Sector ε = val8 (toVec 9 sdM9.1) (4 - 2 * ε) := i9_eq_val8_of_irr hε (irr_dim him)

private noncomputable def i9Norm (f : ℂ → ℂ) (ε : ℂ) : ℂ :=
  i9Beta (1 - ε) (1 - ε) * (Gamma (3 * ε - 1) * f ε) / Gamma (1 + ε) ^ 3

private theorem i9_normalize (ε : ℂ) : setDMasterI9 ε = i9Norm i9T ε := by
  simp only [setDMasterI9, lr96I9, lr96C, lr96LoopFactor_four_sub, mul_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))]
  unfold masslessBubble i9Norm i9Beta
  rw [show (4 - 2 * ε) / 2 = 2 - ε by ring, show 2 - (2 - ε) = ε by ring,
    show 2 - ε - 1 = 1 - ε by ring, show 4 - 2 * ε - 2 = 1 - ε + (1 - ε) by ring]
  by_cases h : Gamma ε = 0
  · obtain ⟨n, hn⟩ := (Gamma_eq_zero_iff ε).mp h
    have hG : Gamma (3 * ε - 1) = 0 := by
      rw [hn, show 3 * (-(n : ℂ)) - 1 = -(↑(3 * n + 1) : ℂ) by push_cast; ring]
      exact Gamma_neg_nat_eq_zero _
    simp [h, hG]
  · field_simp [h]

private theorem i9Gamma_meromorphic {ε : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) :
    MeromorphicAt (fun z => Gamma (f z)) ε :=
  (Meromorphic.Gamma _).comp_analyticAt hf

private theorem i9Beta_meromorphic {ε : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f ε) (hg : AnalyticAt ℂ g ε) :
    MeromorphicAt (fun z => i9Beta (f z) (g z)) ε :=
  ((i9Gamma_meromorphic hf).mul (i9Gamma_meromorphic hg)).div (i9Gamma_meromorphic (hf.add hg))

private theorem i9Norm_meromorphic {ε : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f ε) :
    MeromorphicAt (i9Norm f) ε := by
  have h := i9Beta_meromorphic (f := fun z => 1 - z) (g := fun z => 1 - z)
    (by fun_prop : AnalyticAt ℂ _ ε) (by fun_prop)
  exact (h.mul ((i9Gamma_meromorphic (f := fun z => 3 * z - 1) (by fun_prop)).mul hf)).div
    ((i9Gamma_meromorphic (f := fun z => 1 + z) (by fun_prop)).pow 3)

private theorem i9Master_meromorphic {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (1 / 40)) :
    MeromorphicAt setDMasterI9 ε := by
  have b {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) (hg : AnalyticAt ℂ g ε) :=
    i9Beta_meromorphic hf hg
  have c {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) := hf.meromorphicAt
  have h₁ := b (f := fun z => 2 * z) (g := fun z => 2 * z) (by fun_prop) (by fun_prop)
  have h₂ := b (f := fun z => 1 - 2 * z) (g := id) (by fun_prop) analyticAt_id
  have h₃ := b (f := fun z => 1 - z) (g := fun z => 1 - z) (by fun_prop) (by fun_prop)
  have h₄ := b (f := id) (g := id) analyticAt_id analyticAt_id
  have h₅ := b (f := fun z => 2 * z) (g := fun z => 3 - 6 * z) (by fun_prop) (by fun_prop)
  have h₆ := b (f := id) (g := fun z => 1 + z) analyticAt_id (by fun_prop)
  have h₇ := b (f := fun z => 1 + z) (g := id) (by fun_prop) analyticAt_id
  have hd := c (f := fun z => 1 - z) (by fun_prop)
  have he := c (f := fun z => 2 * z) (by fun_prop)
  rw [show setDMasterI9 = _ from funext i9_normalize]
  exact i9Norm_meromorphic ((((h₁.mul h₂).div hd).add ((h₃.mul h₄).div he) |>.add
    ((h₃.mul (h₅.sub ((MeromorphicAt.const 1 ε).div he))).mul h₆) |>.add
    (h₇.mul (analyticOnNhd_i9K ε hε).meromorphicAt)).add
    (analyticOnNhd_i9Rem ε hε).meromorphicAt)

private noncomputable def i9Glued (ε : ℂ) : ℂ :=
  if 0 < ε.re then i9Norm i9Feyn ε else setDMasterI9 ε

private theorem i9Glued_disk {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (1 / 40)) :
    i9Glued ε = setDMasterI9 ε := by
  unfold i9Glued
  split_ifs with h
  · have hF := d8_i9T_eq_i9Feyn (by simpa only [mem_ball, dist_zero_right] using hε) h
    rw [i9_normalize, show i9Norm i9T ε = i9Norm i9Feyn ε by unfold i9Norm; rw [hF]]
  · rfl

private theorem i9Physical_eq_feyn {ε : ℂ} (hε : ε.re ∈ Ioo (9 / 25) (11 / 25)) :
    d8UnitVal d8I9Sector ε / Gamma (1 + ε) ^ 3 = i9Norm i9Feyn ε := by
  have he : 1 / 3 < ε.re := (by norm_num : (1 / 3 : ℝ) < 9 / 25).trans hε.1
  have hg : ε.re < 1 := hε.2.trans (by norm_num)
  have ha : 0 < ((d8BubbleFamily false).projA (fun _ => 1) (d8UnitDim ε)).re := by
    rw [d8BubbleFamily_projA]
    norm_num [sub_re, mul_re]
    linarith
  have hb : 0 < ((d8BubbleFamily false).projB (fun _ => 1) (d8UnitDim ε)).re := by
    rw [d8BubbleFamily_projB]
    norm_num [sub_re, mul_re]
    linarith [hε.2]
  obtain ⟨hi, hI⟩ := d8UnitVal_eq_schwinger d8I9Sector (d8BubbleFamily false)
    d8I9Family_lpPoly_eq (d8BubbleFamily_homogeneous false) (d8BubbleFamily_U_pos false)
    (d8BubbleFamily_F_pos false) rfl ha hb (i9_reGt_abs hε)
  rw [hI, d8_i9Schwinger_eq_i9Feyn he hg hi, i9Norm]

/-- Near zero, at irrational dimensions, I₉ agrees with its normalized val8 value. -/
theorem setDMasterI9_eq_val8Normalized_of_irr :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) → setDMasterI9 ε = setDVal8Normalized sdM9.1 ε := by
  let B := ball (0 : ℂ) (1 / 40)
  let P : Set ℂ := {z | 0 < z.re ∧ z.re < 1 / 2}
  let U := B ∪ P
  let V : Set ℂ := {z | z.re ∈ Ioo (9 / 25) (11 / 25)}
  let G (ε : ℂ) := d8UnitVal d8I9Sector ε / Gamma (1 + ε) ^ 3
  have hPo : IsOpen P :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hPc : Convex ℝ P :=
    (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hX : ((1 / 80 : ℝ) : ℂ) ∈ B ∩ P := by
    norm_num [B, P, mem_ball, dist_zero_right, norm_real]
  have hU : IsPreconnected U :=
    IsPreconnected.union _ hX.1 hX.2 (convex_ball _ _).isPreconnected hPc.isPreconnected
  have hVU : V ⊆ U := by
    intro z hz
    exact Or.inr ⟨(by norm_num : (0 : ℝ) < 9 / 25).trans hz.1,
      hz.2.trans (by norm_num)⟩
  have hVo : IsOpen V := continuous_re.isOpen_preimage _ isOpen_Ioo
  have hVn : V.Nonempty := ⟨((2 / 5 : ℝ) : ℂ), by norm_num [V]⟩
  have hM : MeromorphicOn i9Glued U := by
    intro z hz
    rcases hz with hB | hP
    · refine (i9Master_meromorphic hB).congr ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hB)] with w hw
      exact (i9Glued_disk hw).symm
    · refine (i9Norm_meromorphic (d8_analyticAt_i9Feyn hP.1 hP.2).meromorphicAt).congr ?_
      filter_upwards [nhdsWithin_le_nhds (hPo.mem_nhds hP)] with w hw
      exact (ite_eq_left hw.1).symm
  have hG : MeromorphicOn G U := by
    intro z hz
    have hm : |z.re| < 1 / 2 := by
      rcases hz with hB | hP
      · change z ∈ ball (0 : ℂ) (1 / 40) at hB
        rw [mem_ball, dist_zero_right] at hB
        exact (abs_re_le_norm z).trans_lt (hB.trans (by norm_num))
      · rw [abs_of_pos hP.1]
        exact hP.2
    exact (meromorphicAt_d8UnitVal d8I9Sector (i9_reGt hm)).div
      ((i9Gamma_meromorphic (f := fun w => 1 + w) (by fun_prop)).pow 3)
  have he := eventuallyEq_nhdsNE_of_meromorphicOn hM hG hU hVU hVo hVn (fun z hz => by
    have hp : 0 < z.re := (by norm_num : (0 : ℝ) < 9 / 25).trans hz.1
    change i9Glued z = d8UnitVal d8I9Sector z / Gamma (1 + z) ^ 3
    rw [i9Glued, ite_eq_left hp, i9Physical_eq_feyn hz]) (Or.inl (mem_ball_self (by norm_num)))
  filter_upwards [he,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 40))] with z hz hB hd
  change i9Glued z = d8UnitVal d8I9Sector z / Gamma (1 + z) ^ 3 at hz
  have hre : |z.re| < 1 / 2 := (abs_re_le_norm z).trans_lt
    ((by simpa only [mem_ball, dist_zero_right] using hB : ‖z‖ < 1 / 40).trans (by norm_num))
  rw [i9Glued_disk hB, i9_eq_val8_of_irr hre hd] at hz
  exact hz

/-- Near zero, at nonreal dimensions, I₉ agrees with its normalized val8 value. -/
theorem setDMasterI9_eq_val8Normalized_of_nonreal :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      setDMasterI9 ε = setDVal8Normalized SetDCertFull.sdM9.1 ε :=
  eventually_nonreal_of_irr setDMasterI9_eq_val8Normalized_of_irr

end QED.ThreeLoopD
