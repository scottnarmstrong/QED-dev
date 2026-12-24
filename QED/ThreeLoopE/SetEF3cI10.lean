/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalShared
public import QED.ThreeLoopE.SetEMastersI10Def
import QED.ThreeLoopE.SetEF3cI17Line
import QED.ThreeLoopE.SetEF3cI10Sector
import QED.ThreeLoopE.SetEF3cI10Feyn
import QED.ThreeLoopE.SetEF3cI10Analytic
import QED.ThreeLoopE.SetEF3cI10Subtractions
import QED.ThreeLoopE.SetEMastersI10KaFactor
import QED.ThreeLoopE.SetEMastersI10K2Factor
import QED.ThreeLoopE.SetEMastersI10KabAn
import QED.ThreeLoopE.SetEMastersI10G0An

/-!
# The master I₁₀ as an f3c certificate value

`f3cI10Active` is the Lee–Pomeransky polynomial of the lines `D₆, D₂, D₈, D₄, D₇` of Laporta and
Remiddi. The sector continuation of its integral is `Γ(3ε - 1) i10Feyn ε` for `re ε` near `2/5`,
`i10Feyn` is analytic on `0 < re ε < 1/2` and equals the subtracted `i10T` near `0`, so the
identity theorem gives the value of `setEMasterI10` at `0`. The value in any direction of
continuation is the sector value by `F3cIsUnitValue.eq_d8UnitVal`.
-/

public section

open Complex Filter Metric Set Topology QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The Lee–Pomeransky polynomial `U + F` of `I₁₀`, parameters on `D₆, D₂, D₈, D₄, D₇`. -/
@[expose]
def f3cI10Active (x : Fin 5 → ℝ) : ℝ :=
  (x 0 + x 1) * (x 2 + x 3) * x 4 + x 0 * x 1 * (x 2 + x 3) + x 2 * x 3 * (x 0 + x 1) +
    (x 4 * (x 1 ^ 2 * (x 2 + x 3) + x 3 ^ 2 * (x 0 + x 1)) +
      (x 1 + x 3) * (x 0 * x 1 * (x 2 + x 3) + x 2 * x 3 * (x 0 + x 1)))

theorem f3cI10Active_pos (x : Fin 5 → ℝ) (hx : x ∈ posOrthant 5) : 0 < f3cI10Active x := by
  have p := mem_posOrthant.mp hx
  exact add_pos (f3cI10U_pos x p) (f3cI10F_pos x p)

private theorem f3cI10Active_eval (x : Fin 5 → ℝ) : f3cI10Active x = f3cI10Poly.eval x :=
  f3cI10Poly_eval x

private theorem i10_reGt {ε : ℂ} (hε : |ε.re| < 1 / 2) :
    f3cI10Sector.ReGt (fun _ _ => 1) d8UnitDim (-(5 : ℕ)) ε :=
  d8Unit_reGt f3cI10Sector
    (fun _ _ hp k => ⟨(f3cI10Sector_bounds hp k).1, (f3cI10Sector_bounds hp k).2.1⟩) hε

private theorem i10_reGt_abs {ε : ℂ} (hε : ε.re ∈ Ioo (9 / 25) (11 / 25)) :
    f3cI10Sector.ReGt (fun _ _ => 1) d8UnitDim 0 ε := by
  intro T ps hp k
  rw [d8UnitLeafS_re]
  let f := d8UnitForm f3cI10Sector T ps k
  have h₀ : 0 < 25 * (d8UnitBase (N := 5) f : ℝ) - 9 * (f.2.2 : ℝ) := by
    exact_mod_cast (f3cI10Sector_bounds hp k).2.2.2.1
  have h₁ : 0 < 25 * (d8UnitBase (N := 5) f : ℝ) - 11 * (f.2.2 : ℝ) := by
    exact_mod_cast (f3cI10Sector_bounds hp k).2.2.2.2
  change 0 < (d8UnitBase (N := 5) f : ℝ) - (f.2.2 : ℝ) * ε.re
  by_cases hb : 0 ≤ (f.2.2 : ℝ)
  · nlinarith [mul_le_mul_of_nonneg_left hε.2.le hb]
  · nlinarith [mul_le_mul_of_nonpos_left hε.1.le (le_of_not_ge hb)]

private noncomputable def i10Norm (f : ℂ → ℂ) (ε : ℂ) : ℂ :=
  Gamma (3 * ε - 1) * f ε / Gamma (1 + ε) ^ 3

private theorem i10_normalize (ε : ℂ) : setEMasterI10 ε = i10Norm i10T ε := by
  unfold setEMasterI10 lr96I10 lr96C
  rw [lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

private theorem i10Gamma_meromorphic {ε : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) :
    MeromorphicAt (fun z => Gamma (f z)) ε :=
  (Meromorphic.Gamma _).comp_analyticAt hf

private theorem i10Beta_meromorphic {ε : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f ε) (hg : AnalyticAt ℂ g ε) :
    MeromorphicAt (fun z => i9Beta (f z) (g z)) ε :=
  ((i10Gamma_meromorphic hf).mul (i10Gamma_meromorphic hg)).div (i10Gamma_meromorphic (hf.add hg))

private theorem i10Norm_meromorphic {ε : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f ε) :
    MeromorphicAt (i10Norm f) ε :=
  ((i10Gamma_meromorphic (f := fun z => 3 * z - 1) (by fun_prop)).mul hf).div
    ((i10Gamma_meromorphic (f := fun z => 1 + z) (by fun_prop)).pow 3)

private theorem i10T_meromorphic {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (1 / 40)) :
    MeromorphicAt i10T ε := by
  have b {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) (hg : AnalyticAt ℂ g ε) :=
    i10Beta_meromorphic hf hg
  have g {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) := i10Gamma_meromorphic hf
  have c {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) := hf.meromorphicAt
  have hi : MeromorphicAt (fun z : ℂ => z) ε := c (by fun_prop)
  have h₁ := b (f := fun z => z - 1) (g := fun z => z - 1) (by fun_prop) (by fun_prop)
  have h₂ := b (f := fun z => 2 * z) (g := fun z => z - 1) (by fun_prop) (by fun_prop)
  have h₃ := b (f := fun z => z) (g := fun z => 1 + z) (by fun_prop) (by fun_prop)
  have h₄ := b (f := fun z => 2 * z) (g := fun z => 1 + z) (by fun_prop) (by fun_prop)
  have h₅ := b (f := fun z => 1 + z) (g := fun z => z) (by fun_prop) (by fun_prop)
  have g₀ := g (f := fun z => z) (by fun_prop)
  have g₁ := g (f := fun z => 1 + z) (by fun_prop)
  have g₂ := g (f := fun z => 1 - z) (by fun_prop)
  have k₁ : MeromorphicAt (fun _ : ℂ => (1 : ℂ)) ε := MeromorphicAt.const 1 ε
  have k₂ : MeromorphicAt (fun _ : ℂ => (2 : ℂ)) ε := MeromorphicAt.const 2 ε
  have p : MeromorphicAt (fun z : ℂ => 1 + z) ε := c (by fun_prop)
  have m : MeromorphicAt (fun z : ℂ => 1 - z) ε := c (by fun_prop)
  have a₀ := (k₁.fun_div m).fun_sub k₁
  have a₂ := (g₀.fun_mul g₂).fun_sub (k₁.fun_div hi)
  have hS0 : MeromorphicAt i10S0 ε := (h₁.fun_sub (k₂.fun_mul h₂)).fun_div (hi.fun_mul p)
  have hCa : MeromorphicAt i10Ca ε :=
    (((h₃.fun_mul a₀).fun_div hi).fun_sub ((h₄.fun_mul ((g₁.fun_mul g₂).fun_sub
      (k₁.fun_div p))).fun_div hi)).fun_add (h₅.fun_mul a₂)
  have hCab : MeromorphicAt i10Cab ε :=
    ((h₃.fun_mul a₀).fun_mul a₂).fun_add ((h₅.fun_mul a₂).fun_mul a₀)
  have hsq : MeromorphicAt (fun z : ℂ => z ^ 2) ε := c (by fun_prop)
  have hKa : MeromorphicAt i10Ka ε := by
    rw [show i10Ka = _ from funext i10Ka_eq]
    exact hsq.fun_mul (analyticOnNhd_i10KaH ε hε).meromorphicAt
  have hKab : MeromorphicAt i10Kab ε := by
    rw [show i10Kab = _ from funext i10Kab_eq]
    exact hsq.fun_mul (analyticOnNhd_i10KabH ε hε).meromorphicAt
  have hS : MeromorphicAt i10S ε :=
    ((hS0.fun_add (k₂.fun_mul (hCa.fun_add (hKa.fun_div hi)))).fun_add hCab).fun_add hKab
  exact ((hS.fun_div m).fun_add ((k₂.fun_mul h₃).fun_mul
    (analyticOnNhd_i10G0 ε hε).meromorphicAt)).fun_add (analyticOnNhd_i10K2 ε hε).meromorphicAt

private theorem i10Master_meromorphic {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (1 / 40)) :
    MeromorphicAt setEMasterI10 ε := by
  rw [show setEMasterI10 = _ from funext i10_normalize]
  exact i10Norm_meromorphic (i10T_meromorphic hε)

private noncomputable def i10Glued (ε : ℂ) : ℂ :=
  if 0 < ε.re then i10Norm i10Feyn ε else setEMasterI10 ε

private theorem i10Glued_disk {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (1 / 40)) :
    i10Glued ε = setEMasterI10 ε := by
  unfold i10Glued
  split_ifs with h
  · have hF := i10T_eq_i10Feyn (by simpa only [mem_ball, dist_zero_right] using hε) h
    rw [i10_normalize, i10Norm, i10Norm, hF]
  · rfl

private theorem i10Physical_eq_feyn {ε : ℂ} (hε : ε.re ∈ Ioo (9 / 25) (11 / 25)) :
    d8UnitVal f3cI10Sector ε / Gamma (1 + ε) ^ 3 = i10Norm i10Feyn ε := by
  have he : 1 / 3 < ε.re := (by norm_num : (1 / 3 : ℝ) < 9 / 25).trans hε.1
  have hg : ε.re < 1 / 2 := hε.2.trans (by norm_num)
  have ha : 0 < (f3cI10Family.projA (fun _ => 1) (d8UnitDim ε)).re := by
    rw [f3cI10Family_projA]
    norm_num [sub_re, mul_re]
    linarith
  have hb : 0 < (f3cI10Family.projB (fun _ => 1) (d8UnitDim ε)).re := by
    rw [f3cI10Family_projB]
    norm_num [sub_re, mul_re]
    linarith
  obtain ⟨hi, hI⟩ := d8UnitVal_eq_schwinger f3cI10Sector f3cI10Family
    f3cI10Family_lpPoly f3cI10Family_homogeneous
    (fun x hx => by rw [f3cI10Family_evalU]; exact f3cI10U_pos x hx)
    (fun x hx => by rw [f3cI10Family_evalF]; exact f3cI10F_pos x hx) rfl ha hb (i10_reGt_abs hε)
  rw [hI, f3cI10_schwinger_eq_i10Feyn he hg hi, i10Norm]

/-- Near zero the master is the sector continuation of the Lee–Pomeransky integral. -/
private theorem setEMasterI10_eq_d8UnitVal :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      setEMasterI10 ε = d8UnitVal f3cI10Sector ε / Gamma (1 + ε) ^ 3 := by
  let B := ball (0 : ℂ) (1 / 40)
  let P : Set ℂ := {z | 0 < z.re ∧ z.re < 1 / 2}
  let U := B ∪ P
  let V : Set ℂ := {z | z.re ∈ Ioo (9 / 25) (11 / 25)}
  let G (ε : ℂ) := d8UnitVal f3cI10Sector ε / Gamma (1 + ε) ^ 3
  have hPo : IsOpen P :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hPc : Convex ℝ P :=
    (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hX : ((1 / 80 : ℝ) : ℂ) ∈ B ∩ P := by
    norm_num [B, P, mem_ball, dist_zero_right, norm_real]
  have hU : IsPreconnected U :=
    IsPreconnected.union _ hX.1 hX.2 (convex_ball _ _).isPreconnected hPc.isPreconnected
  have hVU : V ⊆ U := fun z hz => Or.inr ⟨(by norm_num : (0 : ℝ) < 9 / 25).trans hz.1,
    hz.2.trans (by norm_num)⟩
  have hVo : IsOpen V := continuous_re.isOpen_preimage _ isOpen_Ioo
  have hVn : V.Nonempty := ⟨((2 / 5 : ℝ) : ℂ), by norm_num [V]⟩
  have hM : MeromorphicOn i10Glued U := by
    intro z hz
    rcases hz with hB | hP
    · refine (i10Master_meromorphic hB).congr ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hB)] with w hw
      exact (i10Glued_disk hw).symm
    · refine (i10Norm_meromorphic (analyticAt_i10Feyn hP.1 hP.2).meromorphicAt).congr ?_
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
    exact (meromorphicAt_d8UnitVal f3cI10Sector (i10_reGt hm)).div
      ((i10Gamma_meromorphic (f := fun w => 1 + w) (by fun_prop)).pow 3)
  have he := eventuallyEq_nhdsNE_of_meromorphicOn hM hG hU hVU hVo hVn (fun z hz => by
    have hp : 0 < z.re := (by norm_num : (0 : ℝ) < 9 / 25).trans hz.1
    change i10Glued z = d8UnitVal f3cI10Sector z / Gamma (1 + z) ^ 3
    rw [i10Glued, ite_eq_left hp, i10Physical_eq_feyn hz]) (Or.inl (mem_ball_self (by norm_num)))
  filter_upwards [he,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 40))] with z hz hB
  rw [← i10Glued_disk hB]
  exact hz

/-- **I₁₀** is the f3c value at its label, at irrational dimensions near four. -/
theorem setEMasterI10_eq_f3cNormalized_of_irr {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) → F3cIsUnitValue f3cI10Active I f3cLRI10 ε →
      setEMasterI10 ε = f3cNormalized I f3cLRI10 ε := by
  filter_upwards [setEMasterI10_eq_d8UnitVal,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
    with ε hE hε hd hv
  rw [hE]
  refine (hv.eq_d8UnitVal_of_irr f3cI10Sector f3cI10Active_eval f3cI10Active_pos
    (fun T ps hp k => ?_) ((abs_re_le_norm ε).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hε)) hd).symm
  have H := f3cI10Sector_bounds hp k
  exact ⟨(by norm_num : (-2 : ℤ) ≤ -1).trans H.1, H.2.1, H.2.2.1⟩

/-- **I₁₀** is the f3c value at its label. -/
theorem setEMasterI10_eq_f3cNormalized {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cIsUnitValue f3cI10Active I f3cLRI10 ε) :
    setEMasterI10 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI10 := by
  filter_upwards [h, eventually_nonreal_of_irr setEMasterI10_eq_f3cNormalized_of_irr]
    with ε hv he using he hv

end QED.ThreeLoopE
