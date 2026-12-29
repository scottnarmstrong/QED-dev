/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Jets
public import QED.FourLoop.ProperTime.ChartCover
public import QED.FourLoop.ProperTime.BoxBound
public import QED.FourLoop.ProperTime.Envelope

/-!
# Uniform bound for proper-time integrals of Gaussian loop integrals

`IsGaussianSum.exists_norm_le`: let `F` be a finite sum of Gaussian loop integrals of four photons
on an electron line. If in each chart the cleared function vanishes at the faces, then
`‖F d t‖ ≤ M * exp (-(∑ |log tᵢ|) / 16)`, with one constant for all dimensions `4 ≤ d ≤ 4 + 1/16`
and all positive parameters `t`.

`IsGaussianSum.exists_norm_div_le` is the same for the measure `∏ dtᵢ`: the bound is then an
integrable function, so the integral over the four parameters converges absolutely and uniformly in
the dimension. The vanishing at the faces is where the renormalization enters; it is a hypothesis.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Set Filter Topology

namespace QED.FourLoop.ProperTime

noncomputable section

/-- Each chart weight is positive at a positive ratio. -/
private theorem chart_weight_pos (C : Chart) (d : ℝ) {r : Times} (hr : r ∈ positiveCube) :
    0 < C.weight d r :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (mem_orth.1 hr.2 i) _

/-- Removing the chart weight leaves at least half a power of each ratio. -/
private theorem chart_ratio_bound (C : Chart) {d : ℝ} (hd : d ∈ dimBand)
    {r : Times} (hr : r ∈ positiveCube) :
    (∏ i, r i ^ C.maxOrder i) / C.weight d r ≤ Real.exp ((∑ i, Real.log (r i)) / 2) := by
  have hr₀ (i : Photon) := mem_orth.1 hr.2 i
  have hr₁ (i : Photon) : r i ≤ 1 := hr.1.2 i
  have hd₀ : 0 ≤ d - 4 := sub_nonneg.mpr hd.1
  have hd₁ : d - 4 ≤ 1 / 16 := by linarith [hd.2]
  rw [Chart.weight, ← Finset.prod_div_distrib, Finset.sum_div, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => div_nonneg (pow_nonneg (hr₀ i).le _)
    (Real.rpow_nonneg (hr₀ i).le _))
  intro i _
  have hc : ((C.group i).card : ℝ) ≤ 4 := by
    exact_mod_cast (show (C.group i).card ≤ 4 by simpa using Finset.card_le_univ (C.group i))
  have hsmall : (C.group i).card * (d - 4) ≤ 1 / 4 := by
    calc
      _ ≤ 4 * (d - 4) := mul_le_mul_of_nonneg_right hc hd₀
      _ ≤ 4 * (1 / 16) := mul_le_mul_of_nonneg_left hd₁ (by norm_num)
      _ = _ := by norm_num
  have hnonneg : 0 ≤ (C.group i).card * (d - 4) := mul_nonneg (by positivity) hd₀
  have he : (1 : ℝ) / 2 ≤ (C.maxOrder i : ℝ) -
      (if i ∈ C.hard then (C.group i).card * (d - 4) else 4 - (C.group i).card * (d - 4)) := by
    by_cases hi : i ∈ C.hard
    · simp [Chart.maxOrder, hi]
      linarith
    · simp [Chart.maxOrder, hi]
      linarith
  rw [← Real.rpow_natCast, ← Real.rpow_sub (hr₀ i)]
  calc
    _ ≤ r i ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_ge (hr₀ i) (hr₁ i) he
    _ = _ := by rw [Real.rpow_def_of_pos (hr₀ i)]; congr 1; ring

/-- **Uniform bound for a finite sum of Gaussian loop integrals** whose cleared functions vanish at
the faces of all charts. -/
theorem IsGaussianSum.exists_norm_le {F : ℝ → Times → ℂ} (hF : IsGaussianSum F)
    (hv : ∀ d ∈ dimBand, ∀ C : Chart, C.VanishesAtFaces (C.cleared d (F d))) :
    ∃ M > 0, ∀ d ∈ dimBand, ∀ t ∈ orth Photon,
      ‖F d t‖ ≤ M * Real.exp (-(∑ i, |Real.log (t i)|) / 16) := by
  obtain ⟨M, hM, hjet⟩ := hF.exists_uniform_jets
  refine ⟨M, hM, ?_⟩
  intro d hd t ht
  obtain ⟨C, r, hr, htime, hlog⟩ := exists_chart ht
  obtain ⟨U, hU, hclear⟩ := hjet C d hd
  have hv : C.VanishesAtFaces (U []) := by
    intro a ha i
    apply (hv d hd C a ha i).congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with x hx hx₁
    have hu := update_mem_positiveCube ha i ⟨hx, hx₁.le⟩
    rw [hclear _ hu]
  have hb := hU.norm_le hv hr
  rw [hclear r hr, Chart.cleared, htime, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (chart_weight_pos C d hr).le] at hb
  have hb' : ‖F d t‖ ≤ M * ((∏ i, r i ^ C.maxOrder i) / C.weight d r) := by
    rw [← mul_div_assoc, le_div_iff₀ (chart_weight_pos C d hr), mul_comm ‖F d t‖]
    exact hb
  refine hb'.trans (mul_le_mul_of_nonneg_left ((chart_ratio_bound C hd hr).trans ?_) hM.le)
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_neg_distrib] at hlog
  linarith

/-- **The same bound for the measure `∏ dtᵢ`**, by an integrable function
(`integrableOn_logEnvelope`). -/
theorem IsGaussianSum.exists_norm_div_le {F : ℝ → Times → ℂ} (hF : IsGaussianSum F)
    (hv : ∀ d ∈ dimBand, ∀ C : Chart, C.VanishesAtFaces (C.cleared d (F d))) :
    ∃ M > 0, ∀ d ∈ dimBand, ∀ t ∈ orth Photon,
      ‖F d t / ((∏ i, t i : ℝ) : ℂ)‖ ≤ M * logEnvelope (1 / 16) t := by
  obtain ⟨M, hM, h⟩ := hF.exists_norm_le hv
  refine ⟨M, hM, fun d hd t ht => ?_⟩
  have hp : 0 < ∏ i, t i := Finset.prod_pos fun i _ => mem_orth.1 ht i
  have he : logEnvelope (1 / 16) t =
      Real.exp (-(∑ i, |Real.log (t i)|) / 16) / ∏ i, t i := by
    rw [logEnvelope, Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h d hd t ht) hp.le

end

end QED.FourLoop.ProperTime

end
