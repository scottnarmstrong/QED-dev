module

public import QED.FourLoop.MuonTau.PhotonChain
public import QED.FourLoop.MuonTau.Polarization
import QED.TotalProof.LeptonNumBase
import QED.Chain.ChainBLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint photon removal for the chain with two different insertions. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real Filter Topology MeasureTheory Set

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep)
open GradedProof.RPi4
open ChainProof.SetCK (setCKQ)
open QFT.Corner (μ J inside)
open TwoLoop.UnitVPLink (photonD)
open Chain.ChainB (photonD_bounds tendsto_mul_photonD)
open ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

private def factor (P : Params) : ℝ := 16 * π ^ 4 / P.e ^ 4

private def error (P : Params) (H : Fin n → HeavyLepton) (p : ℝ × ℝ) :=
  remainder (leptonFlavors P H) leptonRep P.e p.1 p.2

private def two (P : Params) (H : Fin n → HeavyLepton) (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  regulatedQ { P with mγ := p.1, Λ := p.2 } H (P.m ^ 2 * setCKQ x)

private theorem two_eq (hf : Fermions P H) (p : ℝ × ℝ) {x : ℝ} (hx : x ∈ J) :
    two P H p x = total spaceQ P H x + factor P * (error P H p (P.m ^ 2 * setCKQ x)).re := by
  let K := P.m ^ 2 * setCKQ x
  have hm := congrArg Complex.re (hf.model (K := K) (mul_nonneg (sq_nonneg _) (momentum_nonneg hx)))
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.ofReal_re] at hm
  have eq : factor P * (asmPolLim (leptonFlavors P H) leptonRep P.e K).re =
      total spaceQ P H x := by
    rw [factor, div_mul_eq_mul_div, mul_div_assoc, hm, mul_div_cancel₀ _ (by positivity)]
    rfl
  change factor P * (subQ (leptonFlavors P H) leptonRep P.e p.1 p.2 K).re =
    total spaceQ P H x + factor P * (error P H p K).re
  rw [error, remainder, Complex.sub_re, mul_sub, eq, add_sub_cancel]

private theorem error_cont {f : ℝ → ℂ} (hw : Weighted 1 f) {K : ℝ} (hK : 0 < K) :
    ContinuousAt f K := by
  have ht : Tendsto (fun y : ℝ => 2 * 1 * √K * |y - K| / K) (𝓝 K) (𝓝 0) := by
    simpa using (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 K) (𝓝 K)).sub_const K).abs.const_mul
      (2 * 1 * √K)).div_const K
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ ht)
  filter_upwards [hw.near K hK] with y hy
  rw [le_div_iff₀ hK, mul_comm]
  exact hy

private theorem two_measurable (hf : Fermions P H) (p : ℝ × ℝ) (hw : Weighted 1 (error P H p)) :
    AEMeasurable (two P H p) μ := by
  have hc : ContinuousOn (fun x => error P H p (P.m ^ 2 * setCKQ x)) J := by
    intro x hx
    have hs := sub_pos.mpr hx.2
    have hk : ContinuousAt (fun z => P.m ^ 2 * setCKQ z) x := by
      unfold setCKQ
      fun_prop (disch := exact hs.ne')
    have ht : ContinuousAt (error P H p) (P.m ^ 2 * setCKQ x) :=
      error_cont hw (mul_pos (pow_pos hf.hm 2) (div_pos (pow_pos hx.1 2) hs))
    exact (ht.comp (f := fun z => P.m ^ 2 * setCKQ z) hk).continuousWithinAt
  have ha := (Complex.continuous_re.comp_continuousOn hc).aemeasurable (μ := volume) measurableSet_Ioo
  exact ((totalQ_measurable P H).add (ha.const_mul (factor P))).congr
    (inside.mono fun x hx => (two_eq hf p hx).symm)

private theorem two_tendsto (hf : Fermions P H) {x : ℝ} (hx : x ∈ J) :
    Tendsto (fun p => two P H p x) photons (𝓝 (total spaceQ P H x)) := by
  let K := P.m ^ 2 * setCKQ x
  have hk : 0 < K := mul_pos (pow_pos hf.hm 2) (div_pos (pow_pos hx.1 _) (sub_pos.mpr hx.2))
  have ht : Tendsto (fun p => error P H p K) photons (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hs := sqrt_pos.mpr hk
    filter_upwards [hf.weighted (div_pos (half_pos hε) hs)] with p hp
    rw [dist_zero_right]
    exact (hp.value K hk).trans_lt (by rw [div_mul_cancel₀ _ hs.ne']; exact half_lt_self hε)
  have hu := ((Complex.continuous_re.continuousAt.tendsto.comp ht).const_mul
    (factor P)).const_add (total spaceQ P H x)
  rw [Complex.zero_re, mul_zero, add_zero] at hu
  exact hu.congr fun p => (two_eq hf p hx).symm

private theorem two_bound (hf : Fermions P H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in photons, ∀ x ∈ J,
      |two P H p x| ≤ C * (1 + P.m * √(setCKQ x)) := by
  obtain ⟨A, δ, R, hδ, hv⟩ := values hf.config
  refine ⟨|factor P| * |A|, by positivity, ?_⟩
  filter_upwards [ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.range
    (R := R) hδ] with p hp
  intro x hx
  let K := P.m ^ 2 * setCKQ x
  have hk : 0 ≤ K := mul_nonneg (sq_nonneg P.m) (momentum_nonneg hx)
  have hb : majW K ≤ 1 + P.m * √(setCKQ x) := by
    have ht := TotalProof.VPNum.log_one_add_le_sqrt hk
    rw [show K = P.m ^ 2 * setCKQ x from rfl, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hf.hm.le] at ht
    exact add_le_add le_rfl ht
  change |factor P * (subQ (leptonFlavors P H) leptonRep P.e p.1 p.2 K).re| ≤ _
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((hv p.1 p.2 hp.1 hp.2.1 hp.2.2 K hk).trans ?_)) (abs_nonneg _)
  exact mul_le_mul (le_abs_self _) hb (majW_pos hk).le (abs_nonneg _)

private theorem uniform_weight {m x : ℝ} (hm : 0 < m) (hx : x ∈ J) :
    (1 - x) * bubble 1 x * (1 + m * √(setCKQ x)) ≤ 1 + m := by
  have hw := sub_pos.mpr hx.2
  have hs := momentum_nonneg hx
  have hb : bubble 1 x ≤ √(setCKQ x) := by
    simp only [bubble, one_pow, one_mul]
    exact (TotalProof.VPNum.piHatTwo_le_sqrt hs).trans
      (div_le_self (sqrt_nonneg _) (by norm_num))
  have ht : (1 - x) * (√(setCKQ x)) ^ 2 = x ^ 2 := by
    rw [sq_sqrt hs, setCKQ, mul_div_cancel₀ _ hw.ne']
  have hu : (1 - x) * √(setCKQ x) ≤ 1 := by
    nlinarith [mul_nonneg hw.le (sq_nonneg (√(setCKQ x) - 1)), hx.1, hx.2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hw.le)
    (by positivity : 0 ≤ 1 + m * √(setCKQ x))).trans ?_
  rw [show (1 - x) * √(setCKQ x) * (1 + m * √(setCKQ x)) =
    (1 - x) * √(setCKQ x) + m * ((1 - x) * (√(setCKQ x)) ^ 2) by ring, ht]
  exact add_le_add hu (mul_le_of_le_one_right hm.le (by nlinarith [hx.1, hx.2]))

private def mixedDensity (P : Params) (H : Fin n → HeavyLepton) (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  2 * (1 - x) * photonRatio P.m p x ^ 3 * total spaceP P H x * two P H p x

private theorem mixed_bound (hf : Fermions P H) :
    ∃ B : ℝ, ∀ᶠ p in photons, ∀ᵐ x ∂μ, ‖mixedDensity P H p x‖ ≤ B := by
  obtain ⟨C, hC, hc⟩ := two_bound hf
  refine ⟨2 * (3 * (n + 1 : ℝ)) * C * (1 + P.m), ?_⟩
  filter_upwards [hc, ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.range
    (R := 1) one_pos] with p hq hp
  filter_upwards [inside] with x hx
  have hw := sub_pos.mpr hx.2
  have hd : 0 ≤ photonRatio P.m p x ∧ photonRatio P.m p x ≤ 1 :=
    photonD_bounds hp.1 (hp.2.1.trans hp.2.2).le
      (mul_nonneg (sq_nonneg _) (momentum_nonneg hx))
  simp only [mixedDensity, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hd.1,
    abs_of_pos hw, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hs := hf.total_bound hx
  have ht := mul_le_mul (mul_le_mul
    (mul_le_of_le_one_right (show 0 ≤ 2 * (1 - x) by positivity) (pow_le_one₀ hd.1 hd.2 (n := 3)))
    hs (abs_nonneg _) (by positivity)) (hq x hx) (abs_nonneg _) (by
      have := (abs_nonneg _).trans hs
      exact mul_nonneg (by positivity) this)
  refine ht.trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (uniform_weight hf.hm hx)
    (show 0 ≤ 2 * (3 * (n + 1 : ℝ)) * C by positivity))
  exact le_of_eq (by ring)

private theorem fixedIb (P : Params) (H : Fin n → HeavyLepton) (p : ℝ × ℝ) :
    Family.Ib.fixed { P with mγ := p.1, Λ := p.2 } H =
      ∫ x, mixedDensity P H p x ∂μ := by
  simp only [Family.fixed, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  change 2 * (1 - x) * photonRatio P.m p x ^ 3 * regulatedP P H (P.m ^ 2 * setCKQ x) *
    two P H p x = mixedDensity P H p x
  rw [regulatedP_eq]
  rfl

theorem Fermions.photonIb (hf : Fermions P H) :
    Tendsto (fun p : ℝ × ℝ => Family.Ib.fixed { P with mγ := p.1, Λ := p.2 } H)
      photons (𝓝 (Family.Ib.dispersion P H)) := by
  obtain ⟨B,hb⟩ := mixed_bound hf
  rw [Family.dispersion_eq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp only [fixedIb]
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := mixedDensity P H) (f := Family.Ib.pvDensity P H) _ ?_ hb (integrable_const B) ?_
  · filter_upwards [hf.weighted one_pos] with p hw
    have hm : Measurable (fun x => 2 * (1 - x) * photonRatio P.m p x ^ 3) := by
      unfold photonRatio photonD setCKQ
      fun_prop
    exact ((hm.aemeasurable.mul (totalP_measurable P H)).mul
      (two_measurable hf p hw)).aestronglyMeasurable
  · filter_upwards [inside] with x hx
    have hs : 0 < setCKQ x := div_pos (pow_pos hx.1 _) (sub_pos.mpr hx.2)
    have ht := (((tendsto_mul_photonD (mul_pos (pow_pos hf.hm 2) hs)).pow 3).const_mul
      (2 * (1 - x))).mul_const (total spaceP P H x)
    rw [one_pow, mul_one] at ht
    exact ht.mul (two_tendsto hf hx)

theorem photonIb : PhotonLimit .Ib :=
  photon_of_tendsto fun hf => hf.photonIb

theorem PhotonLimits.limit (h : PhotonLimits) (G : Family) : PhotonLimit G := by
  cases G with
  | Ia => exact photonIa
  | Ib => exact photonIb
  | IIa => exact h.IIa
  | IIc => exact h.IIc

end QED.FourLoop.MuonTau

end

end
