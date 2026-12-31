module

public import QED.FourLoop.MuonTau.Decouple
import QED.TotalProof.LeptonIntRho
import QED.Chain.ChainBLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint photon removal for the chain of three bubbles. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology MeasureTheory Set

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open TotalProof.LeptonInt
open ChainProof.SetCK (setCKQ)
open QFT.Corner (μ J inside)
open TwoLoop.UnitVPLink (photonD)
open Chain.ChainB (photonD_bounds tendsto_mul_photonD)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- The flavour sum in the actual photon line is the sum of complete signed blocks. -/
theorem regulatedP_eq (P : Params) (H : Fin n → HeavyLepton) (x : ℝ) :
    regulatedP P H (P.m ^ 2 * setCKQ x) = total spaceP P H x := by
  rw [regulatedP, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [leptonFlavors, Params.loopCoeff, Params.mass, Fin.sum_univ_three,
    total, spaceP, block, electron, setCKQ, add_assoc]

private theorem copy_bound {u : HeavyLepton} {m x : ℝ} (hm : 0 < m) (hle : m ≤ u.m)
    (hp : Pair u.m u.M₁ u.M₂ u.c₁ u.c₂) (hx : x ∈ J) :
    |block spaceP u (m ^ 2 * setCKQ x)| ≤ 3 * bubble 1 x := by
  let K := m ^ 2 * setCKQ x
  have hs := momentum_nonneg hx
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hs
  have hc (a : ℝ) (ha : m ≤ a) : spaceP u.m a K ≤ bubble 1 x := by
    simp only [bubble, one_pow, one_mul]
    refine piHatTwo_mono (div_nonneg hK (sq_nonneg a)) ?_
    rw [div_le_iff₀ (pow_pos (hm.trans_le ha) 2)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le ha 2) hs).trans_eq (mul_comm _ _)
  have h₀ : 0 ≤ spaceP u.m u.m K := piHatTwo_nonneg (div_nonneg hK (sq_nonneg u.m))
  refine (abs_add_le _ _).trans ((add_le_add (abs_of_nonneg h₀).le
    (hp.errorP (hm.trans_le hle) hK)).trans ?_)
  linarith only [hc u.m hle, hc _ (hle.trans hp.first.le), hc _ (hle.trans hp.second.le)]

theorem Fermions.total_bound (hf : Fermions P H) {x : ℝ} (hx : x ∈ J) :
    |total spaceP P H x| ≤ (3 * (n + 1 : ℝ)) * bubble 1 x :=
  block_sum_bound (copy_bound (u := MuonTau.electron P) hf.hm le_rfl hf.electron hx)
    fun i => copy_bound (u := H i) hf.hm (hf.heavy i).le (hf.pairs i) hx

private def ratio (m : ℝ) (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  let K := m ^ 2 * setCKQ x
  K * photonD p.1 p.2 K

private theorem fixedIa (P : Params) (H : Fin n → HeavyLepton) (p : ℝ × ℝ) :
    Family.Ia.fixed { P with mγ := p.1, Λ := p.2 } H =
      ∫ x, (ratio P.m p x) ^ 4 * Family.Ia.pvDensity P H x ∂μ := by
  simp only [Family.fixed, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  change (1 - x) * ratio P.m p x ^ 4 * regulatedP P H (P.m ^ 2 * setCKQ x) ^ 3 =
    ratio P.m p x ^ 4 * ((1 - x) * total spaceP P H x ^ 3)
  rw [regulatedP_eq]
  ring

theorem Fermions.photonIa (hf : Fermions P H) :
    Tendsto (fun p : ℝ × ℝ => Family.Ia.fixed { P with mγ := p.1, Λ := p.2 } H)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Family.Ia.dispersion P H)) := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ p.2 := by
    have e : ∀ᶠ m in 𝓝[>] (0 : ℝ), m ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    filter_upwards [e.prod_inl atTop, (eventually_ge_atTop 1).prod_inr (𝓝[>] (0 : ℝ))]
      with p h₁ h₂
    exact ⟨h₁.1, h₁.2.le.trans h₂⟩
  rw [Family.dispersion_eq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp only [fixedIa]
  have hi := Family.Ia.envelope_integrable.const_mul ((3 * (n + 1 : ℝ)) ^ Family.Ia.degree)
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun p x => ratio P.m p x ^ 4 * Family.Ia.pvDensity P H x)
    (f := Family.Ia.pvDensity P H) _ ?_ ?_ hi ?_
  · refine .of_forall fun p => ?_
    have hr : Measurable (ratio P.m p) := by unfold ratio photonD setCKQ; fun_prop
    exact ((hr.pow_const 4).aemeasurable.mul (Family.Ia.pv_measurable P H)).aestronglyMeasurable
  · filter_upwards [hev] with p hp
    filter_upwards [inside] with x hx
    have hb := photonD_bounds hp.1 hp.2 (mul_nonneg (sq_nonneg P.m) (momentum_nonneg hx))
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ratio P.m p x from hb.1)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb.1 hb.2)).trans ?_
    have hq : |(0 : ℝ)| ≤ 3 * (n + 1 : ℝ) * capQ x := by
      rw [abs_zero]
      exact mul_nonneg (by positivity) (capQ_nonneg hx)
    exact Family.Ia.pv_bound (b := 0) hx (by positivity) (hf.total_bound hx) hq
  · filter_upwards [inside] with x hx
    have hs : 0 < setCKQ x := div_pos (pow_pos hx.1 _) (sub_pos.mpr hx.2)
    have ht := ((tendsto_mul_photonD (mul_pos (pow_pos hf.hm 2) hs)).pow 4).mul_const
      (Family.Ia.pvDensity P H x)
    rw [one_pow, one_mul] at ht
    exact ht

/-- Convert an ordinary product-filter limit to the joint photon window. -/
theorem photon_of_tendsto {G : Family}
    (h : ∀ {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}, Fermions P H →
      Tendsto (fun p : ℝ × ℝ => G.fixed { P with mγ := p.1, Λ := p.2 } H)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (G.dispersion P H))) : PhotonLimit G := by
  intro n P H hf ε hε
  obtain ⟨s, hs, t, ht, hall⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp (h hf) ε hε)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨R, hR⟩ := eventually_atTop.mp ht
  refine ⟨δ, hδ, R, fun a b ha ha' hb => ?_⟩
  rw [← Real.dist_eq]
  exact hall (hsub ⟨ha, ha'⟩) (hR b hb.le)

theorem photonIa : PhotonLimit .Ia :=
  photon_of_tendsto fun hf => hf.photonIa

theorem PhotonLimits.limit (h : PhotonLimits) (G : Family) : PhotonLimit G := by
  cases G with
  | Ia => exact photonIa
  | Ib => exact h.Ib
  | IIa => exact h.IIa
  | IIc => exact h.IIc

end QED.FourLoop.MuonTau

end

end
