module

public import QED.FourLoop.MuonTau.Integrable
public import QED.FourLoop.MuonTau.Tail
public import QED.FourLoop.SetOne.InsertCut
import QED.TotalProof.LeptonNumBase
import QED.TotalProof.LeptonIntRho
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Measurability and an integrable majorant independent of the PV coefficients. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory Set

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton)
open TotalProof.LeptonInt
open ChainProof.SetAKS (ksDm ksDmKer ksS_continuousOn_ksDmKer ksS_den_pos)
open ChainProof.SetCK (setCKQ)
open QFT.Corner (μ J inside lambdaRoot)

variable {n : ℕ}

private theorem dm_anti {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) : ksDm t ≤ ksDm s := by
  have ha : -4 < s := by linarith
  have hb := ha.trans_le ht
  refine mul_le_mul_of_nonpos_left (intervalIntegral.integral_mono_on zero_le_one
    ((ksS_continuousOn_ksDmKer ha).intervalIntegrable_of_Icc zero_le_one)
    ((ksS_continuousOn_ksDmKer hb).intervalIntegrable_of_Icc zero_le_one) ?_) (by norm_num)
  intro x hx
  unfold ksDmKer
  refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (ksS_den_pos ha hx)
    (ksS_den_pos hb hx)).mpr ?_) (by positivity)
  linarith only [ht]

private theorem space_measurable (m a b : ℝ) :
    AEMeasurable (fun x => spaceP a b (m ^ 2 * setCKQ x)) μ ∧
    AEMeasurable (fun x => spaceQ a b (m ^ 2 * setCKQ x)) μ := by
  let k := fun x => m ^ 2 * setCKQ x / b ^ 2
  have hk (x) (hx : x ∈ J) : 0 ≤ k x :=
    div_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
      (sub_nonneg.mpr hx.2.le))) (sq_nonneg _)
  have h : MonotoneOn k J := fun x hx z hz hxz =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hx.1.le hxz 2) (sub_pos.mpr hz.2)
        (sub_le_sub_left hxz 1)) (sq_nonneg _)) (sq_nonneg _)
  have hp : AEMeasurable (fun x => ThreeLoop.piHatTwo (k x)) μ :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun x hx _ hz le =>
      piHatTwo_mono (hk x hx) (h hx hz le)
  have hq : AEMeasurable (fun x => ThreeLoop.piHatFour (k x)) μ :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun x hx _ hz le =>
      piHatFour_mono (hk x hx) (h hx hz le)
  have hd : AEMeasurable (fun x => ksDm (k x)) μ :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioo fun x hx _ hz le =>
      dm_anti (hk x hx) (h hx hz le)
  exact ⟨hp, hq.sub (hd.const_mul _)⟩

private theorem total_measurable (f : Insertion) (P : Params) (H : Fin n → HeavyLepton)
    (h : ∀ a b, AEMeasurable (fun x => f a b (P.m ^ 2 * setCKQ x)) μ) :
    AEMeasurable (total f P H) μ := by
  have hi (u : HeavyLepton) : AEMeasurable (fun x => block f u (P.m ^ 2 * setCKQ x)) μ :=
    (h _ _).add (((h _ _).const_mul _).add ((h _ _).const_mul _))
  exact (hi (electron P)).add (Finset.aemeasurable_fun_sum _ fun i _ => hi (H i))

theorem totalP_measurable (P : Params) (H : Fin n → HeavyLepton) :
    AEMeasurable (total spaceP P H) μ :=
  total_measurable spaceP P H fun a b => (space_measurable _ a b).1

theorem totalQ_measurable (P : Params) (H : Fin n → HeavyLepton) :
    AEMeasurable (total spaceQ P H) μ :=
  total_measurable spaceQ P H fun a b => (space_measurable _ a b).2

theorem Family.pv_measurable (G : Family) (P : Params) (H : Fin n → HeavyLepton) :
    AEMeasurable (G.pvDensity P H) μ := by
  have hp := totalP_measurable P H
  have hq := totalQ_measurable P H
  have hweight : Measurable vertexWeight := (funext vertexWeight_eq).symm ▸ QFT.Corner.lambda_meas
  have hw : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
  cases G
  · exact hw.aemeasurable.mul (hp.pow_const 3)
  · exact (((measurable_const (a := (2 : ℝ))).mul hw).aemeasurable.mul hp).mul hq
  · exact hweight.aemeasurable.mul hq
  · exact hweight.aemeasurable.mul (hp.pow_const 2)

/-- Allow a square-root tail in the two-loop function. -/
def capQ (x : ℝ) : ℝ := polarization 1 x + √(setCKQ x)

/-- A common integrable envelope for the electron density and its extra tail. -/
def Family.envelope (G : Family) (x : ℝ) : ℝ :=
  ‖G.integrand ![] x‖ + 2 + lambdaRoot x

theorem Family.envelope_integrable (G : Family) : Integrable G.envelope μ :=
  (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (electron_integrable G)).norm.add (integrable_const 2)).add ChainPilot.Insert.vertex_size.1

theorem momentum_nonneg {x : ℝ} (hx : x ∈ J) : 0 ≤ setCKQ x :=
  div_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2.le)

theorem capQ_nonneg {x : ℝ} (hx : x ∈ J) : 0 ≤ capQ x :=
  add_nonneg (piHatFour_sq_mul_nonneg 1 (momentum_nonneg hx)) (sqrt_nonneg _)

private theorem extra_tail {x : ℝ} (hx : x ∈ J) :
    ‖2 * (1 - x) * bubble 1 x * √(setCKQ x)‖ ≤ 2 := by
  have hw := sub_pos.mpr hx.2
  have hs := momentum_nonneg hx
  have hp : 0 ≤ bubble 1 x := piHatTwo_sq_mul_nonneg 1 hs
  have hb : bubble 1 x ≤ √(setCKQ x) := by
    simp only [bubble, one_pow, one_mul]
    exact (TotalProof.VPNum.piHatTwo_le_sqrt hs).trans
      (div_le_self (sqrt_nonneg _) (by norm_num))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (sqrt_nonneg _)).trans ?_
  rw [mul_assoc, ← sq, Real.sq_sqrt hs, setCKQ, mul_assoc, mul_div_cancel₀ _ hw.ne']
  nlinarith [hx.1, hx.2]

private theorem Family.cap_bound (G : Family) {x : ℝ} (hx : x ∈ J) :
    ‖G.density x (bubble 1 x) (capQ x)‖ ≤ G.envelope x := by
  have hw : 0 ≤ lambdaRoot x := by unfold lambdaRoot; positivity
  have ht : ‖vertexWeight x * √(setCKQ x)‖ = lambdaRoot x := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _), vertexWeight_eq]
    rfl
  cases G <;> simp only [envelope, integrand, sumP, sumQ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, density, capQ, mul_add]
  · linarith
  · exact (norm_add_le _ _).trans ((add_le_add le_rfl (extra_tail hx)).trans
      (le_add_of_nonneg_right hw))
  · exact (norm_add_le _ _).trans (add_le_add (le_add_of_nonneg_right (by norm_num)) ht.le)
  · linarith

theorem Family.pv_bound (G : Family) {x a b c : ℝ} (hx : x ∈ J) (hc : 0 ≤ c)
    (ha : |a| ≤ c * bubble 1 x) (hb : |b| ≤ c * capQ x) :
    ‖G.density x a b‖ ≤ c ^ G.degree * G.envelope x := by
  have ht := (G.density_bound (x := x) (piHatTwo_sq_mul_nonneg 1 (momentum_nonneg hx))
    (capQ_nonneg hx) (abs_nonneg a) (abs_nonneg b) hc ha hb).trans
    (mul_le_mul_of_nonneg_left (G.cap_bound hx) (pow_nonneg hc _))
  have h : ‖G.density x a b‖ = ‖G.density x |a| |b|‖ := by
    cases G <;> simp [density]
  exact h.trans_le ht

end QED.FourLoop.MuonTau

end

end
