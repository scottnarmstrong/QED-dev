/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegDispShellKer.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ThirdLine
public import QED.ChainProof.SetCRegBndPhotonLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three-propagator line with one spectral denominator
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)

/-- Absolute value extends the line to either order of the masses. The physical
order has p ≤ q and agrees exactly with the doubly marked line. -/
def line3 (m p q T s : ℝ) :=
  (s / (s+p^2))^3 * (|q^2-p^2|^3 / ((s + T*m^2) * (s + q^2)^3))

variable {m mγ Λ T s : ℝ}

theorem normalize (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hs : 0 ≤ s) :
    line3 m mγ Λ T s = s * |photonD mγ Λ s| * vpPhotonT m mγ Λ T s := by
  have h₁ : 0 < s + mγ^2 := by positivity
  have h₂ : 0 < s + Λ^2 := by positivity
  have hd : photonD mγ Λ s = (Λ^2-mγ^2)/((s + mγ^2)*(s + Λ^2)) := by
    unfold photonD
    field_simp
    ring
  rw [line3,vpPhotonT,hd,abs_div,abs_of_pos (mul_pos h₁ h₂),pow_succ |Λ^2-mγ^2| 2,sq_abs]
  by_cases h : s + T*m^2 = 0
  · simp [h]
  field_simp

theorem original (hmγ : 0 < mγ) (hreg : mγ ≤ Λ) (hs : 0 ≤ s) :
    line3 m mγ Λ T s = Same.Third.radial m mγ Λ T s := by
  have hn : 0 ≤ photonD mγ Λ s :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hmγ.le hreg 2) _))
  rw [normalize hmγ (hmγ.trans_le hreg) hs,abs_of_nonneg hn]
  rfl

theorem line3_nonneg (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hT : 0 < T) (hm : 0 < m)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ line3 m mγ Λ T s := by
  unfold line3
  positivity

theorem dominated (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hT : 0 < T) (hm : 0 < m)
    {s : ℝ} (hs : 0 ≤ s) : line3 m mγ Λ T s ≤ vpPhotonT m mγ Λ T s := by
  have bound (p : ℝ) (hp : 0 < p) : s/(s+p^2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  rw [normalize hmγ hΛ hs]
  refine mul_le_of_le_one_left (vpPhotonT_nonneg hmγ hΛ hT hm hs) ?_
  rw [← abs_of_nonneg hs,← abs_mul,abs_of_nonneg hs,photonD,mul_sub,mul_one_div,mul_one_div]
  exact abs_le.mpr ⟨by linarith [bound Λ hΛ,show 0 ≤ s/(s+mγ^2) by positivity],
    by linarith [bound mγ hmγ,show 0 ≤ s/(s+Λ^2) by positivity]⟩

theorem line3_le (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hT : 0 < T) (hm : 0 < m)
    {s : ℝ} (hs : 0 ≤ s) :
    line3 m mγ Λ T s ≤ photonK mγ Λ / (T * m ^ 2) * (1 + s ^ 2)⁻¹ :=
  (dominated hmγ hΛ hT hm hs).trans (vpPhotonT_le hmγ hΛ hT hm hs)

theorem line3_le_single (hm : 0 < m) (hmγ : 0 < mγ) (hreg : mγ ≤ Λ)
    (hT : 0 < T) (hs : 0 ≤ s) : line3 m mγ Λ T s ≤ 1 / (s + T*m^2) :=
  (dominated hmγ (hmγ.trans_le hreg) hT hm hs).trans (vpPhotonT_le_single hm hmγ hreg hT hs)

theorem measurable_line3 (m mγ Λ : ℝ) :
    Measurable fun q : ℝ × ℝ => line3 m mγ Λ q.1 q.2 := by
  unfold line3
  fun_prop

theorem integrableOn_line3_shift (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hT : 0 < T) (hm : 0 < m)
    {a : ℝ} (ha : 0 ≤ a) : IntegrableOn (fun u => line3 m mγ Λ T (a + u)) (Ioi 0) := by
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul
    (photonK mγ Λ / (T * m ^ 2))).integrableOn) ?_ ?_
  · exact ((measurable_line3 m mγ Λ).comp (measurable_const.prodMk
      (measurable_const.add measurable_id))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 ≤ u := le_of_lt hu
    have hs : 0 ≤ a + u := by linarith
    rw [Real.norm_of_nonneg (line3_nonneg hmγ hΛ hT hm hs)]
    refine (line3_le hmγ hΛ hT hm hs).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · exact inv_anti₀ (by positivity) (by nlinarith)
    · exact div_nonneg (photonK_nonneg _ _) (by positivity)

theorem tail3_nonneg (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hT : 0 < T) (hm : 0 < m) {a : ℝ}
    (ha : 0 ≤ a) : 0 ≤ photonTail (line3 m mγ Λ T) a :=
  setIntegral_nonneg measurableSet_Ioi fun u hu =>
    line3_nonneg hmγ hΛ hT hm (by have : 0 < u := hu; linarith)

/-- The tail satisfies `∫_a^∞ R_T ≤ π K/(T m²)` for `a ≥ 0`. -/
theorem tail3_le (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hT : 0 < T) (hm : 0 < m) {a : ℝ}
    (ha : 0 ≤ a) : photonTail (line3 m mγ Λ T) a ≤ photonK mγ Λ / (T * m ^ 2) * Real.pi := by
  set c := photonK mγ Λ / (T * m ^ 2)
  have hc : 0 ≤ c := div_nonneg (photonK_nonneg _ _) (by positivity)
  have hg : Integrable (fun u : ℝ => c * (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul c
  calc photonTail (line3 m mγ Λ T) a ≤ ∫ u in Ioi (0 : ℝ), c * (1 + u ^ 2)⁻¹ := by
        refine setIntegral_mono_on (integrableOn_line3_shift hmγ hΛ hT hm ha)
          hg.integrableOn measurableSet_Ioi fun u hu => ?_
        have hu0 : 0 ≤ u := le_of_lt hu
        refine (line3_le hmγ hΛ hT hm (by linarith)).trans
          (mul_le_mul_of_nonneg_left ?_ hc)
        exact inv_anti₀ (by positivity) (by nlinarith)
    _ ≤ ∫ u : ℝ, c * (1 + u ^ 2)⁻¹ :=
        setIntegral_le_integral hg (Eventually.of_forall fun u => by positivity)
    _ = c * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

end
end QED.ChainPilot.Cubic
end
