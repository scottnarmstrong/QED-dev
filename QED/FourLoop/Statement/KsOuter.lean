/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsEnclosure
public import QED.FourLoop.SetOne.ScalarLimit
public import QED.Chain.HeavyLepton
public import QED.ChainProof.SetAKSKWRhoBK
public import QED.FourLoop.Statement.OrderNineBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The regulated mixed photon kernel

The factor 2 represents the two orders of the two insertions.
The spectral function for the order-four polarization is the one
constructed from the graded model in the three-loop set (a) proof.
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Graded QED.Chain QED.Chain.ChainB
open QED.ChainProof.HCValue QED.ChainProof.SetAKS QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli QED.ChainProof.SetARegLim QED.ChainPilot
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPHalf QED.TwoLoop.VPUnit QED.OrderNine
open QED.WickModel (Params)
namespace QED.ChainPilot.KS
noncomputable section

/-- Fixed physical data P and regulator parameters X. -/
structure Valid (P X : Params) : Prop where
  hm : 0 < P.m
  he : P.e ≠ 0
  h₁ : P.m < X.M₁
  h₂ : P.m < X.M₂
  hg : 0 < X.mγ
  hL : X.mγ < X.Λ

def bubble (P X : Params) (s : ℝ) :=
  jSum (X.M₁/P.m) (X.M₂/P.m) (s/P.m^2)

def dressed (P X : Params) (s : ℝ) :=
  bubble P X s * (s * photonD X.mγ X.Λ s)

def R (P X : Params) (s : ℝ) :=
  2 * (P.e^2/(4*π^2)) * dressed P X s * setAR P X.mγ X.Λ X.M₁ X.M₂ s

def scalar (P X : Params) (Q : ℝ) :=
  256 * π^8 / P.e^8 * (P.e^2 * outerAt P.m Q (R P X))

def base (P X : Params) (y : ℝ) :=
  64*π^6 * P.m^2/P.e^6 * (y^2 * R P X (kY P.m y))

def pol (P X : Params) (s : ℝ) :=
  setAPol P X.mγ X.Λ X.M₁ X.M₂ s / (P.e:ℂ)^4

variable {P X : Params}

theorem Valid.one (h : Valid P X) : 1 ≤ X.M₁/P.m ∧ 1 ≤ X.M₂/P.m :=
  ⟨(one_le_div h.hm).mpr h.h₁.le,(one_le_div h.hm).mpr h.h₂.le⟩

theorem Valid.meas (h : Valid P X) : Measurable (R P X) := by
  obtain ⟨ha,_,_⟩ := setAPhotonReg h.hm _ _ _ _ h.h₁ h.h₂ h.hg h.hL
  have hb : Measurable (bubble P X) :=
    (measurable_jSum _ _).comp (measurable_id.div_const (P.m^2))
  exact (measurable_const.mul (hb.mul (measurable_id.mul
    (measurable_photonD X.mγ X.Λ)))).mul ha

theorem Valid.cont (h : Valid P X) : ContinuousOn (R P X) (Ioi 0) := by
  obtain ⟨_,ha,_⟩ := setAPhotonReg h.hm _ _ _ _ h.h₁ h.h₂ h.hg h.hL
  have hc : ContinuousOn (jSum (X.M₁/P.m) (X.M₂/P.m)) (Ioi 0) :=
    (continuousOn_specJ one_ne_zero).add
      ((continuousOn_const.mul (continuousOn_specJ (zero_lt_one.trans_le h.one.1).ne')).add
       (continuousOn_const.mul (continuousOn_specJ (zero_lt_one.trans_le h.one.2).ne')))
  have hb : ContinuousOn (bubble P X) (Ioi 0) :=
    hc.comp (continuousOn_id.div_const _) fun _ hs => div_pos hs (pow_pos h.hm _)
  exact (continuousOn_const.mul (hb.mul (continuousOn_id.mul
    (continuousOn_photonD h.hg h.hL)))).mul ha

theorem Valid.dress (h : Valid P X) {s : ℝ} (hs : 0 ≤ s) :
    |dressed P X s| ≤ X.Λ^2/(15*P.m^2) := by
  have hg := h.hg
  have hm := h.hm
  have hL := h.hg.trans h.hL
  have hb : |bubble P X s| ≤ (s/P.m^2)/15 :=
    (bubble_sum_bound h.one.1 h.one.2 (by positivity)).trans
      (HeavyLepton.piHat_le (by positivity))
  have hd := (photonD_bounds hg h.hL.le hs).1
  rw [dressed,abs_mul,abs_of_nonneg hd]
  refine (mul_le_mul_of_nonneg_right hb hd).trans ?_
  unfold photonD
  field_simp
  linarith [mul_nonneg (mul_nonneg hs (sq_nonneg X.Λ)) (sq_nonneg X.Λ),
    mul_nonneg (mul_nonneg hs (sq_nonneg X.mγ)) (sq_nonneg X.Λ),
    mul_nonneg (sq_nonneg X.mγ) (sq_nonneg (X.Λ^2)),
    mul_nonneg (sq_nonneg s) (sq_nonneg X.mγ)]

theorem Valid.bounded (h : Valid P X) : ∃ C, ∀ s, 0 ≤ s → |R P X s| ≤ C := by
  obtain ⟨_,_,C,hc⟩ := setAPhotonReg h.hm _ _ _ _ h.h₁ h.h₂ h.hg h.hL
  refine ⟨|2 * (P.e^2/(4*π^2))| * (X.Λ^2/(15*P.m^2)) * C,fun s hs => ?_⟩
  rw [R,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.dress hs) (abs_nonneg _))
    (hc _ hs) (abs_nonneg _) (by positivity)

theorem Valid.transfer (h : Valid P X) :
    Tendsto (scalar P X) (𝓝[>] 0) (𝓝 (scalar P X 0)) := by
  obtain ⟨C,hc⟩ := h.bounded
  exact ((tendsto_outerAt h.hm h.meas h.cont hc).const_mul _).const_mul _

theorem Valid.scalar_zero (h : Valid P X) :
    scalar P X 0 = ∫ y in Ioo (0:ℝ) 1, base P X y := by
  have he := h.he
  have hp := pi_ne_zero
  unfold base
  rw [scalar,outerAt_zero,← interval_eq_Ioo,intervalIntegral.integral_const_mul]
  unfold kY
  field_simp
  ring

theorem Valid.base_eq (h : Valid P X) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    base P X y =
    2 * ((1-y)*(16*π^4*(pol P X (kY P.m y)).re)) *
      (kY P.m y * photonD X.mγ X.Λ (kY P.m y))^3 *
      jSum (X.M₁/P.m) (X.M₂/P.m) (photonVar y) := by
  have he := h.he
  have hm := h.hm
  have hp := pi_ne_zero
  have hk := kY_pos h.hm hy
  have hy' := sub_pos.mpr hy.2
  unfold base R dressed bubble pol setAR
  simp only [hk, ↓reduceIte,kY_div hm]
  rw [← Complex.ofReal_pow,Complex.div_ofReal_re]
  unfold kY photonVar
  field_simp
  ring

end
end QED.ChainPilot.KS
end
