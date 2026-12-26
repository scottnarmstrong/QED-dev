/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispDensity

/-!
# Combining a power and a simple spectral pole

The affine combination preserves the prescription exactly. Its real
part again has the form M² + x(1-x) s with an admissible M and x.
The order-zero branch covers the contact terms.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
namespace QED.ChainPilot.Dispersion
noncomputable section


def mix (r : ℕ) (t a b : ℝ) : ℝ := if r = 0 then b else t*b+(1-t)*a
def decode (c : ℝ) := (1 - Real.sqrt (1-4*c))/2
def beta (r : ℕ) (t : ℝ) : ℂ := if r = 0 then 1 else (r:ℂ) * (1-(t:ℂ))^(r-1)

variable {a b x y m t ε : ℝ}

theorem mix_bound (r : ℕ) (ht : t ∈ Ioo (0:ℝ) 1) (ha : m ≤ a) (hb : m ≤ b) :
    m ≤ mix r t a b := by
  unfold mix
  split
  · exact hb
  nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr ha)]

theorem mix_argument (r : ℕ) (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) :
    0 < mix r t (B x) (B y) ∧ mix r t (B x) (B y) ≤ 1/4 := by
  have hi := b_pos hx
  have hj := b_pos hy
  have hk (a : ℝ) : B a ≤ 1/4 := by unfold B;nlinarith [sq_nonneg (a-1/2)]
  unfold mix
  split
  · exact ⟨hj,hk y⟩
  have := ht.1
  have := sub_pos.mpr ht.2
  refine ⟨by positivity,?_⟩
  nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr (hk y)),
    mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr (hk x))]

theorem decode_ok (ha : 0 < a ∧ a ≤ 1/4) :
    decode a ∈ Ioo (0:ℝ) 1 ∧ B (decode a) = a := by
  have h : Real.sqrt (1-4*a) < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [ha.1])
  have h' := Real.sqrt_nonneg (1-4*a)
  have h0 : 0 ≤ 1-4*a := by linarith [ha.2]
  unfold B decode
  exact ⟨⟨by linarith,by linarith⟩,by nlinarith [Real.sq_sqrt h0]⟩

theorem den_mix (r : ℕ) (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (a b ε s : ℝ) :
    den (Real.sqrt (mix r t (a^2) (b^2))) (decode (mix r t (B x) (B y))) ε s =
    (if r = 0 then den b y ε s else
      (t:ℂ)*den b y ε s+(1-(t:ℂ))*den a x ε s) := by
  have hh := (decode_ok (mix_argument r ht hx hy)).2
  unfold den vacuumPolarizationFeynmanMass
  rw [Real.sq_sqrt (mix_bound r ht (sq_nonneg a) (sq_nonneg b)),show
    decode (mix r t (B x) (B y)) * (1-decode (mix r t (B x) (B y))) = _ from hh]
  by_cases hr : r = 0
  · simp [mix,B,hr]
  · simp only [mix,hr,↓reduceIte,B]
    push_cast
    ring

theorem ae_interval : ∀ᵐ t ∂Spectral.ν, t ∈ Ioo (0:ℝ) 1 := by
  rw [Spectral.ν, ← restrict_Ioo_eq_restrict_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem integrable_beta (r : ℕ) : Integrable (beta r) Spectral.ν := by
  have h : Continuous (beta r) := by
    unfold beta
    by_cases he : r = 0 <;> simp only [he,↓reduceIte] <;> fun_prop
  exact h.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem beta_identity (r : ℕ) {L c : ℂ} (hL : L.im < 0) (hc : c.im < 0) :
    (∫ t, beta r t * ((if r = 0 then c else (t:ℂ)*c+(1-t)*L)^(r+1))⁻¹ ∂Spectral.ν) =
      (L^r)⁻¹ * (c^1)⁻¹ := by
  rw [Spectral.ν, ← intervalIntegral.integral_of_le zero_le_one]
  cases r with
  | zero => simp [beta]
  | succ r =>
    simp only [beta, Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,Nat.cast_succ,
      mul_assoc,intervalIntegral.integral_const_mul]
    rw [integral_one_sub_pow_mul_inv_pow hL hc r]
    have hn : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    rw [mul_inv,mul_inv,pow_one]
    linear_combination ((c⁻¹) * ((L^(r+1))⁻¹)) * (mul_inv_cancel₀ hn)
end
end QED.ChainPilot.Dispersion
end
