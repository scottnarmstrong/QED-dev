/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.MassPrimitive
import QED.FourLoop.LoopA.MassMajorant
import QED.FourLoop.LoopA.MassNumer
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An explicit bound of the integral over the photon mass

* `abs_massPrimitive_le`: if `|F T| ≤ M` and `|F T| ≤ M T^(-1/8)` for all `T > 0`, then
  `|T * massPrimitive F T|` is at most `4 M` for `T ≤ 1` and at most `4 M T` for `T ≥ 1`;
* `abs_heavyLbl_le_num`: these two bounds for the light-by-light integral with a massive photon,
  with `M = 12500000000`;
* `abs_massInt_le`: **the bound of `massInt`** with the number `bH = 50000000000`. The number is
  far from the true size, which is below `1`; it comes from the absolute values of all terms of
  the integrand.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopA

/-! ### From a bound of the integrand to a bound of the primitive -/

/-- A bound of the integral over `[0, 1]` by the change of a function `g` whose derivative bounds
the integrand. -/
private theorem abs_integral_le_sub {f g g' : ℝ → ℝ}
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' u) u) (hc : ContinuousOn g' (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ g' u) : |∫ u in (0 : ℝ)..1, f u| ≤ g 1 - g 0 := by
  have hi : IntervalIntegrable g' volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hg u (by rwa [uIcc_of_le zero_le_one] at hu)) hi]
  exact intervalIntegral.norm_integral_le_of_norm_le (f := f) zero_le_one
    (Filter.Eventually.of_forall fun u hu => h u (Ioc_subset_Icc_self hu)) hi

/-- **The bound of the primitive.** -/
theorem abs_massPrimitive_le {F : ℝ → ℝ} {M : ℝ} (h0 : ∀ T, 0 < T → |F T| ≤ M)
    (h1 : ∀ T, 0 < T → |F T| ≤ M * T ^ (-(1 / 8) : ℝ)) {T : ℝ} (hT : 0 < T) :
    |T * massPrimitive F T| ≤ 4 * M * if T ≤ 1 then 1 else T := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h0 1 one_pos)
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 4 + u * (T - 4) := fun u hu => by
    nlinarith [mul_nonneg hu.1 hT.le, hu.2]
  have hroot : ∀ u ∈ Icc (0 : ℝ) 1, √(u * T / (4 + u * (T - 4))) ≤ 1 := fun u hu => by
    refine Real.sqrt_le_one.2 ?_
    rw [div_le_one (hpos u hu)]
    linarith [hu.2]
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 4 + u * (T - 4)) (T - 4) u := fun u => by
    simpa using ((hasDerivAt_id u).mul_const (T - 4)).const_add 4
  have hcont : Continuous fun u : ℝ => 4 + u * (T - 4) := by fun_prop
  have hfac : ∀ {u N : ℝ}, u ∈ Icc (0 : ℝ) 1 → |F (4 + u * (T - 4))| ≤ N →
      |√(u * T / (4 + u * (T - 4))) *
        ((1 + 2 / (4 + u * (T - 4))) / (3 * (4 + u * (T - 4)))) * F (4 + u * (T - 4))| ≤
      (1 + 2 / (4 + u * (T - 4))) / (3 * (4 + u * (T - 4))) * N := fun {u N} hu hN => by
    have hp := hpos u hu
    have hq : 0 ≤ (1 + 2 / (4 + u * (T - 4))) / (3 * (4 + u * (T - 4))) := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hq]
    exact mul_le_mul (mul_le_of_le_one_left hq (hroot u hu)) hN (abs_nonneg _) hq
  rcases le_total T 4 with h4 | h4
  · -- below the threshold
    have key : |massPrimitive F T| ≤ 2 * M * (1 / T - 1 / 4) := by
      rw [massPrimitive, ← intervalIntegral.integral_const_mul]
      refine (abs_integral_le_sub (g := fun u => 2 * M * (4 + u * (T - 4))⁻¹)
        (g' := fun u => 2 * M * (-(T - 4) / (4 + u * (T - 4)) ^ 2))
        (fun u hu => ((hd u).inv (hpos u hu).ne').const_mul (2 * M)) ?_ fun u hu => ?_).trans_eq ?_
      · exact continuousOn_const.mul (continuousOn_const.div (hcont.pow 2).continuousOn
          fun u hu => (pow_pos (hpos u hu) 2).ne')
      · have hp := hpos u hu
        have hp4 : 4 + u * (T - 4) ≤ 4 := by nlinarith [hu.1]
        rw [abs_mul, abs_of_nonpos (by linarith : T - 4 ≤ 0)]
        refine (mul_le_mul_of_nonneg_left (hfac hu (h0 _ hp)) (by linarith)).trans ?_
        generalize 4 + u * (T - 4) = τ at hp hp4
        have e : (1 + 2 / τ) / (3 * τ) ≤ 2 / τ ^ 2 := by
          have e' : (1 + 2 / τ) / (3 * τ) = (τ + 2) / 3 / τ ^ 2 := by field_simp
          rw [e']
          gcongr
          linarith
        calc -(T - 4) * ((1 + 2 / τ) / (3 * τ) * M) ≤ -(T - 4) * (2 / τ ^ 2 * M) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact mul_le_mul_of_nonneg_right e hM
          _ = _ := by ring
      · rw [one_mul, zero_mul, add_zero, add_sub_cancel]
        ring
    have h2 : |T * massPrimitive F T| ≤ 2 * M := by
      rw [abs_mul, abs_of_pos hT]
      calc T * |massPrimitive F T| ≤ T * (2 * M * (1 / T - 1 / 4)) := by gcongr
        _ = 2 * M - M * T / 2 := by field_simp; ring
        _ ≤ _ := by linarith [mul_nonneg hM hT.le]
    refine h2.trans ?_
    split_ifs with h
    · linarith
    · nlinarith [mul_nonneg hM (by linarith : 0 ≤ T - 1)]
  · -- above the threshold
    have key : |massPrimitive F T| ≤ 4 * M := by
      rw [massPrimitive, ← intervalIntegral.integral_const_mul]
      refine (abs_integral_le_sub
        (g := fun u => -(4 * M) * (4 + u * (T - 4)) ^ (-(1 / 8) : ℝ))
        (g' := fun u => -(4 * M) *
          ((T - 4) * (-(1 / 8) : ℝ) * (4 + u * (T - 4)) ^ ((-(1 / 8) : ℝ) - 1)))
        (fun u hu => ((hd u).rpow_const (Or.inl (hpos u hu).ne')).const_mul (-(4 * M)))
        ?_ fun u hu => ?_).trans ?_
      · exact continuousOn_const.mul (continuousOn_const.mul
          (hcont.continuousOn.rpow_const fun u hu => Or.inl (hpos u hu).ne'))
      · have hp := hpos u hu
        have hp4 : 4 ≤ 4 + u * (T - 4) := by nlinarith [hu.1]
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ T - 4)]
        refine (mul_le_mul_of_nonneg_left (hfac hu (h1 _ hp)) (by linarith)).trans ?_
        generalize 4 + u * (T - 4) = τ at hp hp4
        have e : (1 + 2 / τ) / (3 * τ) ≤ 1 / 2 * τ⁻¹ := by
          have e' : (1 + 2 / τ) / (3 * τ) = (τ + 2) / 3 / τ ^ 2 := by field_simp
          have e'' : 1 / 2 * τ⁻¹ = τ / 2 / τ ^ 2 := by field_simp
          rw [e', e'']
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hr : 0 ≤ τ ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg hp.le _
        rw [Real.rpow_sub_one hp.ne']
        calc (T - 4) * ((1 + 2 / τ) / (3 * τ) * (M * τ ^ (-(1 / 8) : ℝ)))
            ≤ (T - 4) * (1 / 2 * τ⁻¹ * (M * τ ^ (-(1 / 8) : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact mul_le_mul_of_nonneg_right e (mul_nonneg hM hr)
          _ = _ := by ring
      · have e1 : 0 ≤ T ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg hT.le _
        have e2 : (4 : ℝ) ^ (-(1 / 8) : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
        rw [one_mul, zero_mul, add_zero, add_sub_cancel]
        nlinarith [mul_nonneg hM e1, mul_nonneg hM (sub_nonneg.2 e2)]
    rw [abs_mul, abs_of_pos hT, ite_eq_right (by linarith), mul_comm T]
    gcongr

/-! ### The light-by-light integral with a massive photon -/

/-- The integral of the absolute value of the light-by-light integrand at the electron mass `1`,
with the weight `(1 + Q₁² + Q₂²)^(1/8)`. -/
theorem integral_abs_integrand_le :
    ∫ q in domain, |integrand 1 q * grow (1 / 8) q.1 q.2.1| ≤ 28224 * Real.pi * 1464320 := by
  have hi : ∀ i, IntegrableOn (fun q => 2 * numerConst i * growMaj (1 / 8) i q) domain :=
    fun i => (integrableOn_growMaj (by norm_num) le_rfl i).const_mul _
  calc ∫ q in domain, |integrand 1 q * grow (1 / 8) q.1 q.2.1|
      ≤ ∫ q in domain, ∑ i, 2 * numerConst i * growMaj (1 / 8) i q := by
        refine setIntegral_mono_on grows_eighth.abs (integrable_finsetSum _ fun i _ => hi i)
          measurableSet_domain fun q hq => ?_
        have g0 : 0 ≤ grow (1 / 8) q.1 q.2.1 := by unfold grow; positivity
        rw [abs_mul, abs_of_nonneg g0, integrand, Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) g0).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have h2 := momentumWeight_nonneg q.1 q.2.1 i
        have h3 := numerConst_nonneg i
        rw [← mul_assoc, abs_mul]
        calc _ ≤ 2 * numerConst i * ((√(1 - q.2.2 ^ 2))⁻¹ * momentumWeight q.1 q.2.1 i) *
              boundFun q.1 q.2.1 q.2.2 i * grow (1 / 8) q.1 q.2.1 := by
              refine mul_le_mul_of_nonneg_right ?_ g0
              exact mul_le_mul (abs_kernel_le i hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)
                (abs_loopFun_le hq.1 hq.2.1 hq.2.2.1 i) (abs_nonneg _) (by positivity)
          _ = _ := by unfold growMaj; ring
    _ = ∑ i, 2 * numerConst i * ∫ q in domain, growMaj (1 / 8) i q := by
        rw [integral_finsetSum _ fun i _ => hi i]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ ≤ ∑ i, 2 * numerConst i * (28224 * Real.pi * coreConst i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (integral_growMaj_le i)
          (mul_nonneg zero_le_two (numerConst_nonneg i))
    _ = 28224 * Real.pi * ∑ i, 2 * numerConst i * coreConst i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        congr 1
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, numerConst, coreConst]
        norm_num [Fin.succ]

/-- **Two explicit bounds of the light-by-light integral with a massive photon.** -/
theorem abs_heavyLbl_le_num {T : ℝ} (hT : 0 < T) :
    |heavyLbl T| ≤ 12500000000 ∧ |heavyLbl T| ≤ 12500000000 * T ^ (-(1 / 8) : ℝ) := by
  have hJ := integral_abs_integrand_le
  have hpi := Real.pi_pos
  -- the bound for every bound of the sum over the photons
  have main : ∀ r : ℝ, 0 ≤ r → (∀ q ∈ domain, photonSum (massPhoton T) q ≤
      6 * (r * grow (1 / 8) q.1 q.2.1)) → |heavyLbl T| ≤ 12500000000 * r := by
    intro r hr h
    unfold heavyLbl
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (24 * Real.pi))]
    calc _ ≤ 1 / (24 * Real.pi) *
          ∫ q in domain, 6 * r * |integrand 1 q * grow (1 / 8) q.1 q.2.1| := by
          gcongr
          refine norm_integral_le_of_norm_le
            (f := fun q => integrand 1 q * photonSum (massPhoton T) q)
            (grows_eighth.norm.const_mul (6 * r)) ?_
          refine ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_
          have g0 : 0 ≤ grow (1 / 8) q.1 q.2.1 := by unfold grow; positivity
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg g0,
            abs_of_nonneg (photonSum_nonneg (fun s hs => massPhoton_nonneg hT.le hs.le) hq)]
          calc _ ≤ |integrand 1 q| * (6 * (r * grow (1 / 8) q.1 q.2.1)) := by
                gcongr
                exact h q hq
            _ = _ := by ring
      _ ≤ 1 / (24 * Real.pi) * (6 * r * (28224 * Real.pi * 1464320)) := by
          rw [integral_const_mul]
          gcongr
      _ = 7056 * 1464320 * r := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨?_, main _ (Real.rpow_nonneg hT.le _) fun q hq =>
    photonSum_massPhoton_le (by norm_num) (by norm_num) hT hq⟩
  have h := main 1 zero_le_one fun q hq => by
    have h0 := photonSum_massPhoton_le (a := 0) le_rfl zero_le_one hT hq
    have hg := one_le_grow (δ := 1 / 8) (by norm_num) q.1 q.2.1
    simp only [neg_zero, Real.rpow_zero, grow] at h0
    linarith
  rwa [mul_one] at h

/-! ### The integral over the photon mass -/

/-- The number in the bound of `massInt`. -/
def bH : ℚ := 50000000000

/-- **The explicit bound of the integral over the photon mass**: at most `bH / T` for `T ≤ 1` and
at most `bH` for `T ≥ 1`. -/
theorem abs_massInt_le {T : ℝ} (hT : 0 < T) : |T * massInt T| ≤ bH * if T ≤ 1 then 1 else T := by
  have h := abs_massPrimitive_le (fun T hT => (abs_heavyLbl_le_num hT).1)
    (fun T hT => (abs_heavyLbl_le_num hT).2) hT
  have e : ((bH : ℚ) : ℝ) = 4 * 12500000000 := by norm_num [bH]
  rw [e]
  exact h

end QED.FourLoop.LoopA

end
