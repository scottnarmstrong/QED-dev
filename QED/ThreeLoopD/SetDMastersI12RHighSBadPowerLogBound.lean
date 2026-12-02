/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadPowerLog
import QED.Polylog.HPLCalculus

/-!
# Set (d), master I₁₂: bounds for finite power-log expansions

A logarithm incurs an arbitrarily small loss in an algebraic decay
bound. Integrating a derivative remainder increases its decay
exponent by one when the primitive remainder has zero endpoint value.
-/

public section

open Set Real Filter Asymptotics
open scoped Topology

namespace QED.ThreeLoopD

theorem i12HSBad_isBigO_rpow_mono {a b : ℝ} (h : a ≤ b) :
    (fun t : ℝ => t ^ b) =O[𝓝[>] 0] (fun t : ℝ => t ^ a) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  simp only [one_mul, norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le h

theorem i12HSBad_isBigO_mul_rpow {f g : ℝ → ℝ} {a b : ℝ}
    (hf : f =O[𝓝[>] 0] fun t => t ^ a) (hg : g =O[𝓝[>] 0] fun t => t ^ b) :
    (fun t => f t * g t) =O[𝓝[>] 0] (fun t => t ^ (a + b)) := by
  apply (hf.mul hg).congr' Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  exact (Real.rpow_add ht a b).symm

theorem i12HSBad_isBigO_log_pow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun t : ℝ => log t ^ k) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-δ)) := by
  obtain ⟨C, -, hC⟩ := QED.Polylog.HPL.abs_log_pow_le k hδ
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  simpa only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)] using
    hC t ⟨ht.1, ht.2.le⟩

theorem I12HSBadPowerLogTerm.isBigO (m : I12HSBadPowerLogTerm) {a δ : ℝ}
    (hm : a ≤ m.power) (hδ : 0 < δ) :
    m.eval =O[𝓝[>] 0] (fun t => t ^ (a - δ)) := by
  have H (p : ℕ) : (fun t : ℝ => t ^ p) =O[𝓝[>] 0] (fun t : ℝ => t ^ (p : ℝ)) := by
    simp only [Real.rpow_natCast]
    exact isBigO_refl _ _
  have h := i12HSBad_isBigO_mul_rpow (H m.power) (i12HSBad_isBigO_log_pow m.logPower hδ)
  exact (h.const_mul_left m.coeff).trans (i12HSBad_isBigO_rpow_mono (by linarith))

theorem i12HSBadPowerLogEval_isBigO (ms : List I12HSBadPowerLogTerm) {a δ : ℝ}
    (h : ∀ m ∈ ms, a ≤ m.power) (hδ : 0 < δ) :
    i12HSBadPowerLogEval ms =O[𝓝[>] 0] (fun t => t ^ (a - δ)) := by
  induction ms with
  | nil => exact isBigO_zero _ _
  | cons m ms ih =>
    exact (m.isBigO (h m List.mem_cons_self) hδ).add
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem i12HSBad_tendsto_zero_of_isBigO_rpow {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : f =O[𝓝[>] 0] (fun t => t ^ a)) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have H := i12HSBad_tendsto_rpow_mul_logpow a ha 0
  exact h.trans_tendsto (by simpa only [pow_zero, mul_one] using H)

theorem i12HSBad_isBigO_of_derivative {f d : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (d t) t)
    (hb : d =O[𝓝[>] 0] (fun t => t ^ (a - 1)))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    f =O[𝓝[>] 0] (fun t => t ^ a) := by
  obtain ⟨C, hC, h⟩ := hb.exists_nonneg
  have h' := h.bound.and (Ioo_mem_nhdsGT zero_lt_one)
  obtain ⟨T, hT, hT'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h'
  refine isBigO_iff.mpr ⟨C / a, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  apply i12HSBad_rpow_error_of_deriv ha (fun u hu => hd u (hT' hu).2) ?_ h0 ht
  intro u hu
  have H := (hT' hu).1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu.1.le _)] using H

end QED.ThreeLoopD
