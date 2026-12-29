/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quotients by a power at the end of an interval

`tendsto_div_pow_iff`: a function on the unit interval with `m` derivatives up to the end `0`,
divided by the power `m` of the variable, tends to zero at `0` if and only if the function and its
first `m` derivatives vanish there. It follows from the rule of L'Hôpital, one derivative at a time.
-/

@[expose] public section

open Filter Set Topology

namespace QED.FourLoop.GroupV.RealDim

noncomputable section

/-- The points of the unit interval form a right neighbourhood of zero. -/
private theorem eventually_mem_Ioo : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 :=
  (nhdsGT_basis 0).mem_of_mem zero_lt_one

/-- Advancing the quotient by one power divides its limit by the new exponent. -/
private theorem real_div_pow_succ {f g : ℝ → ℝ} {n : ℕ} {a : ℝ}
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g x) x)
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hg : Tendsto (fun x => g x / x ^ n) (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    Tendsto (fun x => f x / x ^ (n + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (a / ↑(n + 1 : ℕ))) := by
  have hPos := eventually_mem_Ioo
  have hpow : Tendsto (fun x : ℝ => x ^ (n + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (Nat.succ_ne_zero n), id_eq] using
      (tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))).pow (n + 1)
  refine HasDerivAt.lhopital_zero_nhdsGT (hPos.mono hd)
    (g' := fun x => (↑(n + 1 : ℕ) : ℝ) * x ^ n) ?_ ?_ hf hpow ?_
  · filter_upwards [hPos] with x _
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) x
  · exact hPos.mono fun x hx => (mul_pos (by positivity) (pow_pos hx.1 n)).ne'
  · simpa only [div_div, mul_comm] using hg.div_const (↑(n + 1 : ℕ) : ℝ)

/-- Apply the real power-quotient rule to both components of a complex derivative. -/
private theorem complex_div_pow_succ {f g : ℝ → ℂ} {n : ℕ} {a : ℂ}
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g x) x)
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hg : Tendsto (fun x => g x / (x : ℂ) ^ n) (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    Tendsto (fun x => f x / (x : ℂ) ^ (n + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (a / ↑(n + 1 : ℕ))) := by
  have map_div_real (p : ℂ →L[ℝ] ℝ) (z : ℂ) (x : ℝ) :
      p (z / (x : ℂ)) = p z / x := by
    rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul, smul_eq_mul,
      div_eq_inv_mul]
  have h (p : ℂ →L[ℝ] ℝ) : Tendsto (fun x => p (f x / (x : ℂ) ^ (n + 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (p (a / ↑(n + 1 : ℕ)))) := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_natCast, map_div_real]
    refine real_div_pow_succ (fun x hx =>
      p.hasFDerivAt.comp_hasDerivAt x (hd x hx)) ?_ ?_
    · simpa only [map_zero, Function.comp_def] using (p.continuous.tendsto 0).comp hf
    · simpa only [Function.comp_def, ← Complex.ofReal_pow, map_div_real] using
        (p.continuous.tendsto a).comp hg
  have hre := Complex.continuous_ofReal.continuousAt.tendsto.comp (h Complex.reCLM)
  have him := Complex.continuous_ofReal.continuousAt.tendsto.comp (h Complex.imCLM)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.re_add_im] using hre.add (him.mul_const Complex.I)

/-- Integrating the leading coefficient through a chain of derivatives yields the factorial. -/
private theorem div_pow_of_jet_limits (U : ℕ → ℝ → ℂ) (m : ℕ) {a : ℂ}
    (hd : ∀ k < m, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (U k) (U (k + 1) x) x)
    (hz : ∀ k < m, Tendsto (U k) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ha : Tendsto (U m) (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    Tendsto (fun x => U 0 x / (x : ℂ) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 (a / (m.factorial : ℂ))) := by
  induction m generalizing U with
  | zero => simpa using ha
  | succ m ih =>
    have ht := ih (fun k => U (k + 1))
      (fun k hk => hd (k + 1) (by omega))
      (fun k hk => hz (k + 1) (by omega)) ha
    have h := complex_div_pow_succ (hd 0 (by omega)) (hz 0 (by omega)) ht
    simpa only [div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm] using h

/-- A quotient by a power that vanishes in the limit also vanishes for each lower power. -/
private theorem lower_power_limit {f : ℝ → ℂ} {k m : ℕ} (hk : k ≤ m)
    (hf : Tendsto (fun x => f x / (x : ℂ) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun x => f x / (x : ℂ) ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hx := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
  have h := hf.mul (hx.pow (m - k))
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_mem_Ioo] with x hxp
  have hne := Complex.ofReal_ne_zero.mpr hxp.1.ne'
  have he : (x : ℂ) ^ m = (x : ℂ) ^ k * (x : ℂ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  simp only [Function.comp_apply, id_eq]
  rw [he]
  field_simp

/-- **A function divided by a power tends to zero if and only if its first derivatives vanish.** The
functions `U k` on the closed unit interval are the derivatives of `U 0`, one-sided at the ends. -/
theorem tendsto_div_pow_iff {U : ℕ → ℝ → ℂ} {m : ℕ}
    (hd : ∀ k < m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (U k) (U (k + 1) x) (Icc 0 1) x)
    (hc : ContinuousWithinAt (U m) (Icc 0 1) 0) :
    Tendsto (fun x => U 0 x / (x : ℂ) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔ ∀ k ≤ m, U k 0 = 0 := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one)
  have hlim (k : ℕ) (hk : k ≤ m) : Tendsto (U k) (𝓝[>] (0 : ℝ)) (𝓝 (U k 0)) := by
    rcases hk.eq_or_lt with rfl | hk
    · exact hc.mono_left hle
    · exact (hd k hk 0 ⟨le_rfl, zero_le_one⟩).continuousWithinAt.mono_left hle
  have hd' (k : ℕ) (hk : k < m) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (U k) (U (k + 1) x) x :=
    (hd k hk x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hquot (k : ℕ) (hk : k ≤ m) (hz : ∀ j < k, U j 0 = 0) :
      Tendsto (fun x => U 0 x / (x : ℂ) ^ k) (𝓝[>] (0 : ℝ)) (𝓝 (U k 0 / (k.factorial : ℂ))) :=
    div_pow_of_jet_limits U k (fun j hj => hd' j (hj.trans_le hk))
      (fun j hj => hz j hj ▸ hlim j (hj.le.trans hk)) (hlim k hk)
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hzero := tendsto_nhds_unique (hquot k hk fun j hj => ih j hj (hj.le.trans hk))
        (lower_power_limit hk h)
      exact (div_eq_zero_iff.mp hzero).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · simpa only [h m le_rfl, zero_div] using hquot m le_rfl fun j hj => h j hj.le

end

end QED.FourLoop.GroupV.RealDim

end
