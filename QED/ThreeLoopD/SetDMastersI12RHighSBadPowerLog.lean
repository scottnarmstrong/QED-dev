/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadEndpointBound
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (d), master I₁₂: calculus of powers times logarithms

The local endpoint expansions use finite sums of powers of the
distance times powers of its logarithm. Their antiderivatives and
remainder bounds can be used uniformly at both endpoints.
-/

public section

open Set Real Filter Asymptotics
open scoped Topology

namespace QED.ThreeLoopD

/-- A monomial in a finite power-log expansion at a positive distance. -/
structure I12HSBadPowerLogTerm where
  coeff : ℝ
  power : ℕ
  logPower : ℕ

/-- Evaluate a monomial at distance t. -/
@[expose] noncomputable def I12HSBadPowerLogTerm.eval (m : I12HSBadPowerLogTerm) (t : ℝ) : ℝ :=
  m.coeff * (t ^ m.power * log t ^ m.logPower)

/-- Evaluate a finite endpoint expansion. -/
@[expose] noncomputable def i12HSBadPowerLogEval (ms : List I12HSBadPowerLogTerm) (t : ℝ) : ℝ :=
  (ms.map (·.eval t)).sum

/-- Scale a power-log coefficient and increase its log degree. -/
@[expose] def I12HSBadPowerLogTerm.logScale (c : ℝ) (k : ℕ)
    (m : I12HSBadPowerLogTerm) : I12HSBadPowerLogTerm :=
  ⟨c * m.coeff, m.power, k + m.logPower⟩

theorem i12HSBadPowerLogEval_append (ms ns : List I12HSBadPowerLogTerm) (t : ℝ) :
    i12HSBadPowerLogEval (ms ++ ns) t = i12HSBadPowerLogEval ms t + i12HSBadPowerLogEval ns t := by
  simp [i12HSBadPowerLogEval]

theorem i12HSBadPowerLogEval_logScale (c : ℝ) (k : ℕ) (ms : List I12HSBadPowerLogTerm) (t : ℝ) :
    i12HSBadPowerLogEval (ms.map (I12HSBadPowerLogTerm.logScale c k)) t =
      c * log t ^ k * i12HSBadPowerLogEval ms t := by
  induction ms with
  | nil => simp [i12HSBadPowerLogEval]
  | cons m ms ih =>
    simp only [i12HSBadPowerLogEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [I12HSBadPowerLogTerm.eval, I12HSBadPowerLogTerm.logScale, pow_add]
    ring

private theorem i12HSBad_hasDerivAt_powerLog (p k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => u ^ p * log u ^ k)
      ((p : ℝ) * (t ^ p * log t ^ k / t) + (k : ℝ) * (t ^ p * log t ^ (k - 1) / t)) t := by
  refine ((hasDerivAt_pow p t).mul ((hasDerivAt_log ht.ne').pow k)).congr_deriv ?_
  cases p with
  | zero =>
    simp [div_eq_mul_inv]
    ring
  | succ p =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ, div_eq_mul_inv, Pi.pow_apply]
    field_simp [ht.ne']

/-- Antiderivative terms of t^(p-1) log(t)^k for positive p. -/
@[expose] noncomputable def i12HSBadPowerLogIntPos (p : ℕ) : ℕ → List I12HSBadPowerLogTerm
  | 0 => [⟨1 / (p : ℝ), p, 0⟩]
  | k + 1 => ⟨1 / (p : ℝ), p, k + 1⟩ ::
      (i12HSBadPowerLogIntPos p k).map
        (I12HSBadPowerLogTerm.logScale (-(k + 1 : ℝ) / p) 0)

/-- Antiderivative terms of t^(p-1) log(t)^k, including the logarithmic case p=0. -/
@[expose] noncomputable def i12HSBadPowerLogInt (p k : ℕ) : List I12HSBadPowerLogTerm :=
  if p = 0 then [⟨1 / (k + 1 : ℝ), 0, k + 1⟩] else i12HSBadPowerLogIntPos p k

private theorem i12HSBadPowerLogIntPos_succ (p k : ℕ) (t : ℝ) :
    i12HSBadPowerLogEval (i12HSBadPowerLogIntPos p (k + 1)) t =
      (1 / (p : ℝ)) * (t ^ p * log t ^ (k + 1)) -
        ((k + 1 : ℝ) / p) * i12HSBadPowerLogEval (i12HSBadPowerLogIntPos p k) t := by
  rw [i12HSBadPowerLogIntPos]
  change _ + i12HSBadPowerLogEval ((i12HSBadPowerLogIntPos p k).map
    (I12HSBadPowerLogTerm.logScale (-(k + 1 : ℝ) / p) 0)) t = _
  rw [i12HSBadPowerLogEval_logScale]
  simp [I12HSBadPowerLogTerm.eval, sub_eq_add_neg]
  ring

private theorem hasDerivAt_i12HSBadPowerLogIntPos {p : ℕ} (hp : 0 < p) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (i12HSBadPowerLogEval (i12HSBadPowerLogIntPos p k))
      (t ^ p * log t ^ k / t) t := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  induction k with
  | zero =>
    have H := (i12HSBad_hasDerivAt_powerLog p 0 ht).const_mul (1 / (p : ℝ))
    convert H using 1
    · funext u
      simp [i12HSBadPowerLogIntPos, i12HSBadPowerLogEval, I12HSBadPowerLogTerm.eval]
    · simp [hp']
  | succ k ih =>
    have he : i12HSBadPowerLogEval (i12HSBadPowerLogIntPos p (k + 1)) =
        fun u => (1 / (p : ℝ)) * (u ^ p * log u ^ (k + 1)) -
          ((k + 1 : ℝ) / p) * i12HSBadPowerLogEval (i12HSBadPowerLogIntPos p k) u :=
      funext (i12HSBadPowerLogIntPos_succ p k)
    rw [he]
    refine (((i12HSBad_hasDerivAt_powerLog p (k + 1) ht).const_mul
      (1 / (p : ℝ))).sub (ih.const_mul ((k + 1 : ℝ) / p))).congr_deriv ?_
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    field_simp [ht.ne', hp']
    ring

theorem hasDerivAt_i12HSBadPowerLogInt (p k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (i12HSBadPowerLogEval (i12HSBadPowerLogInt p k))
      (t ^ p * log t ^ k / t) t := by
  by_cases hp : p = 0
  · subst p
    have H := ((hasDerivAt_log ht.ne').pow (k + 1)).const_mul (1 / (k + 1 : ℝ))
    convert H using 1
    · funext u
      simp [i12HSBadPowerLogInt, i12HSBadPowerLogEval, I12HSBadPowerLogTerm.eval]
    · simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_zero, one_mul]
      field_simp [show (k + 1 : ℝ) ≠ 0 by positivity, ht.ne']
  · simpa only [i12HSBadPowerLogInt, hp, ite_false] using
      hasDerivAt_i12HSBadPowerLogIntPos (Nat.pos_of_ne_zero hp) k ht

theorem i12HSBadPowerLogInt_power (p k : ℕ) (m : I12HSBadPowerLogTerm)
    (hm : m ∈ i12HSBadPowerLogInt p k) : m.power = p := by
  by_cases hp : p = 0
  · subst p
    simp [i12HSBadPowerLogInt] at hm
    rw [hm]
  simp only [i12HSBadPowerLogInt, hp, ite_false] at hm
  induction k generalizing m with
  | zero =>
    simp [i12HSBadPowerLogIntPos] at hm
    rw [hm]
  | succ k ih =>
    rw [i12HSBadPowerLogIntPos, List.mem_cons] at hm
    rcases hm with rfl | hm
    · rfl
    · obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
      rw [← he]
      exact ih u hu

/-- A finite expansion whose powers are all positive vanishes at the endpoint. -/
theorem tendsto_i12HSBadPowerLogEval_zero (ms : List I12HSBadPowerLogTerm)
    (h : ∀ m ∈ ms, 0 < m.power) :
    Tendsto (i12HSBadPowerLogEval ms) (𝓝[>] 0) (𝓝 0) := by
  induction ms with
  | nil => exact tendsto_const_nhds
  | cons m ms ih =>
    have hm := (i12HSBad_tendsto_rpow_mul_logpow (m.power : ℝ)
      (by exact_mod_cast h m List.mem_cons_self) m.logPower).const_mul m.coeff
    have H := hm.add (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
    change Tendsto (fun t => m.eval t + i12HSBadPowerLogEval ms t) (𝓝[>] 0) (𝓝 0)
    simpa only [I12HSBadPowerLogTerm.eval, rpow_natCast,
      mul_zero, add_zero] using H

end QED.ThreeLoopD
