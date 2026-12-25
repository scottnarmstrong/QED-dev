/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.KappaFour
public import QED.Polylog.LiN
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QED.Chain.HeavyLeptonBounds
import QED.Polylog.LiCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The kernel `κ⁽⁴⁾` near the end point `x = 1`

With `s = 1 - x` the function `kernM s = (κ⁽⁴⁾(1-s) + 23/18) (1-s)²/s` satisfies
`|kernM s| ≤ 21 (1 - log s)` on `(0, 1)`: the third-order Taylor remainders of the logarithms and
dilogarithms, all at most `s⁴/(1-s)`, meet coefficients with the factor `(1-s)/s⁴`. An explicit
antiderivative without functions of weight three gives `∫₀¹ kernM = 685/108 - 2π²/3`.
-/

public section

open Real MeasureTheory Set Filter Topology QED.ThreeLoop QED.Polylog

namespace QED.TotalProof.VPNum

/-- The kernel minus its value at `s = 0`, times `(1-s)²/s`. -/
@[expose] noncomputable def kernM (s : ℝ) : ℝ := (kappaFour (1 - s) + 23 / 18) * (1 - s) ^ 2 / s

/-- The polynomial common to the dilogarithm terms. -/
noncomputable def kq (s : ℝ) : ℝ := 3 * s ^ 4 - 5 * s ^ 3 + 7 * s ^ 2 - 5 * s + 3

theorem kernM_eq_atoms {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    kernM s = (1 - s) * (1 + s) * kq s / (3 * s ^ 4) * (log s * log (1 - s)) +
      2 * ((1 - s) * (1 + s) * kq s) / (3 * s ^ 4) * (log s * log (1 + s)) -
      (12 * s ^ 8 + 11 * s ^ 7 - 78 * s ^ 6 - 21 * s ^ 5 + 4 * s ^ 4 + 15 * s ^ 3 - 13 * s + 6) /
        (6 * s ^ 3 * (1 - s) * (1 + s) ^ 2) * log s -
      (1 - s) ^ 2 * (1 + s) * (s ^ 3 + 7 * s ^ 2 - 8 * s + 6) / (6 * s ^ 4) * log (1 - s) -
      (1 - s) ^ 2 * (1 + s) ^ 2 * (7 * s ^ 2 - 8 * s + 7) / (6 * s ^ 4) * log (1 + s) +
      2 * ((1 - s) * (1 + s) * kq s) / (3 * s ^ 4) * Li 2 s +
      4 * ((1 - s) * (1 + s) * kq s) / (3 * s ^ 4) * Li 2 (-s) +
      (23 * s ^ 6 + 83 * s ^ 5 + 78 * s ^ 4 + 40 * s ^ 3 - 11 * s ^ 2 - 99 * s + 78) /
        (36 * s ^ 3 * (1 + s)) := by
  obtain ⟨h0, h1⟩ := hs
  have hm : 0 < 1 - s := by linarith
  have hp : 0 < 1 + s := by linarith
  have eF : ∀ u : ℝ, fFour u =
      (23 * u ^ 6 - 37 * u ^ 5 + 124 * u ^ 4 - 86 * u ^ 3 - 57 * u ^ 2 + 99 * u + 78) /
        (72 * (u - 1) ^ 2 * u * (u + 1)) +
      (12 * u ^ 8 - 11 * u ^ 7 - 78 * u ^ 6 + 21 * u ^ 5 + 4 * u ^ 4 - 15 * u ^ 3 + 13 * u + 6) /
        (12 * (u - 1) ^ 3 * u * (u + 1) ^ 2) * log (-u) +
      (u + 1) * (-u ^ 3 + 7 * u ^ 2 + 8 * u + 6) / (12 * u ^ 2) * log (1 + u) +
      (-7 * u ^ 4 - 8 * u ^ 3 + 8 * u + 7) / (12 * u ^ 2) * log (1 - u) +
      -(3 * u ^ 4 + 5 * u ^ 3 + 7 * u ^ 2 + 5 * u + 3) / (6 * u ^ 2) *
        (4 * Li 2 u + 2 * Li 2 (-u) + log (-u) * log ((1 - u) ^ 2 * (1 + u))) := fun u => by
    unfold fFour Li; rfl
  have l1 : log ((1 + s) ^ 2 * (1 - s)) = 2 * log (1 + s) + log (1 - s) := by
    rw [log_mul (by positivity) hm.ne', log_pow]
    push_cast; ring
  unfold kernM kappaFour kq
  rw [show 1 - s - 1 = -s by ring, eF, neg_neg, ← sub_eq_add_neg 1 s, sub_neg_eq_add, l1]
  generalize log s = A0
  generalize log (1 - s) = A1
  generalize log (1 + s) = A2
  generalize Li 2 s = A3
  generalize Li 2 (-s) = A4
  have := h0.ne'
  have := hm.ne'
  have := hp.ne'
  have h2 : -s - 1 ≠ 0 := by linarith
  have h3 : -s + 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### Taylor remainders -/

/-- A quantity of size at most `s⁴/(1-s)` as a multiple of `s⁴/(1-s)`. -/
theorem exists_theta {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (h : |r| ≤ s ^ 4 / (1 - s)) :
    |r * (1 - s) / s ^ 4| ≤ 1 := by
  have h0 := hs.1
  have hm : 0 < 1 - s := by linarith [hs.2]
  rw [abs_div, abs_mul, abs_of_pos hm, abs_of_pos (by positivity : 0 < s ^ 4),
    div_le_one (by positivity)]
  rwa [le_div_iff₀ hm] at h

/-- Scaled remainder of `log (1 - s)`. -/
noncomputable def thA (s : ℝ) : ℝ := (log (1 - s) + s + s ^ 2 / 2 + s ^ 3 / 3) * (1 - s) / s ^ 4

/-- Scaled remainder of `log (1 + s)`. -/
noncomputable def thB (s : ℝ) : ℝ := (log (1 + s) - s + s ^ 2 / 2 - s ^ 3 / 3) * (1 - s) / s ^ 4

/-- Scaled remainder of `Li 2 s`. -/
noncomputable def thP (s : ℝ) : ℝ := (Li 2 s - s - s ^ 2 / 4 - s ^ 3 / 9) * (1 - s) / s ^ 4

/-- Scaled remainder of `Li 2 (-s)`. -/
noncomputable def thQ (s : ℝ) : ℝ := (Li 2 (-s) + s - s ^ 2 / 4 + s ^ 3 / 9) * (1 - s) / s ^ 4

theorem abs_thA_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : |thA s| ≤ 1 := by
  have h := abs_log_sub_add_sum_range_le (x := s) (by rw [abs_of_pos hs.1]; exact hs.2) 3
  rw [abs_of_pos hs.1] at h
  refine exists_theta hs (le_trans (le_of_eq ?_) h)
  congr 1
  norm_num [Finset.sum_range_succ]
  ring

theorem abs_thB_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : |thB s| ≤ 1 := by
  have h := abs_log_sub_add_sum_range_le (x := -s)
    (by rw [abs_neg, abs_of_pos hs.1]; exact hs.2) 3
  rw [abs_neg, abs_of_pos hs.1] at h
  refine exists_theta hs (le_trans (le_of_eq ?_) h)
  congr 1
  norm_num [Finset.sum_range_succ]
  ring

theorem abs_thP_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : |thP s| ≤ 1 := by
  have h := QED.Chain.HeavyLepton.abs_Li₂_sub_lT_le (t := s) (by rw [abs_of_pos hs.1]; exact hs.2) 3
  rw [abs_of_pos hs.1] at h
  refine exists_theta hs (le_trans (le_of_eq ?_) h)
  congr 1
  norm_num [QED.Chain.HeavyLepton.lT, Finset.sum_range_succ, Li_two]
  ring

theorem abs_thQ_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : |thQ s| ≤ 1 := by
  have h := QED.Chain.HeavyLepton.abs_Li₂_sub_lT_le (t := -s) (by rw [abs_neg, abs_of_pos hs.1];
    exact hs.2) 3
  rw [abs_neg, abs_of_pos hs.1] at h
  refine exists_theta hs (le_trans (le_of_eq ?_) h)
  congr 1
  norm_num [QED.Chain.HeavyLepton.lT, Finset.sum_range_succ, Li_two]
  ring

theorem atoms_eq_theta {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    log (1 - s) = -s - s ^ 2 / 2 - s ^ 3 / 3 + s ^ 4 / (1 - s) * thA s ∧
      log (1 + s) = s - s ^ 2 / 2 + s ^ 3 / 3 + s ^ 4 / (1 - s) * thB s ∧
      Li 2 s = s + s ^ 2 / 4 + s ^ 3 / 9 + s ^ 4 / (1 - s) * thP s ∧
      Li 2 (-s) = -s + s ^ 2 / 4 - s ^ 3 / 9 + s ^ 4 / (1 - s) * thQ s := by
  have h0 := hs.1.ne'
  have hm : 1 - s ≠ 0 := by linarith [hs.2]
  unfold thA thB thP thQ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem kernM_eq_theta {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    kernM s = -(6 * s ^ 6 + 29 * s ^ 5 - 146 * s ^ 4 + 86 * s ^ 3 - 38 * s ^ 2 - 367 * s + 142) /
        (54 * (1 + s)) +
      (6 * s ^ 8 - 31 * s ^ 7 + 28 * s ^ 6 - 117 * s ^ 4 + 291 * s ^ 3 + 84 * s ^ 2 - 92 * s + 23) /
        (18 * (1 + s) ^ 2) * (log s / (1 - s)) +
      (1 + s) * kq s / 3 * (log s * thA s + 2 * (log s * thB s) + 2 * thP s + 4 * thQ s) -
      (1 - s) * (1 + s) * (s ^ 3 + 7 * s ^ 2 - 8 * s + 6) / 6 * thA s -
      (1 - s) * (1 + s) ^ 2 * (7 * s ^ 2 - 8 * s + 7) / 6 * thB s := by
  obtain ⟨eA, eB, eP, eQ⟩ := atoms_eq_theta hs
  rw [kernM_eq_atoms hs, eA, eB, eP, eQ]
  have h0 := hs.1.ne'
  have hm : 1 - s ≠ 0 := by linarith [hs.2]
  have hp : 1 + s ≠ 0 := by linarith [hs.1]
  unfold kq
  field_simp
  ring

theorem abs_log_div_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : |log s / (1 - s)| ≤ 1 - log s := by
  have hm : 0 < 1 - s := by linarith [hs.2]
  have hl : log s ≤ 0 := log_nonpos hs.1.le hs.2.le
  have h := log_le_sub_one_of_pos (inv_pos.2 hs.1)
  rw [log_inv] at h
  have h2 : -log s * s ≤ 1 - s := by
    have := mul_le_mul_of_nonneg_right h hs.1.le
    rwa [sub_mul, inv_mul_cancel₀ hs.1.ne', one_mul] at this
  rw [abs_div, abs_of_pos hm, abs_of_nonpos hl, div_le_iff₀ hm]
  nlinarith

theorem abs_kernM_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : |kernM s| ≤ 21 * (1 - log s) := by
  have hl : log s ≤ 0 := log_nonpos hs.1.le hs.2.le
  have hD := abs_log_div_le hs
  have hA := abs_thA_le hs
  have hB := abs_thB_le hs
  have hP := abs_thP_le hs
  have hQ := abs_thQ_le hs
  rw [kernM_eq_theta hs]
  obtain ⟨h0, h1⟩ := hs
  have hm : 0 < 1 - s := by linarith
  have hp : 0 < 1 + s := by linarith
  have s2 : s ^ 2 ≤ s := by nlinarith
  have s3 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  have s4 : s ^ 4 ≤ s ^ 3 := by nlinarith [pow_pos h0 3]
  have s5 : s ^ 5 ≤ s ^ 4 := by nlinarith [pow_pos h0 4]
  have s6 : s ^ 6 ≤ s ^ 5 := by nlinarith [pow_pos h0 5]
  have s7 : s ^ 7 ≤ s ^ 6 := by nlinarith [pow_pos h0 6]
  have s8 : s ^ 8 ≤ s ^ 7 := by nlinarith [pow_pos h0 7]
  have p2 := pow_pos h0 2
  have p8 := pow_pos h0 8
  -- the coefficients
  have c0 : |-(6 * s ^ 6 + 29 * s ^ 5 - 146 * s ^ 4 + 86 * s ^ 3 - 38 * s ^ 2 - 367 * s + 142) /
      (54 * (1 + s))| ≤ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 54 * (1 + s)), div_le_iff₀ (by positivity),
      abs_le]
    constructor <;> nlinarith
  have c1 : |(6 * s ^ 8 - 31 * s ^ 7 + 28 * s ^ 6 - 117 * s ^ 4 + 291 * s ^ 3 + 84 * s ^ 2 -
      92 * s + 23) / (18 * (1 + s) ^ 2)| ≤ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 18 * (1 + s) ^ 2), div_le_iff₀ (by positivity),
      abs_le]
    constructor <;> nlinarith
  have q0 : 0 ≤ (1 + s) * kq s / 3 := by
    have : 0 ≤ kq s := by unfold kq; nlinarith [sq_nonneg (s ^ 2 - s), sq_nonneg (s - 1)]
    positivity
  have q1 : (1 + s) * kq s / 3 ≤ 2 := by
    unfold kq; nlinarith [mul_nonneg (sq_nonneg (1 - s)) hp.le]
  have a0 : 0 ≤ (1 - s) * (1 + s) * (s ^ 3 + 7 * s ^ 2 - 8 * s + 6) / 6 := by
    have : 0 ≤ s ^ 3 + 7 * s ^ 2 - 8 * s + 6 := by nlinarith [sq_nonneg (7 * s - 4)]
    positivity
  have a1 : (1 - s) * (1 + s) * (s ^ 3 + 7 * s ^ 2 - 8 * s + 6) / 6 ≤ 1 := by
    nlinarith
  have b0 : 0 ≤ (1 - s) * (1 + s) ^ 2 * (7 * s ^ 2 - 8 * s + 7) / 6 := by
    have : 0 ≤ 7 * s ^ 2 - 8 * s + 7 := by nlinarith [sq_nonneg (7 * s - 4)]
    positivity
  have b1 : (1 - s) * (1 + s) ^ 2 * (7 * s ^ 2 - 8 * s + 7) / 6 ≤ 3 / 2 := by
    nlinarith
  -- products
  have hbd : ∀ {c x C X : ℝ}, |c| ≤ C → |x| ≤ X → |c * x| ≤ C * X := fun hc hx => by
    rw [abs_mul]
    exact mul_le_mul hc hx (abs_nonneg _) ((abs_nonneg _).trans hc)
  have hL : |log s| ≤ -log s := (abs_of_nonpos hl).le
  have t1 := hbd c1 hD
  have hin : |log s * thA s + 2 * (log s * thB s) + 2 * thP s + 4 * thQ s| ≤ 6 - 3 * log s := by
    have h1 := abs_le.1 (hbd hL hA)
    have h2 := abs_le.1 (hbd hL hB)
    have h3 := abs_le.1 hP
    have h4 := abs_le.1 hQ
    rw [abs_le]
    constructor <;> linarith
  have t2 := hbd ((abs_of_nonneg q0).trans_le q1) hin
  have t3 := hbd ((abs_of_nonneg a0).trans_le a1) hA
  have t4 := hbd ((abs_of_nonneg b0).trans_le b1) hB
  have c0 := abs_le.1 c0
  have t1 := abs_le.1 t1
  have t2 := abs_le.1 t2
  have t3 := abs_le.1 t3
  have t4 := abs_le.1 t4
  rw [abs_le]
  constructor <;> linarith

/-! ### Integrability -/

theorem continuousOn_kernM : ContinuousOn kernM (Ioo 0 1) := by
  refine ContinuousOn.congr ?_ fun s hs => kernM_eq_atoms hs
  have h0 : ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ 0 := fun s hs => hs.1.ne'
  have hm : ∀ s ∈ Ioo (0 : ℝ) 1, 1 - s ≠ 0 := fun s hs => by linarith [hs.2]
  have hp : ∀ s ∈ Ioo (0 : ℝ) 1, 1 + s ≠ 0 := fun s hs => by linarith [hs.1]
  have L0 : ContinuousOn (fun s : ℝ => log s) (Ioo 0 1) := continuousOn_id.log h0
  have L1 : ContinuousOn (fun s : ℝ => log (1 - s)) (Ioo 0 1) :=
    ContinuousOn.log (by fun_prop) hm
  have L2 : ContinuousOn (fun s : ℝ => log (1 + s)) (Ioo 0 1) :=
    ContinuousOn.log (by fun_prop) hp
  have L3 : ContinuousOn (fun s : ℝ => Li 2 s) (Ioo 0 1) :=
    (continuousOn_Li le_rfl).mono fun s hs => ⟨by linarith [hs.1], hs.2.le⟩
  have L4 : ContinuousOn (fun s : ℝ => Li 2 (-s)) (Ioo 0 1) :=
    (continuousOn_Li le_rfl).comp continuousOn_neg fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hq : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → (∀ s ∈ Ioo (0 : ℝ) 1, g s ≠ 0) →
      ContinuousOn (fun s => f s / g s) (Ioo 0 1) := fun hf hg h =>
    hf.continuousOn.div hg.continuousOn h
  have hkq : Continuous kq := by unfold kq; fun_prop
  have hs4 : ∀ (c : ℝ), c ≠ 0 → ∀ s ∈ Ioo (0 : ℝ) 1, c * s ^ 4 ≠ 0 := fun c hc s hs =>
    mul_ne_zero hc (pow_ne_zero _ (h0 s hs))
  refine (((((((((hq ?_ ?_ (hs4 3 (by norm_num))).mul (L0.mul L1)).add
    ((hq ?_ ?_ (hs4 3 (by norm_num))).mul (L0.mul L2))).sub ((hq ?_ ?_ fun s hs => ?_).mul L0)).sub
    ((hq ?_ ?_ (hs4 6 (by norm_num))).mul L1)).sub
    ((hq ?_ ?_ (hs4 6 (by norm_num))).mul L2)).add
    ((hq ?_ ?_ (hs4 3 (by norm_num))).mul L3)).add
    ((hq ?_ ?_ (hs4 3 (by norm_num))).mul L4)).add (hq ?_ ?_ fun s hs => ?_)) <;>
    first
    | fun_prop
    | (have := h0 s hs; have := hm s hs; have := hp s hs; positivity)

theorem intervalIntegrable_one_sub_log :
    IntervalIntegrable (fun s : ℝ => 1 - log s) volume 0 1 :=
  intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'

theorem intervalIntegrable_kernM : IntervalIntegrable kernM volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegrable_one_sub_log.const_mul 21))
    (continuousOn_kernM.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using abs_kernM_le hs

/-! ### The antiderivative -/

/-- Coefficient polynomial of `kernPrim`. -/
noncomputable def kLA (s : ℝ) : ℝ :=
  -(1 / 3 * s ^ 6) + 5 / 6 * s ^ 5 - 4 / 3 * s ^ 4 - 1 * s ^ 3 - 4 / 3 * s ^ 2 + 5 / 6 * s - 1
  / 3

/-- Coefficient polynomial of `kernPrim`. -/
noncomputable def kLB (s : ℝ) : ℝ :=
  -(2 / 3 * s ^ 6) + 5 / 3 * s ^ 5 - 8 / 3 * s ^ 4 + 6 * s ^ 3 - 8 / 3 * s ^ 2 + 5 / 3 * s - 2
  / 3

/-- Coefficient polynomial of `kernPrim`. -/
noncomputable def kL (s : ℝ) : ℝ :=
  1 * s ^ 6 - 3 / 2 * s ^ 5 - 5 * s ^ 4 - 47 / 36 * s ^ 3 - 4 / 3 * s ^ 2 + 1 / 3 * s

/-- Coefficient polynomial of `kernPrim`. -/
noncomputable def kA (s : ℝ) : ℝ :=
  -(1 / 6 * s ^ 6) - 1 / 12 * s ^ 5 + 4 / 3 * s ^ 4 - 25 / 9 * s ^ 3 + 17 / 6 * s ^ 2 - 19 / 12
  * s + 4 / 9

/-- Coefficient polynomial of `kernPrim`. -/
noncomputable def kB (s : ℝ) : ℝ :=
  -(11 / 18 * s ^ 6) + 3 / 2 * s ^ 5 - 3 / 2 * s ^ 4 + 3 / 2 * s ^ 2 - 3 / 2 * s + 11 / 18

/-- Coefficient polynomial of `kernPrim`. -/
noncomputable def kP (s : ℝ) : ℝ :=
  -(2 / 3 * s ^ 6) + 5 / 3 * s ^ 5 - 8 / 3 * s ^ 4 + 1 / 3 * s ^ 3 - 8 / 3 * s ^ 2 + 5 / 3 * s
  - 2 / 3

/-- Coefficient polynomial of `kernPrim`. -/
noncomputable def kQ (s : ℝ) : ℝ :=
  -(4 / 3 * s ^ 6) + 10 / 3 * s ^ 5 - 16 / 3 * s ^ 4 + 26 / 3 * s ^ 3 - 16 / 3 * s ^ 2 + 10 / 3
  * s - 4 / 3

/-- Coefficient polynomial of `kernPrim`. -/
noncomputable def kO (s : ℝ) : ℝ :=
  5 / 36 * s ^ 6 + 47 / 72 * s ^ 5 + 289 / 36 * s ^ 4 + 47 / 18 * s ^ 2 - 5 / 6 * s

/-- The antiderivative of `kernM`. -/
noncomputable def kernPrim (s : ℝ) : ℝ :=
  (kLA s * (log s * log (1 - s)) + kLB s * (log s * log (1 + s)) + kL s * log s +
    kA s * log (1 - s) + kB s * log (1 + s) + kP s * Li 2 s + kQ s * Li 2 (-s) + kO s) / s ^ 3 +
    4 * (log s / (1 + s))

theorem hasDerivAt_kLA (s : ℝ) : HasDerivAt kLA
    (-(2 * s ^ 5) + 25 / 6 * s ^ 4 - 16 / 3 * s ^ 3 - 3 * s ^ 2 - 8 / 3 * s + 5 / 6) s := by
  have h := ((((((((hasDerivAt_pow 6 s).const_mul (-1 / 3)).add ((hasDerivAt_pow 5 s).const_mul (5 /
    6))).add ((hasDerivAt_pow 4 s).const_mul (-4 / 3))).add ((hasDerivAt_pow 3 s).const_mul
    (-1))).add ((hasDerivAt_pow 2 s).const_mul (-4 / 3))).add ((hasDerivAt_pow 1 s).const_mul
    (5 / 6))).add ((hasDerivAt_pow 0 s).const_mul (-1 / 3)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · push_cast; ring
  · simp only [kLA, Pi.add_apply]; ring

theorem hasDerivAt_kLB (s : ℝ) : HasDerivAt kLB
    (-(4 * s ^ 5) + 25 / 3 * s ^ 4 - 32 / 3 * s ^ 3 + 18 * s ^ 2 - 16 / 3 * s + 5 / 3) s := by
  have h := ((((((((hasDerivAt_pow 6 s).const_mul (-2 / 3)).add ((hasDerivAt_pow 5 s).const_mul (5 /
    3))).add ((hasDerivAt_pow 4 s).const_mul (-8 / 3))).add ((hasDerivAt_pow 3 s).const_mul
    (6))).add ((hasDerivAt_pow 2 s).const_mul (-8 / 3))).add ((hasDerivAt_pow 1 s).const_mul (5
    / 3))).add ((hasDerivAt_pow 0 s).const_mul (-2 / 3)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · push_cast; ring
  · simp only [kLB, Pi.add_apply]; ring

theorem hasDerivAt_kL (s : ℝ) : HasDerivAt kL
    (6 * s ^ 5 - 15 / 2 * s ^ 4 - 20 * s ^ 3 - 47 / 12 * s ^ 2 - 8 / 3 * s + 1 / 3) s := by
  have h := (((((((hasDerivAt_pow 6 s).const_mul (1)).add ((hasDerivAt_pow 5 s).const_mul (-3 /
    2))).add ((hasDerivAt_pow 4 s).const_mul (-5))).add ((hasDerivAt_pow 3 s).const_mul (-47 /
    36))).add ((hasDerivAt_pow 2 s).const_mul (-4 / 3))).add ((hasDerivAt_pow 1 s).const_mul (1
    / 3)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · push_cast; ring
  · simp only [kL, Pi.add_apply]; ring

theorem hasDerivAt_kA (s : ℝ) : HasDerivAt kA
    (-(1 * s ^ 5) - 5 / 12 * s ^ 4 + 16 / 3 * s ^ 3 - 25 / 3 * s ^ 2 + 17 / 3 * s - 19 / 12) s := by
  have h := ((((((((hasDerivAt_pow 6 s).const_mul (-1 / 6)).add ((hasDerivAt_pow 5 s).const_mul
    (-1 /
    12))).add ((hasDerivAt_pow 4 s).const_mul (4 / 3))).add ((hasDerivAt_pow 3 s).const_mul
    (-25 / 9))).add ((hasDerivAt_pow 2 s).const_mul (17 / 6))).add ((hasDerivAt_pow 1
    s).const_mul (-19 / 12))).add ((hasDerivAt_pow 0 s).const_mul (4 / 9)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · push_cast; ring
  · simp only [kA, Pi.add_apply]; ring

theorem hasDerivAt_kB (s : ℝ) : HasDerivAt kB
    (-(11 / 3 * s ^ 5) + 15 / 2 * s ^ 4 - 6 * s ^ 3 + 3 * s - 3 / 2) s := by
  have h := (((((((hasDerivAt_pow 6 s).const_mul (-11 / 18)).add ((hasDerivAt_pow 5 s).const_mul
    (3 /
    2))).add ((hasDerivAt_pow 4 s).const_mul (-3 / 2))).add ((hasDerivAt_pow 2 s).const_mul (3
    / 2))).add ((hasDerivAt_pow 1 s).const_mul (-3 / 2))).add ((hasDerivAt_pow 0 s).const_mul
    (11 / 18)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · push_cast; ring
  · simp only [kB, Pi.add_apply]; ring

theorem hasDerivAt_kP (s : ℝ) : HasDerivAt kP
    (-(4 * s ^ 5) + 25 / 3 * s ^ 4 - 32 / 3 * s ^ 3 + 1 * s ^ 2 - 16 / 3 * s + 5 / 3) s := by
  have h := ((((((((hasDerivAt_pow 6 s).const_mul (-2 / 3)).add ((hasDerivAt_pow 5 s).const_mul (5 /
    3))).add ((hasDerivAt_pow 4 s).const_mul (-8 / 3))).add ((hasDerivAt_pow 3 s).const_mul (1
    / 3))).add ((hasDerivAt_pow 2 s).const_mul (-8 / 3))).add ((hasDerivAt_pow 1 s).const_mul
    (5 / 3))).add ((hasDerivAt_pow 0 s).const_mul (-2 / 3)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · push_cast; ring
  · simp only [kP, Pi.add_apply]; ring

theorem hasDerivAt_kQ (s : ℝ) : HasDerivAt kQ
    (-(8 * s ^ 5) + 50 / 3 * s ^ 4 - 64 / 3 * s ^ 3 + 26 * s ^ 2 - 32 / 3 * s + 10 / 3) s := by
  have h := ((((((((hasDerivAt_pow 6 s).const_mul (-4 / 3)).add ((hasDerivAt_pow 5 s).const_mul
    (10 /
    3))).add ((hasDerivAt_pow 4 s).const_mul (-16 / 3))).add ((hasDerivAt_pow 3 s).const_mul
    (26 / 3))).add ((hasDerivAt_pow 2 s).const_mul (-16 / 3))).add ((hasDerivAt_pow 1
    s).const_mul (10 / 3))).add ((hasDerivAt_pow 0 s).const_mul (-4 / 3)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · push_cast; ring
  · simp only [kQ, Pi.add_apply]; ring

theorem hasDerivAt_kO (s : ℝ) : HasDerivAt kO
    (5 / 6 * s ^ 5 + 235 / 72 * s ^ 4 + 289 / 9 * s ^ 3 + 47 / 9 * s - 5 / 6) s := by
  have h := ((((((hasDerivAt_pow 6 s).const_mul (5 / 36)).add ((hasDerivAt_pow 5 s).const_mul (47 /
    72))).add ((hasDerivAt_pow 4 s).const_mul (289 / 36))).add ((hasDerivAt_pow 2 s).const_mul
    (47 / 18))).add ((hasDerivAt_pow 1 s).const_mul (-5 / 6)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · push_cast; ring
  · simp only [kO, Pi.add_apply]; ring

theorem hasDerivAt_kernPrim {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt kernPrim (kernM s) s := by
  rw [kernM_eq_atoms hs]
  obtain ⟨h0, h1⟩ := hs
  have hm : 0 < 1 - s := by linarith
  have hp : 0 < 1 + s := by linarith
  have d0 : HasDerivAt log (1 / s) s := by simpa using hasDerivAt_log h0.ne'
  have ip : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by simpa using (hasDerivAt_id' s).const_add 1
  have im : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub 1
  have dp := ip.log hp.ne'
  have dm := im.log hm.ne'
  have dK : HasDerivAt (fun x : ℝ => Li 2 x) (-log (1 - s) * (1 / s)) s :=
    hasDerivAt_Li_two_of (hasDerivAt_id' s) (by rwa [abs_of_pos h0]) h0.ne' rfl rfl
  have dJ : HasDerivAt (fun x : ℝ => Li 2 (-x)) (-log (1 + s) * (1 / s)) s :=
    hasDerivAt_Li_two_of (hasDerivAt_id' s).fun_neg (by rwa [abs_neg, abs_of_pos h0])
      (neg_ne_zero.2 h0.ne') (by field_simp) (by rw [sub_neg_eq_add])
  have h := ((((((((((hasDerivAt_kLA s).mul (d0.mul dm)).add
    ((hasDerivAt_kLB s).mul (d0.mul dp))).add ((hasDerivAt_kL s).mul d0)).add
    ((hasDerivAt_kA s).mul dm)).add ((hasDerivAt_kB s).mul dp)).add
    ((hasDerivAt_kP s).mul dK)).add ((hasDerivAt_kQ s).mul dJ)).add (hasDerivAt_kO s)).div
    (hasDerivAt_pow 3 s) (pow_ne_zero 3 h0.ne')).add ((d0.div ip hp.ne').const_mul 4)
  refine h.congr_deriv ?_
  clear dK dJ
  simp only [Pi.mul_apply, Pi.add_apply, kLA, kLB, kL, kA, kB, kP, kQ, kO, kq]
  generalize log s = A at *
  generalize log (1 - s) = B at *
  generalize log (1 + s) = C at *
  generalize Li 2 s = U at *
  generalize Li 2 (-s) = V at *
  have := h0.ne'
  have := hm.ne'
  have := hp.ne'
  field_simp
  push_cast
  ring

theorem kernPrim_eq_theta {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    kernPrim s = -(16 * s ^ 6 - 50 * s ^ 5 - 25 * s ^ 4 + 402 * s ^ 3 - 859 * s ^ 2 + 400 * s -
        919) / 216 -
      (4 * s ^ 6 - 24 * s ^ 5 + 45 * s ^ 4 - 149 * s ^ 3 - 14 * s ^ 2 + 54 * s - 10) /
        (36 * (1 + s)) * (s * log s) +
      kLA s / (1 - s) * (s * log s * thA s) + kLB s / (1 - s) * (s * log s * thB s) +
      kA s / (1 - s) * (s * thA s) + kB s / (1 - s) * (s * thB s) +
      kP s / (1 - s) * (s * thP s) + kQ s / (1 - s) * (s * thQ s) := by
  obtain ⟨eA, eB, eP, eQ⟩ := atoms_eq_theta hs
  unfold kernPrim
  rw [eA, eB, eP, eQ]
  have h0 := hs.1.ne'
  have hm : 1 - s ≠ 0 := by linarith [hs.2]
  have hp : 1 + s ≠ 0 := by linarith [hs.1]
  simp only [kLA, kLB, kL, kA, kB, kP, kQ, kO]
  field_simp
  ring

theorem tendsto_kernPrim_zero : Tendsto kernPrim (𝓝[>] 0) (𝓝 (919 / 216)) := by
  have hc : ∀ {f : ℝ → ℝ}, ContinuousAt f 0 → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun hf =>
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsl : Tendsto (fun s : ℝ => s * log s) (𝓝[>] 0) (𝓝 0) := tendsto_mul_log_comp hid
  have hz : ∀ {f g : ℝ → ℝ}, Tendsto f (𝓝[>] 0) (𝓝 0) → (∀ s ∈ Ioo (0 : ℝ) 1, |g s| ≤ 1) →
      Tendsto (fun s => f s * g s) (𝓝[>] 0) (𝓝 0) := by
    intro f g hf hg
    refine squeeze_zero_norm' (a := fun s => |f s|) (hev.mono fun s hs => ?_)
      (by simpa using hf.abs)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg s hs)
  have hk : ∀ {f : ℝ → ℝ}, Continuous f →
      Tendsto (fun s => f s / (1 - s)) (𝓝[>] 0) (𝓝 (f 0 / (1 - 0))) := fun hf =>
    hc (hf.continuousAt.div (by fun_prop) (by norm_num))
  have h1 := hc (f := fun s : ℝ => -(16 * s ^ 6 - 50 * s ^ 5 - 25 * s ^ 4 + 402 * s ^ 3 -
    859 * s ^ 2 + 400 * s - 919) / 216) (by fun_prop)
  have h2 := hc (f := fun s : ℝ => (4 * s ^ 6 - 24 * s ^ 5 + 45 * s ^ 4 - 149 * s ^ 3 -
    14 * s ^ 2 + 54 * s - 10) / (36 * (1 + s))) (by fun_prop (disch := norm_num))
  have h := ((((((h1.sub (h2.mul hsl)).add
    ((hk (f := kLA) (by unfold kLA; fun_prop)).mul (hz hsl fun s hs => abs_thA_le hs))).add
    ((hk (f := kLB) (by unfold kLB; fun_prop)).mul (hz hsl fun s hs => abs_thB_le hs))).add
    ((hk (f := kA) (by unfold kA; fun_prop)).mul (hz hid fun s hs => abs_thA_le hs))).add
    ((hk (f := kB) (by unfold kB; fun_prop)).mul (hz hid fun s hs => abs_thB_le hs))).add
    ((hk (f := kP) (by unfold kP; fun_prop)).mul (hz hid fun s hs => abs_thP_le hs))).add
    ((hk (f := kQ) (by unfold kQ; fun_prop)).mul (hz hid fun s hs => abs_thQ_le hs))
  refine (h.congr' (hev.mono fun s hs => (kernPrim_eq_theta hs).symm)).trans_eq ?_
  congr 1
  norm_num

theorem tendsto_kernPrim_one :
    Tendsto kernPrim (𝓝[<] 1) (𝓝 (763 / 72 - 2 / 3 * π ^ 2)) := by
  have hc : ∀ {f : ℝ → ℝ}, ContinuousAt f 1 → Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := fun hf =>
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hK := tendsto_Li_comp (k := 2) le_rfl (by norm_num) hid
    (hev.mono fun s hs => ⟨by linarith [hs.1], hs.2.le⟩)
  have hJ := tendsto_Li_comp (k := 2) le_rfl (by norm_num) hid.neg
    (hev.mono fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  rw [Li_two, Li₂_one] at hK
  rw [Li_two, Li₂_neg_one] at hJ
  have hsl : Tendsto (fun s : ℝ => (1 - s) * log (1 - s)) (𝓝[<] 1) (𝓝 0) := by
    have hs : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝 0) := by
      have := hc (f := fun s : ℝ => 1 - s) (by fun_prop)
      simpa using this
    exact tendsto_mul_log_comp hs
  have hLA : Tendsto (fun s : ℝ => log s * log (1 - s)) (𝓝[<] 1) (𝓝 0) := by
    have hb : Tendsto (fun s : ℝ => |(1 - s) * log (1 - s)| * (1 - log s)) (𝓝[<] 1) (𝓝 0) := by
      have := hsl.abs.mul (hc (f := fun s : ℝ => 1 - log s) (by fun_prop (disch := norm_num)))
      simpa using this
    refine squeeze_zero_norm' (hev.mono fun s hs => ?_) hb
    have hm : 1 - s ≠ 0 := by linarith [hs.2]
    rw [show log s * log (1 - s) = (1 - s) * log (1 - s) * (log s / (1 - s)) by field_simp,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_log_div_le hs) (abs_nonneg _)
  have hk : ∀ {f : ℝ → ℝ}, Continuous f →
      Tendsto (fun s => f s / s ^ 3) (𝓝[<] 1) (𝓝 (f 1 / 1 ^ 3)) := fun hf =>
    hc (hf.continuousAt.div (by fun_prop) (by norm_num))
  have h2 := hc (f := fun s : ℝ => (6 * s ^ 5 + 9 * s ^ 4 - 39 * s ^ 3 + 61 * s ^ 2 - 41 * s +
    16) / (36 * s ^ 3)) (by fun_prop (disch := norm_num))
  have hl : Tendsto (fun s : ℝ => log s) (𝓝[<] 1) (𝓝 (log 1)) :=
    hc (f := fun s : ℝ => log s) (by fun_prop (disch := norm_num))
  have hlp : Tendsto (fun s : ℝ => log (1 + s)) (𝓝[<] 1) (𝓝 (log (1 + 1))) :=
    hc (f := fun s : ℝ => log (1 + s)) (by fun_prop (disch := norm_num))
  have h4 := hc (f := fun s : ℝ => 4 * (log s / (1 + s))) (by fun_prop (disch := norm_num))
  have h := ((((((((hk (f := kLA) (by unfold kLA; fun_prop)).mul hLA).add
    ((hk (f := kLB) (by unfold kLB; fun_prop)).mul (hl.mul hlp))).add
    ((hk (f := kL) (by unfold kL; fun_prop)).mul hl)).add (h2.mul hsl)).add
    ((hk (f := kB) (by unfold kB; fun_prop)).mul hlp)).add
    ((hk (f := kP) (by unfold kP; fun_prop)).mul hK)).add
    ((hk (f := kQ) (by unfold kQ; fun_prop)).mul hJ)).add
    ((hk (f := kO) (by unfold kO; fun_prop)).add h4)
  refine (h.congr' (hev.mono fun s hs => ?_)).trans_eq ?_
  · have h0 := hs.1.ne'
    unfold kernPrim
    rw [Li_two]
    simp only [kA]
    field_simp
    ring
  · congr 1
    simp only [kLA, kLB, kL, kB, kP, kQ, kO, log_one]
    ring

/-- `∫₀¹ (κ⁽⁴⁾(1-s) + 23/18) (1-s)²/s ds = 685/108 - 2π²/3`. -/
theorem integral_kernM : ∫ s in (0 : ℝ)..1, kernM s = 685 / 108 - 2 / 3 * π ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx => hasDerivAt_kernPrim hx) intervalIntegrable_kernM tendsto_kernPrim_zero
    tendsto_kernPrim_one]
  ring

end QED.TotalProof.VPNum

end
