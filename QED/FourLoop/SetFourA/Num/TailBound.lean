/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.TailPairs
import QED.TotalProof.LeptonIntRho
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integrand at real points and the two tails

With `M = exp x` and `0 < r, w < 1`:

* `abs_weighted_high`: for `x ≥ 0`, `|weighted| ≤ 518096128 (1 + x)² r / (1 + r² M²)`;
* `abs_weighted_low`: for `x ≤ 0`, `|weighted| ≤ 1872365 M⁵`;
* `realBound`, `tailBound`: the propositions `RealBound` and `TailBound` for all constants which are
  not smaller than these.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl
open QED.ThreeLoop (piHatTwo)

namespace QED.FourLoop.SetFourA.Num.Tail

variable {x r w : ℝ}

/-! ### The numbers -/

/-- The integers in `loopSize`. -/
def sizeNat : Fin 12 → ℕ := ![8, 8, 74, 74, 16, 16, 16, 8, 8, 32, 32, 32]

/-- The integers in `loopChange`. -/
def changeNat : Fin 12 → ℕ := ![16, 16, 84, 84, 48, 48, 48, 24, 24, 96, 96, 96]

theorem loopSize_eq (i : Fin 12) : loopSize i = sizeNat i := by
  fin_cases i <;> simp [loopSize, sizeNat]

theorem loopChange_eq (i : Fin 12) : loopChange i = changeNat i := by
  fin_cases i <;> simp [loopChange, changeNat]

/-- The bound of a pair as an integer. -/
def pairNat (l : List Term) (i : Fin 12) : ℕ :=
  2 * change l * sizeNat i + 6 * baseNorm l * changeNat i + 6 * norm l 1 2 * sizeNat i

theorem pairTotal_eq : pairTotal = 32381008 := by
  have e : pairTotal = ((∑ i, (pairNat (numerTable i) i + pairNat (mirror (numerTable i)) i +
      (norm (numerTable i) 1 2 + norm (numerTable i) 2 1) * sizeNat i) : ℕ) : ℝ) := by
    rw [pairTotal, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairSize, pairSize, pairNat, pairNat, loopSize_eq, loopChange_eq]
    push_cast; ring
  have v : ∑ i, (pairNat (numerTable i) i + pairNat (mirror (numerTable i)) i +
      (norm (numerTable i) 1 2 + norm (numerTable i) 2 1) * sizeNat i) = 32381008 := by
    decide +kernel
  rw [e, v]; norm_num

/-- The sum of the bounds of the numerators. -/
theorem plainTotal_eq : ∑ i, 6 * ((norm (numerTable i) 1 2 + norm (numerTable i) 2 1 : ℕ) : ℝ) *
    loopSize i = 17342304 := by
  have v : ∑ i, 6 * (norm (numerTable i) 1 2 + norm (numerTable i) 2 1) * sizeNat i =
      17342304 := by decide +kernel
  have := congrArg (Nat.cast (R := ℝ)) v
  rw [Nat.cast_sum] at this
  simp only [loopSize_eq]
  push_cast at this ⊢
  exact this

/-- The sum of the bounds of the numerators near the degenerate point. -/
theorem dropTotal_eq : ∑ i, 6 * ((drop (numerTable i) 1 2 + drop (numerTable i) 2 1 : ℕ) : ℝ) *
    loopSize i = 37447296 := by
  have v : ∑ i, 6 * (drop (numerTable i) 1 2 + drop (numerTable i) 2 1) * sizeNat i =
      37447296 := by decide +kernel
  have := congrArg (Nat.cast (R := ℝ)) v
  rw [Nat.cast_sum] at this
  simp only [loopSize_eq]
  push_cast at this ⊢
  exact this

/-! ### The weights -/

theorem sideLen_sq (x r w : ℝ) : photonWeight x r w = piHatTwo (Real.exp x ^ 2 * r ^ 2) +
    piHatTwo (Real.exp x ^ 2) + piHatTwo (Real.exp x ^ 2 * (1 + r * w) ^ 2) := by
  rw [photonWeight, Fin.sum_univ_three]
  simp [sideLen, ratioLen, mul_pow]

theorem photonWeight_bounds (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    0 ≤ photonWeight x r w ∧ photonWeight x r w ≤ 2 / 5 * Real.exp x ^ 2 ∧
      (0 ≤ x → photonWeight x r w ≤ 2 * (1 + x)) := by
  have M₀ := Real.exp_pos x
  have r₂ : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  have rw₀ := mul_pos hr.1 hw.1
  have rw₁ : r * w ≤ 1 := (mul_le_of_le_one_right hr.1.le hw.2.le).trans hr.2.le
  have L₂ : (1 + r * w) ^ 2 ≤ 4 := by nlinarith
  have s₁ : Real.exp x ^ 2 * r ^ 2 ≤ Real.exp x ^ 2 * 1 := by gcongr
  have s₃ : Real.exp x ^ 2 * (1 + r * w) ^ 2 ≤ Real.exp x ^ 2 * 4 := by gcongr
  have n₁ : 0 ≤ Real.exp x ^ 2 * r ^ 2 := by positivity
  have n₂ : 0 ≤ Real.exp x ^ 2 := by positivity
  have n₃ : 0 ≤ Real.exp x ^ 2 * (1 + r * w) ^ 2 := by positivity
  rw [sideLen_sq]
  refine ⟨?_, ?_, fun hx => ?_⟩
  · have := QED.TotalProof.LeptonInt.piHatTwo_nonneg n₁
    have := QED.TotalProof.LeptonInt.piHatTwo_nonneg n₂
    have := QED.TotalProof.LeptonInt.piHatTwo_nonneg n₃
    linarith
  · have := QED.TotalProof.LeptonInt.piHatTwo_le_div n₁
    have := QED.TotalProof.LeptonInt.piHatTwo_le_div n₂
    have := QED.TotalProof.LeptonInt.piHatTwo_le_div n₃
    linarith
  · have one : 1 ≤ Real.exp x ^ 2 := one_le_pow₀ (Real.one_le_exp hx)
    have top : Real.log (1 + Real.exp x ^ 2 * 4) ≤ 2 * (1 + x) := by
      have e : 1 + Real.exp x ^ 2 * 4 ≤ Real.exp (2 * (1 + x)) := by
        rw [show 2 * (1 + x) = 2 + x + x by ring, Real.exp_add, Real.exp_add]
        have : 5 ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_one_gt_d9]
        nlinarith
      calc _ ≤ Real.log (Real.exp (2 * (1 + x))) := Real.log_le_log (by positivity) e
        _ = _ := Real.log_exp _
    have l {s : ℝ} (h₀ : 0 ≤ s) (h : s ≤ Real.exp x ^ 2 * 4) : piHatTwo s ≤ 2 * (1 + x) / 3 := by
      refine (QED.TotalProof.LeptonInt.piHatTwo_le_log h₀).trans ?_
      have := Real.log_le_log (by linarith : 0 < 1 + s) (add_le_add_right h 1)
      linarith
    have := l n₁ (by linarith)
    have := l n₂ (by linarith)
    have := l n₃ s₃
    linarith

theorem abs_jacobian_le (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |jacobian x r w| ≤ r ^ 3 * Real.exp x ^ 8 / 24 := by
  have M₀ := Real.exp_pos x
  have r₀ := hr.1
  have rw₀ := mul_pos hr.1 hw.1
  have rw₁ : r * w ≤ 1 := (mul_le_of_le_one_right hr.1.le hw.2.le).trans hr.2.le
  have δ : √(areaFactor r w) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num), areaFactor]
    have k₁ : 0 ≤ (2 + r * w) ^ 2 - r ^ 2 := by nlinarith [hr.2]
    have k₂ : 1 - w ^ 2 ≤ 1 := by nlinarith [sq_nonneg w]
    calc _ ≤ 1 * ((2 + r * w) ^ 2 - r ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg r]
  have δ₀ := Real.sqrt_nonneg (areaFactor r w)
  rw [jacobian, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
  have p := Real.pi_gt_three
  calc _ ≤ r ^ 3 * Real.exp x ^ 8 * 2 * 3 * 24 := by gcongr; linarith
    _ = r ^ 3 * Real.exp x ^ 8 * (48 * 3) := by ring
    _ ≤ _ := by gcongr

/-- The three factors of the integrand. -/
theorem abs_weighted_le (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) {W T : ℝ}
    (hW : photonWeight x r w ≤ W)
    (hT : r ^ 3 * Real.exp x ^ 6 * |sixSum (sideLen x r w)| ≤ T) :
    |weighted x r w| ≤ Real.exp x ^ 2 / 24 * T * W := by
  have W₀ := (photonWeight_bounds (x := x) hr hw).1
  have T₀ : 0 ≤ T := le_trans (by have := hr.1; positivity) hT
  rw [weighted, abs_mul, abs_mul, abs_of_nonneg W₀]
  calc _ ≤ r ^ 3 * Real.exp x ^ 8 / 24 * |sixSum (sideLen x r w)| * photonWeight x r w := by
        gcongr
        exact abs_jacobian_le hr hw
    _ = Real.exp x ^ 2 / 24 * (r ^ 3 * Real.exp x ^ 6 * |sixSum (sideLen x r w)|) *
        photonWeight x r w := by ring
    _ ≤ _ := by gcongr

/-! ### The integrand -/

theorem majorantTotal_scale_le (hx : 0 ≤ x) (hr : r ∈ Ioo (0 : ℝ) 1) :
    majorantTotal (Real.exp x) (r * Real.exp x) ≤
      192 * (1 + x) / (Real.exp x ^ 2 * (1 + r ^ 2 * Real.exp x ^ 2)) := by
  have M₀ := Real.exp_pos x
  refine (majorantTotal_le M₀ (mul_nonneg hr.1.le M₀.le)
    (mul_le_of_le_one_left M₀.le hr.2.le)).trans (le_of_eq ?_)
  rw [Real.log_exp, max_eq_right hx, mul_pow]

/-- **The integrand at large scales.** -/
theorem abs_weighted_high (hx : 0 ≤ x) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |weighted x r w| ≤ 518096128 * (1 + x) ^ 2 * (r / (1 + r ^ 2 * Real.exp x ^ 2)) := by
  have M₀ := Real.exp_pos x
  have r₀ := hr.1
  have K := majorantTotal_scale_le hx hr
  have T := sixSum_pair_le hx hr hw
  rw [pairTotal_eq] at T
  have T' : r ^ 3 * Real.exp x ^ 6 * |sixSum (sideLen x r w)| ≤ r * (192 * (1 + x) /
      (Real.exp x ^ 2 * (1 + r ^ 2 * Real.exp x ^ 2))) * 32381008 := T.trans (by gcongr)
  refine (abs_weighted_le hr hw ((photonWeight_bounds hr hw).2.2 hx) T').trans (le_of_eq ?_)
  field_simp
  ring

/-- The integrand at large scales without the factor `r`. -/
theorem abs_weighted_plain (hx : 0 ≤ x) (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |weighted x r w| ≤ 277476864 * (1 + x) ^ 2 * (1 / (1 + r ^ 2 * Real.exp x ^ 2)) := by
  have M₀ := Real.exp_pos x
  have r₀ := hr.1
  have K := majorantTotal_scale_le hx hr
  have T := sixSum_plain_le (x := x) hr hw
    (V := fun i => ((norm (numerTable i) 1 2 + norm (numerTable i) 2 1 : ℕ) : ℝ)) (by
      intro a b c h hab i
      push_cast
      have p₁ : (0 : ℝ) ≤ norm (numerTable i) 1 2 := Nat.cast_nonneg _
      have p₂ : (0 : ℝ) ≤ norm (numerTable i) 2 1 := Nat.cast_nonneg _
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · linarith [abs_rowValue_le h M₀ (α := 1) (β := 2) (by simpa using ha) (by simpa using hb) i]
      · linarith [abs_rowValue_le h M₀ (α := 2) (β := 1) (by simpa using ha) (by simpa using hb) i])
  rw [plainTotal_eq] at T
  have T' : r ^ 3 * Real.exp x ^ 6 * |sixSum (sideLen x r w)| ≤ 192 * (1 + x) /
      (Real.exp x ^ 2 * (1 + r ^ 2 * Real.exp x ^ 2)) * 17342304 := T.trans (by gcongr)
  refine (abs_weighted_le hr hw ((photonWeight_bounds hr hw).2.2 hx) T').trans (le_of_eq ?_)
  field_simp
  ring

/-- The numerators vanish at `A = B = w = 0`, `z = 1`. -/
theorem value_degenerate (t a b : ℝ) (i : Fin 12) : value (numerTable i) 1 1 1 0 t a b = 0 := by
  have h := numer_eq_value 0 0 1 0 t a b i
  rw [sub_zero] at h
  rw [← h]
  fin_cases i <;> simp only [numer, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, num1, num2, num3, num4, num5, num6, num7, num8, num9,
    num10, num11, num12] <;> ring

/-- **The integrand at small scales.** -/
theorem abs_weighted_low (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |weighted x r w| ≤ 1872365 * Real.exp x ^ 5 := by
  have M₀ := Real.exp_pos x
  have T := sixSum_plain_le (x := x) hr hw
    (V := fun i => 2 * Real.exp x *
      ((drop (numerTable i) 1 2 + drop (numerTable i) 2 1 : ℕ) : ℝ)) (by
      intro a b c h hab i
      have h' := h.scale M₀
      have ht := h.cos_sq_lt
      have a₂ : a ≤ 2 := by rcases hab with h | h <;> linarith [h.1]
      have b₂ : b ≤ 2 := by rcases hab with h | h <;> linarith [h.2]
      obtain ⟨d₁, d₂, d₃, d₄⟩ := degenerate_variables h'.pos₁ h'.pos₂ ht (δ := 2 * Real.exp x)
        (by nlinarith) (by nlinarith)
      have shr {Q : ℝ} (hQ : 0 < Q) : |1 - shrink Q 1| ≤ 1 :=
        (abs_le_one_of_mem (shrink_pos Q 1) (shrink_lt_one hQ one_pos)).2
      have key {α β : ℕ} (hα : a ≤ α) (hβ : b ≤ β) := value_near_degenerate (shr h'.pos₁)
        (shr h'.pos₂) (abs_le_one_of_mem (angleZ_pos h'.pos₁ h'.pos₂ one_pos)
          (angleZ_lt_one h'.pos₁ h'.pos₂ one_pos)).1 (abs_angleRem_le h'.pos₁ h'.pos₂ one_pos ht)
        ((sq_lt_one_iff_abs_lt_one _).mp ht).le h.pos₁.le hα h.pos₂.le hβ d₁ d₂ d₃ d₄
        (numerTable i)
      simp only [value_degenerate, sub_zero] at key
      push_cast
      have p₁ : (0 : ℝ) ≤ 2 * Real.exp x * drop (numerTable i) 1 2 := by positivity
      have p₂ : (0 : ℝ) ≤ 2 * Real.exp x * drop (numerTable i) 2 1 := by positivity
      rw [mul_add]
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact (key (α := 1) (β := 2) (by simpa using ha) (by simpa using hb)).trans (by linarith)
      · exact (key (α := 2) (β := 1) (by simpa using ha) (by simpa using hb)).trans (by linarith))
  have e : ∑ i, 6 * (2 * Real.exp x *
      ((drop (numerTable i) 1 2 + drop (numerTable i) 2 1 : ℕ) : ℝ)) * loopSize i =
        2 * Real.exp x * 37447296 := by
    rw [← dropTotal_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at T
  have T' : r ^ 3 * Real.exp x ^ 6 * |sixSum (sideLen x r w)| ≤
      3 / 2 * (2 * Real.exp x * 37447296) := by
    refine T.trans ?_
    gcongr
    exact majorantTotal_le_area _ _
  refine (abs_weighted_le hr hw (photonWeight_bounds hr hw).2.1 T').trans ?_
  have : 0 ≤ Real.exp x ^ 5 := by positivity
  nlinarith

/-! ### The propositions of the contract -/

/-- **The bound of the integrand at real points.** -/
theorem realBound (c : BoundData) (hc : 277476864 ≤ c.realConst) : RealBound c := by
  intro x r w hr hw
  have M₀ := Real.exp_pos x
  have r₀ := hr.1
  have e : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e, logGrowth]
  have D₁ : 1 ≤ 1 + r ^ 2 * Real.exp x ^ 2 := le_add_of_nonneg_right (by positivity)
  rcases le_total 0 x with hx | hx
  · have one : 1 ≤ Real.exp x ^ 2 := one_le_pow₀ (Real.one_le_exp hx)
    rw [max_eq_right hx, min_eq_right (((div_le_one (by linarith)).mpr D₁).trans one)]
    refine (abs_weighted_plain hx hr hw).trans ?_
    gcongr
  · have M₁ : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    have M₂ : Real.exp x ^ 2 ≤ 1 := pow_le_one₀ M₀.le M₁
    rw [max_eq_left hx]
    refine (abs_weighted_low hr hw).trans ?_
    have low : Real.exp x ^ 2 / 2 ≤ min (Real.exp x ^ 2) (1 / (1 + r ^ 2 * Real.exp x ^ 2)) := by
      refine le_min (by linarith [sq_nonneg (Real.exp x)]) ?_
      have r₂ : r ^ 2 ≤ 1 := pow_le_one₀ r₀.le hr.2.le
      rw [div_le_div_iff₀ two_pos (by linarith)]
      nlinarith [mul_le_mul r₂ M₂ (sq_nonneg _) zero_le_one, sq_nonneg (Real.exp x)]
    have p : Real.exp x ^ 5 ≤ Real.exp x ^ 2 := pow_le_pow_of_le_one M₀.le M₁ (by norm_num)
    calc _ ≤ 1872365 * Real.exp x ^ 2 := by gcongr
      _ ≤ 277476864 * (1 + 0) ^ 2 * (Real.exp x ^ 2 / 2) := by nlinarith [sq_nonneg (Real.exp x)]
      _ ≤ _ := by gcongr

/-- The integral over `r` of the majorant at large scales. -/
theorem integral_ratio_majorant (hx : 0 ≤ x) :
    IntegrableOn (fun r : ℝ => r / (1 + r ^ 2 * Real.exp x ^ 2)) (Ioo 0 1) ∧
      ∫ r in Ioo (0 : ℝ) 1, r / (1 + r ^ 2 * Real.exp x ^ 2) ≤ (1 + x) / Real.exp x ^ 2 := by
  have M₀ := Real.exp_pos x
  have pos (r : ℝ) : 0 < 1 + r ^ 2 * Real.exp x ^ 2 := by positivity
  have cont : Continuous fun r : ℝ => r / (1 + r ^ 2 * Real.exp x ^ 2) :=
    continuous_id.div (by fun_prop) fun r => (pos r).ne'
  have int := cont.intervalIntegrable (μ := volume) 0 1
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp int), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun r => Real.log (1 + r ^ 2 * Real.exp x ^ 2) / (2 * Real.exp x ^ 2))
    (f' := fun r => r / (1 + r ^ 2 * Real.exp x ^ 2)) (fun r _ => by
      have h₁ : HasDerivAt (fun r : ℝ => 1 + r ^ 2 * Real.exp x ^ 2)
          ((2 : ℕ) * r ^ (2 - 1) * Real.exp x ^ 2) r :=
        ((hasDerivAt_pow 2 r).mul_const _).const_add 1
      refine ((h₁.log (pos r).ne').div_const _).congr_deriv ?_
      have := (pos r).ne'
      norm_num
      field_simp) int
  rw [h]
  have one : 1 ≤ Real.exp x ^ 2 := one_le_pow₀ (Real.one_le_exp hx)
  have top : Real.log (1 + Real.exp x ^ 2) ≤ 2 * (1 + x) := by
    have e : 1 + Real.exp x ^ 2 ≤ Real.exp (2 * (1 + x)) := by
      rw [show 2 * (1 + x) = 2 + x + x by ring, Real.exp_add, Real.exp_add]
      have : 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      nlinarith
    calc _ ≤ Real.log (Real.exp (2 * (1 + x))) := Real.log_le_log (by positivity) e
      _ = _ := Real.log_exp _
  simp only [one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero, Real.log_one, zero_div, sub_zero]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A bound of the inner integral. -/
theorem abs_ratioIntegral_le {C : ℝ} (h : ∀ w ∈ Ioo (0 : ℝ) 1, |weighted x r w| ≤ C) :
    |ratioIntegral x r| ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
    (f := fun w => weighted x r w) (C := C) (by simp) h
  simpa [ratioIntegral] using this

/-- **The two tails.** -/
theorem tailBound (c : BoundData) (h₁ : c.lowEnd ≤ 0) (h₂ : c.lowRate ≤ 5)
    (h₃ : 1872365 ≤ c.lowConst) (h₄ : 0 ≤ c.highEnd) (h₅ : 518096128 ≤ c.highConst) :
    TailBound c := by
  constructor
  · intro x hx
    have x₀ := hx.trans h₁
    have key := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
      (f := fun r => ratioIntegral x r) (C := 1872365 * Real.exp x ^ 5) (by simp)
      fun r hr => abs_ratioIntegral_le fun w hw => abs_weighted_low hr hw
    have key' : |scaleIntegral x| ≤ 1872365 * Real.exp x ^ 5 := by
      simpa [scaleIntegral] using key
    have e : Real.exp x ^ 5 ≤ Real.exp (c.lowRate * x) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      exact mul_le_mul_of_nonpos_right h₂ x₀
    refine key'.trans ?_
    gcongr
  · intro x hx
    have x₀ := h₄.trans hx
    have M₀ := Real.exp_pos x
    obtain ⟨int, le⟩ := integral_ratio_majorant x₀
    have key : |scaleIntegral x| ≤ ∫ r in Ioo (0 : ℝ) 1, 518096128 * (1 + x) ^ 2 *
        (r / (1 + r ^ 2 * Real.exp x ^ 2)) :=
      norm_integral_le_of_norm_le (f := fun r => ratioIntegral x r) (int.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
          abs_ratioIntegral_le fun w hw => abs_weighted_high x₀ hr hw)
    rw [integral_const_mul] at key
    have e : Real.exp (-2 * x) = (Real.exp x ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    rw [e]
    calc _ ≤ 518096128 * (1 + x) ^ 2 * ((1 + x) / Real.exp x ^ 2) := key.trans (by gcongr)
      _ = 518096128 * (1 + x) ^ 3 * (Real.exp x ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by gcongr

end QED.FourLoop.SetFourA.Num.Tail

end
