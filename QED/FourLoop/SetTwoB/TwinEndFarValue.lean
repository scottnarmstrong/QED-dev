/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinEndFarRowLow
public import QED.FourLoop.SetTwoB.TwinEndFarStart
public import QED.FourLoop.SetTwoB.TwinSpaceStartConst
public import QED.FourLoop.SetTwoB.TwinSpaceValue
import QED.FourLoop.SetTwoB.TwinEndFarMatch
import QED.FourLoop.SetTwoB.TwinEndFarStartTest
import QED.FourLoop.SetTwoB.TwinEndFarTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The end point at infinity: the value of the integral

The integral of the integrand over `0 < u ≤ 1 / 1024`, from the finite tests of the data for the
end point. The only hypothesis is that the fifty-four functions at `u = 1 / 1024` are close to the
rational numbers `startValues`.

* `far_integral`: the integral, with the errors of the start values as in the data.
* `far_end`: the same in the form of the results of the panels.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.EndFar
open QED.Quadrature QED.Quadrature.Residual QED.Quadrature.RegularEnd
open QED.Quadrature.RegularEnd.Check Matrix Real Set MeasureTheory
open Space.Path (pathFun pathDen pathNum readDen readNum readPart)
open Space.Value (density low_deriv low_integral low_row)

noncomputable section

/-! ### The tests -/

theorem passed_low : data.PassedRow rowLow where
  four := fun k hk j hj => Data.block_sound four_low (Nat.zero_le k) (by rw [zero_add]; exact hk)
    (Nat.zero_le j) (by rw [zero_add]; exact hj)
  norm := norm_low

/-! ### The system and the integrand -/

theorem scale {y : ℝ} : y = 2 ^ 10 * (1 / 1024 * y) := by ring

theorem quotient_eq {y : ℝ} (hy : y ≠ 0) (D N : ℝ) : (D * y ^ 3)⁻¹ * N =
    1 / 1024 * y * (N / 2 ^ 300 / ((1 / 1024 * y) ^ 4 * D / 2 ^ 270)) := by
  have e : (2 : ℝ) ^ 300 = 2 ^ 270 * 2 ^ 30 := by rw [← pow_add]
  rw [e]
  rcases eq_or_ne D 0 with h | h
  · simp [h]
  · have h' : (2 : ℝ) ^ 270 ≠ 0 := pow_ne_zero _ two_ne_zero
    generalize (2 : ℝ) ^ 270 = T at *
    field_simp
    norm_num

theorem system_eq {y : ℝ} (hy : 0 < y) : data.mA y = Matrix.of fun i j : Fin 54 =>
    1 / 1024 * y * gmat pathDen pathNum (1 / 1024 * y) i j := by
  refine Matrix.ext fun (i j : Fin 54) => ?_
  have h₀ := agree_eval den_match (u := 1 / 1024 * y) scale
  have h₁ := agree_eval (Data.block_sound num_match (Nat.zero_le (i : ℕ))
    (by rw [zero_add]; exact i.2) (Nat.zero_le (j : ℕ)) (by rw [zero_add]; exact j.2))
    (u := 1 / 1024 * y) scale
  have e : data.mA y i j = (Polynomial.aeval y (poly 316 data.D) * y ^ 3)⁻¹ *
      Polynomial.aeval y (poly 316 (nth nil (nth [] data.N j) i)) := rfl
  have e' : gmat pathDen pathNum (1 / 1024 * y) i j =
      lval (entryAt pathNum i j) (1 / 1024 * y) / lval pathDen (1 / 1024 * y) := rfl
  change _ = 1 / 1024 * y * gmat pathDen pathNum (1 / 1024 * y) i j
  rw [e, e']
  generalize Polynomial.aeval y (poly 316 data.D) = D at *
  generalize Polynomial.aeval y (poly 316 (nth nil (nth [] data.N j) i)) = N at *
  have h₂ : lval pathDen (1 / 1024 * y) = (1 / 1024 * y) ^ 4 * D / 2 ^ 270 := by
    rw [eq_div_iff (by positivity)]; push_cast at h₀; linarith
  have h₃ : lval (entryAt pathNum i j) (1 / 1024 * y) = N / 2 ^ 300 := by
    rw [eq_div_iff (by positivity)]; push_cast at h₁; linarith
  rw [h₂, h₃]
  exact quotient_eq hy.ne' D N

theorem lval_neg (l : List ℤ) (t : ℝ) : lval (l.map Int.neg) t = -lval l t := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, lval_cons, lval_cons, ih, show Int.neg c = -c from rfl]
    push_cast; ring

theorem row_eq {S D d u p q : ℝ} (hS : S ≠ 0) (hu : u ≠ 0) (hd : 2 ^ 290 * d = 1 * (u ^ 5 * D))
    (h : S * 2 ^ 290 * q = p) : p / (S * D) = u ^ 5 * (q / d) := by
  have h₁ : d = u ^ 5 * D / 2 ^ 290 := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [h₁, ← h]
  have h' : (2 : ℝ) ^ 290 ≠ 0 := pow_ne_zero _ two_ne_zero
  generalize (2 : ℝ) ^ 290 = T at *
  rcases eq_or_ne D 0 with h₀ | h₀
  · simp [h₀]
  · field_simp

/-- The real factors of the two parts of the rows. -/
def factor (a : ℕ) : ℝ := if a = 0 then 1 else log 2

theorem integrand_eq {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    1 / 1024 * density (1 / 1024 * y) / 2 ^ 40 =
      ∑ j : Fin 54, total rowLow.rho rowLow.K (data.fullR rowLow factor fun _ _ => 0) y j *
        pathFun (1 / 1024 * y) j := by
  have hy₀ := hy.1
  have hl : -log (1 / 1024 : ℝ) = 10 * log 2 := by
    rw [show (1 / 1024 : ℝ) = (2 ^ 10)⁻¹ by norm_num, log_inv, log_pow]; push_cast; ring
  have key (i : Fin 54) : data.mR rowLow 0 y i =
        (1 / 1024 * y) ^ 5 * readPart 0 i (1 / 1024 * y) ∧
      data.mR rowLow 1 y i = -((1 / 1024 * y) ^ 5 * readPart 1 i (1 / 1024 * y)) ∧
      data.mR rowLow 2 y i = 10 * ((1 / 1024 * y) ^ 5 * readPart 1 i (1 / 1024 * y)) ∧
      data.mR rowLow 3 y i = 0 := by
    have hi (f : ℕ → Bool) (h : all f 0 54 = true) : f i = true :=
      all_sound h (Nat.zero_le (i : ℕ)) (by rw [zero_add]; exact i.2)
    have hd := agree_eval read_den_match (u := 1 / 1024 * y) scale
    have z₀ := hi _ read_zero
    have h₀ := agree_eval z₀ (u := 1 / 1024 * y) scale
    have z₁ := hi _ read_one
    have h₁ := agree_eval z₁ (u := 1 / 1024 * y) scale
    have z₂ := hi _ read_two
    have h₂ := agree_eval z₂ (u := 1 / 1024 * y) scale
    have h₃ : (nth nil (nth [] rowLow.R 3) i).len = 0 :=
      Nat.eq_of_beq_eq_true (hi _ read_three)
    have e (k : ℕ) : data.mR rowLow k y i =
        Polynomial.aeval y (poly 393 (nth nil (nth [] rowLow.R k) i)) /
          (rowLow.sig * Polynomial.aeval y (poly 393 rowLow.D)) := rfl
    have r₀ : readPart 0 i (1 / 1024 * y) =
      lval (entryAt readNum i 0) (1 / 1024 * y) / lval readDen (1 / 1024 * y) := rfl
    have r₁ : readPart 1 i (1 / 1024 * y) =
      lval (entryAt readNum i 1) (1 / 1024 * y) / lval readDen (1 / 1024 * y) := rfl
    have hs : (rowLow.sig : ℝ) ≠ 0 := by
      exact_mod_cast (by decide +kernel : rowLow.sig ≠ 0)
    have h₄ : Polynomial.aeval y (poly 393 (nth nil (nth [] rowLow.R 3) i)) = (0 : ℝ) := by
      rw [poly, h₃, Finset.range_zero, Finset.sum_empty, map_zero]
    rw [e, e, e, e, r₀, r₁, h₄, zero_div]
    rw [lval_neg] at h₁
    push_cast at hd h₀ h₁ h₂
    have hu : (1 / 1024 * y) ≠ 0 := by positivity
    generalize 1 / 1024 * y = u at *
    generalize (rowLow.sig : ℝ) = S at *
    generalize Polynomial.aeval y (poly 393 rowLow.D) = D at *
    generalize lval readDen u = d at *
    refine ⟨?_, ?_, ?_, rfl⟩
    · exact row_eq hs hu hd (by linarith)
    · rw [← mul_neg, ← neg_div]; exact row_eq hs hu hd (by linarith)
    · rw [mul_left_comm, mul_div_assoc']; exact row_eq hs hu hd (by linarith)
  have ht (j : Fin 54) : total rowLow.rho rowLow.K (data.fullR rowLow factor fun _ _ => 0) y j =
      (y ^ 5)⁻¹ * ((data.mR rowLow 0 y j + log 2 * data.mR rowLow 2 y j) +
        log y * (data.mR rowLow 1 y j + log 2 * data.mR rowLow 3 y j)) := by
    have e (k : ℕ) : data.fullR rowLow factor (fun _ _ => 0) k y =
        data.mR rowLow k y + log 2 • data.mR rowLow (2 + k) y := by
      have e₀ : data.fullR rowLow factor (fun _ _ => 0) k y =
        ∑ a ∈ Finset.range 2, factor a • data.mR rowLow (a * 2 + k) y + y ^ 14 • 0 := rfl
      rw [e₀, Finset.sum_range_succ, Finset.sum_range_one, smul_zero, add_zero, factor, factor]
      simp
    have e₀ : total rowLow.rho rowLow.K (data.fullR rowLow factor fun _ _ => 0) y j =
        y ^ (-((5 : ℕ) : ℝ)) * (∑ k ∈ Finset.range 2,
          log y ^ k • data.fullR rowLow factor (fun _ _ => 0) k y) j := rfl
    rw [e₀, Finset.sum_range_succ, Finset.sum_range_one, e, e, rpow_neg hy₀.le, rpow_natCast,
      pow_zero, one_smul, pow_one]
    rfl
  rw [low_row (by norm_num) (by norm_num) hy, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨k₀, k₁, k₂, k₃⟩ := key j
  rw [ht, k₀, k₁, k₂, k₃, sub_eq_add_neg, ← neg_mul, hl]
  field_simp
  ring

/-! ### The constants -/

theorem powers : (2 : ℝ) ^ 331 = 2 ^ 200 * 2 ^ 131 ∧ (2 : ℝ) ^ 323 = 2 ^ 200 * 2 ^ 123 ∧
    (2 : ℝ) ^ 481 = 2 ^ 200 * 2 ^ 200 * 2 ^ 81 ∧ (2 : ℝ) ^ 320 = 2 ^ 200 * 2 ^ 120 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [← pow_add]

theorem fields : data.k = 17 ∧ data.r = 3 ∧ data.p = 3 ∧ data.h = 4 ∧ data.sq = 2 ∧
    data.tL = 2 ∧ data.tG = 215 ∧ data.tW = 204 ∧ rowLow.rho = 5 ∧ rowLow.pole = 10 ∧
    rowLow.K = 2 ∧ rowLow.C = 2 ∧ rowLow.g = 14 ∧ rowLow.tQ = 331 ∧ rowLow.tE = 15 ∧
    start.P = 320 ∧ start.tS = 481 ∧ start.tB = 323 ∧ start.Q = 250 ∧ start.lo = 0 ∧
    start.top = 6 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

theorem theta_eq : data.theta = 1 / 2 := by
  rw [Data.theta, show data.tL = 2 from rfl]; norm_num

theorem den_eq : (data.d : ℝ) = 27 * (2 ^ 200 * 2 ^ 75) ∧
    (bound data.nD data.eD : ℝ) = 24 * (2 ^ 200 * 2 ^ 75) := by
  constructor
  · exact_mod_cast (by decide +kernel : data.d = 27 * (2 ^ 200 * 2 ^ 75))
  · exact_mod_cast (by decide +kernel : bound data.nD data.eD = 24 * (2 ^ 200 * 2 ^ 75))

theorem factor_le (a : ℕ) : |factor a| ≤ 1 := by
  have h₁ : 0 < log 2 := log_pos (by norm_num)
  have h₂ := Real.log_two_lt_d9
  rw [factor]
  split_ifs
  · simp
  · rw [abs_of_pos h₁]; linarith

/-! ### The value -/

/-- The approximate values of the fifty-four functions at `u = 1 / 1024`. -/
def startValue (i : Fin 54) : ℚ := (nth zero startValues i).z / 2 ^ 320

/-- The errors allowed for these values. -/
def startError (i : Fin 54) : ℚ := (nth 0 startErrors i : ℕ) / 2 ^ 320

theorem start_cast (i : Fin 54) :
    (startValue i : ℝ) = ((nth zero startValues i).z : ℝ) / 2 ^ 320 := by
  rw [startValue]; push_cast; rfl

theorem error_cast (i : Fin 54) :
    (startError i : ℝ) = (nth 0 startErrors i : ℕ) / 2 ^ 320 := by
  rw [startError]; push_cast; rfl

/-- The part of the value without `log 2`, and the factor of `log 2`. -/
def part (a : ℕ) : ℚ := 2 ^ 40 * (nth zero start.A a).z / 2 ^ 250

/-- **The integral over `0 < u ≤ 1 / 1024`.** -/
theorem far_integral
    (h : ∀ i, |pathFun (1 / 1024) i - startValue i| ≤ startError i) :
    |(∫ y in Ioc (0 : ℝ) 1, 1 / 1024 * density (1 / 1024 * y)) - (part 0 + log 2 * part 1)| ≤
      9 / 10 ^ 45 := by
  have hi := (low_integral (b := 1 / 1024) (by norm_num) (by norm_num)).1
  have key := Data.value (d := data) (ρ := rowLow) (σ := start) passed passed_low start_test
    value_test (t := 195) error_test (Z := fun y => pathFun (1 / 1024 * y))
    (F := fun y => 1 / 1024 * density (1 / 1024 * y) / 2 ^ 40) (l := factor)
    (P := fun _ _ => 0) (κ := 18 / (2 ^ 200 * 2 ^ 200 * 2 ^ 127)) (μ := 7)
    (M := 12 * 2 ^ 331) (N := 2 ^ 120) (H := 40 / 2 ^ 204) (px := 0) (ro := 2 * 2 ^ 331)
    (ep := 2 * (1 / 2 ^ 15)) (T₃ := 34 * 2 ^ 331)
    (fun y hy => by
      rw [system_eq hy.1]
      exact (low_deriv (by norm_num) (by norm_num) hy).hasDerivWithinAt)
    (fun y hy => integrand_eq hy) (hi.div_const _) factor_le (fun y _ k _ => by simp) le_rfl
    (by decide +kernel) (fun j => ?_) ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_ (by norm_num) ?_
    (by decide +kernel) ?_ ?_ ?_
  · have e : ∑ a ∈ Finset.range rowLow.C,
        factor a * (((nth zero start.A a).z : ℝ) / 2 ^ start.Q) =
          (part 0 + log 2 * part 1) / 2 ^ 40 := by
      rw [show rowLow.C = 2 from rfl, show start.Q = 250 from rfl, Finset.sum_range_succ,
        Finset.sum_range_one, factor, factor, part, part]
      push_cast
      ring
    rw [integral_div, e, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40),
      div_le_iff₀ (by positivity)] at key
    refine key.trans ?_
    simp only [fields, theta_eq, powers]
    norm_num
  · have h₁ := h j
    rw [start_cast j, error_cast j] at h₁
    have e₁ : Data.zr data start j = ((nth Check.zero startValues j).z : ℝ) / 2 ^ 320 := rfl
    have e₂ : ((nth 0 start.del j : ℕ) : ℝ) / 2 ^ start.P =
      (nth 0 startErrors j : ℕ) / 2 ^ 320 := rfl
    rw [e₁, e₂]
    simpa only [mul_one] using h₁
  all_goals simp only [fields, theta_eq, den_eq, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial, powers]
  all_goals norm_num

/-- The rational value of the integral, with one hundred decimals of `log 2`. -/
def farValue : ℚ := part 0 + Start.logTwo * part 1

/-- **The end point at infinity, from the results of the panels.** The hypotheses `t` compare the
rational results of the panels at `u = 1 / 1024` with the values and errors in the data. -/
theorem far_end {A w : Fin 54 → ℚ} {e : ℚ} (t : ∀ i, w i * e + |A i - startValue i| ≤ startError i)
    (h : ∀ i, |pathFun ((1 / 1024 : ℚ) : ℝ) i - A i| ≤ (w i : ℝ) * e) :
    |(∫ y in Ioc (0 : ℝ) 1, ((1 / 1024 : ℚ) : ℝ) * density (((1 / 1024 : ℚ) : ℝ) * y)) -
      farValue| ≤ (1 / 10 ^ 44 : ℚ) := by
  have e₀ : ((1 / 1024 : ℚ) : ℝ) = 1 / 1024 := by norm_num
  rw [e₀] at h ⊢
  have h₁ := far_integral fun i => by
    have h₂ := (Rat.cast_le (K := ℝ)).mpr (t i)
    push_cast at h₂
    exact (abs_sub_le _ (A i : ℝ) _).trans ((add_le_add_left (h i) _).trans h₂)
  have h₂ : |(part 1 : ℝ)| ≤ 1 := by
    have : |part 1| ≤ 1 := by
      rw [part, show (nth zero start.A 1).z =
        11989862471258508340547882512079781087767060387454203668521709 by decide +kernel]
      norm_num [abs_le]
    exact_mod_cast this
  have h₃ : |(part 0 + log 2 * part 1 : ℝ) - farValue| ≤ 1 / 10 ^ 100 := by
    have e₁ : (part 0 + log 2 * part 1 : ℝ) - farValue = (log 2 - Start.logTwo) * part 1 := by
      rw [farValue]; push_cast; ring
    rw [e₁, abs_mul]
    calc _ ≤ 1 / 10 ^ 100 * 1 := mul_le_mul Start.log_two_near h₂ (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans ?_)
  norm_num

end
end QED.ChainPilot.Twin.Space.EndFar
end
