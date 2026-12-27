/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.ZeroEnd
public import QED.FourLoop.SetOneD.Num.ZeroTerms
public import QED.FourLoop.SetOneD.Num.ZeroKnown
public import QED.FourLoop.SetOneD.Num.StartTable
public import QED.FourLoop.SetOneD.Num.StartZeta
public import QED.FourLoop.SetOneD.Num.Panel0Data
public import QED.Quadrature.RegularEndRows
public import QED.Quadrature.RegularEndValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The thirty functions at `y = 1 / 32`

* `knownAt`: the known coefficient of an equation of `leadData`, as `x + y ζ(3)`.
* `known_test`, `start_test`, `near_test`, `size_test`, `end_test`: finite tests.
* `start_near`: the thirty functions at `y = 1 / 32` are the values of the approximate solution of
  the first panel, up to `2 ^ (-340)` times the weights.
-/

@[expose] public section

open Set Filter Topology Matrix Polynomial
namespace QED.FourLoop.QuenchedLoop.Num.Zero
noncomputable section
open QED.Quadrature
open QED.Quadrature.Residual (Code nil val poly coef)
open QED.Quadrature.RegularEnd (term)
open QED.Quadrature.RegularEnd.Check QED.Quadrature.RegularEnd.Check.Data
open QED.Polylog (zeta3)

/-! ### The known coefficients -/

/-- The coefficient of `x ^ j` in the function 0: the part of the constant with the number `w`. -/
def knownQ (w : Fin 4) (j : Fin 21) : ℚ :=
  (∑ k : Fin 9, startTable k w * ((powerList.getD k []).getD j 0 : ℤ)) / 32 ^ (j : ℕ)

/-- The known coefficient of the equation `q`: the part of the constant with the number `w`. -/
def knownAt (w : Fin 4) (q : ℕ × ℕ × ℕ) : ℚ :=
  if q.1 = 0 then ∑ j : Fin 21,
    if (exEq data q).1 = ((j : ℕ) : ℤ) ∧ (exEq data q).2 = 0 then knownQ w j else 0 else 0

/-- The integers are the known coefficients. -/
theorem known_test : ∀ t : Fin 30,
    ((nth 0 knownOne t : ℤ) : ℚ) = facQ data leadData (eqn leadData t) *
      knownAt 0 (eqn leadData t) * knownDen ∧
    ((nth 0 knownZeta t : ℤ) : ℚ) = facQ data leadData (eqn leadData t) *
      knownAt 1 (eqn leadData t) * knownDen := by decide +kernel

theorem table_pi : ∀ k : Fin 9, startTable k 2 = 0 ∧ startTable k 3 = 0 := by decide +kernel

theorem startValue_table (k : Fin 9) :
    startValue (startTable k) = startTable k 0 + startTable k 1 * zeta3 := by
  rw [startValue, (table_pi k).1, (table_pi k).2, QED.Polylog.riemannZeta_three_re]
  push_cast; ring

/-- The coefficients of the function 0. -/
theorem firstCoef_eq {u : ℕ → ℝ} (hu : ∀ k : Fin 9, u k = startValue (startTable k))
    (j : Fin 21) : firstCoef u j / 32 ^ (j : ℕ) = knownQ 0 j + knownQ 1 j * zeta3 := by
  have h : firstCoef u j = ∑ k : Fin 9, (startTable k 0 + startTable k 1 * zeta3) *
      ((powerList.getD k []).getD j 0 : ℤ) :=
    Finset.sum_congr rfl fun k _ => by rw [hu, startValue_table]
  rw [h, knownQ, knownQ]
  push_cast
  rw [div_mul_eq_mul_div, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### The approximate values -/

/-- The value of a packed polynomial at `-1`. -/
def atLeft (c : Code) : ℤ := intSum (fun k => (-1) ^ k * coef 365 c k) c.len

theorem val_left (c : Code) : val 365 360 c (-1) = atLeft c / 2 ^ 360 := by
  rw [val, poly, atLeft, intSum_eq, map_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

/-- The integers are the values of the approximate solution. -/
theorem start_test : ∀ i : Fin 30,
    atLeft (Panel0.sol.getD i nil) = nth 0 startInt i := by decide +kernel

/-! ### The coordinates -/

/-- The rational parts of the coordinates, without the denominator. -/
def gamOne (i : ℕ) : ℤ := intSum (fun t => kz leadData i t * nth 0 knownOne t) 30
/-- The coefficients of `ζ(3)` in the coordinates, without the denominator. -/
def gamZeta (i : ℕ) : ℤ := intSum (fun t => kz leadData i t * nth 0 knownZeta t) 30
/-- The denominator of the coordinates. -/
def gamDen : ℕ := leadData.den * knownDen
/-- The approximate coordinates, times `2 ^ 360`. -/
def gamInt (i : ℕ) : ℤ :=
  intSum (fun j => (RegularEnd.Check.atOne data.a (data.s i j)).z * nth 0 startInt j) 30

/-- The unit of the decimals of `ζ(3)`. -/
def unit : ℕ := 10 ^ 147
/-- The decimals of `ζ(3)`. -/
def zetaInt : ℤ :=
  120205690315959428539973816151144999076498629234049888179227155534183820578 * 10 ^ 73 +
    6313090186455873609335258146199157795260719418491995998673283213776396837

theorem zeta_near : |zeta3 - zetaInt / unit| ≤ 1 / unit := by
  have h := zeta3_enclosure
  have e : (zetaDecimals : ℝ) = zetaInt / unit := by
    rw [zetaDecimals, zetaInt, unit]; push_cast; ring
  have e' : (unit : ℝ) = 10 ^ 147 := by rw [unit]; norm_num
  rw [e] at h
  rw [e'] at h ⊢
  rw [abs_le]
  constructor
  · have : (0 : ℝ) < 1 / 10 ^ 147 := by positivity
    linarith [h.1]
  · linarith [h.2]

/-- The approximate coordinates are near the exact ones. -/
theorem near_test : ∀ i : Fin 30,
    2 ^ 745 * (|gamInt i * (gamDen * unit) -
      2 ^ 360 * (gamOne i * unit + gamZeta i * zetaInt)| + 2 ^ 360 * |gamZeta i|) ≤
    (data.wn i : ℤ) * (2 ^ 360 * (gamDen * unit)) := by decide +kernel

/-- The size of the coordinates. -/
theorem size_test : ∀ i : Fin 30,
    2 ^ 395 * (|gamOne i * unit + gamZeta i * zetaInt| + |gamZeta i|) ≤
    (data.wn i : ℤ) * (gamDen * unit) := by decide +kernel

theorem den_pos : 0 < gamDen := by decide +kernel

theorem unit_pos : 0 < unit := by decide +kernel

/-- The constant of the end. -/
def rateQ : ℚ := 2 ^ 2 * (data.d / 2 ^ data.tW * 1 * (1 - 1 / 2 ^ data.tG)⁻¹) /
  (data.d - bound data.nD data.eD : ℚ)

theorem rate_test : rateQ ≤ 1 / 2 ^ 356 := by decide +kernel

/-- The error at `y = 1 / 32` relative to the weights. -/
theorem end_test : ∀ i : Fin 30, (data.vn i : ℚ) * ((1 - 1 / 2 ^ data.tG)⁻¹ *
    (6 * (1 / 2 ^ 395) * (1 / 2 ^ 356) / (207 / 8) + 1 / 2 ^ 745)) ≤
    (Panel0.wt.getD i 0 : ℕ) * (1 / 2 ^ 340) := by decide +kernel

/-- The equations are equations for the functions 0 and 29. -/
theorem row_test : ∀ t : Fin 30, ((eqn leadData t).1 = 0 ∧ (exEq data (eqn leadData t)).1 < 21) ∨
    ((eqn leadData t).1 = 29 ∧ (exEq data (eqn leadData t)).1 < 4) := by decide +kernel

theorem exponent_test : ∀ i < 30, 0 ≤ nth 0 data.f i ∧ nth 0 data.f i ≤ 14 := by decide +kernel

/-- **The exact coordinates.** -/
def gamma (i : Fin data.n) : ℝ := (gamOne i + gamZeta i * zeta3) / gamDen

theorem gamma_eq (i : Fin data.n) : gamma i = ∑ t : Fin data.n, (invQ data leadData i t : ℝ) *
    (knownAt 0 (eqn leadData t) + knownAt 1 (eqn leadData t) * zeta3) := by
  have hQ : (knownDen : ℝ) ≠ 0 := by
    have : knownDen ≠ 0 := by decide +kernel
    exact_mod_cast this
  have hD : (leadData.den : ℝ) ≠ 0 := by
    have : leadData.den ≠ 0 := by decide +kernel
    exact_mod_cast this
  have e₁ : (gamOne i : ℝ) = ∑ t : Fin data.n, (kz leadData i t : ℝ) * (nth 0 knownOne t : ℤ) := by
    rw [gamOne, intSum_eq]; push_cast
    exact Finset.sum_range fun t => (kz leadData i t : ℝ) * (nth 0 knownOne t : ℤ)
  have e₂ : (gamZeta i : ℝ) =
      ∑ t : Fin data.n, (kz leadData i t : ℝ) * (nth 0 knownZeta t : ℤ) := by
    rw [gamZeta, intSum_eq]; push_cast
    exact Finset.sum_range fun t => (kz leadData i t : ℝ) * (nth 0 knownZeta t : ℤ)
  rw [gamma, e₁, e₂, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨h₁, h₂⟩ := known_test t
  have h₁' := congrArg (Rat.cast : ℚ → ℝ) h₁
  have h₂' := congrArg (Rat.cast : ℚ → ℝ) h₂
  push_cast at h₁' h₂'
  rw [h₁', h₂', invQ, gamDen]
  push_cast
  field_simp

theorem coordinate (i : Fin data.n) :
    (data.mS 1 *ᵥ fun j => val 365 360 (Panel0.sol.getD j nil) (-1)) i = gamInt i / 2 ^ 360 := by
  rw [gamInt, intSum_eq, mulVec, dotProduct]
  push_cast
  rw [Finset.sum_div]
  refine Eq.trans ?_ (Finset.sum_range fun j =>
    ((RegularEnd.Check.atOne data.a (data.s i j)).z : ℝ) * (nth 0 startInt j : ℤ) / 2 ^ 360).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mS_one, val_left, start_test j, mul_div_assoc]

theorem abs_combine {a b z e : ℝ} (hz : |zeta3 - z| ≤ e) :
    |a + b * zeta3 - (a + b * z)| ≤ |b| * e := by
  rw [show a + b * zeta3 - (a + b * z) = b * (zeta3 - z) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg b)

theorem split_error (c a b x z : ℝ) {p D T : ℝ} (hp : p ≠ 0) (hD : D ≠ 0) (hT : T ≠ 0) :
    c / p - (a + b * x) / D = (c * (D * T) - p * (a * T + b * z)) / (p * (D * T)) -
      (a + b * x - (a + b * (z / T))) / D := by
  field_simp; ring

theorem gamma_near (i : Fin data.n) :
    |(data.mS 1 *ᵥ fun j => val 365 360 (Panel0.sol.getD j nil) (-1)) i - gamma i| ≤
      data.rw' i * (1 / 2 ^ 745) := by
  have hD : (0 : ℝ) < gamDen := by exact_mod_cast den_pos
  have hT : (0 : ℝ) < unit := by exact_mod_cast unit_pos
  have h := (Int.cast_le (R := ℝ)).mpr (near_test i)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_sub, Int.cast_abs, Int.cast_ofNat,
    Int.cast_natCast] at h
  have h₁ := abs_combine (a := gamOne i) (b := gamZeta i) zeta_near
  rw [coordinate, gamma]
  change _ ≤ ((data.wn i : ℕ) : ℝ) * _
  set c : ℝ := (gamInt i : ℝ)
  set a : ℝ := (gamOne i : ℝ)
  set b : ℝ := (gamZeta i : ℝ)
  set w : ℝ := ((data.wn i : ℕ) : ℝ)
  set D : ℝ := (gamDen : ℝ)
  set z : ℝ := (zetaInt : ℝ)
  set T : ℝ := (unit : ℝ)
  have e := split_error c a b zeta3 z (p := 2 ^ 360) (by positivity) hD.ne' hT.ne'
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hD, abs_of_pos (a := 2 ^ 360 * (D * T)) (by positivity)]
  have h₂ : |a + b * zeta3 - (a + b * (z / T))| / D ≤ |b| * (1 / T) / D :=
    div_le_div_of_nonneg_right h₁ hD.le
  refine (add_le_add le_rfl h₂).trans ?_
  have e₂ : |b| * (1 / T) / D = 2 ^ 360 * |b| / (2 ^ 360 * (D * T)) := by
    field_simp
  rw [e₂, ← add_div, div_le_iff₀ (by positivity), mul_one_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_comm _ ((2 : ℝ) ^ 745)]
  exact h

theorem gamma_size (i : Fin data.n) : |gamma i| ≤ data.rw' i * (1 / 2 ^ 395) := by
  have hD : (0 : ℝ) < gamDen := by exact_mod_cast den_pos
  have hT : (0 : ℝ) < unit := by exact_mod_cast unit_pos
  have h := (Int.cast_le (R := ℝ)).mpr (size_test i)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_abs, Int.cast_ofNat,
    Int.cast_natCast] at h
  have h₁ := abs_combine (a := gamOne i) (b := gamZeta i) zeta_near
  rw [gamma, abs_div, abs_of_pos hD]
  change _ ≤ ((data.wn i : ℕ) : ℝ) * _
  set a : ℝ := (gamOne i : ℝ)
  set b : ℝ := (gamZeta i : ℝ)
  set w : ℝ := ((data.wn i : ℕ) : ℝ)
  set D : ℝ := (gamDen : ℝ)
  set z : ℝ := (zetaInt : ℝ)
  set T : ℝ := (unit : ℝ)
  have h₂ : |a + b * zeta3| ≤ (|a * T + b * z| + |b|) / T := by
    have e₁ : |a + b * (z / T)| = |a * T + b * z| / T := by
      rw [← abs_of_pos hT, ← abs_div,
        abs_of_pos hT]
      congr 1
      field_simp
    have e₂ := abs_sub_abs_le_abs_sub (a + b * zeta3) (a + b * (z / T))
    rw [add_div, ← e₁]
    have e₃ : |b| * (1 / T) = |b| / T := by ring
    linarith
  refine (div_le_div_of_nonneg_right h₂ hD.le).trans ?_
  rw [div_div, div_le_iff₀ (by positivity), mul_one_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_comm _ ((2 : ℝ) ^ 395), mul_comm (T) D]
  exact h

/-! ### The start value -/

theorem inside : ∀ x ∈ Ioc (0 : ℝ) 1, endVar 0 1 5 x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
  have e : endVar 0 1 5 x = x / 32 := by norm_num [endVar]
  rw [e]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

variable {G : ℝ → Fin 30 → ℝ} {V : ℝ → ℝ} {u : ℕ → ℝ}

/-- The leading coefficients of the components. -/
def leadCoef (u : ℕ → ℝ) (i : Fin data.n) (j : Fin 21) : ℝ :=
  if (i : ℕ) = 0 then firstCoef u j / 32 ^ (j : ℕ) else 0

/-- The known coefficient of an equation. -/
theorem known_sum (hu : ∀ k : Fin 9, u k = startValue (startTable k)) (t : Fin data.n)
    (h : (eqn leadData t).1 < data.n) :
    ∑ j with firstTerm j = (((exEq data (eqn leadData t)).1 : ℝ), (exEq data (eqn leadData t)).2),
      leadCoef u ⟨_, h⟩ j =
    knownAt 0 (eqn leadData t) + knownAt 1 (eqn leadData t) * zeta3 := by
  simp only [leadCoef, knownAt]
  split_ifs with h₀
  · push_cast
    rw [Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : firstTerm j = (((exEq data (eqn leadData t)).1 : ℝ), (exEq data (eqn leadData t)).2) ↔
        (exEq data (eqn leadData t)).1 = ((j : ℕ) : ℤ) ∧ (exEq data (eqn leadData t)).2 = 0 := by
      rw [firstTerm, Prod.mk.injEq, eq_comm (a := (0 : ℕ)), eq_comm (a := ((j : ℕ) : ℝ))]
      refine and_congr_left fun _ => ?_
      exact_mod_cast Iff.rfl
    simp only [e]
    split_ifs with h₁
    · exact firstCoef_eq hu j
    · simp
  · simp

theorem six_le (n : ℕ) : 6 * ((1 : ℝ) / 2 ^ n) ≤ 207 / 8 := by
  have : (1 : ℝ) / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
  linarith

/-- **The thirty functions at `y = 1 / 32`.** -/
theorem start_near (hG : Input G V) (hV : HasSeries V u)
    (hu : ∀ k : Fin 9, u k = startValue (startTable k)) (i : Fin 30) :
    |G (1 / 32) i - val 365 360 (Panel0.sol.getD i nil) (-1)| ≤
      (Panel0.wt.getD i 0 : ℝ) * (1 / 2 ^ 340) := by
  have hr : ∀ t < data.n, (eqn leadData t).1 < data.n := fun t ht => by
    rcases row_test ⟨t, ht⟩ with h | h <;> simp only at h <;> rw [h.1] <;> decide
  obtain ⟨C₁, h₁⟩ := first_terms hG hV
  obtain ⟨C₂, h₂⟩ := last_terms hG
  have hθ : (data.theta : ℝ) = 1 / 16 := by
    rw [theta, show data.tL = 5 from rfl]; norm_num
  have hrate := (Rat.cast_le (K := ℝ)).mpr rate_test
  rw [rateQ] at hrate
  push_cast at hrate
  have key := start_rows (κι := Fin 21) passed passed_lead hr
    (Z := endFun G 0 1 5 data_n) (J := fun _ => Finset.univ) (P := fun _ => firstTerm)
    (ζ := leadCoef u) (C := fun i => if (i : ℕ) = 0 then C₁ else C₂)
    (σ := fun i => if (i : ℕ) = 0 then 21 else 4) (γ := gamma) (b := 1 / 2 ^ 395)
    (H := 1 / 2 ^ 356) (μ := 207 / 8) (lo := 0) (top := 14)
    (end_solution hG.sol inside data_n rfl passed system) exponent_test (by decide)
    (fun t => ?_) (by
      rw [hθ, show data.k = 33 from rfl, show data.r = 0 from rfl, show data.p = 0 from rfl]
      norm_num) (by norm_num) (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun i => ?_) gamma_size
    (by positivity) hrate (six_le 356)
  · have e := value_near passed (z := endFun G 0 1 5 data_n 1)
      (P := fun j => val 365 360 (Panel0.sol.getD j nil) (-1)) key gamma_near i
    have h₃ := (Rat.cast_le (K := ℝ)).mpr (end_test i)
    push_cast at h₃
    have e₁ : endFun G 0 1 5 data_n 1 i = G (1 / 32) i := by
      change G (endVar 0 1 5 1) i = _
      rw [show endVar 0 1 5 1 = 1 / 32 by norm_num [endVar]]
    rw [e₁] at e
    exact e.trans h₃
  · rcases row_test t with h | h
    · have e : (⟨_, hr t t.2⟩ : Fin data.n) = (⟨0, by decide⟩ : Fin data.n) := Fin.ext h.1
      rw [e]
      simpa [leadCoef, endFun] using h₁
    · have e : (⟨_, hr t t.2⟩ : Fin data.n) = (⟨29, by decide⟩ : Fin data.n) := Fin.ext h.1
      rw [e]
      simpa [leadCoef, endFun] using h₂
  · rw [hθ, show data.h = 6 from rfl]
    split_ifs <;> norm_num
  · rw [hθ, show data.h = 6 from rfl, show leadData.T = 25 from rfl]
    split_ifs <;> norm_num
  · rcases row_test t with h | h
    · rw [ite_eq_left h.1]; exact_mod_cast h.2
    · rw [ite_eq_right (by simp [h.1])]; exact_mod_cast h.2
  · rw [gamma_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [known_sum hu t (hr t t.2)]

end
end QED.FourLoop.QuenchedLoop.Num.Zero
end
