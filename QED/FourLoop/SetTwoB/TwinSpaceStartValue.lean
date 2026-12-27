/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStartSplit
public import QED.FourLoop.SetTwoB.TwinSpaceStartFar
public import QED.FourLoop.SetTwoB.TwinSpaceStartNear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The start values at `s = 4/3` from the two ends and the panels

* `far_terms`, `near_terms`: the integrands at the two ends as a row applied to the solution of the
  linear system, minus terms with exponents at most `-1`. This is the form which
  `Normal.integral_counter` uses.
* `wide_deriv`: the sixteen functions together with the forty integrals from `T` to `t` solve one
  linear system. So the regular panels between the ends give the integrals and the functions.
* `residue_rows`: the residues of the forms are linear in the fourteen functions at `t = s`.
* `rim_near`: the fourteen functions at `t = s` from the values of the seven functions `Edge.edge`.
* `start_statement`: `Sys.StartStatement` from enclosures of the pieces. All data are parameters.
-/

@[expose] public section

open Real Set MeasureTheory Matrix
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open Tele (form shape)
open QED.Quadrature.RegularEnd (term)

local notation "𝕀" => Set.Ioc (0 : ℝ) 1

/-! ### The integrands at the two ends -/

/-- The row of form `k` near infinity, for `t = T / x`. -/
def farRow (T : ℝ) (k : Fin 40) (x : ℝ) : Fin 16 → ℝ := (T / x ^ 2) • formRow k (T / x)

/-- The row of form `k` near `t = s`, for `t = s + b x`. -/
def nearRow (b : ℝ) (k : Fin 40) (x : ℝ) : Fin 16 → ℝ := b • formRow k (base + b * x)

/-- The coefficients of `x⁻²`, `x⁻² log x`, `x⁻¹`, `x⁻¹ log x` in the counterterm at infinity. -/
def farPole (T : ℝ) (k : Fin 40) : Fin 4 → ℝ :=
  ![T * (Forms.head k base 0 + Forms.head k base 2 * log T), -(T * Forms.head k base 2),
    Forms.head k base 1 + Forms.head k base 3 * log T, -Forms.head k base 3]

/-- The exponents and the powers of the logarithm of these terms. -/
def farPoleTerm : Fin 4 → ℝ × ℕ := ![(-2, 0), (-2, 1), (-1, 0), (-1, 1)]

theorem farPoleTerm_le (j : Fin 4) : (farPoleTerm j).1 ≤ -1 := by
  fin_cases j <;> norm_num [farPoleTerm]

/-- **The integrand near infinity.** -/
theorem far_terms {T : ℝ} (hT : 0 < T) (k : Fin 40) : ∀ x ∈ 𝕀,
    ∑ j, farRow T k x j * state (T / x) j - ∑ j, farPole T k j * term (farPoleTerm j) x =
      farRest T k x := by
  intro x hx
  have hx₀ := hx.1
  have p₁ : x ^ (-1 : ℝ) = x⁻¹ := rpow_neg_one x
  have p₂ : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by rw [rpow_neg hx₀.le, rpow_two]
  have e : ∑ j, farRow T k x j * state (T / x) j = T / x ^ 2 * form k base (T / x) := by
    rw [form_row, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [farRow, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [e, farRest]
  simp only [Fin.sum_univ_four, farPole, farPoleTerm, Matrix.cons_val, term, p₁, p₂, pow_zero,
    pow_one, mul_one, log_div hT.ne' hx₀.ne']
  field_simp
  ring

/-- **The integrand near `t = s`.** -/
theorem near_terms (b : ℝ) (k : Fin 40) (x : ℝ) :
    ∑ j, nearRow b k x j * state (base + b * x) j -
      ∑ _j : Fin 1, Forms.residue k base * term (-1, 0) x = nearRest b k x := by
  have e : ∑ j, nearRow b k x j * state (base + b * x) j = b * form k base (base + b * x) := by
    rw [form_row, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [nearRow, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [e, nearRest]
  simp [term, rpow_neg_one, div_eq_mul_inv]

/-- The difference near infinity is integrable, with the integral of `farRest`. -/
theorem far_integrable {T : ℝ} (hT : base < T) (k : Fin 40) :
    IntegrableOn (fun x => ∑ j, farRow T k x j * state (T / x) j -
      ∑ j, farPole T k j * term (farPoleTerm j) x) 𝕀 ∧
    ∫ x in 𝕀, (∑ j, farRow T k x j * state (T / x) j -
      ∑ j, farPole T k j * term (farPoleTerm j) x) = ∫ x in 𝕀, farRest T k x := by
  have h := far_terms (base_pos.trans hT) k
  have hi := (part_split_ends (b := (T - base) / 2) (T := T) (by linarith) (by linarith) k).2.1
  exact ⟨hi.congr_fun (fun x hx => (h x hx).symm) measurableSet_Ioc,
    setIntegral_congr_fun measurableSet_Ioc h⟩

/-- The difference near `t = s` is integrable, with the integral of `nearRest`. -/
theorem near_integrable {b : ℝ} (hb : 0 < b) (k : Fin 40) :
    IntegrableOn (fun x => ∑ j, nearRow b k x j * state (base + b * x) j -
      ∑ _j : Fin 1, Forms.residue k base * term (-1, 0) x) 𝕀 ∧
    ∫ x in 𝕀, (∑ j, nearRow b k x j * state (base + b * x) j -
      ∑ _j : Fin 1, Forms.residue k base * term (-1, 0) x) = ∫ x in 𝕀, nearRest b k x := by
  have hi := (part_split_ends hb (T := base + b + 1) (by linarith) k).1
  simp only [near_terms]
  exact ⟨hi, trivial⟩

/-! ### The regular part -/

/-- The sixteen functions and the forty integrals of the forms from `T` to `t`. -/
def wide (T t : ℝ) : Fin 56 → ℝ :=
  Fin.append (m := 16) (n := 40) (state t) fun k => ∫ r in T..t, form k base r

/-- The matrix of the system for these fifty-six functions. -/
def wideMatrix (t : ℝ) : Fin 56 → Fin 56 → ℝ :=
  Fin.append (m := 16) (n := 40)
    (fun c => Fin.append (m := 16) (n := 40) (stepMatrix t c) 0)
    fun k => Fin.append (m := 16) (n := 40) (formRow k t) 0

theorem form_cont (k : Fin 40) : ContinuousOn (form k base) (Ioi base) := fun _ ht =>
  (Tele.form_second base_pos ht k).continuousAt.continuousWithinAt

/-- **The system for the functions and the integrals.** -/
theorem wide_deriv {T t : ℝ} (hT : base < T) (ht : base < t) :
    HasDerivAt (wide T) (fun i => ∑ j, wideMatrix t i j * wide T t j) t := by
  have sum (u : Fin 16 → ℝ) : ∑ j, Fin.append (m := 16) (n := 40) u 0 j * wide T t j =
      ∑ j, u j * state t j := by
    rw [Fin.sum_univ_add (a := 16) (b := 40)]
    simp [wide]
  refine hasDerivAt_pi.mpr fun i => ?_
  refine Fin.addCases (m := 16) (n := 40) (fun c => ?_) (fun k => ?_) i
  · have h := hasDerivAt_pi.mp (state_deriv ht) c
    simp only [wideMatrix, wide, Fin.append_left]
    refine h.congr_deriv ?_
    exact (sum _).symm
  · simp only [wideMatrix, wide, Fin.append_right]
    refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_).congr_deriv ?_
    · exact ((form_cont k).mono fun x hx => (lt_min hT ht).trans_le hx.1).intervalIntegrable
    · exact (form_cont k).stronglyMeasurableAtFilter isOpen_Ioi t ht
    · exact (form_cont k).continuousAt (Ioi_mem_nhds ht)
    · rw [form_row]; exact (sum _).symm

theorem wide_start (T : ℝ) (k : Fin 40) : wide T T (Fin.natAdd 16 k) = 0 := by
  rw [wide, Fin.append_right, intervalIntegral.integral_same]

theorem wide_end (T a : ℝ) (k : Fin 40) :
    wide T a (Fin.natAdd 16 k) = -∫ t in a..T, form k base t := by
  rw [wide, Fin.append_right, intervalIntegral.integral_symm]

theorem wide_state (T t : ℝ) (c : Fin 16) : wide T t (Fin.castAdd 40 c) = state t c := by
  rw [wide, Fin.append_left]

/-! ### The functions at `t = s` -/

/-- The angle at `s = 4/3`. -/
theorem angle_base : 2 * arsinh (√base / 2) = log 3 := by
  have h : √(1 + (√base / 2) ^ 2) = √base := by
    congr 1
    rw [div_pow, sq_sqrt base_pos.le]
    norm_num [base]
  have h₂ : √base ^ 2 = 4 / 3 := by rw [sq_sqrt base_pos.le]; rfl
  have h₃ := sqrt_pos.mpr base_pos
  rw [arsinh, h, ← log_rpow (by positivity), rpow_two]
  congr 1
  linear_combination (9 / 4) * h₂

theorem disc_base : disc base = 8 / 3 := by
  rw [disc, show base ^ 2 + 4 * base = (8 / 3) ^ 2 by norm_num [base]]
  exact sqrt_sq (by norm_num)

theorem arc_base : Tele.arc base = 8 / 3 * log 3 := by
  rw [Tele.arc, disc_base, Tele.angle, angle_base]

/-- The value of one of the sixteen functions at `t = s = 4/3` in the fourteen functions
`Sys.rim`, for the functions which occur with a pole. -/
def poleRow : Fin 16 → Fin 14 → ℚ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0, 0,
    ![0, 0, 0, 0, 0, 0, 0, 8 / 3, 0, 0, 0, 0, 0, 0],
    ![9 / 2, -28 / 3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    0, 0, 0, ![0, 0, 0, 0, 0, 0, 0, 12, -224 / 9, -8, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 8 / 3, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 8 / 3, 0, 0, 0, 0], 0, 0, 0]

/-- The coefficients of the residue of form `k` in the fourteen functions at `t = s`. -/
def residueRow (k : Fin 40) : Fin 14 → ℚ :=
  if (shape k).2 = 10 then poleRow (shape k).1 else 0

theorem rim_left (j : Fin 7) : Sys.rim base (Fin.castAdd 7 j) = Edge.edge j base := by
  rw [Sys.rim, Fin.append_left]

theorem rim_right (j : Fin 7) : Sys.rim base (Fin.natAdd 7 j) = log 3 * Edge.edge j base := by
  rw [Sys.rim, Fin.append_right, angle_base]

theorem pole_value (c : Fin 16) (hc : c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 10 ∨ c = 11 ∨
    c = 12) : Forms.whole c base base = ∑ j, (poleRow c j : ℝ) * Sys.rim base j := by
  have e₀ : Edge.edge 0 base = 1 := rfl
  have f₀ : Diag.joined 0 base base = 9 / 2 - 28 / 3 * Edge.edge 1 base - 3 * Edge.edge 2 base :=
    rim_first
  have f₁ : Diag.joined 1 base base = Edge.edge 1 base := rfl
  have f₂ : Diag.joined 3 base base = Edge.edge 2 base := rfl
  rw [Fin.sum_univ_add (a := 7) (b := 7)]
  simp only [rim_left, rim_right]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Fin.sum_univ_seven, poleRow, Forms.whole, arc_base, f₀, f₁, f₂, e₀, Fin.natAdd,
      Fin.castAdd, Fin.castLE] <;> ring

theorem pole_shape (k : Fin 40) (h : (shape k).2 = 10) : (shape k).1 = 0 ∨ (shape k).1 = 3 ∨
    (shape k).1 = 4 ∨ (shape k).1 = 5 ∨ (shape k).1 = 6 ∨ (shape k).1 = 10 ∨ (shape k).1 = 11 ∨
      (shape k).1 = 12 := by
  revert k; decide

/-- **The residues** in the fourteen functions at `t = s`. -/
theorem residue_rows (k : Fin 40) :
    Forms.residue k base = ∑ j, (residueRow k j : ℝ) * Sys.rim base j := by
  by_cases h : (shape k).2 = 10
  · rw [Forms.residue, ite_eq_left h, residueRow, ite_eq_left h]
    exact pole_value _ (pole_shape k h)
  · rw [Forms.residue, ite_eq_right h, residueRow, ite_eq_right h]
    simp

/-- The fourteen functions at `t = s` from approximate values `v` of the seven functions and an
approximate value `ℓ` of `log 3`. -/
theorem rim_near {v δ : Fin 7 → ℝ} {ℓ η : ℝ} (h : ∀ j, |Edge.edge j base - v j| ≤ δ j)
    (hℓ : |log 3 - ℓ| ≤ η) (j : Fin 14) :
    |Sys.rim base j - Fin.append (m := 7) (n := 7) v (fun j => ℓ * v j) j| ≤
      Fin.append (m := 7) (n := 7) δ (fun j => (|ℓ| + η) * δ j + η * |v j|) j := by
  refine Fin.addCases (m := 7) (n := 7) (fun j => ?_) (fun j => ?_) j
  · rw [rim_left, Fin.append_left, Fin.append_left]; exact h j
  · rw [rim_right, Fin.append_right, Fin.append_right]
    have h₁ : |log 3| ≤ |ℓ| + η := by
      have := abs_add_le (log 3 - ℓ) ℓ
      rw [sub_add_cancel] at this
      linarith
    calc |log 3 * Edge.edge j base - ℓ * v j| =
          |log 3 * (Edge.edge j base - v j) + (log 3 - ℓ) * v j| := by congr 1; ring
      _ ≤ |log 3| * |Edge.edge j base - v j| + |log 3 - ℓ| * |v j| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := add_le_add (mul_le_mul h₁ (h j) (abs_nonneg _) ((abs_nonneg _).trans h₁))
          (mul_le_mul_of_nonneg_right hℓ (abs_nonneg _))

/-! ### The start values -/

/-- **The start values from the pieces.** The hypotheses are enclosures of the integral near
`t = s`, of the integral over the regular part, of the integral near infinity and of the fourteen
functions at `t = s`, and for each function one inequality between the data. -/
theorem start_statement {b T : ℝ} (hb : 0 < b) (hT : base + b < T) {n ν m μ f φ : Fin 40 → ℝ}
    {r ρ : Fin 14 → ℝ} {c e : Fin 54 → ℝ}
    (h₁ : ∀ k, |(∫ x in 𝕀, nearRest b k x) - n k| ≤ ν k)
    (h₂ : ∀ k, |(∫ t in (base + b)..T, form k base t) - m k| ≤ μ k)
    (h₃ : ∀ k, |(∫ x in 𝕀, farRest T k x) - f k| ≤ φ k)
    (h₄ : ∀ j, |Sys.rim base j - r j| ≤ ρ j)
    (t₁ : ∀ k : Fin 40, ν k + (∑ j, |(residueRow k j : ℝ)| * ρ j) * |log b| + μ k + φ k +
      |n k + (∑ j, (residueRow k j : ℝ) * r j) * log b + m k + (f k - tailAt T k) -
        c (Fin.castAdd 14 k)| ≤ e (Fin.castAdd 14 k))
    (t₂ : ∀ j : Fin 14, ρ j + |r j - c (Fin.natAdd 40 j)| ≤ e (Fin.natAdd 40 j)) :
    Sys.StartStatement c e := by
  intro i
  change |Sys.outer base i - c i| ≤ e i
  refine Fin.addCases (m := 40) (n := 14) (fun k => ?_) (fun j => ?_) i
  · rw [Sys.outer, Fin.append_left, (part_split_ends hb hT k).2.2, residue_rows]
    refine le_trans ?_ (t₁ k)
    have hr : |(∑ j, (residueRow k j : ℝ) * Sys.rim base j) * log b -
        (∑ j, (residueRow k j : ℝ) * r j) * log b| ≤
          (∑ j, |(residueRow k j : ℝ)| * ρ j) * |log b| := by
      rw [← sub_mul, abs_mul, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h₄ j) (abs_nonneg _)
    have a₁ := h₁ k
    have a₂ := h₂ k
    have a₃ := h₃ k
    set R := (∑ j, (residueRow k j : ℝ) * r j) * log b
    set z := n k + R + m k + (f k - tailAt T k) - c (Fin.castAdd 14 k)
    have := neg_abs_le z
    have := le_abs_self z
    rw [abs_le] at a₁ a₂ a₃ hr ⊢
    constructor <;> linarith
  · rw [Sys.outer, Fin.append_right]
    refine (abs_sub_le _ (r j) _).trans ((add_le_add (h₄ j) le_rfl).trans (t₂ j))

end
end QED.ChainPilot.Twin.Space.Start
end
