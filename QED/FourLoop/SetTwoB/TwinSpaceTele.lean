/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTeleValue
public import QED.FourLoop.SetTwoB.TwinSpaceTeleCheck
public import QED.FourLoop.SetTwoB.TwinSpaceTeleJoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The derivatives of forty forms in the first photon square

A form is one of sixteen functions of `s, t` times a power of `t`, `t+4`, `s+t+4` or `t-s`. For
`0 < s < t` the derivative in `s` of each of the forty forms is a combination of the forms, with
coefficients which depend only on `s`, plus the derivative in `t` of an explicit function, the
certificate. The same is stated along the lines on which `t - s` is constant.
-/

@[expose] public section

open Real
namespace QED.ChainPilot.Twin.Space.Tele
noncomputable section
open Rows

variable {s t : ℝ}

/-- The value of a rational function of one variable. -/
def Coef.val (c : Coef) (x : ℝ) : ℝ :=
  val₁ x c.top / (c.den * (x ^ c.pows 0 * (1 - x) ^ c.pows 1 * (1 + x) ^ c.pows 2 *
    (1 + x ^ 2) ^ c.pows 3 * (1 - x + x ^ 2) ^ c.pows 4 * (1 + 14 * x + x ^ 2) ^ c.pows 5))

/-- The twelve powers. -/
def power (m : Fin 12) (s t : ℝ) : ℝ :=
  ![1, t, t ^ 2, t ^ 3, 1 / t, 1 / t ^ 2, 1 / t ^ 3, 1 / (t + 4), 1 / (t + 4) ^ 2, 1 / (s + t + 4),
    1 / (t - s), 1 / (t - s) ^ 2] m

/-- Their derivatives in `t`. -/
def powerSecond (m : Fin 12) (s t : ℝ) : ℝ :=
  ![0, 1, 2 * t, 3 * t ^ 2, -1 / t ^ 2, -2 / t ^ 3, -3 / t ^ 4, -1 / (t + 4) ^ 2, -2 / (t + 4) ^ 3,
    -1 / (s + t + 4) ^ 2, -1 / (t - s) ^ 2, -2 / (t - s) ^ 3] m

/-- Their derivatives in `s`. -/
def powerFirst (m : Fin 12) (s t : ℝ) : ℝ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1 / (s + t + 4) ^ 2, 1 / (t - s) ^ 2, 2 / (t - s) ^ 3] m

/-- **The forty forms.** -/
def form (k : Fin 40) (s t : ℝ) : ℝ := power (shape k).2 s t * comp (shape k).1 s t

/-- The derivative of a form in `s`. -/
def formFirst (k : Fin 40) (s t : ℝ) : ℝ :=
  powerFirst (shape k).2 s t * comp (shape k).1 s t +
    power (shape k).2 s t * compFirst (shape k).1 s t

/-- The derivative of a form in `t`. -/
def formSecond (k : Fin 40) (s t : ℝ) : ℝ :=
  powerSecond (shape k).2 s t * comp (shape k).1 s t +
    power (shape k).2 s t * compSecond (shape k).1 s t

/-- The coefficients of the relations: the sum of the entries with number `l` in row `k`. -/
def entryAt (l : List (Fin 40 × Coef)) (j : Fin 40) (x : ℝ) : ℝ :=
  match l with
  | [] => 0
  | r :: l => (if r.1 = j then r.2.val x else 0) + entryAt l j x

/-- **The matrix of the relations.** -/
def matrix (k l : Fin 40) (s : ℝ) : ℝ := entryAt (row k) l (root s)

/-- The value of a certificate. -/
def tailVal (s t : ℝ) : List (Fin 16 × Fin 12 × Coef) → ℝ
  | [] => 0
  | r :: l => r.2.2.val (root s) * (power r.2.1 s t * comp r.1 s t) + tailVal s t l

/-- The derivative of a certificate in `t`. -/
def tailSecond (s t : ℝ) : List (Fin 16 × Fin 12 × Coef) → ℝ
  | [] => 0
  | r :: l => r.2.2.val (root s) * (powerSecond r.2.1 s t * comp r.1 s t +
      power r.2.1 s t * compSecond r.1 s t) + tailSecond s t l

/-- **The certificate** of relation `k`. -/
def tail (k : Fin 40) (s t : ℝ) : ℝ := tailVal s t (certs k)

/-- The sum of a list of forms. -/
def rowVal (s t : ℝ) : List (Fin 40 × Coef) → ℝ
  | [] => 0
  | r :: l => r.2.val (root s) * form r.1 s t + rowVal s t l

theorem rowVal_eq (s t : ℝ) : ∀ l, rowVal s t l = ∑ j, entryAt l j (root s) * form j s t
  | [] => by simp [rowVal, entryAt]
  | r :: l => by
    have ih := rowVal_eq s t l
    simp only [rowVal, entryAt, add_mul, Finset.sum_add_distrib, ih, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### The powers -/

theorem power_first (hs : 0 < s) (h : s < t) (m : Fin 12) :
    HasDerivAt (fun s => power m s t) (powerFirst m s t) s := by
  have hd : t - s ≠ 0 := (sub_pos.mpr h).ne'
  have hp : s + t + 4 ≠ 0 := by have := hs.trans h; positivity
  have a : HasDerivAt (fun s => s + t + 4) 1 s := ((hasDerivAt_id s).add_const t).add_const 4
  have b : HasDerivAt (fun s => t - s) (-1) s := (hasDerivAt_id s).const_sub t
  fin_cases m
  iterate 9 exact hasDerivAt_const s _
  · refine ((hasDerivAt_const s (1 : ℝ)).fun_div a hp).congr_deriv ?_
    change _ = -1 / (s + t + 4) ^ 2
    ring
  · refine ((hasDerivAt_const s (1 : ℝ)).fun_div b hd).congr_deriv ?_
    change _ = 1 / (t - s) ^ 2
    ring
  · refine ((hasDerivAt_const s (1 : ℝ)).fun_div (b.fun_pow 2) (pow_ne_zero 2 hd)).congr_deriv ?_
    change _ = 2 / (t - s) ^ 3
    field_simp; ring

theorem power_second (hs : 0 < s) (h : s < t) (m : Fin 12) :
    HasDerivAt (fun t => power m s t) (powerSecond m s t) t := by
  have h₀ := hs.trans h
  have ht : t ≠ 0 := h₀.ne'
  have hd : t - s ≠ 0 := (sub_pos.mpr h).ne'
  have hp : s + t + 4 ≠ 0 := by positivity
  have hf : t + 4 ≠ 0 := by positivity
  have i := hasDerivAt_id t
  have a : HasDerivAt (fun t => s + t + 4) 1 t := (i.const_add s).add_const 4
  have b : HasDerivAt (fun t => t - s) 1 t := i.sub_const s
  have c : HasDerivAt (fun t : ℝ => t + 4) 1 t := i.add_const 4
  have o := hasDerivAt_const t (1 : ℝ)
  fin_cases m
  · exact o
  · exact i
  · exact (hasDerivAt_pow 2 t).congr_deriv (by change _ = 2 * t; norm_num)
  · exact (hasDerivAt_pow 3 t).congr_deriv (by change _ = 3 * t ^ 2; norm_num)
  · refine (o.fun_div i ht).congr_deriv ?_
    change _ = -1 / t ^ 2
    simp only [id]; ring
  · refine (o.fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)).congr_deriv ?_
    change _ = -2 / t ^ 3
    field_simp; ring
  · refine (o.fun_div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht)).congr_deriv ?_
    change _ = -3 / t ^ 4
    field_simp; ring
  · refine (o.fun_div c hf).congr_deriv ?_
    change _ = -1 / (t + 4) ^ 2
    ring
  · refine (o.fun_div (c.fun_pow 2) (pow_ne_zero 2 hf)).congr_deriv ?_
    change _ = -2 / (t + 4) ^ 3
    field_simp; ring
  · refine (o.fun_div a hp).congr_deriv ?_
    change _ = -1 / (s + t + 4) ^ 2
    ring
  · refine (o.fun_div b hd).congr_deriv ?_
    change _ = -1 / (t - s) ^ 2
    ring
  · refine (o.fun_div (b.fun_pow 2) (pow_ne_zero 2 hd)).congr_deriv ?_
    change _ = -2 / (t - s) ^ 3
    field_simp; ring

theorem form_first (hs : 0 < s) (h : s < t) (k : Fin 40) :
    HasDerivAt (fun s => form k s t) (formFirst k s t) s :=
  (power_first hs h _).fun_mul (comp_first hs (hs.trans h) h.ne _)

theorem form_second (hs : 0 < s) (h : s < t) (k : Fin 40) :
    HasDerivAt (fun t => form k s t) (formSecond k s t) t :=
  (power_second hs h _).fun_mul (comp_second hs (hs.trans h) h.ne _)

theorem tail_second (hs : 0 < s) (h : s < t) : ∀ l,
    HasDerivAt (fun t => tailVal s t l) (tailSecond s t l) t
  | [] => hasDerivAt_const t 0
  | _ :: l => (((power_second hs h _).fun_mul (comp_second hs (hs.trans h) h.ne _)).const_mul
      _).fun_add (tail_second hs h l)

/-! ### The powers and the coefficients as fractions -/

theorem coef_val (c : Coef) (x y : ℝ) : c.frac.val x y = c.val x := by
  have h : ∀ l : List ℤ, val₂ x y (l.map fun a => [a]) = val₁ x l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [val₂, val₁, ih]
  have e₀ : val₂ x y [[], [1]] = x := by simp [val₂, val₁]
  have e₁ : val₂ x y [[1], [-1]] = 1 - x := by simp [val₂, val₁]; ring
  have e₂ : val₂ x y [[1], [1]] = 1 + x := by simp [val₂, val₁]
  have e₃ : val₂ x y [[1], [], [1]] = 1 + x ^ 2 := by simp [val₂, val₁]; ring
  have e₄ : val₂ x y [[1], [-1], [1]] = 1 - x + x ^ 2 := by simp [val₂, val₁]; ring
  have e₅ : val₂ x y [[1], [14], [1]] = 1 + 14 * x + x ^ 2 := by simp [val₂, val₁]; ring
  simp only [Frac.val, prodVal, Coef.frac, Coef.val, h, low, factors, e₀, e₁, e₂, e₃, e₄, e₅,
    div_eq_mul_inv, mul_inv]
  ring

theorem powers_val (hs : 0 < s) (h : s < t) (m : Fin 12) :
    (powers₂ m).val (root s) t = power m s t ∧
    (powersFirst m).val (root s) t = powerFirst m s t ∧
    (powersSecond m).val (root s) t = powerSecond m s t := by
  obtain ⟨w, p, q, l⟩ := symbols hs h
  obtain ⟨f₀, f₁, f₂, f₆, f₇, f₈, f₉, f₁₀⟩ := factor_vals l
  have hx := l.hx
  have h₀ := l.ht
  have h₄ := l.hf
  have hw := l.hw
  have hp := l.hp
  fin_cases m <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [powers₂, powersFirst, powersSecond, power, powerFirst, powerSecond, Frac.val,
      prodVal, low, factors, f₆, f₇, f₈, f₉, l.ts, l.sp, Fin.isValue,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pow_zero, pow_one, inv_one,
      one_mul, mul_one]
  all_goals try simp only [val₂, val₁]
  all_goals try push_cast
  all_goals field_simp
  all_goals ring

/-! ### The relations -/

theorem lessRow_val (hs : 0 < s) (h : s < t) : ∀ l,
    Comb.val (root s) t (fun i => comp i s t) (lessRow l) = -rowVal s t l
  | [] => by simp [lessRow, Comb.val, rowVal]
  | r :: l => by
    have ih := lessRow_val hs h l
    unfold lessRow at ih ⊢
    simp only [List.map, Comb.val, ih, rowVal, Frac.val_neg, Frac.val_mul, coef_val,
      (powers_val hs h _).1, form]
    ring

theorem lessCert_val (hs : 0 < s) (h : s < t) : ∀ l,
    Comb.val (root s) t (fun i => comp i s t) (lessCert l) = -tailSecond s t l
  | [] => by simp [lessCert, Comb.val, tailSecond]
  | r :: l => by
    simp only [lessCert, Comb.val, Comb.val_append, Comb.val_times, lessCert_val hs h l, tailSecond,
      Frac.val_neg, Frac.val_mul, coef_val, (powers_val hs h _).1, (powers_val hs h _).2.2,
      second_val hs h]
    ring

/-- The derivative of a form in `s` as a combination of forms and of a derivative in `t`. -/
theorem relation (hs : 0 < s) (h : s < t) (k : Fin 40) :
    formFirst k s t = ∑ l, matrix k l s * form l s t + tailSecond s t (certs k) := by
  have z := Comb.val_zero (v := fun i => comp i s t) (good hs h) (residual_zero k)
  simp only [residual, firstForm, Comb.val_append, Comb.val, Comb.val_times, lessRow_val hs h,
    lessCert_val hs h, first_val hs h, (powers_val hs h _).1, (powers_val hs h _).2.1] at z
  simp only [matrix, ← rowVal_eq, formFirst]
  linarith

/-- **The forty relations.** The derivative of a form in `s` minus a combination of the forms is
the derivative in `t` of the certificate. -/
theorem telescope (hs : 0 < s) (h : s < t) (k : Fin 40) :
    HasDerivAt (fun s => form k s t) (formFirst k s t) s ∧
    HasDerivAt (fun t => tail k s t) (formFirst k s t - ∑ l, matrix k l s * form l s t) t :=
  ⟨form_first hs h k, (tail_second hs h _).congr_deriv (by rw [relation hs h k]; ring)⟩

/-! ### Constant difference of the two squares -/

/-- The derivative of a form in `s` for a constant difference `t - s`. -/
def formDrift (k : Fin 40) (s t : ℝ) : ℝ := formFirst k s t + formSecond k s t

/-- The certificate for a constant difference `t - s`. -/
def cert (k : Fin 40) (s t : ℝ) : ℝ := tail k s t + form k s t

variable {d : ℝ}

/-- The first nine powers do not depend on `s`. -/
theorem power_free (m : Fin 12) (hm : m < 9) (s t : ℝ) :
    powerFirst m s t = 0 ∧ power m s t = power m 0 t := by
  fin_cases m <;> first
    | exact absurd hm (by decide)
    | simp [power, powerFirst]

theorem power_line (hs : 0 < s) (hd : 0 < d) (m : Fin 12) :
    HasDerivAt (fun s => power m s (s + d))
      (powerFirst m s (s + d) + powerSecond m s (s + d)) s := by
  have h : s < s + d := lt_add_of_pos_right s hd
  by_cases hm : m < 9
  · have p := (power_second hs h m).comp_add_const s d
    have e : (fun x => power m x (x + d)) = fun x => power m s (x + d) :=
      funext fun x => (power_free m hm x _).2.trans (power_free m hm s _).2.symm
    rw [e, (power_free m hm s _).1, zero_add]
    exact p
  have hp : s + (s + d) + 4 ≠ 0 := by positivity
  have e (x : ℝ) : x + d - x = d := add_sub_cancel_left x d
  have a : HasDerivAt (fun s => s + (s + d) + 4) (1 + 1) s :=
    ((hasDerivAt_id s).fun_add ((hasDerivAt_id s).add_const d)).add_const 4
  have hc : m = 9 ∨ m = 10 ∨ m = 11 := by revert m; decide
  rcases hc with rfl | rfl | rfl
  · refine ((hasDerivAt_const s (1 : ℝ)).fun_div a hp).congr_deriv ?_
    change _ = -1 / (s + (s + d) + 4) ^ 2 + -1 / (s + (s + d) + 4) ^ 2
    ring
  · change HasDerivAt (fun s => 1 / (s + d - s)) (1 / (s + d - s) ^ 2 + -1 / (s + d - s) ^ 2) s
    simp only [e]
    exact (hasDerivAt_const s _).congr_deriv (by ring)
  · change HasDerivAt (fun s => 1 / (s + d - s) ^ 2)
      (2 / (s + d - s) ^ 3 + -2 / (s + d - s) ^ 3) s
    simp only [e]
    exact (hasDerivAt_const s _).congr_deriv (by ring)

/-- **The forty relations along the lines of constant difference** `d = t - s`: the derivative of a
form minus a combination of the forms is the derivative in `d` of the certificate. -/
theorem telescope_line (hs : 0 < s) (hd : 0 < d) (k : Fin 40) :
    HasDerivAt (fun s => form k s (s + d)) (formDrift k s (s + d)) s ∧
    HasDerivAt (fun d => cert k s (s + d))
      (formDrift k s (s + d) - ∑ l, matrix k l s * form l s (s + d)) d := by
  have h : s < s + d := lt_add_of_pos_right s hd
  constructor
  · refine ((power_line hs hd _).fun_mul (comp_line hs hd _)).congr_deriv ?_
    rw [formDrift, formFirst, formSecond]; ring
  · refine (((telescope hs h k).2.fun_add (form_second hs h k)).comp_const_add s d).congr_deriv ?_
    rw [formDrift]; ring

end
end QED.ChainPilot.Twin.Space.Tele
end
