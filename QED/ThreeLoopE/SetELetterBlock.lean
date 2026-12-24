/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetELetterVertex
public import QED.ThreeLoopE.SetEEngineSharp
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp

/-!
# The analytic block of a two-loop vertex table

For electron lines with integer loop momenta `q k` and photon parameters `a, b > 0`, let `A` be the
matrix `diag (a, b) + Σ x k q k (q k)ᵀ`. Its determinant is `loopU`, and the entries of its inverse
are the atoms of `vtxTable`. `vtxBlock` is the block of the letter engine with these atoms and the
weight `loopU ^ (-s)`, for every `s` for which this power is integrable. The atoms are bounded:
`x k (R q k)ₛ` is estimated by the determinant with the line `k` removed.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

section Loop

variable {n : ℕ} (u v : Fin n → ℝ) (a b : ℝ) (x : Fin n → ℝ)

/-- The entry `(0, 0)` of the matrix. -/
def loop00 : ℝ := a + ∑ i, x i * u i ^ 2

/-- The entry `(0, 1)` of the matrix. -/
def loop01 : ℝ := ∑ i, x i * (u i * v i)

/-- The entry `(1, 1)` of the matrix. -/
def loop11 : ℝ := b + ∑ i, x i * v i ^ 2

/-- The determinant. -/
def loopU : ℝ := loop00 u a x * loop11 v b x - loop01 u v x ^ 2

variable {u v a b x}

private theorem cs (s : Finset (Fin n)) (hx : ∀ i, 0 < x i) :
    (∑ i ∈ s, x i * (u i * v i)) ^ 2 ≤ (∑ i ∈ s, x i * u i ^ 2) * ∑ i ∈ s, x i * v i ^ 2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i _ => mul_nonneg (hx i).le (sq_nonneg _)) (fun i _ => mul_nonneg (hx i).le (sq_nonneg _))
    fun i _ => le_of_eq (by ring)

theorem loopU_ge (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, 0 < x i) : a * b ≤ loopU u v a b x := by
  have h := cs (u := u) (v := v) Finset.univ hx
  have h1 : 0 ≤ ∑ i, x i * u i ^ 2 := Finset.sum_nonneg fun i _ => by have := hx i; positivity
  have h2 : 0 ≤ ∑ i, x i * v i ^ 2 := Finset.sum_nonneg fun i _ => by have := hx i; positivity
  unfold loopU loop00 loop01 loop11
  nlinarith [mul_nonneg ha.le h2, mul_nonneg hb.le h1]

theorem loopU_pos (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, 0 < x i) : 0 < loopU u v a b x :=
  (mul_pos ha hb).trans_le (loopU_ge ha hb hx)

/-- The form of the adjugate at the momentum of the line `k`. -/
theorem loop_form (k : Fin n) :
    u k ^ 2 * loop11 v b x - 2 * (u k * v k) * loop01 u v x + v k ^ 2 * loop00 u a x =
      b * u k ^ 2 + a * v k ^ 2 + ∑ j, x j * (u k * v j - v k * u j) ^ 2 := by
  have : ∑ j, x j * (u k * v j - v k * u j) ^ 2 = u k ^ 2 * ∑ j, x j * v j ^ 2 -
      2 * (u k * v k) * ∑ j, x j * (u j * v j) + v k ^ 2 * ∑ j, x j * u j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; unfold loop00 loop01 loop11; ring

/-- Without the line `k` the determinant is still nonnegative. -/
theorem loop_form_le (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, 0 < x i) (k : Fin n) :
    x k * (b * u k ^ 2 + a * v k ^ 2 + ∑ j, x j * (u k * v j - v k * u j) ^ 2) ≤
      loopU u v a b x := by
  rw [← loop_form k]
  have h := cs (u := u) (v := v) (Finset.univ.erase k) hx
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, x i * u i ^ 2 :=
    Finset.sum_nonneg fun i _ => by have := hx i; positivity
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase k, x i * v i ^ 2 :=
    Finset.sum_nonneg fun i _ => by have := hx i; positivity
  have e (f : Fin n → ℝ) : ∑ i, f i = f k + ∑ i ∈ Finset.univ.erase k, f i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  unfold loopU loop00 loop01 loop11
  rw [e fun i => x i * u i ^ 2, e fun i => x i * v i ^ 2, e fun i => x i * (u i * v i)]
  generalize ∑ i ∈ Finset.univ.erase k, x i * u i ^ 2 = P at *
  generalize ∑ i ∈ Finset.univ.erase k, x i * v i ^ 2 = Q at *
  generalize ∑ i ∈ Finset.univ.erase k, x i * (u i * v i) = W at *
  nlinarith [mul_nonneg ha.le h2, mul_nonneg hb.le h1, mul_pos ha hb]

/-! ### Derivatives -/

private theorem hasDerivAt_lin (f : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t => ∑ i, Function.update x k t i * f i) (f k) (x k) := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasDerivAt
      (fun t => Function.update x k t i * f i) (if i = k then f k else 0) (x k) := fun i _ => by
    by_cases hi : i = k
    · subst hi; simpa using (hasDerivAt_id' (x i)).mul_const (f i)
    · simpa [hi] using hasDerivAt_const (x k) (x i * f i)
  simpa using HasDerivAt.fun_sum h

theorem hasDerivAt_loop00 (k : Fin n) :
    HasDerivAt (fun t => loop00 u a (Function.update x k t)) (u k ^ 2) (x k) :=
  (hasDerivAt_lin (fun i => u i ^ 2) k).const_add a

theorem hasDerivAt_loop01 (k : Fin n) :
    HasDerivAt (fun t => loop01 u v (Function.update x k t)) (u k * v k) (x k) :=
  hasDerivAt_lin (fun i => u i * v i) k

theorem hasDerivAt_loop11 (k : Fin n) :
    HasDerivAt (fun t => loop11 v b (Function.update x k t)) (v k ^ 2) (x k) :=
  (hasDerivAt_lin (fun i => v i ^ 2) k).const_add b

variable (u v a b x)

/-- The entries of the inverse matrix: `R₀₀, R₀₁, R₁₁` for `i = 0, 1, 2`. -/
noncomputable def loopR (i : ℕ) : ℝ :=
  (match i with
    | 0 => loop11 v b x
    | 1 => -loop01 u v x
    | _ => loop00 u a x) / loopU u v a b x

/-- The product `(R q k)ₛ`. -/
noncomputable def loopRq (k : Fin n) (s : ℕ) : ℝ :=
  u k * loopR u v a b x s + v k * loopR u v a b x (s + 1)

variable {u v a b x}

theorem hasDerivAt_loopU (h : loopU u v a b x ≠ 0) (k : Fin n) :
    HasDerivAt (fun t => loopU u v a b (Function.update x k t)) (loopU u v a b x *
      (u k * loopRq u v a b x k 0 + v k * loopRq u v a b x k 1)) (x k) := by
  have := ((hasDerivAt_loop00 (u := u) (a := a) (x := x) k).fun_mul
    (hasDerivAt_loop11 (v := v) (b := b) k)).fun_sub
      ((hasDerivAt_loop01 (u := u) (v := v) k).fun_pow 2)
  simp only [Function.update_eq_self] at this
  refine this.congr_deriv ?_
  simp only [loopRq, loopR]
  field_simp
  ring

theorem hasDerivAt_loopR (h : loopU u v a b x ≠ 0) (k : Fin n) (s t : ℕ) (hs : s < 2)
    (ht : t < 2) : HasDerivAt (fun y => loopR u v a b (Function.update x k y) (s + t))
      (-(loopRq u v a b x k s * loopRq u v a b x k t)) (x k) := by
  have h' : loopU u v a b (Function.update x k (x k)) ≠ 0 := by rwa [Function.update_eq_self]
  have hU := hasDerivAt_loopU h k
  have e0 := (hasDerivAt_loop11 (v := v) (b := b) (x := x) k).fun_div hU h'
  have e1 := (hasDerivAt_loop01 (u := u) (v := v) (x := x) k).fun_neg.fun_div hU h'
  have e2 := (hasDerivAt_loop00 (u := u) (a := a) (x := x) k).fun_div hU h'
  simp only [Function.update_eq_self] at e0 e1 e2
  interval_cases s <;> interval_cases t
  · refine e0.congr_deriv ?_
    simp only [loopRq, loopR]; field_simp; unfold loopU; ring
  · refine e1.congr_deriv ?_
    simp only [loopRq, loopR]; field_simp; unfold loopU; ring
  · refine e1.congr_deriv ?_
    simp only [loopRq, loopR]; field_simp; unfold loopU; ring
  · refine e2.congr_deriv ?_
    simp only [loopRq, loopR]; field_simp; unfold loopU; ring

/-! ### Bounds -/

theorem abs_loopR_le (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, 0 < x i) (i : ℕ) :
    |loopR u v a b x i| ≤ 1 / a + 1 / b := by
  have hU := loopU_pos (u := u) (v := v) ha hb hx
  have h := cs (u := u) (v := v) Finset.univ hx
  have h1 : 0 ≤ ∑ i, x i * u i ^ 2 := Finset.sum_nonneg fun i _ => by have := hx i; positivity
  have h2 : 0 ≤ ∑ i, x i * v i ^ 2 := Finset.sum_nonneg fun i _ => by have := hx i; positivity
  have h0 : loop11 v b x ≤ loopU u v a b x / a := by
    rw [le_div_iff₀ ha]; unfold loopU loop00 loop01 loop11; nlinarith [mul_nonneg hb.le h1]
  have h3 : loop00 u a x ≤ loopU u v a b x / b := by
    rw [le_div_iff₀ hb]; unfold loopU loop00 loop01 loop11; nlinarith [mul_nonneg ha.le h2]
  have p0 : 0 ≤ loop11 v b x := add_nonneg hb.le h2
  have p3 : 0 ≤ loop00 u a x := add_nonneg ha.le h1
  have h4 : |loop01 u v x| ≤ loop00 u a x + loop11 v b x := by
    refine abs_le_of_sq_le_sq ?_ (add_nonneg p3 p0)
    unfold loop00 loop01 loop11 at *
    nlinarith [mul_nonneg h1 h2, mul_nonneg ha.le h1, mul_nonneg hb.le h2, mul_nonneg ha.le h2,
      mul_nonneg hb.le h1, mul_pos ha hb]
  have e : (1 / a + 1 / b) * loopU u v a b x = loopU u v a b x / a + loopU u v a b x / b := by ring
  have q0 : 0 ≤ loopU u v a b x / a := by positivity
  have q3 : 0 ≤ loopU u v a b x / b := by positivity
  unfold loopR
  rw [abs_div, abs_of_pos hU, div_le_iff₀ hU, e]
  split
  · rw [abs_of_nonneg p0]; linarith
  · rw [abs_neg]; linarith
  · rw [abs_of_nonneg p3]; linarith

theorem loopRq_swap (k : Fin n) : loopRq v u b a x k 0 = loopRq u v a b x k 1 := by
  have e : loopU v u b a x = loopU u v a b x := by
    simp only [loopU, loop00, loop01, loop11, mul_comm (v _) (u _)]; ring
  simp only [loopRq, loopR, e, loop00, loop01, loop11, mul_comm (v _) (u _)]; ring

private theorem abs_loopRq_zero_le (hu : ∀ i, ∃ z : ℤ, u i = z) (hv : ∀ i, ∃ z : ℤ, v i = z)
    (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, 0 < x i) (k : Fin n) :
    |x k * loopRq u v a b x k 0| ≤ 1 + ∑ j, |v j| := by
  have hU := loopU_pos (u := u) (v := v) ha hb hx
  have hz : ∀ r : ℝ, (∃ z : ℤ, r = z) → |r| ≤ r ^ 2 := by
    rintro _ ⟨z, rfl⟩
    exact_mod_cast (Int.natAbs_le_self_sq z)
  set C := 1 + ∑ j, |v j| with hC
  have hj : ∀ j, |v j| ≤ C := fun j => by
    have := Finset.single_le_sum (f := fun j => |v j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  have h1 : 1 ≤ C := by
    have : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have e : x k * loopRq u v a b x k 0 =
      x k * (b * u k + ∑ j, x j * (v j * (u k * v j - v k * u j))) / loopU u v a b x := by
    have : ∑ j, x j * (v j * (u k * v j - v k * u j)) =
        u k * ∑ j, x j * v j ^ 2 - v k * ∑ j, x j * (u j * v j) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    simp only [loopRq, loopR, loop01, loop11]; ring
  have key : |b * u k + ∑ j, x j * (v j * (u k * v j - v k * u j))| ≤
      C * (b * u k ^ 2 + a * v k ^ 2 + ∑ j, x j * (u k * v j - v k * u j) ^ 2) := by
    have h2 : |b * u k| ≤ C * (b * u k ^ 2) := by
      rw [abs_mul, abs_of_pos hb]
      have := mul_le_mul_of_nonneg_left (hz _ (hu k)) hb.le
      nlinarith [mul_nonneg hb.le (sq_nonneg (u k))]
    have h3 : |∑ j, x j * (v j * (u k * v j - v k * u j))| ≤
        C * ∑ j, x j * (u k * v j - v k * u j) ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hd : |u k * v j - v k * u j| ≤ (u k * v j - v k * u j) ^ 2 := by
        obtain ⟨p, hp⟩ := hu k
        obtain ⟨p', hp'⟩ := hu j
        obtain ⟨r, hr⟩ := hv k
        obtain ⟨r', hr'⟩ := hv j
        exact hz _ ⟨p * r' - r * p', by rw [hp, hp', hr, hr']; push_cast; ring⟩
      rw [abs_mul, abs_mul, abs_of_pos (hx j), mul_left_comm C]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hj j) hd (abs_nonneg _) (by linarith)) (hx j).le
    have h4 : 0 ≤ C * (a * v k ^ 2) := by have := sq_nonneg (v k); positivity
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [e, abs_div, abs_of_pos hU, div_le_iff₀ hU, abs_mul, abs_of_pos (hx k)]
  calc _ ≤ x k * (C * _) := mul_le_mul_of_nonneg_left key (hx k).le
    _ = C * (x k * _) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (loop_form_le ha hb hx k) (by linarith)

theorem abs_loopRq_le (hu : ∀ i, ∃ z : ℤ, u i = z) (hv : ∀ i, ∃ z : ℤ, v i = z)
    (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, 0 < x i) (k : Fin n) {s : ℕ} (hs : s < 2) :
    |x k * loopRq u v a b x k s| ≤ 1 + ∑ j, |u j| + ∑ j, |v j| := by
  have h1 : 0 ≤ ∑ j, |u j| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2 : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun i _ => abs_nonneg _
  interval_cases s
  · have := abs_loopRq_zero_le hu hv ha hb hx k; linarith
  · have := abs_loopRq_zero_le hv hu hb ha hx k
    rw [loopRq_swap] at this; linarith

theorem continuousOn_loopU : ContinuousOn (fun x => loopU u v a b x) (orth (Fin n)) := by
  unfold loopU loop00 loop01 loop11; fun_prop

theorem continuousOn_loopR (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    ContinuousOn (fun x => loopR u v a b x i) (orth (Fin n)) := by
  have h0 : ∀ x ∈ orth (Fin n), loopU u v a b x ≠ 0 := fun x hx =>
    (loopU_pos ha hb (mem_orth.1 hx)).ne'
  unfold loopR
  refine ContinuousOn.div ?_ continuousOn_loopU h0
  split
  · unfold loop11; fun_prop
  · unfold loop01; fun_prop
  · unfold loop00; fun_prop

end Loop

/-! ### Values of the table -/

open CPoly

theorem eval_atomP (i : ℕ) (v : ℕ → ℝ) : (atomP i).eval v = v i := by
  simp [atomP, Mono.eval_replicate, Mono.eval_cons, Mono.eval_nil]

theorem eval_vtxLin (q : ℤ × ℤ) (A B : CPoly) (v : ℕ → ℝ) :
    (vtxLin q A B).eval v = q.1 * A.eval v + q.2 * B.eval v := by
  have h (z : ℤ) (P : CPoly) :
      CPoly.eval (bif intIsZero z then [] else smul z P) v = z * P.eval v := by
    by_cases hz : z = 0
    · subst hz; exact (by simp : CPoly.eval [] v = ((0 : ℤ) : ℝ) * P.eval v)
    · have : intIsZero z = false := by
        rw [← Bool.not_eq_true]; exact fun h => hz (eq_zero_of_intIsZero h)
      rw [this, Bool.cond_false, eval_smul]
  rw [vtxLin, eval_add, h, h]

variable (q : List (ℤ × ℤ)) (a b s : ℝ)

/-- The first momenta of the lines. -/
def vtxU (i : Fin q.length) : ℝ := (q.getD i (0, 0)).1

/-- The second momenta of the lines. -/
def vtxV (i : Fin q.length) : ℝ := (q.getD i (0, 0)).2

/-- The atoms of `vtxTable` as functions of the electron parameters. -/
noncomputable def vtxAtom (i : ℕ) (x : Fin q.length → ℝ) : ℝ :=
  match i with
  | 0 => s
  | 1 => loopR (vtxU q) (vtxV q) a b x 0
  | 2 => loopR (vtxU q) (vtxV q) a b x 1
  | 3 => loopR (vtxU q) (vtxV q) a b x 2
  | i + 4 => if h : i / 2 < q.length then
      x ⟨i / 2, h⟩ * loopRq (vtxU q) (vtxV q) a b x ⟨i / 2, h⟩ (i % 2) else 0

theorem vtxAtom_R (x : Fin q.length → ℝ) {i j : ℕ} (hi : i < 2) (hj : j < 2) :
    vtxAtom q a b s (1 + i + j) x = loopR (vtxU q) (vtxV q) a b x (i + j) := by
  interval_cases i <;> interval_cases j <;> rfl

theorem vtxAtom_Y (x : Fin q.length → ℝ) (k : Fin q.length) {i : ℕ} (hi : i < 2) :
    vtxAtom q a b s (4 + 2 * k + i) x = x k * loopRq (vtxU q) (vtxV q) a b x k i := by
  have e : 4 + 2 * (k : ℕ) + i = (2 * k + i) + 4 := by ring
  have h1 : (2 * (k : ℕ) + i) / 2 = k := by omega
  have h2 : (2 * (k : ℕ) + i) % 2 = i := by omega
  rw [e, vtxAtom]
  simp only [h1, h2, k.2, dite_true, Fin.eta]

/-- `x k * ∂ₖ` of the atoms. -/
theorem hasDerivAt_vtxAtom {x : Fin q.length → ℝ}
    (hU : loopU (vtxU q) (vtxV q) a b x ≠ 0) {k : Fin q.length} (h0 : x k ≠ 0) (i : ℕ) :
    HasDerivAt (fun t => vtxAtom q a b s i (Function.update x k t))
      ((x k)⁻¹ * (vtxDatom q k i).eval fun j => vtxAtom q a b s j x) (x k) := by
  have hR (i j : ℕ) (hi : i < 2) (hj : j < 2) :=
    hasDerivAt_loopR (u := vtxU q) (v := vtxV q) hU k i j hi hj
  match i with
  | 0 => simpa [vtxDatom, vtxAtom] using hasDerivAt_const (x k) s
  | 1 =>
    refine (hR 0 0 two_pos two_pos).congr_deriv ?_
    simp only [vtxDatom, vtxR, vtxY, eval_smul, eval_mul, eval_vtxLin, eval_atomP, two_pos,
      one_lt_two, vtxAtom_R, vtxAtom_Y]
    simp only [loopRq, vtxU, vtxV]; push_cast; field_simp
  | 2 =>
    refine (hR 0 1 two_pos one_lt_two).congr_deriv ?_
    simp only [vtxDatom, vtxR, vtxY, eval_smul, eval_mul, eval_vtxLin, eval_atomP, two_pos,
      one_lt_two, vtxAtom_R, vtxAtom_Y]
    simp only [loopRq, vtxU, vtxV]; push_cast; field_simp
  | 3 =>
    refine (hR 1 1 one_lt_two one_lt_two).congr_deriv ?_
    simp only [vtxDatom, vtxR, vtxY, eval_smul, eval_mul, eval_vtxLin, eval_atomP, two_pos,
      one_lt_two, vtxAtom_R, vtxAtom_Y]
    simp only [loopRq, vtxU, vtxV]; push_cast; field_simp
  | i + 4 =>
    have hs : i % 2 < 2 := Nat.mod_lt _ two_pos
    simp only [vtxDatom, vtxY, eval_sub, eval_mul, eval_vtxLin, eval_atomP]
    by_cases h : i / 2 < q.length
    · obtain ⟨j, hj⟩ : ∃ j : Fin q.length, (j : ℕ) = i / 2 := ⟨⟨_, h⟩, rfl⟩
      have e (y : Fin q.length → ℝ) : vtxAtom q a b s (i + 4) y =
          y j * loopRq (vtxU q) (vtxV q) a b y j (i % 2) := by
        rw [← vtxAtom_Y q a b s y j hs, hj]; congr 1; omega
      have h1 : HasDerivAt (fun t => Function.update x k t j) (if j = k then 1 else 0) (x k) := by
        by_cases hi : j = k
        · subst hi; simpa using hasDerivAt_id' (x j)
        · simpa [hi] using hasDerivAt_const (x k) (x j)
      have h2 := ((hR 0 (i % 2) two_pos hs).const_mul (vtxU q j)).fun_add
        ((hR (i % 2) 1 hs one_lt_two).const_mul (vtxV q j))
      simp only [zero_add] at h2
      simp only [e]
      refine (h1.fun_mul h2).congr_deriv ?_
      simp only [← hj, Function.update_eq_self, vtxAtom_Y q a b s x _ hs,
        vtxAtom_Y q a b s x _ two_pos, vtxAtom_Y q a b s x _ one_lt_two]
      by_cases hi : j = k
      · subst hi
        simp only [ite_true, beq_self_eq_true, Bool.cond_true, eval_atomP,
          vtxAtom_Y q a b s x _ hs]
        simp only [loopRq, vtxU, vtxV]; field_simp; ring_nf
      · have hi' : ((j : ℕ) == (k : ℕ)) = false := by simpa using fun h => hi (Fin.ext h)
        simp only [hi, ite_false, hi', Bool.cond_false, eval_nil]
        simp only [loopRq, vtxU, vtxV]; field_simp; ring_nf
    · have h0' (m : ℕ) (hm : m < 2) (y : Fin q.length → ℝ) :
          vtxAtom q a b s (4 + 2 * (i / 2) + m) y = 0 := by
        have e : 4 + 2 * (i / 2) + m = (2 * (i / 2) + m) + 4 := by ring
        have h1 : (2 * (i / 2) + m) / 2 = i / 2 := by omega
        rw [e, vtxAtom]
        simp only [h1, h, dite_false]
      have hk : (i / 2 == (k : ℕ)) = false := by
        have := k.2
        simpa using fun h' : i / 2 = k => h (h' ▸ this)
      have e (y : Fin q.length → ℝ) : vtxAtom q a b s (i + 4) y = 0 := by
        rw [← h0' _ hs y]; congr 1; omega
      simp only [e, hk, Bool.cond_false, eval_nil, h0' 0 two_pos, h0' 1 one_lt_two]
      simpa using hasDerivAt_const (x k) (0 : ℝ)

/-- **The block of the vertex table.** -/
noncomputable def vtxBlock (ha : 0 < a) (hb : 0 < b)
    (hc : IntegrableOn (fun x => loopU (vtxU q) (vtxV q) a b x ^ (-s)) (orth (Fin q.length))) :
    Block (vtxTable q) where
  atom := vtxAtom q a b s
  w x := loopU (vtxU q) (vtxV q) a b x ^ (-s)
  deriv_atom := fun x hx k i =>
    hasDerivAt_vtxAtom q a b s (loopU_pos ha hb (mem_orth.1 hx)).ne' (mem_orth.1 hx k).ne' i
  deriv_w := fun (x : Fin q.length → ℝ) hx (k : Fin q.length) => by
    have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
    have hU := loopU_pos (u := vtxU q) (v := vtxV q) ha hb (mem_orth.1 hx)
    have h1 := (hasDerivAt_loopU hU.ne' k).rpow_const (p := -s)
      (.inl (by simpa only [Function.update_eq_self] using hU.ne'))
    simp only [Function.update_eq_self] at h1
    refine h1.congr_deriv ?_
    change _ = _ * (smul (-1) (mul (atomP 0) (vtxLin _ (vtxY k 0) (vtxY k 1)))).eval _ * _
    simp only [vtxY, eval_smul, eval_mul, eval_vtxLin, eval_atomP, two_pos, one_lt_two, vtxAtom_Y]
    rw [Real.rpow_sub_one hU.ne']
    simp only [vtxAtom, vtxU, vtxV]; push_cast; field_simp
  integrable P := by
    set C := 1 + ∑ j, |vtxU q j| + ∑ j, |vtxV q j| + (1 / a + 1 / b) + |s| with hC
    have n1 : 0 ≤ ∑ j, |vtxU q j| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have n2 : 0 ≤ ∑ j, |vtxV q j| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have n3 : 0 ≤ 1 / a + 1 / b := by positivity
    have n4 := abs_nonneg s
    have hB : ∀ x ∈ orth (Fin q.length), ∀ i, |vtxAtom q a b s i x| ≤ C := fun x hx i => by
      have hx' := mem_orth.1 hx
      have hR := abs_loopR_le (u := vtxU q) (v := vtxV q) ha hb hx'
      unfold vtxAtom
      split
      · linarith
      · linarith [hR 0]
      · linarith [hR 1]
      · linarith [hR 2]
      · split_ifs with h
        · refine (abs_loopRq_le (u := vtxU q) (v := vtxV q) (fun i => ⟨_, rfl⟩) (fun i => ⟨_, rfl⟩)
            ha hb hx' ⟨_, h⟩ (Nat.mod_lt _ two_pos)).trans ?_
          linarith
        · rw [abs_zero]; linarith
    have hc' : ∀ i, ContinuousOn (fun x => vtxAtom q a b s i x) (orth (Fin q.length)) := fun i => by
      have hR := continuousOn_loopR (u := vtxU q) (v := vtxV q) ha hb
      unfold vtxAtom
      split
      · exact continuousOn_const
      · exact hR 0
      · exact hR 1
      · exact hR 2
      · split_ifs
        · exact (continuous_apply _).continuousOn.mul
            ((continuousOn_const.mul (hR _)).add (continuousOn_const.mul (hR _)))
        · exact continuousOn_const
    refine Integrable.bdd_mul hc
      ((CPoly.continuousOn_eval P hc').aestronglyMeasurable measurableSet_orth)
      (c := (P.map fun t => |(t.2 : ℝ)| * t.1.eval fun _ => C).sum) ?_
    filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
    rw [Real.norm_eq_abs]
    exact CPoly.abs_eval_le (by linarith) P (hB x hx)
  rels_zero x hx r hr := by simp [vtxTable] at hr
  atom_const i hi x hx y hy := by
    simp only [vtxTable, List.mem_singleton] at hi
    subst hi; rfl

end QED.ThreeLoopE.Engine
