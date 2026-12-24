/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngineSound
public import QED.ThreeLoopE.SetESharp
import Mathlib.Tactic.FieldSimp

/-!
# Sharp ultraviolet blocks as blocks of the letter engine

`sharpTable n`: the table of a sharp block with `n` lines. The atoms are `x i * R i j` (index
`n * i + j`), `R i j` (index `n * n + n * i + j`) and the power `s` of `U` (index `n * n + n * n`).
`Sharp.Block.toEngine S hs`: a sharp block with `S.s₀ < s` is a block of the engine with the
weight `U ^ (-s)`.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

open CPoly

/-- The monomial of one atom. -/
def Mono.var (i : ℕ) : Mono := List.replicate i 0 ++ [1]

theorem Mono.eval_var (i : ℕ) (v : ℕ → ℝ) : Mono.eval (Mono.var i) v = v i := by
  simp [Mono.var, Mono.eval_replicate, Mono.eval_cons, Mono.eval_nil]

/-- The term `c * atom a`. -/
def CPoly.t1 (c : ℤ) (a : ℕ) : CPoly := [(Mono.var a, c)]

/-- The term `c * atom a * atom b`. -/
def CPoly.t2 (c : ℤ) (a b : ℕ) : CPoly := [(madd (Mono.var a) (Mono.var b), c)]

theorem CPoly.eval_t1 (c : ℤ) (a : ℕ) (v : ℕ → ℝ) : (t1 c a).eval v = c * v a := by
  simp [t1, Mono.eval_var]

theorem CPoly.eval_t2 (c : ℤ) (a b : ℕ) (v : ℕ → ℝ) : (t2 c a b).eval v = c * v a * v b := by
  simp [t2, Mono.eval_madd, Mono.eval_var]
  ring

theorem CPoly.eval_append (P Q : CPoly) (v : ℕ → ℝ) : (P ++ Q).eval v = P.eval v + Q.eval v := by
  simp [CPoly.eval]

theorem CPoly.eval_norm (P : CPoly) (v : ℕ → ℝ) : (norm P).eval v = P.eval v := by
  rw [norm, eval_sum, List.map_map]
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih, eval_cons]
    cases h : intIsZero t.2
    · simp
    · simp [QED.Algebra.IBPCert.eq_zero_of_intIsZero h]

/-- Bounded atoms give bounded polynomials. -/
theorem Mono.abs_eval_le {B : ℝ} (hB : 0 ≤ B) : ∀ (m : Mono) {v : ℕ → ℝ}, (∀ i, |v i| ≤ B) →
    |Mono.eval m v| ≤ Mono.eval m fun _ => B
  | [], _, _ => by simp [Mono.eval_nil]
  | e :: m, v, h => by
    rw [Mono.eval_cons, Mono.eval_cons, abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h 0) e)
      (Mono.abs_eval_le hB m fun i => h (i + 1)) (abs_nonneg _) (pow_nonneg hB e)

theorem CPoly.abs_eval_le {B : ℝ} (hB : 0 ≤ B) (P : CPoly) {v : ℕ → ℝ} (h : ∀ i, |v i| ≤ B) :
    |P.eval v| ≤ (P.map fun t => |(t.2 : ℝ)| * t.1.eval fun _ => B).sum := by
  induction P with
  | nil => simp
  | cons t P ih =>
    rw [eval_cons, List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Mono.abs_eval_le hB t.1 h) (abs_nonneg _)

theorem Mono.continuousOn_eval {α : Type*} [TopologicalSpace α] {u : Set α} :
    ∀ (m : Mono) {v : α → ℕ → ℝ}, (∀ i, ContinuousOn (fun x => v x i) u) →
      ContinuousOn (fun x => Mono.eval m (v x)) u
  | [], _, _ => by simpa [Mono.eval_nil] using continuousOn_const
  | e :: m, v, h => by
    simp only [Mono.eval_cons]
    exact ((h 0).pow e).mul (Mono.continuousOn_eval m fun i => h (i + 1))

theorem CPoly.continuousOn_eval {α : Type*} [TopologicalSpace α] {u : Set α} (P : CPoly)
    {v : α → ℕ → ℝ} (h : ∀ i, ContinuousOn (fun x => v x i) u) :
    ContinuousOn (fun x => P.eval (v x)) u := by
  induction P with
  | nil => simpa using continuousOn_const
  | cons t P ih =>
    simp only [eval_cons]
    exact (continuousOn_const.mul (Mono.continuousOn_eval t.1 h)).add ih

section Sharp

variable (n : ℕ)

/-- The index of the atom `x i * R i j`. -/
def xIdx (i j : ℕ) : ℕ := n * i + j

/-- The index of the atom `R i j`. -/
def cIdx (i j : ℕ) : ℕ := n * n + n * i + j

/-- The index of the power `s` of `U`. -/
def hIdx : ℕ := n * n + n * n

/-- `x k * ∂ₖ` of the atoms of a sharp block. -/
def sharpDatom (k a : ℕ) : CPoly :=
  if a < n * n then
    norm ((if a / n = k then t1 1 a else []) ++ t2 (-1) (xIdx n (a / n) k) (xIdx n k (a % n)))
  else if a < n * n + n * n then t2 (-1) (cIdx n ((a - n * n) / n) k) (xIdx n k ((a - n * n) % n))
  else []

/-- The table of a sharp block with `n` lines. -/
abbrev sharpTable : Table where
  n := n
  datom := sharpDatom n
  dlog k := t2 (-1) (hIdx n) (xIdx n k k)
  rels := []
  consts := [hIdx n]

variable {n}

theorem lt_of_xIdx (i j : Fin n) : xIdx n i j < n * n := by
  have := j.2
  calc n * i + j < n * i + n := by omega
    _ = n * (i + 1) := by ring
    _ ≤ n * n := Nat.mul_le_mul_left _ i.2

theorem pos_of_lt_mul {a n : ℕ} (h : a < n * n) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at h

theorem pos_of_lt_mul2 {a n : ℕ} (h : a < n * n + n * n) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at h

theorem xIdx_div (i j : Fin n) : xIdx n i j / n = i := by
  unfold xIdx; rw [Nat.mul_add_div (Fin.pos i), Nat.div_eq_of_lt j.2, add_zero]

theorem xIdx_mod (i j : Fin n) : xIdx n i j % n = j := by
  unfold xIdx; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- The atoms of a sharp block with power `s`. -/
noncomputable def sharpAtom (S : Sharp.Block n) (s : ℝ) (a : ℕ) (x : Fin n → ℝ) : ℝ :=
  if h : a < n * n then
    x ⟨a / n, (Nat.div_lt_iff_lt_mul (pos_of_lt_mul h)).2 h⟩ *
      S.R ⟨a / n, (Nat.div_lt_iff_lt_mul (pos_of_lt_mul h)).2 h⟩
        ⟨a % n, Nat.mod_lt _ (pos_of_lt_mul h)⟩ x
  else if h' : a < n * n + n * n then
    S.R ⟨(a - n * n) / n, (Nat.div_lt_iff_lt_mul (pos_of_lt_mul2 h')).2
      (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) h')⟩
      ⟨(a - n * n) % n, Nat.mod_lt _ (pos_of_lt_mul2 h')⟩ x
  else if a = n * n + n * n then s else 0

variable (S : Sharp.Block n) (s : ℝ)

theorem sharpAtom_x (i j : Fin n) (x : Fin n → ℝ) :
    sharpAtom S s (xIdx n i j) x = x i * S.R i j x := by
  rw [sharpAtom, dite_eq_left_of_eq_true (eq_true (lt_of_xIdx i j))]
  congr 2 <;> ext <;> simp [xIdx_div, xIdx_mod]

theorem sharpAtom_c (i j : Fin n) (x : Fin n → ℝ) :
    sharpAtom S s (cIdx n i j) x = S.R i j x := by
  have h1 : ¬ cIdx n i j < n * n := by unfold cIdx; omega
  have h2 : cIdx n i j < n * n + n * n := by have := lt_of_xIdx i j; unfold cIdx xIdx at *; omega
  have h3 : cIdx n i j - n * n = xIdx n i j := by unfold cIdx xIdx; omega
  rw [sharpAtom, dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
  congr 1 <;> ext <;> simp [h3, xIdx_div, xIdx_mod]

theorem sharpAtom_h (x : Fin n → ℝ) : sharpAtom S s (hIdx n) x = s := by
  simp [sharpAtom, hIdx]

theorem sharpAtom_cases (a : ℕ) :
    (∃ i j : Fin n, a = xIdx n i j) ∨ (∃ i j : Fin n, a = cIdx n i j) ∨ a = hIdx n ∨
      n * n + n * n < a := by
  by_cases h : a < n * n
  · have hn := pos_of_lt_mul h
    refine .inl ⟨⟨a / n, (Nat.div_lt_iff_lt_mul hn).2 h⟩, ⟨a % n, Nat.mod_lt _ hn⟩, ?_⟩
    simp [xIdx, Nat.div_add_mod]
  by_cases h' : a < n * n + n * n
  · have hn := pos_of_lt_mul2 h'
    have h2 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) h'
    refine .inr (.inl ⟨⟨(a - n * n) / n, (Nat.div_lt_iff_lt_mul hn).2 h2⟩,
      ⟨(a - n * n) % n, Nat.mod_lt _ hn⟩, ?_⟩)
    have := Nat.div_add_mod (a - n * n) n
    simp only [cIdx]
    omega
  · by_cases h3 : a = n * n + n * n
    · exact .inr (.inr (.inl h3))
    · exact .inr (.inr (.inr (by omega)))

theorem sharpAtom_big {a : ℕ} (h : n * n + n * n < a) (x : Fin n → ℝ) : sharpAtom S s a x = 0 := by
  have h1 : ¬ a < n * n := by omega
  have h2 : ¬ a < n * n + n * n := by omega
  have h3 : a ≠ n * n + n * n := by omega
  simp [sharpAtom, h1, h2, h3]

theorem eval_sharpDatom_x (k : ℕ) (i j : Fin n) (v : ℕ → ℝ) : (sharpDatom n k (xIdx n i j)).eval v =
    (if (i : ℕ) = k then v (xIdx n i j) else 0) - v (xIdx n i k) * v (xIdx n k j) := by
  simp only [sharpDatom, lt_of_xIdx, ite_true, xIdx_div, xIdx_mod, eval_norm, eval_append, eval_t2]
  split_ifs
  · simp [eval_t1]; ring
  · simp

theorem eval_sharpDatom_c (k : ℕ) (i j : Fin n) (v : ℕ → ℝ) : (sharpDatom n k (cIdx n i j)).eval v =
    -(v (cIdx n i k) * v (xIdx n k j)) := by
  have h1 : ¬ cIdx n i j < n * n := by unfold cIdx; omega
  have h2 : cIdx n i j < n * n + n * n := by have := lt_of_xIdx i j; unfold cIdx xIdx at *; omega
  have h3 : cIdx n i j - n * n = xIdx n i j := by unfold cIdx xIdx; omega
  simp only [sharpDatom, h1, h2, ite_false, ite_true, h3, xIdx_div, xIdx_mod, eval_t2]
  push_cast; ring

theorem sharpDatom_big {k a : ℕ} (h : n * n + n * n ≤ a) : sharpDatom n k a = [] := by
  have h1 : ¬ a < n * n := by omega
  have h2 : ¬ a < n * n + n * n := by omega
  simp [sharpDatom, h1, h2]

/-- **A sharp block is a block of the engine**, with the weight `U ^ (-s)`. -/
noncomputable def _root_.QED.ThreeLoopE.Sharp.Block.toEngine (S : Sharp.Block n) {s : ℝ}
    (hs : S.s₀ < s) : Block (sharpTable n) where
  atom := sharpAtom S s
  w x := S.U x ^ (-s)
  deriv_atom := fun (x : Fin n → ℝ) hx (k : Fin n) a => by
    have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
    rcases sharpAtom_cases (n := n) a with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | rfl | h
    · have h1 : HasDerivAt (fun t => Function.update x k t i) (if i = k then 1 else 0) (x k) := by
        by_cases hi : i = k
        · subst hi; simpa using hasDerivAt_id' (x i)
        · simpa [hi] using hasDerivAt_const (x k) (x i)
      simp only [sharpAtom_x]
      refine (h1.fun_mul (S.deriv_R x hx i j k)).congr_deriv ?_
      rw [eval_sharpDatom_x]
      simp only [sharpAtom_x]
      by_cases hi : i = k
      · subst hi; simp; field_simp; ring
      · have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        simp [hi, this]; field_simp
    · simp only [sharpAtom_c]
      refine (S.deriv_R x hx i j k).congr_deriv ?_
      rw [eval_sharpDatom_c]
      simp only [sharpAtom_c, sharpAtom_x]
      field_simp
    · simp only [sharpAtom_h]
      change HasDerivAt _ (_ * (sharpDatom n k (hIdx n)).eval _) _
      rw [sharpDatom_big (le_of_eq rfl : n * n + n * n ≤ hIdx n)]
      simpa using hasDerivAt_const (x k) s
    · simp only [sharpAtom_big S s h]
      change HasDerivAt _ (_ * (sharpDatom n k a).eval _) _
      rw [sharpDatom_big h.le]
      simpa using hasDerivAt_const (x k) (0 : ℝ)
  deriv_w := fun (x : Fin n → ℝ) hx (k : Fin n) => by
    have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
    have hU := S.U_pos x hx
    have h1 := (S.deriv_U x hx k).rpow_const (p := -s)
      (.inl (by simpa only [Function.update_eq_self] using hU.ne'))
    simp only [Function.update_eq_self] at h1
    refine h1.congr_deriv ?_
    change _ = _ * (t2 (-1) (hIdx n) (xIdx n k k)).eval _ * _
    rw [eval_t2, sharpAtom_h, sharpAtom_x, Real.rpow_sub_one hU.ne']
    field_simp
    ring
  integrable P := by
    have hB : ∀ x ∈ orth (Fin n), ∀ a, |sharpAtom S s a x| ≤ |S.B| + |s| := fun x hx a => by
      rcases sharpAtom_cases (n := n) a with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | rfl | h
      · rw [sharpAtom_x]; linarith [S.bound_X x hx i j, le_abs_self S.B, abs_nonneg s]
      · rw [sharpAtom_c]; linarith [S.bound_R x hx i j, le_abs_self S.B, abs_nonneg s]
      · rw [sharpAtom_h]; linarith [abs_nonneg S.B]
      · rw [sharpAtom_big S s h]; simp only [abs_zero]; positivity
    have hc : ∀ a, ContinuousOn (fun x => sharpAtom S s a x) (orth (Fin n)) := fun a => by
      unfold sharpAtom
      split_ifs
      · exact (continuous_apply _).continuousOn.mul (S.cont_R _ _)
      · exact S.cont_R _ _
      · exact continuousOn_const
      · exact continuousOn_const
    refine Integrable.bdd_mul (S.conv s hs)
      ((CPoly.continuousOn_eval P hc).aestronglyMeasurable measurableSet_orth)
      (c := (P.map fun t => |(t.2 : ℝ)| * t.1.eval fun _ => |S.B| + |s|).sum) ?_
    filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
    rw [Real.norm_eq_abs]
    exact CPoly.abs_eval_le (by positivity) P (hB x hx)
  rels_zero x hx r hr := by simp at hr
  atom_const i hi x hx y hy := by
    simp only [List.mem_singleton] at hi
    subst hi
    rw [sharpAtom_h, sharpAtom_h]

end Sharp

end QED.ThreeLoopE.Engine
