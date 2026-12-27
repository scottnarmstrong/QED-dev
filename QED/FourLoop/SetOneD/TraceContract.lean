/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTraceExpand
public import QED.Algebra.Dirac
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic

/-!
# Traces of slashes with contracted indices, by contraction before pairing

In four dimensions a contracted pair of gamma matrices around an odd product of slashes gives twice
the reversed product, and around an even product it gives two products (`contract`,
`contract_sound`). `closeAll` removes all contracted indices of a word in this way; `traceList`
expands the remaining trace into scalar products. This is much shorter than pairing all matrices
first and contracting the indices afterwards.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Trace
noncomputable section
open Matrix QED.Algebra.DiracTrace QED.Dirac

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev CVec := Fin 4 → ℂ

/-- The diagonal entry of the metric. -/
def sign (μ : Fin 4) : ℂ := (Minkowski.metric μ μ : ℂ)

/-! ### Reversal -/

/-- The product of the gamma matrices `1` and `3`. -/
def conj : Mat := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- Reversal of products of slashes, as a linear map on all matrices. -/
def reversal (M : Mat) : Mat := -(conj * Mᵀ * conj)

theorem conj_sq : conj * conj = -(1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conj, Matrix.mul_apply, Fin.sum_univ_four]

theorem reversal_gamma (μ : Fin 4) : reversal (gamma μ) = gamma μ := by
  ext i j
  simp only [reversal, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.transpose_apply]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [conj, gamma]

theorem reversal_one : reversal 1 = 1 := by
  rw [reversal, Matrix.transpose_one, Matrix.mul_one, conj_sq, neg_neg]

theorem reversal_mul (A B : Mat) : reversal (A * B) = reversal B * reversal A := by
  simp only [reversal, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h : conj * Bᵀ * conj * (conj * Aᵀ *
      conj) = conj * Bᵀ * (conj * conj) *
        Aᵀ * conj := by simp only [Matrix.mul_assoc]
  rw [h, conj_sq]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]

theorem reversal_slash (a : CVec) : reversal (slashV a) = slashV a := by
  have h : reversal (slashV a) =
      ∑ μ, (∑ ν, (Minkowski.metric μ ν : ℂ) * a ν) • reversal (gamma μ) := by
    simp only [reversal, slashV, Matrix.transpose_sum, Matrix.transpose_smul, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg, Finset.sum_neg_distrib]
  rw [h]
  simp only [reversal_gamma, slashV]

theorem slashProd_append (l m : List CVec) :
    slashProd (l ++ m) = slashProd l * slashProd m := by
  induction l with
  | nil => simp [slashProd]
  | cons a l ih => rw [List.cons_append, slashProd, slashProd, ih, Matrix.mul_assoc]

theorem reversal_prod (l : List CVec) : reversal (slashProd l) = slashProd l.reverse := by
  induction l with
  | nil => exact reversal_one
  | cons a l ih =>
    rw [slashProd, reversal_mul, ih, reversal_slash, List.reverse_cons, slashProd_append,
      slashProd, slashProd, Matrix.mul_one]

/-! ### Contraction -/

/-- The contraction of an index around a matrix. -/
def around (M : Mat) : Mat := ∑ μ, sign μ • (gamma μ * M * gamma μ)

/-- The matrix that anticommutes with all gamma matrices. -/
def parity : Mat := Matrix.diagonal ![1, 1, -1, -1]

theorem parity_sq : parity * parity = 1 := by
  rw [parity, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem parity_gamma (μ : Fin 4) : parity * gamma μ * parity = -gamma μ := by
  ext i j
  rw [parity, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gamma]

theorem parity_slash (a : CVec) : parity * slashV a * parity = -slashV a := by
  simp only [slashV, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    parity_gamma, smul_neg, Finset.sum_neg_distrib]

theorem parity_prod (l : List CVec) :
    parity * slashProd l * parity = (-1 : ℂ) ^ l.length • slashProd l := by
  induction l with
  | nil => simp [slashProd, parity_sq]
  | cons a l ih =>
    have h : parity * (slashV a * slashProd l) * parity =
        parity * slashV a * (parity * parity) * slashProd l * parity := by
      rw [parity_sq, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [slashProd, h, show parity * slashV a * (parity * parity) * slashProd l * parity =
      (parity * slashV a * parity) * (parity * slashProd l * parity) by
        simp only [Matrix.mul_assoc], ih, parity_slash, List.length_cons, pow_succ]
    simp

theorem around_odd (M : Mat) :
    around (M - parity * M * parity) = (2 : ℂ) • reversal (M - parity * M * parity) := by
  ext i j
  simp only [around, reversal, sign, Minkowski.metric, Fin.sum_univ_four, parity, Matrix.add_apply,
    Matrix.smul_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [gamma, conj] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

/-- **An index around an odd product of slashes.** -/
theorem around_prod_odd {l : List CVec} (h : Odd l.length) :
    around (slashProd l) = (2 : ℂ) • slashProd l.reverse := by
  have e : slashProd l - parity * slashProd l * parity = (2 : ℂ) • slashProd l := by
    rw [parity_prod, h.neg_one_pow, neg_one_smul, sub_neg_eq_add, two_smul]
  have k := around_odd (slashProd l)
  have a2 (M : Mat) : around ((2 : ℂ) • M) = (2 : ℂ) • around M := by
    simp only [around, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm (2 : ℂ)]
  have r2 (M : Mat) : reversal ((2 : ℂ) • M) = (2 : ℂ) • reversal M := by
    simp only [reversal, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  rw [e, a2, r2, reversal_prod] at k
  exact smul_right_injective Mat (two_ne_zero (α := ℂ)) k

theorem around_one : around 1 = (-4 : ℂ) • (1 : Mat) := by
  ext i j
  simp only [around, sign, Minkowski.metric, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [gamma] <;> norm_num

theorem sign_dot (μ : Fin 4) (a : CVec) :
    dotV (fun ν => (Minkowski.metric μ ν : ℂ)) a = a μ := by
  simp only [dotV, Minkowski.metric, Fin.sum_univ_four]
  fin_cases μ <;> simp

theorem slash_diag (a : CVec) : slashV a = ∑ μ, (sign μ * a μ) • gamma μ := by
  simp only [slashV, sign]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  refine Finset.sum_eq_single μ (fun ν _ h => ?_) (by simp)
  simp [Minkowski.metric, h.symm]

/-- Moving the first slash out of a contraction. -/
theorem around_cons (a : CVec) (M : Mat) :
    around (slashV a * M) = -(slashV a * around M) - (2 : ℂ) • (M * slashV a) := by
  have h (μ : Fin 4) : gamma μ * slashV a = (-2 * a μ) • (1 : Mat) - slashV a * gamma μ := by
    have := slashV_mul_slashV_add (fun ν => (Minkowski.metric μ ν : ℂ)) a
    rw [← gamma_eq_slashV, sign_dot] at this
    exact eq_sub_of_add_eq this
  have e : around (slashV a * M) = ∑ μ, ((-2 : ℂ) • (M * ((sign μ * a μ) • gamma μ)) -
      slashV a * (sign μ • (gamma μ * M * gamma μ))) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Matrix.mul_assoc (gamma μ), h, Matrix.sub_mul, Matrix.sub_mul, smul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.mul_assoc]
    congr 2
    ring
  rw [e, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← slash_diag, ← around, neg_smul]
  abel

variable {α β : Type*}

/-- The products that replace a contracted pair of gamma matrices around the word `s`. -/
def contract (s : List α) : List (ℤ × List α) :=
  match s with
  | [] => [(-4, [])]
  | a :: s => if s.length % 2 = 0 then [(2, s.reverse ++ [a])]
      else [(-2, a :: s.reverse), (-2, s ++ [a])]

/-- The value of a list of words with integer coefficients. -/
def value (f : α → CVec) (T : List (ℤ × List α)) : Mat :=
  (T.map fun t => (t.1 : ℂ) • slashProd (t.2.map f)).sum

theorem contract_sound (f : α → CVec) (s : List α) :
    around (slashProd (s.map f)) = value f (contract s) := by
  cases s with
  | nil => simp [contract, value, slashProd, around_one]
  | cons a s =>
    rw [contract]
    split_ifs with h
    · have ho : Odd ((a :: s).map f).length := by
        rw [List.length_map, List.length_cons]
        exact (Nat.even_iff.mpr h).add_one
      rw [around_prod_odd ho]
      simp [value, List.map_reverse]
    · have ho : Odd (s.map f).length := by
        rw [List.length_map]
        exact Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp h)
      rw [List.map_cons, slashProd, around_cons, around_prod_odd ho]
      simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_append,
        List.map_reverse, slashProd_append, slashProd, Matrix.mul_one, Matrix.mul_smul, add_zero]
      push_cast
      rw [neg_smul, neg_smul, sub_eq_add_neg]

/-! ### Words with contracted indices -/

/-- A factor of a word: a gamma matrix with a contracted index, or a slash. -/
inductive Atom (m : ℕ)
  | ind (i : Fin m)
  | line (j : ℕ)
  deriving DecidableEq

variable {m : ℕ}

/-- The vector of an atom, for the values `ν` of the indices. -/
def Atom.vec (ν : Fin m → Fin 4) (v : ℕ → CVec) : Atom m → CVec
  | .ind i => fun μ => (Minkowski.metric (ν i) μ : ℂ)
  | .line j => v j

/-- The atom without the first index. -/
def Atom.lower : Atom (m+1) → Atom m
  | .ind i => if h : i = 0 then .line 0 else .ind (i.pred h)
  | .line j => .line j

/-- The word before the first occurrence of the index `0`, and the word after it. -/
def cut : List (Atom (m+1)) → List (Atom m) × List (Atom (m+1))
  | [] => ([], [])
  | a :: w => if a = .ind 0 then ([], w) else (a.lower :: (cut w).1, (cut w).2)

/-- Contraction of the index `0`. -/
def closeOne (w : List (Atom (m+1))) : List (ℤ × List (Atom m)) :=
  (contract (cut (cut w).2).1).map fun t =>
    (t.1, (cut w).1 ++ t.2 ++ (cut (cut w).2).2.map Atom.lower)

/-- Contraction of all indices. -/
def closeAll : (m : ℕ) → List (Atom m) → List (ℤ × List ℕ)
  | 0, w => [(1, w.filterMap fun | .line j => some j | .ind _ => none)]
  | m+1, w => (closeOne w).flatMap fun t => (closeAll m t.2).map fun u => (t.1 * u.1, u.2)

/-- Every index occurs twice. -/
def Closed (w : List (Atom m)) : Prop := ∀ i, w.count (.ind i) = 2

instance (w : List (Atom m)) : Decidable (Closed w) := inferInstanceAs (Decidable (∀ _, _ = _))

theorem lower_vec {a : Atom (m+1)} (h : a ≠ .ind 0) (μ : Fin 4) (ν : Fin m → Fin 4)
    (v : ℕ → CVec) : a.vec (Fin.cons μ ν) v = a.lower.vec ν v := by
  cases a with
  | line j => rfl
  | ind i =>
    have hi : i ≠ 0 := fun e => h (by rw [e])
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    simp [Atom.vec, Atom.lower]

theorem lower_count {a : Atom (m+1)} (h : a ≠ .ind 0) (i : Fin m) :
    (a = .ind i.succ) ↔ a.lower = .ind i := by
  cases a with
  | line j => simp [Atom.lower]
  | ind k =>
    have hk : k ≠ 0 := fun e => h (by rw [e])
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
    simp [Atom.lower]

theorem cut_vec (w : List (Atom (m+1))) (h : .ind 0 ∈ w) (μ : Fin 4) (ν : Fin m → Fin 4)
    (v : ℕ → CVec) : w.map (Atom.vec (Fin.cons μ ν) v) = (cut w).1.map (Atom.vec ν v) ++
      (fun ρ => (Minkowski.metric μ ρ : ℂ)) :: (cut w).2.map (Atom.vec (Fin.cons μ ν) v) := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rw [cut]
    split_ifs with ha
    · subst ha
      simp [Atom.vec]
    · have hw : .ind 0 ∈ w := (List.mem_cons.mp h).resolve_left (Ne.symm ha)
      rw [List.map_cons, ih hw, lower_vec ha]
      rfl

theorem cut_count (w : List (Atom (m+1))) (h : .ind 0 ∈ w) :
    (cut w).2.count (.ind 0) + 1 = w.count (.ind 0) ∧ ∀ i : Fin m,
      (cut w).1.count (.ind i) + (cut w).2.count (.ind i.succ) = w.count (.ind i.succ) := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rw [cut]
    split_ifs with ha
    · subst ha
      refine ⟨by simp, fun i => ?_⟩
      rw [List.count_cons_of_ne (by simp [Fin.succ_ne_zero, eq_comm])]
      simp
    · have hw : .ind 0 ∈ w := (List.mem_cons.mp h).resolve_left (Ne.symm ha)
      obtain ⟨h1, h2⟩ := ih hw
      refine ⟨by rw [List.count_cons_of_ne ha, h1], fun i => ?_⟩
      have h3 := h2 i
      simp only [List.count_cons, beq_iff_eq, lower_count ha i]
      omega

theorem map_lower (w : List (Atom (m+1))) (h : .ind 0 ∉ w) :
    (∀ (μ : Fin 4) (ν : Fin m → Fin 4) (v : ℕ → CVec),
      w.map (Atom.vec (Fin.cons μ ν) v) = (w.map Atom.lower).map (Atom.vec ν v)) ∧
      ∀ i : Fin m, (w.map Atom.lower).count (.ind i) = w.count (.ind i.succ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha : a ≠ .ind 0 := fun e => h (e ▸ List.mem_cons_self)
    obtain ⟨h1, h2⟩ := ih fun e => h (List.mem_cons_of_mem _ e)
    refine ⟨fun μ ν v => ?_, fun i => ?_⟩
    · rw [List.map_cons, List.map_cons, List.map_cons, h1, lower_vec ha]
    · simp only [List.map_cons, List.count_cons, h2, beq_iff_eq, lower_count ha i]

theorem contract_perm {s : List α} {t : ℤ × List α} (h : t ∈ contract s) : t.2.Perm s := by
  cases s with
  | nil => simp_all [contract]
  | cons a s =>
    rw [contract] at h
    split_ifs at h
    · rw [List.mem_singleton.mp h]
      exact (List.perm_append_singleton _ _).trans ((List.reverse_perm s).cons a)
    · rcases List.mem_cons.mp h with rfl | h
      · exact (List.reverse_perm s).cons a
      · rw [List.mem_singleton.mp h]
        exact List.perm_append_singleton _ _

theorem closeOne_sound {w : List (Atom (m+1))} (h : Closed w) (ν : Fin m → Fin 4)
    (v : ℕ → CVec) : (∀ t ∈ closeOne w, Closed t.2) ∧
      ∑ μ, sign μ • slashProd (w.map (Atom.vec (Fin.cons μ ν) v)) =
        value (Atom.vec ν v) (closeOne w) := by
  have h0 : .ind 0 ∈ w := List.count_pos_iff.mp (by rw [h 0]; norm_num)
  obtain ⟨c0, c1⟩ := cut_count w h0
  have h1 : .ind 0 ∈ (cut w).2 := List.count_pos_iff.mp (by rw [h 0] at c0; omega)
  obtain ⟨d0, d1⟩ := cut_count _ h1
  have h2 : .ind 0 ∉ (cut (cut w).2).2 := by
    rw [← List.count_eq_zero]
    rw [h 0] at c0
    omega
  obtain ⟨e0, e1⟩ := map_lower _ h2
  constructor
  · intro t ht i
    rw [closeOne, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have a1 := c1 i
    have a2 := d1 i
    have a3 := h i.succ
    simp only [List.count_append, (contract_perm hu).count_eq, e1]
    omega
  · simp only [cut_vec w h0, cut_vec _ h1, e0]
    have k := contract_sound (Atom.vec ν v) (cut (cut w).2).1
    set A := (cut w).1.map (Atom.vec ν v)
    set B := ((cut (cut w).2).2.map Atom.lower).map (Atom.vec ν v)
    set S := (cut (cut w).2).1.map (Atom.vec ν v)
    have l : ∑ μ, sign μ • slashProd (A ++ (fun ρ => (Minkowski.metric μ ρ : ℂ)) ::
        (S ++ (fun ρ => (Minkowski.metric μ ρ : ℂ)) :: B)) =
          slashProd A * around (slashProd S) * slashProd B := by
      rw [around, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [slashProd_append, slashProd, slashProd_append, slashProd, ← gamma_eq_slashV]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [l, k, value, value, closeOne]
    generalize contract (cut (cut w).2).1 = T
    induction T with
    | nil => simp
    | cons t T ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul, List.map_append,
        slashProd_append, Matrix.mul_smul, Matrix.smul_mul] at ih ⊢
      rw [ih]

theorem value_append (f : α → CVec) (S T : List (ℤ × List α)) :
    value f (S ++ T) = value f S + value f T := by
  simp [value]

theorem value_scale (f : α → CVec) (c : ℤ) (T : List (ℤ × List α)) :
    value f (T.map fun u => (c * u.1, u.2)) = (c : ℂ) • value f T := by
  induction T with
  | nil => simp [value]
  | cons t T ih =>
    simp only [value, List.map_cons, List.sum_cons, smul_add] at ih ⊢
    rw [ih, smul_smul, Int.cast_mul]

/-- **The contraction of all indices.** -/
theorem closeAll_sound (m : ℕ) (w : List (Atom m)) (h : Closed w) (v : ℕ → CVec) :
    ∑ ν : Fin m → Fin 4, (∏ i, sign (ν i)) • slashProd (w.map (Atom.vec ν v)) =
      value v (closeAll m w) := by
  induction m with
  | zero =>
    have e (ν : Fin 0 → Fin 4) : w.map (Atom.vec ν v) =
        (w.filterMap fun | .line j => some j | .ind _ => none).map v := by
      clear h
      induction w with
      | nil => rfl
      | cons a w ih =>
        cases a with
        | ind i => exact i.elim0
        | line j => simp [ih, Atom.vec]
    simp [closeAll, value, e]
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have e : ∑ ν : Fin m → Fin 4, ∑ μ : Fin 4,
        (∏ i, sign (Fin.consEquiv (fun _ => Fin 4) (μ, ν) i)) •
          slashProd (w.map (Atom.vec (Fin.consEquiv (fun _ => Fin 4) (μ, ν)) v)) =
          ∑ ν : Fin m → Fin 4, (∏ i, sign (ν i)) • value (Atom.vec ν v) (closeOne w) := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← (closeOne_sound h ν v).2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Fin.prod_univ_succ, smul_smul, mul_comm]
      rfl
    rw [e, closeAll]
    have hc := (closeOne_sound h 0 v).1
    generalize closeOne w = T at hc ⊢
    induction T with
    | nil => simp [value]
    | cons t T iT =>
      have h1 := iT fun u hu => hc u (List.mem_cons_of_mem _ hu)
      have h2 := ih t.2 (hc t List.mem_cons_self)
      rw [List.flatMap_cons, value_append, value_scale, ← h1, ← h2, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [value, List.map_cons, List.sum_cons, smul_add, smul_comm]
      rfl

end
end QED.FourLoop.QuenchedLoop.Trace
end
