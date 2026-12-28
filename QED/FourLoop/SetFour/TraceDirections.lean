/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceMatrix
public import QED.FourLoop.SetFour.TraceBlade
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
# Matrices for every number of directions, and formal traces

* `exists_gammas`: for every `D` there are matrices that anticommute like the gamma matrices, with
  a trace that is `4` on the unit;
* `exists_vectors`: vectors with given scalar products in ten or more directions;
* `wordTrace_eq_trace`: for even `D` the formal trace of a word is the trace of the matrices;
* `eq_zero_of_even`: a polynomial that vanishes for all large even dimensions vanishes.
-/

@[expose] public section

open Finset QED.DimReg.FormalTrace

namespace QED.FourLoop.TraceBlade

/-! ### Matrices -/

/-- One more direction: the matrices of size two over the ring of the old matrices. -/
def Gammas.double {A : Type} [Ring A] [Algebra ℂ A] {D : ℕ} (g : Gammas ℂ A D) :
    Gammas ℂ (Matrix (Fin 2) (Fin 2) A) (D + 1) where
  g := Fin.cons !![0, 1; -1, 0] fun a => !![0, g.g a; g.g a, 0]
  sq a := by
    refine Fin.cases ?_ (fun a => ?_) a
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have h := g.sq a
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]
  swap {a b} := by
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> intro hab
    · exact absurd rfl hab
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have h := g.swap fun e : a = b => hab (e ▸ rfl)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]

/-- **Matrices for every number of directions**, with a trace that is `4` on the unit. -/
theorem exists_gammas (D : ℕ) : ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (_ : Gammas ℂ A D)
    (τ : A →ₗ[ℂ] ℂ), (∀ x y, τ (x * y) = τ (y * x)) ∧ τ 1 = 4 := by
  induction D with
  | zero =>
    exact ⟨ℂ, inferInstance, inferInstance, ⟨Fin.elim0, fun a => a.elim0, fun {a} => a.elim0⟩,
      (4 : ℂ) • LinearMap.id, fun x y => by simp [mul_comm], by simp⟩
  | succ D ih =>
    obtain ⟨A, _, _, g, τ, h1, h2⟩ := ih
    refine ⟨Matrix (Fin 2) (Fin 2) A, inferInstance, inferInstance, g.double,
      (1 / 2 : ℂ) • τ ∘ₗ Matrix.traceLinearMap (Fin 2) ℂ A, fun x y => ?_, ?_⟩
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply, Matrix.traceLinearMap_apply,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, map_add]
      rw [h1 (x 0 0), h1 (x 0 1), h1 (x 1 0), h1 (x 1 1)]
      congr 1
      ring
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply, Matrix.traceLinearMap_apply,
        Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Fin.sum_univ_two, map_add, h2]
      norm_num

/-! ### Vectors -/

/-- **Vectors with given scalar products**, in ten or more directions. -/
theorem exists_vectors {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a) {D : ℕ} (hD : 10 ≤ D) :
    ∃ V : Fin 5 → Fin D → ℂ, ∀ a b, ∑ μ, V a μ * V b μ = G a b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hD
  let δ (a b : Fin 5) : ℂ := if a = b then 1 else 0
  let P (a b : Fin 5) : ℂ := δ a b + G a b / 4
  let Q (a b : Fin 5) : ℂ := Complex.I * (δ a b - G a b / 4)
  refine ⟨fun a => Fin.append (Fin.append (P a) (Q a)) (fun _ : Fin m => 0), fun a b => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_zero, sum_const_zero, add_zero]
  rw [show (∑ x : Fin 10, Fin.append (P a) (Q a) x * Fin.append (P b) (Q b) x) =
    ∑ x : Fin (5 + 5), Fin.append (P a) (Q a) x * Fin.append (P b) (Q b) x from rfl,
    Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, ← sum_add_distrib]
  have h (c : Fin 5) : P a c * P b c + Q a c * Q b c = (δ a c * G b c + δ b c * G a c) / 2 := by
    simp only [P, Q]
    linear_combination (δ a c - G a c / 4) * (δ b c - G b c / 4) * Complex.I_sq
  simp only [h, ← Finset.sum_div, sum_add_distrib, δ, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true]
  rw [hG b a]
  ring

/-! ### Traces -/

section Trace

variable {A : Type*} [Ring A] [Algebra ℂ A] {D : ℕ} (g : Gammas ℂ A D)

/-- A product of slashed vectors is the value of an element with the same parity. -/
theorem exists_blade [Invertible (2 : ℂ)] (l : List (Fin D → ℂ)) :
    ∃ y, g.blade y = (l.map g.slash).prod ∧ flip y = (-1 : ℂ) ^ l.length • y := by
  induction l with
  | nil => exact ⟨1, g.blade_one, by simpa [wedge] using flip_wedge (R := ℂ) (D := D) []⟩
  | cons v l ih =>
    obtain ⟨y, h1, h2⟩ := ih
    refine ⟨vec v * y + cut v y, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, ← h1, g.slash_mul_blade]
      rw [map_add]
    · have h3 : flip (vec v * y) = -(vec v * flip y) := flip_vec_mul v y
      have h5 : flip (cut v y) = -cut v (flip y) := by rw [cut_flip, neg_neg]
      rw [map_add, h3, h5, h2, map_smul, mul_smul_comm, List.length_cons, pow_succ, mul_neg_one,
        neg_smul, smul_add, neg_add]

/-- For even `D` a product of an odd number of slashed vectors has the trace zero. -/
theorem trace_odd (hD : Even D) {τ : A →ₗ[ℂ] ℂ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (l : List (Fin D → ℂ)) (hl : Odd l.length) : τ (l.map g.slash).prod = 0 := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨y, h1, h2⟩ := exists_blade g l
  let q (x : Ext ℂ D) : Prop := τ (g.blade (x - flip x)) = 0
  have h3 (y : Ext ℂ D) : ∀ m : List (Fin D → ℂ), q (wedge m * y) := by
    induction y using induct with
    | h1 =>
      intro m
      simp only [q, mul_one, flip_wedge]
      rcases Nat.even_or_odd m.length with h | h
      · rw [h.neg_one_pow, one_smul, sub_self, map_zero, map_zero]
      · have h4 := g.trace_blade τ hτ m (fun h0 => by rw [h0] at h; exact absurd h (by decide))
          (.inr fun h0 => (Nat.not_even_iff_odd.mpr h) (by rw [h0]; exact hD))
        rw [h.neg_one_pow, neg_one_smul, sub_neg_eq_add, map_add, map_add, h4, add_zero]
    | ha x y hx hy =>
      intro m
      have h := congrArg₂ (· + ·) (hx m) (hy m)
      simp only [q, map_sub, map_add, mul_add, add_zero] at h ⊢
      linear_combination h
    | hs c x hx =>
      intro m
      have h := hx m
      simp only [q] at h ⊢
      rw [mul_smul_comm, map_smul, ← smul_sub, map_smul, map_smul, h, smul_zero]
    | hv v x hx =>
      intro m
      have h := hx (m ++ [v])
      have h5 : wedge (m ++ [v]) * x = wedge m * (vec v * x) := by
        simp only [wedge, List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      rwa [h5] at h
  have h4 : τ (g.blade (y - flip y)) = 0 := by
    have h := h3 y []
    rwa [show wedge [] * y = y from one_mul y] at h
  rw [h2, hl.neg_one_pow, neg_one_smul, sub_neg_eq_add, map_add, map_add, ← two_mul] at h4
  rw [← h1]
  exact (mul_eq_zero.mp h4).resolve_left two_ne_zero

variable {V : Type*}

/-- The matrix of a letter. -/
noncomputable def letterEnd (v : V → Fin D → ℂ) (i : ℕ → Fin D) : Letter V → A
  | .vec u => g.slash (v u)
  | .idx q => g.g (i q)

/-- The matrix of a factor. -/
noncomputable def factorEnd (M : ℂ) (v : V → Fin D → ℂ) (i : ℕ → Fin D) : Factor V → A
  | .site z => letterEnd g v i z
  | .prop u => M • 1 - g.slash (v u)

theorem factorEnd_prod (M : ℂ) (v : V → Fin D → ℂ) (i : ℕ → Fin D) (φ : A →ₗ[ℂ] ℂ)
    (w : List (Factor V)) : φ (w.map (factorEnd g M v i)).prod =
      ev (fun l => φ (l.map (letterEnd g v i)).prod) M w := by
  induction w generalizing φ with
  | nil => rw [ev_nil]; rfl
  | cons z w ih =>
    have h (a : A) : φ (a * (w.map (factorEnd g M v i)).prod) =
        ev (fun l => φ (a * (l.map (letterEnd g v i)).prod)) M w := ih (φ ∘ₗ LinearMap.mulLeft ℂ a)
    rw [List.map_cons, List.prod_cons]
    rcases z with z | u
    · rw [ev_site]; exact h _
    · rw [ev_prop, h]
      congr 1
      funext l
      rw [factorEnd, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul,
        List.map_cons, List.prod_cons]
      rfl

/-- **For an even number of directions the formal trace is the trace of the matrices**, summed over
the contracted indices. -/
theorem wordTrace_eq_trace (hD : Even D) {τ : A →ₗ[ℂ] ℂ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (h1 : τ 1 = 4) (M : ℂ) (v : V → Fin D → ℂ) {l : List (Factor V)} {Q : Finset ℕ} (i₀ : Fin D)
    (hQ : ∀ q, countF q l = if q ∈ Q then 2 else 0) :
    ∑ i : Q → Fin D, τ ((l.map (factorEnd g M v fun q =>
      if h : q ∈ Q then i ⟨q, h⟩ else i₀)).prod) =
        wordTrace (D : ℂ) (fun a b => ∑ μ, v a μ * v b μ) M l := by
  have hγ (μ ν : Fin D) : g.g μ * g.g ν + g.g ν * g.g μ = if μ = ν then -2 else 0 := by
    split_ifs with h
    · subst h
      rw [g.sq]
      norm_num
    · rw [g.swap h, neg_add_cancel]
  refine (Finset.sum_congr rfl fun i _ => factorEnd_prod g M v _ τ l).trans ?_
  rw [wordTrace_eq_ev, ← ev_sum]
  refine ev_congr fun m hm => ?_
  have h := sum_eq_letterTrace hτ h1 hγ (fun l hl => trace_odd g hD hτ l hl) v i₀ Q m
    fun q => by rw [hm, hQ]
  rw [Fintype.card_fin] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  congr 3

end Trace

/-! ### From even dimensions to all dimensions -/

/-- **A polynomial that vanishes for all even dimensions from `10` on**, and for all complex values
of the other variables, is zero. -/
theorem eq_zero_of_even {σ : Type*} (P : MvPolynomial (Option σ) ℤ)
    (h : ∀ (n : ℕ) (y : σ → ℂ), 5 ≤ n →
      MvPolynomial.aeval (fun i : Option σ => i.elim ((2 * n : ℕ) : ℂ) y) P = 0) : P = 0 := by
  let s : Option σ → Set ℂ := fun i => i.elim {z | ∃ n : ℕ, 5 ≤ n ∧ z = ((2 * n : ℕ) : ℂ)}
    fun _ => Set.univ
  have hs (i) : (s i).Infinite := by
    rcases i with _ | i
    · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((2 * (n + 5) : ℕ) : ℂ))
        (fun a b hab => ?_) fun n => ⟨n + 5, by omega, rfl⟩
      have := Nat.cast_injective (R := ℂ) hab
      omega
    · exact Set.infinite_univ
  have h1 : MvPolynomial.map (Int.castRingHom ℂ) P = 0 := by
    refine MvPolynomial.funext_set s hs fun x hx => ?_
    obtain ⟨n, hn, h2⟩ := hx none (Set.mem_univ _)
    rw [map_zero, MvPolynomial.eval_map, ← h n (fun i => x (some i)) hn, MvPolynomial.aeval_def]
    congr 1
    funext i
    rcases i with _ | i
    · exact h2
    · rfl
  exact MvPolynomial.map_injective _ (Int.cast_injective) (h1.trans (map_zero _).symm)

end QED.FourLoop.TraceBlade

end
