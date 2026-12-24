/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESplitDefs
public import QED.ThreeLoopE.SetEEngineSharp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp

/-!
# Evaluation of the polynomials of a split

Values of substitutions, coded comparisons and symbols, as needed for the soundness of
`Split.check`.
-/

public section

open QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

/-- Monomials at quotients. -/
theorem Mono.eval_div : ∀ (m : Mono) (u v : ℕ → ℝ),
    Mono.eval m (fun i => u i / v i) = Mono.eval m u / Mono.eval m v
  | [], u, v => by simp [Mono.eval_nil]
  | e :: m, u, v => by
    simp only [Mono.eval_cons, Mono.eval_div m, div_pow]
    exact div_mul_div_comm _ _ _ _

theorem Mono.eval_pos : ∀ (m : Mono) {v : ℕ → ℝ}, (∀ i, 0 < v i) → 0 < Mono.eval m v
  | [], _, _ => by simp [Mono.eval_nil]
  | e :: m, v, h => by
    rw [Mono.eval_cons]
    exact mul_pos (pow_pos (h 0) e) (Mono.eval_pos m fun i => h (i + 1))

namespace CPoly

theorem eval_one (v : ℕ → ℝ) : eval one v = 1 := by simp [one, Mono.eval_nil]

theorem eval_var (i : ℕ) (v : ℕ → ℝ) : eval (var i) v = v i := by
  have h := Mono.eval_var i v
  simp only [Mono.var] at h
  simp [var, h]

theorem eval_pow (P : CPoly) (v : ℕ → ℝ) : ∀ k, eval (pow P k) v = eval P v ^ k
  | 0 => by simp [pow, eval_one]
  | 1 => by simp [pow]
  | k + 2 => by rw [pow, eval_mul, eval_pow P v (k + 1)]; ring

theorem eval_prod (ps : List CPoly) (v : ℕ → ℝ) :
    eval (prod ps) v = (ps.map fun P => eval P v).prod := by
  induction ps with
  | nil => simp [prod, eval_one]
  | cons P ps ih => simp only [prod, List.foldr_cons, eval_mul] at ih ⊢; simp [ih]

theorem eval_monoSubstL (v : ℕ → ℝ) : ∀ (s : List CPoly) (m : Mono),
    eval (monoSubstL s m) v = Mono.eval m fun i => eval (s.getD i []) v
  | s, [] => by cases s <;> simp [monoSubstL, eval_one, Mono.eval_nil]
  | [], e :: m => by
    have ih := eval_monoSubstL v [] m
    rw [monoSubstL, Mono.eval_cons]
    by_cases he : e = 0
    · subst he
      simpa using ih
    · simp [he]
  | q :: s, e :: m => by
    have ih := eval_monoSubstL v s m
    rw [monoSubstL, Mono.eval_cons]
    by_cases he : e = 0
    · subst he
      simpa using ih
    · simp [he, eval_mul, eval_pow, ih]

theorem eval_flatMap {α : Type*} (l : List α) (f : α → CPoly) (v : ℕ → ℝ) :
    eval (l.flatMap f) v = (l.map fun a => eval (f a) v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [eval_append, ih]

theorem eval_eq_sum (P : CPoly) (v : ℕ → ℝ) :
    eval P v = (P.map fun t => (t.2 : ℝ) * t.1.eval v).sum := rfl

theorem eval_substL (s : List CPoly) (P : CPoly) (v : ℕ → ℝ) :
    eval (substL s P) v = eval P fun i => eval (s.getD i []) v := by
  rw [substL, eval_sum, List.map_map, eval_eq_sum]
  simp [Function.comp_def, eval_smul, eval_monoSubstL]

theorem eval_rawSubst (s : List CPoly) (P : CPoly) (v : ℕ → ℝ) :
    eval (rawSubst s P) v = eval P fun i => eval (s.getD i []) v := by
  rw [rawSubst, eval_flatMap, eval_eq_sum]
  simp [eval_smul, eval_monoSubstL]

theorem eval_rawMul (P Q : CPoly) (v : ℕ → ℝ) : eval (rawMul P Q) v = eval P v * eval Q v := by
  rw [rawMul, eval_flatMap, eval_eq_sum, ← List.sum_map_mul_right]
  simp [eval_mulT]

theorem eval_of_eqv {P Q : CPoly} (h : eqv P Q = true) (v : ℕ → ℝ) : eval P v = eval Q v := by
  have := eval_eq_zero_of_allZero h v
  rw [eval_sub, eval_norm, eval_norm] at this
  linarith

theorem eval_up (P : CPoly) (h : ℝ) (α : ℕ → ℝ) : eval (up P) (vcons h α) = eval P α := by
  rw [up, eval_eq_sum, eval_eq_sum, List.map_map]
  simp [Function.comp_def, Mono.eval_cons, vcons]

theorem eval_pos_of_pos {P : CPoly} (h : pos P = true) {v : ℕ → ℝ} (hv : ∀ i, 0 < v i) :
    0 < eval P v := by
  simp only [pos, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  rw [eval_eq_sum]
  refine List.sum_pos _ (fun x hx => ?_) (by simpa using h0)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact mul_pos (by exact_mod_cast h1 t ht) (Mono.eval_pos _ hv)

/-! ### Coded monomials -/

/-- The digits of a number in base `64`. -/
def dec : ℕ → ℕ → Mono
  | 0, _ => []
  | n + 1, k => k % 64 :: dec n (k / 64)

theorem eval_dec_code (v : ℕ → ℝ) : ∀ (n : ℕ) (m : Mono), m.length ≤ n →
    (m.all (Nat.ble · 63)) = true → Mono.eval (dec n (code m)) v = Mono.eval m v
  | n, [], _, _ => by
    have : ∀ n, (dec n 0).all (· == 0) = true := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [dec, List.all_cons, Nat.zero_mod, Nat.zero_div, ih]; rfl
    rw [code, Mono.eval_of_all _ _ (this n), Mono.eval_nil]
  | 0, e :: m, h, _ => by simp at h
  | n + 1, e :: m, h, h1 => by
    simp only [List.all_cons, Bool.and_eq_true] at h1
    have he : e ≤ 63 := Nat.le_of_ble_eq_true h1.1
    have e1 : code (e :: m) % 64 = e := by simp only [code, Nat.add_eq, Nat.mul_eq]; omega
    have e2 : code (e :: m) / 64 = code m := by simp only [code, Nat.add_eq, Nat.mul_eq]; omega
    rw [dec, e1, e2, Mono.eval_cons, Mono.eval_cons,
      eval_dec_code (fun i => v (i + 1)) n m (by simpa using h) (by simpa using h1.2)]

theorem eval_of_coded {P : List (Mono × ℝ)} {n : ℕ}
    (hP : ∀ t ∈ P, t.1.length ≤ n ∧ (t.1.all (Nat.ble · 63)) = true)
    (h : ∀ x : ℝ, (P.map fun t => t.2 * x ^ code t.1).sum = 0) (v : ℕ → ℝ) :
    (P.map fun t => t.2 * t.1.eval v).sum = 0 := by
  let Q : Polynomial ℝ := (P.map fun t => Polynomial.monomial (code t.1) t.2).sum
  have hQ : Q = 0 := by
    refine Polynomial.funext fun x => ?_
    rw [Polynomial.eval_zero, ← h x]
    simp only [Q, ← Polynomial.coe_evalRingHom, map_list_sum, List.map_map]
    simp [Function.comp_def]
  let L : Polynomial ℝ →ₗ[ℝ] ℝ :=
    Polynomial.lsum fun k => LinearMap.toSpanSingleton ℝ ℝ (Mono.eval (dec n k) v)
  have e : L Q = (P.map fun t => t.2 * t.1.eval v).sum := by
    simp only [Q, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply, L, Polynomial.lsum_apply]
    rw [Polynomial.sum_monomial_index _ _ (by simp)]
    simp [eval_dec_code v n t.1 (hP t ht).1 (hP t ht).2]
  rw [← e, hQ, map_zero]

theorem sum_map_neg' {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map fun a => -f a).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem eval_of_eqvCode {P Q : CPoly} (h : eqvCode P Q = true) (v : ℕ → ℝ) :
    eval P v = eval Q v := by
  simp only [eqvCode, Bool.and_eq_true] at h
  obtain ⟨hP, hQ, hz⟩ := h
  have key := eval_of_coded (n := 32)
    (P := P.map (fun t => (t.1, (t.2 : ℝ))) ++ Q.map fun t => (t.1, -(t.2 : ℝ))) (fun t ht => ?_)
    (fun x => ?_) v
  · simp only [List.map_append, List.map_map, List.sum_append, Function.comp_def, neg_mul] at key
    rw [sum_map_neg', ← eval_eq_sum, ← eval_eq_sum] at key
    linarith
  · have h1 : ∀ R : CPoly, (R.all fun t => Nat.ble t.1.length 32 && t.1.all (Nat.ble · 63)) =
        true → ∀ t ∈ R, t.1.length ≤ 32 ∧ (t.1.all (Nat.ble · 63)) = true := fun R hR t ht => by
      have := List.all_eq_true.1 hR t ht
      rw [Bool.and_eq_true] at this
      exact ⟨Nat.le_of_ble_eq_true this.1, this.2⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht; exact h1 P hP s hs
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht; exact h1 Q hQ s hs
  · have := eval_eq_zero_of_allZero hz fun _ => x
    rw [eval_sum] at this
    have e : ∀ a : ℤ, ((Int.neg a : ℤ) : ℝ) = -(a : ℝ) := fun a => Int.cast_neg a
    simpa [Function.comp_def, Mono.eval_cons, Mono.eval_nil, e] using this

/-! ### Polynomials of the data -/

theorem evM_ofReal : ∀ (m : List ℕ) (v : ℕ → ℝ),
    ThmR.evM m (fun i => (v i : ℂ)) = (Mono.eval m v : ℝ)
  | [], v => by simp [ThmR.evM, Mono.eval_nil]
  | e :: m, v => by simp [ThmR.evM, Mono.eval_cons, evM_ofReal m]

theorem ev_ofReal (p : ThmR.Poly) (v : ℕ → ℝ) :
    ThmR.ev p (fun i => (v i : ℂ)) = (eval p v : ℝ) := by
  induction p with
  | nil => simp [ThmR.ev]
  | cons t p ih =>
    simp only [ThmR.ev, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, evM_ofReal, eval_cons]
    push_cast
    rfl

theorem eval_dPoly (v : ℕ → ℝ) : ∀ (k : ℕ) (q : ℤ) (c : List ℤ),
    ((eval (dPoly k q c) v : ℝ) : ℂ) = q * v 0 ^ k * ThmR.evC c (2 * v 0 : ℝ)
  | _, _, [] => by simp [dPoly, ThmR.evC]
  | k, q, a :: c => by
    have ih := eval_dPoly v (k + 1) (2 * q) c
    simp only [dPoly, eval_cons, Mono.eval_cons, Mono.eval_nil, ThmR.evC, Complex.ofReal_add, ih]
    push_cast
    ring

theorem eval_ins (off : ℕ) (v : ℕ → ℝ) : ∀ (k : ℕ) (m : Mono),
    Mono.eval (ins off k m) v = Mono.eval m fun i => if i < k then v i else v (i + off)
  | 0, m => by simp [ins, Mono.eval_replicate]
  | _ + 1, [] => by simp [ins, Mono.eval_nil]
  | k + 1, e :: m => by
    rw [ins, Mono.eval_cons, Mono.eval_cons, eval_ins off (fun i => v (i + 1)) k m]
    simp [add_right_comm]

end CPoly

open CPoly

/-! ### Values of the symbols -/

section Sym

variable (N : ℕ) (fs : List Fac) (h : ℝ) (α : ℕ → ℝ)

theorem symVal_lt {i : ℕ} (hi : i < N + 1) : symVal N fs h α i = vcons h α i := by
  have hl : ∀ g : ℕ → CPoly, i < ((List.range (N + 1)).map g).length := fun g => by simpa using hi
  rw [symVal, symNum, symDen, List.getD_append _ _ _ _ (hl _), List.getD_append _ _ _ _ (hl _)]
  simp [List.getD_eq_getElem?_getD, hi, eval_var, eval_one]

theorem getD_flatMap (g : Fac → CPoly → CPoly) {b j : ℕ} (hb : b < fs.length)
    (hj : j < (fs.getD b default).syms.length) :
    (fs.flatMap fun f => f.syms.map (g f)).getD (((fs.take b).flatMap Fac.syms).length + j) [] =
      g (fs.getD b default) ((fs.getD b default).syms.getD j []) := by
  induction fs generalizing b with
  | nil => simp at hb
  | cons f fs ih =>
    cases b with
    | zero =>
      simp only [List.getD_cons_zero] at hj
      simp only [List.flatMap_cons, List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by simpa using hj)]
      simp [List.getD_eq_getElem?_getD, hj]
    | succ b =>
      simp only [List.getD_cons_succ] at hj
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map,
        show f.syms.length + ((fs.take b).flatMap Fac.syms).length + j - f.syms.length =
          ((fs.take b).flatMap Fac.syms).length + j by omega]
      exact ih (by simpa using hb) hj

theorem symVal_sym {b j : ℕ} (hb : b < fs.length) (hj : j < (fs.getD b default).syms.length) :
    symVal N fs h α (N + 1 + j + ((fs.take b).flatMap Fac.syms).length) =
      ((fs.getD b default).syms.getD j []).eval α / (fs.getD b default).U.eval α := by
  have e : ∀ g : ℕ → CPoly, N + 1 + j + ((fs.take b).flatMap Fac.syms).length -
      ((List.range (N + 1)).map g).length = ((fs.take b).flatMap Fac.syms).length + j := fun g => by
    simp only [List.length_map, List.length_range]; omega
  have hl : ∀ g : ℕ → CPoly, ((List.range (N + 1)).map g).length ≤
      N + 1 + j + ((fs.take b).flatMap Fac.syms).length := fun g => by
    simp only [List.length_map, List.length_range]; omega
  rw [symVal, symNum, symDen, List.getD_append_right _ _ _ _ (hl _),
    List.getD_append_right _ _ _ _ (hl _), e, e, getD_flatMap fs (fun _ => up) hb hj,
    getD_flatMap fs (fun f _ => up f.U) hb hj, eval_up, eval_up]

theorem symVal_own (f : Fac) {j : ℕ} (hj : j < f.syms.length) :
    symVal N [f] h α (N + 1 + j) = (f.syms.getD j []).eval α / f.U.eval α := by
  simpa using symVal_sym N [f] h α (b := 0) (j := j) (by simp) (by simpa using hj)

end Sym

/-- The atoms of a block depend only on the photon parameters and on its own lines. -/
theorem Fac.eval_atom_congr {f : Fac} {p N : ℕ} (hf : f.own p N = true) (h : ℝ) {α β : ℕ → ℝ}
    (hN : ∀ i ∈ List.range p ++ f.lines, i < N)
    (hα : ∀ i ∈ List.range p ++ f.lines, α i = β i) (i : ℕ) :
    (f.atoms.getD i []).eval (symVal N [f] h α) = (f.atoms.getD i []).eval (symVal N [f] h β) := by
  simp only [Fac.own, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨hU, -⟩, hs⟩, ha⟩ := hf
  by_cases hi : i < f.atoms.length
  swap
  · rw [List.getD_eq_default _ _ (not_lt.1 hi), eval_nil, eval_nil]
  refine eval_of_usesOnly (List.all_eq_true.1 ha _ ?_) fun k hk => ?_
  · rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hk
  rcases hk with rfl | ⟨l, hl, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [symVal_lt _ _ _ _ (by omega), symVal_lt _ _ _ _ (by omega)]; rfl
  · have hl : l ∈ List.range p ++ f.lines := by simpa using hl
    have := hN l hl
    rw [symVal_lt _ _ _ _ (by omega), symVal_lt _ _ _ _ (by omega)]
    exact hα l hl
  · have hj := List.mem_range.1 hj
    rw [symVal_own _ _ _ _ hj, symVal_own _ _ _ _ hj, eval_of_usesOnly hU hα,
      eval_of_usesOnly (List.all_eq_true.1 hs _ ?_) hα]
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

end QED.ThreeLoopE.Engine
