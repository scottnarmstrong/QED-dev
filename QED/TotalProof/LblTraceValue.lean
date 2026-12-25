/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceParts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Traces of words in the loop momenta as polynomials in scalar products

The proof of `PartTrace`. A chiral word becomes alternating when the axis vector `(i, 0, 0, 0)`,
whose block is the identity, is inserted. The trace of an alternating word does not change when all
flags are exchanged, since there is a nonzero real vector orthogonal to the axis, `k₁` and `k₃`.
Hence the usual reduction of a trace to scalar products holds for each chiral trace separately.
-/

public section

open Matrix Complex
open QED.ChainProof.SetDModel

namespace QED.TotalProof.Lbl.Tr.Val

/-! ### Blocks of complex vectors -/

/-- The block of a complex vector. -/
@[expose] noncomputable def cblk (v : Fin 4 → ℂ) : M2 := ∑ μ, v μ • sig μ

theorem cblk_eq (v : Fin 4 → ℂ) :
    cblk v = !![-I * v 0 + v 3, v 1 - I * v 2; v 1 + I * v 2, -I * v 0 - v 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cblk, Fin.sum_univ_four, sig] <;> ring

theorem adj_cblk (v : Fin 4 → ℂ) : (cblk v).adjugate =
    !![-I * v 0 - v 3, -(v 1 - I * v 2); -(v 1 + I * v 2), -I * v 0 + v 3] := by
  rw [cblk_eq, adjugate_fin_two_of]

theorem cliff₀ (a b : Fin 4 → ℂ) :
    cblk a * (cblk b).adjugate + cblk b * (cblk a).adjugate = (-2 * a ⬝ᵥ b) • (1 : M2) := by
  rw [adj_cblk, adj_cblk, cblk_eq, cblk_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_four] <;> ring_nf <;>
    simp only [I_sq] <;> ring

theorem cliff₁ (a b : Fin 4 → ℂ) :
    (cblk a).adjugate * cblk b + (cblk b).adjugate * cblk a = (-2 * a ⬝ᵥ b) • (1 : M2) := by
  rw [adj_cblk, adj_cblk, cblk_eq, cblk_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_four] <;> ring_nf <;>
    simp only [I_sq] <;> ring

theorem flag_add_two (s : ℕ) (X : M2) : flag (s + 2) X = flag s X := by
  simp [flag]

theorem cliff (s : ℕ) (a b : Fin 4 → ℂ) :
    flag s (cblk a) * flag (s + 1) (cblk b) + flag s (cblk b) * flag (s + 1) (cblk a) =
      (-2 * a ⬝ᵥ b) • (1 : M2) := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have h' : (s + 1) % 2 = 1 := by omega
    simpa [flag, h, h'] using cliff₀ a b
  · have h' : (s + 1) % 2 = 0 := by omega
    simpa [flag, h, h'] using cliff₁ a b

/-! ### Alternating words -/

/-- The product of blocks with alternating flags, starting with the flag `s`. -/
@[expose] noncomputable def altP (B : ℕ → Fin 4 → ℂ) : ℕ → Word → M2
  | _, [] => 1
  | s, a :: w => flag s (cblk (B a)) * altP B (s + 1) w

variable (B : ℕ → Fin 4 → ℂ)

theorem altP_add_two : ∀ (s : ℕ) (w : Word), altP B (s + 2) w = altP B s w
  | _, [] => rfl
  | s, a :: w => by rw [altP, altP, flag_add_two, Nat.add_right_comm, altP_add_two]

theorem altP_append : ∀ (s : ℕ) (v w : Word),
    altP B s (v ++ w) = altP B s v * altP B (s + v.length) w
  | s, [], w => by simp [altP]
  | s, a :: v, w => by
    rw [List.cons_append, altP, altP, altP_append, Matrix.mul_assoc, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

theorem altP_swap (s : ℕ) (p w : Word) (a b : ℕ) :
    altP B s (p ++ a :: b :: w) =
      (-2 * B a ⬝ᵥ B b) • altP B s (p ++ w) - altP B s ((p ++ [b]) ++ a :: w) := by
  have h := cliff (s + p.length) (B a) (B b)
  have h' := congrArg (fun X => altP B s p * (X * altP B (s + p.length) w)) h
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul] at h'
  rw [List.append_assoc, List.singleton_append]
  simp only [altP_append B s p, altP]
  rw [Nat.add_assoc _ 1 1, altP_add_two, ← h']
  simp only [Matrix.mul_assoc]
  abel

theorem altP_picks (s a : ℕ) : ∀ (w p : Word) (σ : ℤ),
    (-(σ : ℂ)) • altP B s (p ++ a :: w) =
      (-(σ : ℂ) * (-1) ^ w.length) • altP B s (p ++ w ++ [a]) +
        ((picks σ p w).map fun t =>
          (2 * ((t.1 : ℂ) * B a ⬝ᵥ B t.2.1)) • altP B s t.2.2).sum
  | [], p, σ => by simp [picks]
  | b :: w, p, σ => by
    have ih := altP_picks s a w (p ++ [b]) (Int.neg σ)
    have hn : ((Int.neg σ : ℤ) : ℂ) = -(σ : ℂ) := Int.cast_neg σ
    rw [hn, neg_neg, List.append_assoc p [b] w, List.singleton_append] at ih
    rw [altP_swap, smul_sub, picks, List.map_cons, List.sum_cons, List.length_cons,
      sub_eq_add_neg, ← neg_smul, neg_neg, ih, pow_succ]
    module

theorem trace_list_sum {α : Type} (f : α → M2) : ∀ l : List α,
    trace (l.map f).sum = (l.map fun t => trace (f t)).sum
  | [] => by simp
  | a :: l => by simp [trace_add, trace_list_sum f l]

/-- The reduction of the sum of the two chiral traces. -/
theorem trace_altP_add (s a : ℕ) (w : Word) (hw : w.length % 2 = 1) :
    trace (altP B s (a :: w)) + trace (altP B (s + 1) (a :: w)) =
      2 * ((picks (-1) [] w).map fun t =>
        ((t.1 : ℂ) * B a ⬝ᵥ B t.2.1) * trace (altP B s t.2.2)).sum := by
  have h := congrArg trace (altP_picks B s a w [] (-1))
  have ho : (-1 : ℂ) ^ w.length = -1 := (Nat.odd_iff.2 hw).neg_one_pow
  have hf : flag (s + w.length) (cblk (B a)) = flag (s + 1) (cblk (B a)) := by
    have : (s + w.length) % 2 = (s + 1) % 2 := by omega
    simp [flag, this]
  have hc : trace (altP B s (w ++ [a])) = trace (altP B (s + 1) (a :: w)) := by
    rw [altP_append, altP, altP, altP, Matrix.mul_one, hf, trace_mul_comm, Nat.add_assoc,
      altP_add_two]
  rw [trace_add, trace_list_sum, trace_smul, trace_smul, ho] at h
  simp only [List.nil_append, hc, trace_smul, smul_eq_mul, mul_assoc (2 : ℂ),
    List.sum_map_mul_left, Int.cast_neg, Int.cast_one] at h
  linear_combination h

/-! ### Exchange of the flags -/

/-- A block which exchanges the flags of the letters in `S`. -/
@[expose] def Flips (U : M2) (S : ℕ → Prop) : Prop :=
  ∀ a, S a → ∀ s, flag s (cblk (B a)) * U = U * flag (s + 1) (cblk (B a))

variable {B}

theorem altP_flip {U : M2} {S : ℕ → Prop} (hU : Flips B U S) : ∀ (w : Word), (∀ a ∈ w, S a) →
    ∀ s, altP B s w * U = U * altP B (s + 1) w
  | [], _, _ => by simp [altP]
  | a :: w, h, s => by
    rw [altP, altP, Matrix.mul_assoc, altP_flip hU w fun b hb => h b (List.mem_cons_of_mem _ hb),
      ← Matrix.mul_assoc, hU a (h a List.mem_cons_self), Matrix.mul_assoc]

theorem trace_flip {U : M2} {S : ℕ → Prop} (hU : Flips B U S) {r : ℂ} (hr : r ≠ 0)
    (h2 : U * U = r • (1 : M2)) (w : Word) (hw : ∀ a ∈ w, S a) (s : ℕ) :
    trace (altP B (s + 1) w) = trace (altP B s w) := by
  have h : trace (altP B s w * U * U) = trace (altP B (s + 1) w * U * U) := by
    rw [altP_flip hU w hw, Matrix.mul_assoc, trace_mul_comm]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h2] at h
  simp only [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul] at h
  exact (mul_left_cancel₀ hr h).symm

/-- Three linear forms on `ℝ⁴` have a common nonzero zero. -/
theorem exists_orth (k₁ k₃ : Fin 4 → ℝ) :
    ∃ n : Fin 4 → ℝ, n ≠ 0 ∧ n 0 = 0 ∧ k₁ ⬝ᵥ n = 0 ∧ k₃ ⬝ᵥ n = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![Pi.single 0 1, k₁, k₃, 0]
  have hM : M.det = 0 := det_eq_zero_of_row_eq_zero 3 fun _ => rfl
  obtain ⟨n, hn, h⟩ := exists_mulVec_eq_zero_iff.2 hM
  refine ⟨n, hn, ?_, congrFun h 1, congrFun h 2⟩
  have h0 : (Pi.single 0 1 : Fin 4 → ℝ) ⬝ᵥ n = 0 := congrFun h 0
  simpa using h0

/-! ### The letters -/

/-- The complex vectors of the letters; `12` is the axis. -/
@[expose] noncomputable def cvec (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) : ℕ → Fin 4 → ℂ
  | 7 => fun μ => (k₁ μ : ℂ)
  | 8 => fun μ => (k₃ μ : ℂ)
  | 9 => fun μ => (lineE k₁ k₃ x y 0 μ : ℂ)
  | 10 => fun μ => (lineE k₁ k₃ x y 1 μ : ℂ)
  | 11 => fun μ => (lineE k₁ k₃ x y 2 μ : ℂ)
  | 12 => ![I, 0, 0, 0]
  | _ => 0

/-- The ids of the vectors. -/
@[expose] def IsVec (a : ℕ) : Prop := 7 ≤ a ∧ a ≤ 12

variable (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ)

theorem cblk_axis : cblk (cvec k₁ k₃ x y 12) = 1 := by
  rw [cblk_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cvec]

theorem cblk_vec {a : ℕ} (h7 : 7 ≤ a) (h : a ≤ 11) :
    cblk (cvec k₁ k₃ x y a) = vecE k₁ k₃ x y a := by
  interval_cases a <;> rfl

theorem exists_flips : ∃ (U : M2) (r : ℂ), r ≠ 0 ∧ U * U = r • (1 : M2) ∧
    Flips (cvec k₁ k₃ x y) U IsVec := by
  obtain ⟨n, hn, h0, h1, h3⟩ := exists_orth k₁ k₃
  let N : Fin 4 → ℂ := fun μ => (n μ : ℂ)
  have hN : N 0 = 0 := by simp [N, h0]
  have hadj : (cblk N).adjugate = -cblk N := by
    rw [adj_cblk, cblk_eq, hN]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have c1 : (∑ μ, (k₁ μ : ℂ) * N μ) = 0 := by
    simpa [dotProduct, N] using congrArg ofReal h1
  have c3 : (∑ μ, (k₃ μ : ℂ) * N μ) = 0 := by
    simpa [dotProduct, N] using congrArg ofReal h3
  have hd : ∀ a, IsVec a → cvec k₁ k₃ x y a ⬝ᵥ N = 0 := by
    rintro a ⟨ha, hb⟩
    simp only [Fin.sum_univ_four, hN] at c1 c3
    interval_cases a <;>
      simp only [cvec, dotProduct, Fin.sum_univ_four, lineE, Pi.sub_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, cons_val, ofReal_sub, ofReal_mul, ofReal_zero, hN]
    · exact c1
    · exact c3
    · linear_combination (-(x : ℂ)) * c1 - (y : ℂ) * c3
    · linear_combination (1 - (x : ℂ)) * c1 - (y : ℂ) * c3
    · linear_combination (-(x : ℂ)) * c1 + (1 - (y : ℂ)) * c3
    · ring
  refine ⟨cblk N, N ⬝ᵥ N, ?_, ?_, ?_⟩
  · have hr : N ⬝ᵥ N = ((n ⬝ᵥ n : ℝ) : ℂ) := by simp [N, dotProduct]
    rw [hr, Ne, ofReal_eq_zero, dotProduct_self_eq_zero]
    exact hn
  · have h := cliff₀ N N
    rw [hadj, ← two_smul ℂ, Matrix.mul_neg, smul_neg, ← neg_smul] at h
    have h' := congrArg (fun X => (-(1 / 2) : ℂ) • X) h
    simp only [smul_smul] at h'
    convert h' using 1
    · norm_num
    · congr 1
      ring
  · intro a ha s
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · have h' : (s + 1) % 2 = 1 := by omega
      have hc := cliff₀ (cvec k₁ k₃ x y a) N
      rw [hd a ha, hadj, mul_zero, zero_smul, Matrix.mul_neg] at hc
      simp only [flag, h, h', one_ne_zero, ite_true, ite_false]
      exact (neg_add_eq_zero.1 hc)
    · have h' : (s + 1) % 2 = 0 := by omega
      have hc := cliff₁ (cvec k₁ k₃ x y a) N
      rw [hd a ha, hadj, mul_zero, zero_smul, Matrix.neg_mul] at hc
      simp only [flag, h, h', one_ne_zero, ite_true, ite_false]
      exact (add_neg_eq_zero.1 hc)

/-- **Reduction of one chiral trace to scalar products.** -/
theorem trace_altP_cons (s a : ℕ) (w : Word) (hw : w.length % 2 = 1)
    (hv : ∀ b ∈ a :: w, IsVec b) :
    trace (altP (cvec k₁ k₃ x y) s (a :: w)) =
      ((picks (-1) [] w).map fun t => ((t.1 : ℂ) * cvec k₁ k₃ x y a ⬝ᵥ cvec k₁ k₃ x y t.2.1) *
        trace (altP (cvec k₁ k₃ x y) s t.2.2)).sum := by
  obtain ⟨U, r, hr, h2, hU⟩ := exists_flips k₁ k₃ x y
  have h := trace_altP_add (cvec k₁ k₃ x y) s a w hw
  rw [trace_flip hU hr h2 _ hv, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

/-! ### Values of packed polynomials -/

section Poly

variable (v : Fin 11 → ℂ)

theorem pev_nil : pev v [] = 0 := by simp [pev]

theorem pev_cons (s : ℕ × ℤ) (p : DomPoly) :
    pev v (s :: p) = s.2 * MvPolynomial.aeval v (domMono s.1) + pev v p := by
  simp [pev]

theorem mono_zero : MvPolynomial.aeval v (domMono 0) = 1 := by
  have h : domMono 0 = 1 := Finset.prod_eq_one fun k _ => by
    rw [show domDigit k 0 = 0 by simp [domDigit_eq], pow_zero]
  rw [h, map_one]

theorem mono_var (k : Fin 11) {m : ℕ} (h : domVar k = m) :
    MvPolynomial.aeval v (domMono m) = v k := by
  rw [← h, domMono_var, MvPolynomial.aeval_X]

theorem pev_sum (n : ℕ) (l : List DomPoly) : pev v (domSum n l) = (l.map (pev v)).sum := by
  rw [pev, domToPoly_sum, map_list_sum, List.map_map]
  rfl

theorem pev_mulO {p q r : DomPoly} (h : domMulO p q = some r) : pev v r = pev v p * pev v q := by
  rw [domMulO] at h
  cases hb : domValid p && domValid q
  · simp [hb] at h
  · rw [hb, Bool.cond_true, Option.some.injEq] at h
    rw [Bool.and_eq_true] at hb
    rw [← h, pev, domToPoly_mul hb.1 hb.2, map_mul, pev, pev]

theorem pev_scale (c : ℤ) : ∀ p : DomPoly, pev v (domShift (0, c) p) = c * pev v p
  | [] => by simp [domShift, pev_nil]
  | s :: p => by
    have h : pev v (domShift (0, c) (s :: p)) = ((Int.mul s.2 c : ℤ) : ℂ) *
        MvPolynomial.aeval v (domMono s.1) + pev v (domShift (0, c) p) := pev_cons v _ _
    have hm : ((Int.mul s.2 c : ℤ) : ℂ) = s.2 * c := Int.cast_mul _ _
    rw [h, pev_scale c p, pev_cons, hm]
    ring

theorem pev_const (c : ℤ) : pev v [(0, c)] = c := by
  rw [pev_cons, pev_nil, mono_zero, mul_one, add_zero]

end Poly

/-- The table of scalar products. -/
theorem pev_dotL {a b : ℕ} (ha : IsVec a) (hb : IsVec b) :
    pev (dotE k₁ k₃ x y) (dotL a b) = cvec k₁ k₃ x y a ⬝ᵥ cvec k₁ k₃ x y b := by
  have e : ∀ μ, k₁ μ = lineE k₁ k₃ x y 1 μ - lineE k₁ k₃ x y 0 μ := fun μ => by simp [lineE]
  have e' : ∀ μ, k₃ μ = lineE k₁ k₃ x y 2 μ - lineE k₁ k₃ x y 0 μ := fun μ => by simp [lineE]
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  have h7 : cvec k₁ k₃ x y 7 = cvec k₁ k₃ x y 10 - cvec k₁ k₃ x y 9 := by
    funext μ
    simp only [cvec, Pi.sub_apply]
    exact_mod_cast e μ
  have h8 : cvec k₁ k₃ x y 8 = cvec k₁ k₃ x y 11 - cvec k₁ k₃ x y 9 := by
    funext μ
    simp only [cvec, Pi.sub_apply]
    exact_mod_cast e' μ
  have m0 := mono_var (dotE k₁ k₃ x y) 0 (m := 1) rfl
  have m1 := mono_var (dotE k₁ k₃ x y) 1 (m := 32) rfl
  have m2 := mono_var (dotE k₁ k₃ x y) 2 (m := 1024) rfl
  have m3 := mono_var (dotE k₁ k₃ x y) 3 (m := 32768) rfl
  have m4 := mono_var (dotE k₁ k₃ x y) 4 (m := 1048576) rfl
  have m5 := mono_var (dotE k₁ k₃ x y) 5 (m := 33554432) rfl
  have m6 := mono_var (dotE k₁ k₃ x y) 6 (m := 1073741824) rfl
  have m7 := mono_var (dotE k₁ k₃ x y) 7 (m := 34359738368) rfl
  have m8 := mono_var (dotE k₁ k₃ x y) 8 (m := 1099511627776) rfl
  interval_cases a <;> interval_cases b <;>
    simp only [h7, h8, dotL, dots, Nat.sub_eq, Nat.reduceSub, List.getD_cons_zero,
      List.getD_cons_succ, pev_cons, pev_nil, mono_zero, m0, m1, m2, m3, m4, m5, m6, m7, m8] <;>
    simp only [dotE, cvec, dotProduct, Fin.sum_univ_four, Pi.sub_apply, cons_val, ofReal_add,
      ofReal_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat] <;>
    ring_nf
  simp only [I_sq]

/-! ### Soundness of the recursion -/

theorem allO_sum {α β : Type} {F : α → Option β} {h : β → ℂ} {G : α → ℂ} :
    ∀ {l : List α} {r : List β}, allO (l.map F) = some r →
      (∀ t ∈ l, ∀ q, F t = some q → h q = G t) → (r.map h).sum = (l.map G).sum
  | [], r, hr, _ => by
    simp only [List.map_nil, allO, Option.some.injEq] at hr
    simp [← hr]
  | a :: l, r, hr, hF => by
    rw [List.map_cons] at hr
    cases ha : F a with
    | none => simp [ha, allO] at hr
    | some q =>
      cases hl : allO (l.map F) with
      | none => simp [ha, allO, hl] at hr
      | some r' =>
        simp only [ha, allO, hl, Option.some.injEq] at hr
        rw [← hr, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          hF a List.mem_cons_self q ha, allO_sum hl fun t ht => hF t (List.mem_cons_of_mem _ ht)]

theorem picks_mem : ∀ (w p : Word) (σ : ℤ), ∀ t ∈ picks σ p w,
    t.2.1 ∈ w ∧ t.2.2.length + 1 = p.length + w.length ∧ ∀ b ∈ t.2.2, b ∈ p ∨ b ∈ w
  | [], _, _, t, h => by simp [picks] at h
  | l :: w, p, σ, t, h => by
    rw [picks, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨List.mem_cons_self, by simp [Nat.add_assoc], fun b hb => ?_⟩
      exact (List.mem_append.1 hb).imp id (List.mem_cons_of_mem _)
    · obtain ⟨h1, h2, h3⟩ := picks_mem w (p ++ [l]) _ t h
      refine ⟨List.mem_cons_of_mem _ h1, ?_, fun b hb => ?_⟩
      · rw [h2]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · have := h3 b hb
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        tauto

theorem pf_spec (s : ℕ) : ∀ (n : ℕ) (w : Word) (p : DomPoly), pf n w = some p →
    w.length % 2 = 0 → (∀ b ∈ w, IsVec b) →
      trace (altP (cvec k₁ k₃ x y) s w) = pev (dotE k₁ k₃ x y) p
  | n, [], p, h, _, _ => by
    have h' : p = [(0, 2)] := by cases n <;> simpa [pf, eq_comm] using h
    rw [h', pev_const, altP, trace_one]
    simp
  | 0, _ :: _, p, h, _, _ => by simp [pf] at h
  | n + 1, a :: w, p, h, hl, hv => by
    rw [List.length_cons] at hl
    rw [pf] at h
    split at h
    · simp at h
    · rename_i r hr
      rw [Option.some.injEq] at h
      rw [← h, pev_sum, trace_altP_cons k₁ k₃ x y s a w (by omega) hv]
      symm
      refine allO_sum hr fun t ht q hq => ?_
      obtain ⟨h1, h2, h3⟩ := picks_mem w [] _ t ht
      rw [List.length_nil] at h2
      split at hq
      · simp at hq
      · rename_i q' hq'
        rw [pev_mulO _ hq, pev_scale, pev_dotL k₁ k₃ x y (hv a List.mem_cons_self)
          (hv _ (List.mem_cons_of_mem _ h1)), pf_spec s n _ _ hq' (by omega) fun b hb =>
            hv b (List.mem_cons_of_mem _ ((h3 b hb).resolve_left List.not_mem_nil))]

/-! ### Words -/

theorem flag_one (s : ℕ) : flag s (1 : M2) = 1 := by simp [flag]

theorem alt_spec (ε : ℕ) (φ : ℕ → Fin 4) : ∀ (w : Word) (f : ℕ), f < 2 → okW w = true →
    altP (cvec k₁ k₃ x y) (f + ε) (alt w f) = wordM ε (vecE k₁ k₃ x y) φ w ∧
      (alt w f).length % 2 = f ∧ ∀ b ∈ alt w f, IsVec b
  | [], f, hf, _ => by
    interval_cases f
    · simp [alt, altP]
    · simp [alt, altP, cblk_axis, flag_one, IsVec]
  | l :: w, f, hf, h => by
    have h' : 14 ≤ l ∧ l ≤ 23 ∧ okW w = true := by
      simpa [okW, Bool.and_eq_true] using h
    obtain ⟨h1, h2, h3⟩ := h'
    have hl : letM ε (vecE k₁ k₃ x y) φ l = flag (l + ε) (cblk (cvec k₁ k₃ x y (l / 2))) := by
      rw [letM, ite_eq_right (by omega), cblk_vec k₁ k₃ x y (by omega) (by omega)]
    have hvl : IsVec (l / 2) := ⟨by omega, by omega⟩
    have hdiv : Nat.div l 2 = l / 2 := rfl
    rw [alt, hdiv]
    cases hb : Nat.beq (Nat.mod l 2) f
    · have hb' : l % 2 ≠ f := Nat.ne_of_beq_eq_false hb
      obtain ⟨i1, i2, i3⟩ := alt_spec ε φ w f hf h3
      have hfl : flag (f + ε + 1) (cblk (cvec k₁ k₃ x y (l / 2))) =
          flag (l + ε) (cblk (cvec k₁ k₃ x y (l / 2))) := by
        have : (f + ε + 1) % 2 = (l + ε) % 2 := by omega
        simp only [flag, this]
      rw [Bool.cond_false]
      refine ⟨?_, by simp only [List.length_cons]; omega, ?_⟩
      · rw [altP, altP, cblk_axis, flag_one, Matrix.one_mul, hfl, Nat.add_assoc (f + ε) 1 1,
          altP_add_two, i1, wordM_cons, hl]
      · simp only [List.mem_cons]
        rintro b (rfl | rfl | hb)
        · exact ⟨by omega, le_rfl⟩
        · exact hvl
        · exact i3 b hb
    · have hb' : l % 2 = f := Nat.eq_of_beq_eq_true hb
      obtain ⟨i1, i2, i3⟩ := alt_spec ε φ w (1 - f) (by omega) h3
      have hfl : flag (f + ε) (cblk (cvec k₁ k₃ x y (l / 2))) =
          flag (l + ε) (cblk (cvec k₁ k₃ x y (l / 2))) := by
        have : (f + ε) % 2 = (l + ε) % 2 := by omega
        simp only [flag, this]
      have hsub : Nat.sub 1 f = 1 - f := rfl
      have ha : altP (cvec k₁ k₃ x y) (f + ε + 1) (alt w (1 - f)) =
          altP (cvec k₁ k₃ x y) (1 - f + ε) (alt w (1 - f)) := by
        interval_cases f
        · rw [Nat.add_right_comm]
        · rw [show 1 + ε + 1 = 1 - 1 + ε + 2 by omega, altP_add_two]
      rw [Bool.cond_true, hsub]
      refine ⟨by rw [altP, ha, i1, hfl, wordM_cons, hl], ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.mem_cons]
        rintro b (rfl | hb)
        · exact hvl
        · exact i3 b hb

theorem pfs_spec (ε : ℕ) (φ : ℕ → Fin 4) : ∀ (ws : List Word) (p q : DomPoly),
    pfs ws p = some q → pev (dotE k₁ k₃ x y) q =
      pev (dotE k₁ k₃ x y) p * trP ε (vecE k₁ k₃ x y) φ ws
  | [], p, q, h => by
    rw [pfs, Option.some.injEq] at h
    rw [h, trP_nil, mul_one]
  | w :: ws, p, q, h => by
    rw [pfs] at h
    cases hw : okW w
    · simp [hw] at h
    · rw [hw, Bool.cond_true] at h
      split at h
      · rename_i q' r h1 h2
        obtain ⟨i1, i2, i3⟩ := alt_spec k₁ k₃ x y ε φ w 0 (by omega) hw
        rw [pev_mulO _ h, ← pf_spec k₁ k₃ x y (0 + ε) _ _ _ h1 i2 i3, i1,
          pfs_spec ε φ ws p r h2, trP_cons]
        ring
      · simp at h

end Val

/-- **Traces of words in the vectors are polynomials in the scalar products.** -/
theorem partTrace : PartTrace := by
  intro l p h k₁ k₃ x y ε φ
  rw [value] at h
  split at h
  · simp at h
  · rename_i r hr
    rw [Option.some.injEq] at h
    rw [← h, Val.pev_sum, tVal]
    symm
    refine Val.allO_sum hr fun t _ q hq => ?_
    rw [Val.pfs_spec k₁ k₃ x y ε φ _ _ _ hq, Val.pev_const]

end QED.TotalProof.Lbl.Tr

end
