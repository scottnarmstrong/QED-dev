/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceEngine
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Soundness of the contraction of chiral words

The Fierz identities for the `2 × 2` blocks of the Euclidean gamma matrices, and the theorem that
`contract` computes the sum over a repeated index of a product of traces.
-/

@[expose] public section

open Matrix Complex

namespace QED.TotalProof.Lbl.Tr

/-- Complex `2 × 2` matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The upper right blocks of the Euclidean gamma matrices. -/
noncomputable def sig : Fin 4 → M2
  | 0 => !![-I, 0; 0, -I]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -I; I, 0]
  | 3 => !![1, 0; 0, -1]

/-- A block with a flag. -/
noncomputable def flag (f : ℕ) (X : M2) : M2 := if f % 2 = 0 then X else X.adjugate

/-- The matrix of a letter: `φ` gives the summation indices and `A` the other letters. For odd `ε`
all flags are exchanged. -/
noncomputable def letM (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) (l : ℕ) : M2 :=
  flag (l + ε) (if l / 2 < 7 then sig (φ (l / 2)) else A (l / 2))

/-- The matrix of a word. -/
noncomputable def wordM (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) (w : Word) : M2 :=
  (w.map (letM ε A φ)).prod

/-- The product of the traces of the words. -/
noncomputable def trP (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4) (ws : List Word) : ℂ :=
  (ws.map fun w => trace (wordM ε A φ w)).prod

/-! ### Fierz identities -/

private theorem adj2 (X : M2) : X.adjugate = !![X 1 1, -X 0 1; -X 1 0, X 0 0] :=
  adjugate_fin_two X

/-- The sum over the index of a pair of letters in two traces. -/
theorem sum_tr_tr (f g : ℕ) (X Y : M2) :
    ∑ μ, trace (flag f (sig μ) * X) * trace (flag g (sig μ) * Y) =
      -2 * trace ((if f % 2 = g % 2 then X.adjugate else X) * Y) := by
  rcases Nat.mod_two_eq_zero_or_one f with hf | hf <;>
    rcases Nat.mod_two_eq_zero_or_one g with hg | hg <;>
    simp only [flag, hf, hg, one_ne_zero, zero_ne_one, ite_true, ite_false, Fin.sum_univ_four, sig,
      adj2, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] <;>
    ring_nf <;> simp only [I_sq] <;> ring

/-- The sum over the index of a pair of letters in one trace, with equal flags. -/
theorem sum_tr_same {f g : ℕ} (h : f % 2 = g % 2) (X Y : M2) :
    ∑ μ, trace (flag f (sig μ) * (X * (flag g (sig μ) * Y))) = 2 * trace (X.adjugate * Y) := by
  rcases Nat.mod_two_eq_zero_or_one g with hg | hg <;>
    simp only [flag, h, hg, one_ne_zero, ite_true, ite_false, Fin.sum_univ_four, sig,
      adj2, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] <;>
    ring_nf <;> simp only [I_sq] <;> ring

/-- The sum over the index of a pair of letters in one trace, with different flags. -/
theorem sum_tr_diff {f g : ℕ} (h : f % 2 ≠ g % 2) (X Y : M2) :
    ∑ μ, trace (flag f (sig μ) * (X * (flag g (sig μ) * Y))) = -2 * (trace X * trace Y) := by
  rcases Nat.mod_two_eq_zero_or_one f with hf | hf <;>
    rcases Nat.mod_two_eq_zero_or_one g with hg | hg <;>
    first
    | exact absurd (hf.trans hg.symm) h
    | (simp only [flag, hf, hg, one_ne_zero, ite_true, ite_false, Fin.sum_univ_four, sig,
        adj2, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
       ring_nf
       simp only [I_sq]
       ring)

/-! ### Words -/

variable (ε : ℕ) (A : ℕ → M2) (φ : ℕ → Fin 4)

@[simp] theorem wordM_nil : wordM ε A φ [] = 1 := rfl

@[simp] theorem wordM_cons (l : ℕ) (w : Word) :
    wordM ε A φ (l :: w) = letM ε A φ l * wordM ε A φ w := by simp [wordM]

@[simp] theorem wordM_append (v w : Word) :
    wordM ε A φ (v ++ w) = wordM ε A φ v * wordM ε A φ w := by simp [wordM]

@[simp] theorem trP_nil : trP ε A φ [] = 1 := rfl

@[simp] theorem trP_cons (w : Word) (ws : List Word) :
    trP ε A φ (w :: ws) = trace (wordM ε A φ w) * trP ε A φ ws := by simp [trP]

theorem flag_adj (f : ℕ) (X : M2) : flag (f + 1) X = (flag f X).adjugate := by
  rcases Nat.mod_two_eq_zero_or_one f with h | h
  · have h' : (f + 1) % 2 = 1 := by omega
    simp [flag, h, h']
  · have h' : (f + 1) % 2 = 0 := by omega
    simp only [flag, h, h', one_ne_zero, ite_false, ite_true]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj2]

theorem letM_flip (l : ℕ) : letM ε A φ (flip l) = (letM ε A φ l).adjugate := by
  unfold flip
  cases h : Nat.beq (Nat.mod l 2) 0
  · have h0 : l % 2 ≠ 0 := Nat.ne_of_beq_eq_false h
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have hk : (k + 1) / 2 = k / 2 := by omega
    simp only [Bool.cond_false, Nat.pred_eq_sub_one, Nat.add_sub_cancel, letM, hk,
      Nat.add_right_comm k 1 ε, flag_adj]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj2]
  · have h0 : l % 2 = 0 := Nat.eq_of_beq_eq_true h
    have hk : (l + 1) / 2 = l / 2 := by omega
    simp only [Bool.cond_true, Nat.succ_eq_add_one, letM, hk, Nat.add_right_comm l 1 ε,
      flag_adj]

theorem wordM_adjOnto : ∀ w v : Word,
    wordM ε A φ (adjOnto w v) = (wordM ε A φ w).adjugate * wordM ε A φ v
  | [], v => by simp [adjOnto]
  | l :: w, v => by
    rw [adjOnto, wordM_adjOnto w, wordM_cons, wordM_cons, adjugate_mul_distrib, letM_flip,
      Matrix.mul_assoc]

/-! ### Finding an index -/

theorem findL_spec {i : ℕ} : ∀ {w x y : Word} {f : ℕ}, findL i w = some (x, f, y) →
    w = x ++ f :: y ∧ f / 2 = i
  | [], _, _, _, h => by simp [findL] at h
  | l :: w, x, y, f, h => by
    rw [findL] at h
    cases hb : Nat.beq (Nat.div l 2) i
    · rw [hb, Bool.cond_false] at h
      split at h
      · simp at h
      · rename_i x' f' y' h'
        obtain ⟨h1, h2⟩ := findL_spec h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by rw [h1]; rfl, h2⟩
    · rw [hb, Bool.cond_true] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, Nat.eq_of_beq_eq_true hb⟩

theorem findWs_spec {i : ℕ} : ∀ {ws vs : List Word} {r : Word} {f : ℕ},
    findWs i ws = some (r, f, vs) → f / 2 = i ∧
      ∀ φ, trP ε A φ ws = trace (letM ε A φ f * wordM ε A φ r) * trP ε A φ vs
  | [], _, _, _, h => by simp [findWs] at h
  | w :: ws, vs, r, f, h => by
    rw [findWs] at h
    split at h
    · rename_i x f' y h'
      obtain ⟨rfl, h2⟩ := findL_spec h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨h2, fun φ => ?_⟩
      rw [trP_cons, wordM_append, trace_mul_comm, wordM_cons, wordM_append, Matrix.mul_assoc]
    · split at h
      · simp at h
      · rename_i r' f' vs' h'
        obtain ⟨h1, h2⟩ := findWs_spec h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨h1, fun φ => ?_⟩
        rw [trP_cons, h2, trP_cons]
        ring

theorem wordM_free {i : ℕ} (μ : Fin 4) : ∀ {w : Word}, freeW i w = true →
    wordM ε A (Function.update φ i μ) w = wordM ε A φ w
  | [], _ => rfl
  | l :: w, h => by
    rw [freeW] at h
    cases hb : Nat.beq (Nat.div l 2) i
    · rw [hb, Bool.cond_false] at h
      have hl : l / 2 ≠ i := Nat.ne_of_beq_eq_false hb
      rw [wordM_cons, wordM_cons, wordM_free μ h, letM, letM, Function.update_of_ne hl]
    · simp [hb] at h

theorem trP_free {i : ℕ} (μ : Fin 4) : ∀ {ws : List Word}, freeWs i ws = true →
    trP ε A (Function.update φ i μ) ws = trP ε A φ ws
  | [], _ => rfl
  | w :: ws, h => by
    rw [freeWs, Bool.and_eq_true] at h
    rw [trP_cons, trP_cons, wordM_free ε A φ μ h.1, trP_free μ h.2]

private theorem letM_index {i f : ℕ} (hi : i < 7) (h : f / 2 = i) (μ : Fin 4) :
    letM ε A (Function.update φ i μ) f = flag (f + ε) (sig μ) := by
  rw [letM, h, ite_eq_left hi, Function.update_self]

/-- **Soundness of one contraction.** -/
theorem contract_spec {i : ℕ} (hi : i < 7) {c c' : ℤ} {ws ws' : List Word}
    (h : contract i c ws = some (c', ws')) :
    (c : ℂ) * ∑ μ, trP ε A (Function.update φ i μ) ws = c' * trP ε A φ ws' := by
  have hm : ∀ x y : ℤ, Int.mul x y = x * y := fun _ _ => rfl
  have hq : ∀ {f g : ℕ}, f / 2 = i → g / 2 = i →
      (Nat.beq f g = true ↔ (f + ε) % 2 = (g + ε) % 2) := by
    intro f g hf hg
    refine ⟨fun h => congrArg (fun k => (k + ε) % 2) (Nat.eq_of_beq_eq_true h), fun h => ?_⟩
    have hfg : f = g := by omega
    exact hfg ▸ Nat.beq_refl f
  rw [contract] at h
  split at h
  · simp at h
  · rename_i r f vs h1
    obtain ⟨hf, h1⟩ := findWs_spec ε A h1
    simp only [h1, letM_index ε A φ hi hf]
    split at h
    · rename_i x g y h2
      obtain ⟨rfl, hg⟩ := findL_spec h2
      cases hb : freeW i x && (freeW i y && freeWs i vs)
      · simp [hb] at h
      · rw [hb, Bool.cond_true] at h
        simp only [Bool.and_eq_true] at hb
        simp only [wordM_append, wordM_cons, wordM_free ε A φ _ hb.1, wordM_free ε A φ _ hb.2.1,
          trP_free ε A φ _ hb.2.2, letM_index ε A φ hi hg, ← Finset.sum_mul]
        cases he : Nat.beq f g
        · rw [he, Bool.cond_false] at h
          simp only [Option.some.injEq, Prod.mk.injEq, hm] at h
          obtain ⟨rfl, rfl⟩ := h
          have hne : (f + ε) % 2 ≠ (g + ε) % 2 := fun h => by simp [(hq hf hg).2 h] at he
          rw [sum_tr_diff hne, trP_cons, trP_cons]
          push_cast
          ring
        · rw [he, Bool.cond_true] at h
          simp only [Option.some.injEq, Prod.mk.injEq, hm] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [sum_tr_same ((hq hf hg).1 he), trP_cons, wordM_adjOnto]
          push_cast
          ring
    · split at h
      · simp at h
      · rename_i r' g us h2
        obtain ⟨hg, h2⟩ := findWs_spec ε A h2
        cases hb : freeW i r && (freeW i r' && freeWs i us)
        · simp [hb] at h
        · rw [hb, Bool.cond_true] at h
          simp only [Bool.and_eq_true] at hb
          simp only [Option.some.injEq, Prod.mk.injEq, hm] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [h2, wordM_free ε A φ _ hb.1, wordM_free ε A φ _ hb.2.1,
            trP_free ε A φ _ hb.2.2, letM_index ε A φ hi hg, ← mul_assoc, ← Finset.sum_mul]
          rw [mul_assoc (c : ℂ), sum_tr_tr, trP_cons]
          cases he : Nat.beq f g
          · have hne : (f + ε) % 2 ≠ (g + ε) % 2 := fun h => by simp [(hq hf hg).2 h] at he
            rw [ite_eq_right hne, Bool.cond_false, wordM_append]
            push_cast
            ring
          · rw [ite_eq_left ((hq hf hg).1 he), Bool.cond_true, wordM_adjOnto]
            push_cast
            ring

/-- The sum over several indices. -/
noncomputable def sumOver : List ℕ → ((ℕ → Fin 4) → ℂ) → (ℕ → Fin 4) → ℂ
  | [], F, φ => F φ
  | i :: is, F, φ => sumOver is (fun φ => ∑ μ, F (Function.update φ i μ)) φ

theorem sumOver_mul (c : ℂ) : ∀ (is : List ℕ) (F : (ℕ → Fin 4) → ℂ) (φ : ℕ → Fin 4),
    sumOver is (fun φ => c * F φ) φ = c * sumOver is F φ
  | [], _, _ => rfl
  | i :: is, F, φ => by
    simp only [sumOver, ← Finset.mul_sum]
    exact sumOver_mul c is _ φ

/-- **Soundness of several contractions.** -/
theorem contracts_spec : ∀ {is : List ℕ}, (∀ i ∈ is, i < 7) → ∀ {c c' : ℤ} {ws ws' : List Word},
    contracts is c ws = some (c', ws') →
      (c : ℂ) * sumOver is (fun φ => trP ε A φ ws) φ = c' * trP ε A φ ws'
  | [], _, c, c', ws, ws', h => by
    simp only [contracts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | i :: is, hi, c, c', ws, ws', h => by
    rw [contracts] at h
    split at h
    · simp at h
    · rename_i d vs h1
      have h2 := fun φ => contract_spec ε A φ (hi i List.mem_cons_self) h1
      rw [← contracts_spec (fun j hj => hi j (List.mem_cons_of_mem _ hj)) h, sumOver,
        ← sumOver_mul, ← sumOver_mul]
      simp only [h2]

end QED.TotalProof.Lbl.Tr

end
