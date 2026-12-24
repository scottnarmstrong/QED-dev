/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckDefs
public import QED.ThreeLoopE.SetETraceCheckGamma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Soundness of the contraction of words

The trace of the prefix tree `run ms c w t` is the trace of `t` plus `c` times the sum, over the
values of the indices `ms`, of the trace of the word `w` (`trace_run`).
-/

public section

namespace QED.ThreeLoopE.SetETrace.Check

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace QED.Algebra.IBPCert.Sector

/-! ### Prefix trees -/

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := iff_of_eq Nat.blt_eq

theorem Trie.strict_eq (t : Trie) (k : Trie → Trie) : t.strict k = k t := by cases t <;> rfl

theorem intStrict_eq (c : ℤ) (k : ℤ → Trie) : intStrict c k = k c := by
  cases c with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

/-- The matrix of a combination of words, given the matrices of the letters. -/
@[expose] noncomputable def Trie.den (M : ℕ → Matrix (Fin 4) (Fin 4) ℂ) :
    Trie → Matrix (Fin 4) (Fin 4) ℂ
  | .nil => 0
  | .cst c r => (c : ℂ) • 1 + r.den M
  | .br l ch s => M l * ch.den M + s.den M

theorem Trie.den_ins (M : ℕ → Matrix (Fin 4) (Fin 4) ℂ) (c : ℤ) :
    ∀ (w : List ℕ) (t : Trie), (Trie.ins c w t).den M = t.den M + (c : ℂ) • (w.map M).prod
  | [], t => by
    change (Trie.insNil c t).den M = _
    cases t with
    | nil => simp [Trie.insNil, Trie.den]
    | cst d r =>
      change (intStrict (Int.add c d) fun e => Trie.cst e r).den M = _
      rw [intStrict_eq]
      simp only [Trie.den, List.map_nil, List.prod_nil, show Int.add c d = c + d from rfl]
      push_cast
      module
    | br l ch s => simp [Trie.insNil, Trie.den, add_comm]
  | l :: w, t => by
    have ih := Trie.den_ins M c w
    change (Trie.insCons l (Trie.ins c w) t).den M = _
    induction t with
    | nil =>
      change ((Trie.ins c w .nil).strict fun u => .br l u .nil).den M = _
      rw [Trie.strict_eq]
      simp [Trie.den, ih]
    | cst d r ihr =>
      change ((Trie.insCons l (Trie.ins c w) r).strict fun u => .cst d u).den M = _
      rw [Trie.strict_eq]
      simp only [Trie.den, ihr, add_assoc]
    | br m ch s _ ihs =>
      change (bif Nat.beq l m then (Trie.ins c w ch).strict fun u => .br m u s
        else (Trie.insCons l (Trie.ins c w) s).strict fun u => .br m ch u).den M = _
      cases h : Nat.beq l m
      · rw [Bool.cond_false, Trie.strict_eq]
        simp only [Trie.den, ihs, add_assoc]
      · rw [Bool.cond_true, Trie.strict_eq]
        obtain rfl := Nat.eq_of_beq_eq_true h
        simp only [Trie.den, ih, List.map_cons, List.prod_cons, Matrix.mul_add, Matrix.mul_smul]
        abel

/-! ### Letters -/

/-- The vector of a letter that is not a unit numerator. -/
@[expose] noncomputable def vecL (v : ℕ → Fin 4 → ℂ) (σ : ℕ → Fin 4) (l : ℕ) : Fin 4 → ℂ :=
  if l < 10 then v l else fun ν => (Minkowski.metric (σ l) ν : ℂ)

/-- The matrix of a letter. -/
@[expose] noncomputable def matL (v : ℕ → Fin 4 → ℂ) (σ : ℕ → Fin 4) (l : ℕ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  if l < 10 then slashV (v l) else if l < 20 then 1 - slashV (v (l - 10)) else gamma (σ l)

/-- The matrix of a word. -/
@[expose] noncomputable def prodL (v : ℕ → Fin 4 → ℂ) (σ : ℕ → Fin 4) (w : List ℕ) :
    Matrix (Fin 4) (Fin 4) ℂ := (w.map (matL v σ)).prod

variable (v : ℕ → Fin 4 → ℂ)

theorem prodL_append (σ : ℕ → Fin 4) (a b : List ℕ) :
    prodL v σ (a ++ b) = prodL v σ a * prodL v σ b := by simp [prodL]

theorem prodL_cons (σ : ℕ → Fin 4) (a : ℕ) (b : List ℕ) :
    prodL v σ (a :: b) = matL v σ a * prodL v σ b := by simp [prodL]

theorem prodL_nil (σ : ℕ → Fin 4) : prodL v σ [] = 1 := rfl

/-- The letter is a slash or a gamma matrix. -/
@[expose] def IsVec (l : ℕ) : Prop := l < 10 ∨ 20 ≤ l

theorem matL_of_isVec (σ : ℕ → Fin 4) {l : ℕ} (h : IsVec l) :
    matL v σ l = slashV (vecL v σ l) := by
  rcases h with h | h
  · simp [matL, vecL, h]
  · simp only [matL, vecL, show ¬ l < 10 by omega, show ¬ l < 20 by omega, ite_false]
    exact gamma_eq_slashV _

theorem prodL_of_isVec (σ : ℕ → Fin 4) {w : List ℕ} (h : ∀ l ∈ w, IsVec l) :
    prodL v σ w = slashProd (w.map (vecL v σ)) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [prodL_cons, matL_of_isVec v σ (h l (by simp)), ih fun m hm => h m (by simp [hm])]
    rfl

theorem prodL_update (σ : ℕ → Fin 4) {m : ℕ} (x : Fin 4) {w : List ℕ} (h : m ∉ w) :
    prodL v (Function.update σ m x) w = prodL v σ w := by
  unfold prodL
  congr 1
  refine List.map_congr_left fun l hl => ?_
  have : l ≠ m := fun e => h (e ▸ hl)
  simp [matL, Function.update_of_ne this]

/-! ### Sums over index values -/

/-- The sum over the values of the indices in the list, with the signs of the metric. -/
@[expose] noncomputable def sumI : List ℕ → ((ℕ → Fin 4) → ℂ) → (ℕ → Fin 4) → ℂ
  | [], F => F
  | m :: ms, F => sumI ms fun σ => ∑ x : Fin 4, sdTraceMetricSign x * F (Function.update σ m x)

theorem sumI_add (ms : List ℕ) (F G : (ℕ → Fin 4) → ℂ) (σ : ℕ → Fin 4) :
    sumI ms (fun σ => F σ + G σ) σ = sumI ms F σ + sumI ms G σ := by
  induction ms generalizing F G with
  | nil => rfl
  | cons m ms ih => simp only [sumI, mul_add, Finset.sum_add_distrib, ih]

theorem sumI_mul (ms : List ℕ) (c : ℂ) (F : (ℕ → Fin 4) → ℂ) (σ : ℕ → Fin 4) :
    sumI ms (fun σ => c * F σ) σ = c * sumI ms F σ := by
  induction ms generalizing F with
  | nil => rfl
  | cons m ms ih =>
    simp only [sumI, ← ih, Finset.mul_sum]
    congr 1
    funext σ
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- A family of matrices, traced and summed. -/
@[expose] noncomputable def trI (ms : List ℕ) (σ : ℕ → Fin 4)
    (A : (ℕ → Fin 4) → Matrix (Fin 4) (Fin 4) ℂ) : ℂ := sumI ms (fun σ => (A σ).trace) σ

theorem trI_add (ms : List ℕ) (σ : ℕ → Fin 4) (A B : (ℕ → Fin 4) → Matrix (Fin 4) (Fin 4) ℂ) :
    trI ms σ (fun σ => A σ + B σ) = trI ms σ A + trI ms σ B := by
  simp only [trI, Matrix.trace_add, sumI_add]

theorem trI_smul (ms : List ℕ) (σ : ℕ → Fin 4) (c : ℂ)
    (A : (ℕ → Fin 4) → Matrix (Fin 4) (Fin 4) ℂ) :
    trI ms σ (fun σ => c • A σ) = c * trI ms σ A := by
  simp only [trI, Matrix.trace_smul, smul_eq_mul, sumI_mul]

/-! ### The contraction step -/

theorem rApp_eq {α : Type*} (l m : List α) : rApp l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih => change a :: rApp l m = _; rw [ih]; rfl

theorem revApp_eq (l m : List ℕ) : revApp l m = l.reverse ++ m := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => change revApp l (a :: m) = _; rw [ih]; simp

theorem splitK_eq {m : ℕ} {w : List ℕ} (h : m ∈ w) : ∃ A B, w = A ++ m :: B ∧ m ∉ A ∧
    ∀ {β : Type} (k : List ℕ → List ℕ → β), splitK m w k = k A B := by
  induction w with
  | nil => simp at h
  | cons l t ih =>
    have e : ∀ {β : Type} (k : List ℕ → List ℕ → β), splitK m (l :: t) k =
      bif Nat.beq l m then k [] t else splitK m t fun a b => k (l :: a) b := fun _ => rfl
    cases hb : Nat.beq l m
    · have hne : l ≠ m := fun h => by simp [h] at hb
      obtain ⟨A, B, rfl, hA, hk⟩ := ih ((List.mem_cons.1 h).resolve_left (Ne.symm hne))
      refine ⟨l :: A, B, rfl, by simp [hA, Ne.symm hne], fun k => ?_⟩
      rw [e, hb, Bool.cond_false, hk]
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      exact ⟨[], t, rfl, by simp, fun k => by rw [e, hb, Bool.cond_true]⟩

/-- The property of the continuation used in the contraction step. -/
@[expose] def GoodK (T : Trie → ℂ) (ms : List ℕ) (σ : ℕ → Fin 4)
    (k : ℤ → List ℕ → Trie → Trie) : Prop :=
  ∀ c w t, (∀ m ∈ ms, w.count m = 2) →
    T (k c w t) = T t + c * trI ms σ fun σ => prodL v σ w

variable {v} {T : Trie → ℂ} {ms : List ℕ} {σ : ℕ → Fin 4} {k : ℤ → List ℕ → Trie → Trie}

theorem expand1_spec (hk : GoodK v T ms σ k) (hms : ∀ m ∈ ms, 20 ≤ m) (R : List ℕ) {a : ℕ}
    (ha : IsVec a) : ∀ (S y : List ℕ) (b : Bool) (c : ℤ) (t : Trie), (∀ l ∈ y, IsVec l) →
    (b = true ↔ Odd y.length) →
    (∀ m ∈ ms, (a :: y).count m + S.count m + R.count m = 2) →
    T (expand1 k R a S y b c t) = T t + c * trI ms σ fun σ =>
      contr (matL v σ a * prodL v σ y.reverse * prodL v σ S) * prodL v σ R
  | [], y, b, c, t, hy, hb, hc => by
    have hv : ∀ σ, prodL v σ y.reverse = slashProd (y.reverse.map (vecL v σ)) := fun σ =>
      prodL_of_isVec v σ fun l hl => hy l (by simpa using hl)
    have hv' : ∀ σ, prodL v σ y = slashProd (y.map (vecL v σ)) := fun σ =>
      prodL_of_isVec v σ hy
    cases b with
    | true =>
      have ho : Odd y.length := hb.1 rfl
      change T ((k (Int.mul (-2) c) (a :: rApp y R) t).strict
        (k (Int.mul (-2) c) (revApp y (a :: R)))) = _
      rw [Trie.strict_eq, rApp_eq, revApp_eq, hk, hk]
      · have e : (fun σ => contr (matL v σ a * prodL v σ y.reverse * prodL v σ []) *
            prodL v σ R) = fun σ => (-2 : ℂ) • (prodL v σ (a :: (y ++ R)) +
              prodL v σ (y.reverse ++ a :: R)) := by
          funext σ
          rw [prodL_nil, Matrix.mul_one, hv, matL_of_isVec v σ ha, contr_even _ _ (by simpa)]
          simp only [prodL_cons, prodL_append, hv, hv', matL_of_isVec v σ ha,
            ← List.map_reverse, List.reverse_reverse, Matrix.smul_mul, Matrix.add_mul,
            Matrix.mul_assoc]
        rw [e, trI_smul, trI_add, show Int.mul (-2) c = -2 * c from rfl]
        push_cast
        ring
      · intro m hm
        have := hc m hm
        simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢
        omega
      · intro m hm
        have := hc m hm
        simp only [List.count_cons, List.count_append, List.count_nil, List.count_reverse]
          at this ⊢
        omega
    | false =>
      have ho : ¬ Odd y.length := fun h => by simpa using hb.2 h
      change T (k (Int.mul 2 c) (rApp y (a :: R)) t) = _
      rw [rApp_eq, hk]
      · have e : (fun σ => contr (matL v σ a * prodL v σ y.reverse * prodL v σ []) *
            prodL v σ R) = fun σ => (2 : ℂ) • prodL v σ (y ++ a :: R) := by
          funext σ
          have h1 : slashV (vecL v σ a) * slashProd (y.reverse.map (vecL v σ)) =
            slashProd (vecL v σ a :: y.reverse.map (vecL v σ)) := rfl
          rw [prodL_nil, Matrix.mul_one, hv, matL_of_isVec v σ ha, h1, contr_odd]
          · simp [prodL_cons, prodL_append, hv', matL_of_isVec v σ ha, slashProd_append,
              slashProd, Matrix.mul_assoc]
          · simpa [Nat.odd_add_one] using ho
        rw [e, trI_smul, show Int.mul 2 c = 2 * c from rfl]
        push_cast
        ring
      · intro m hm
        have := hc m hm
        simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢
        omega
  | l :: S, y, b, c, t, hy, hb, hc => by
    have ih := expand1_spec hk hms R ha S
    have hb' : (!b) = true ↔ Odd (y.length + 1) := by
      rw [Nat.odd_add_one, ← hb]; simp
    -- a letter that is a vector moves to the prefix
    have key : IsVec l → T (expand1 k R a S (l :: y) (!b) c t) = T t + c * trI ms σ fun σ =>
        contr (matL v σ a * prodL v σ y.reverse * prodL v σ (l :: S)) * prodL v σ R := by
      intro hl
      rw [ih (l :: y) (!b) c t (by simpa [hl] using hy) hb']
      · simp only [List.reverse_cons, prodL_append, prodL_cons, prodL_nil, Matrix.mul_one,
          Matrix.mul_assoc]
      · intro m hm
        have := hc m hm
        simp only [List.count_cons] at this ⊢
        omega
    change T (bif Nat.blt l 10 then expand1 k R a S (l :: y) (!b) c t else
      bif Nat.blt l 20 then (expand1 k R a S y b c t).strict
        (expand1 k R a S (Nat.sub l 10 :: y) (!b) (Int.neg c))
      else expand1 k R a S (l :: y) (!b) c t) = _
    cases h1 : Nat.blt l 10
    · have h1' : ¬ l < 10 := fun h => by simp [blt_iff.2 h] at h1
      cases h2 : Nat.blt l 20
      · have h2' : ¬ l < 20 := fun h => by simp [blt_iff.2 h] at h2
        exact key (Or.inr (by omega))
      · have h2' : l < 20 := blt_iff.1 h2
        rw [Bool.cond_false, Bool.cond_true, Trie.strict_eq,
          ih (Nat.sub l 10 :: y) (!b) (Int.neg c) _ ?_ hb', ih y b c t hy hb]
        · have hm : ∀ σ, matL v σ l = 1 - matL v σ (Nat.sub l 10) := fun σ => by
            have : Nat.sub l 10 < 10 := by change l - 10 < 10; omega
            simp only [matL, h1', h2', this, ite_true, ite_false]; rfl
          have e : (fun σ => contr (matL v σ a * prodL v σ y.reverse * prodL v σ (l :: S)) *
              prodL v σ R) = fun σ =>
              contr (matL v σ a * prodL v σ y.reverse * prodL v σ S) * prodL v σ R +
              (-1 : ℂ) • (contr (matL v σ a * prodL v σ (Nat.sub l 10 :: y).reverse *
                prodL v σ S) * prodL v σ R) := by
            funext σ
            have h3 : matL v σ a * prodL v σ y.reverse * prodL v σ (l :: S) =
                matL v σ a * prodL v σ y.reverse * prodL v σ S + (-1 : ℂ) •
                (matL v σ a * prodL v σ (Nat.sub l 10 :: y).reverse * prodL v σ S) := by
              rw [prodL_cons, hm, List.reverse_cons, prodL_append, prodL_cons, prodL_nil]
              rw [neg_one_smul]
              noncomm_ring
            rw [h3, contr_add, contr_smul, Matrix.add_mul, Matrix.smul_mul]
          rw [e, trI_add, trI_smul, show Int.neg c = -c from rfl]
          push_cast
          ring
        · intro m hm
          have := hc m hm
          have := hms m hm
          simp only [List.count_cons, beq_iff_eq] at *
          have : l ≠ m := by omega
          simp_all
        · intro m hm
          have := hc m hm
          have := hms m hm
          have h5 : Nat.sub l 10 ≠ m := by change l - 10 ≠ m; omega
          have h6 : l ≠ m := by omega
          simp only [List.count_cons, beq_iff_eq, h5, h6, ite_false] at *
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · left; change l - 10 < 10; omega
          · exact hy x hx
    · exact key (Or.inl (blt_iff.1 h1))

theorem expand0_spec (hk : GoodK v T ms σ k) (hms : ∀ m ∈ ms, 20 ≤ m) (R : List ℕ) :
    ∀ (S : List ℕ) (c : ℤ) (t : Trie), (∀ m ∈ ms, S.count m + R.count m = 2) →
    T (expand0 k R S c t) = T t + c * trI ms σ fun σ =>
      contr (prodL v σ S) * prodL v σ R
  | [], c, t, hc => by
    change T (k (Int.mul (-4) c) R t) = _
    rw [hk _ _ _ fun m hm => by simpa using hc m hm]
    simp only [prodL_nil, contr_one, Matrix.smul_mul, Matrix.one_mul, trI_smul,
      show Int.mul (-4) c = -4 * c from rfl]
    push_cast
    ring
  | l :: S, c, t, hc => by
    have key : IsVec l → T (expand1 k R l S [] false c t) = T t + c * trI ms σ fun σ =>
        contr (prodL v σ (l :: S)) * prodL v σ R := by
      intro hl
      rw [expand1_spec hk hms R hl S [] false c t (by simp) (by simp)]
      · simp only [List.reverse_nil, prodL_nil, Matrix.mul_one, prodL_cons]
      · intro m hm
        have := hc m hm
        simp only [List.count_cons, List.count_nil] at this ⊢
        omega
    change T (bif Nat.blt l 10 then expand1 k R l S [] false c t else
      bif Nat.blt l 20 then
        (expand0 k R S c t).strict (expand1 k R (Nat.sub l 10) S [] false (Int.neg c))
      else expand1 k R l S [] false c t) = _
    cases h1 : Nat.blt l 10
    · have h1' : ¬ l < 10 := fun h => by simp [blt_iff.2 h] at h1
      cases h2 : Nat.blt l 20
      · have h2' : ¬ l < 20 := fun h => by simp [blt_iff.2 h] at h2
        exact key (Or.inr (by omega))
      · have h2' : l < 20 := blt_iff.1 h2
        have h7 : Nat.sub l 10 < 10 := by change l - 10 < 10; omega
        have hcS : ∀ m ∈ ms, S.count m + R.count m = 2 := by
          intro m hm
          have := hc m hm
          have := hms m hm
          have h6 : l ≠ m := by omega
          simp only [List.count_cons, beq_iff_eq, h6, ite_false] at *
          omega
        rw [Bool.cond_false, Bool.cond_true, Trie.strict_eq,
          expand1_spec hk hms R (Or.inl h7) S [] false (Int.neg c) _ (by simp) (by simp),
          expand0_spec hk hms R S c t hcS]
        · have e : (fun σ => contr (prodL v σ (l :: S)) * prodL v σ R) = fun σ =>
              contr (prodL v σ S) * prodL v σ R +
              (-1 : ℂ) • (contr (matL v σ (Nat.sub l 10) * prodL v σ ([] : List ℕ).reverse *
                prodL v σ S) * prodL v σ R) := by
            funext σ
            have hm : matL v σ l = 1 - matL v σ (Nat.sub l 10) := by
              simp only [matL, h1', h2', h7, ite_true, ite_false]; rfl
            have h3 : prodL v σ (l :: S) = prodL v σ S + (-1 : ℂ) •
                (matL v σ (Nat.sub l 10) * prodL v σ ([] : List ℕ).reverse * prodL v σ S) := by
              rw [prodL_cons, hm, List.reverse_nil, prodL_nil]
              rw [neg_one_smul]
              noncomm_ring
            rw [h3, contr_add, contr_smul, Matrix.add_mul, Matrix.smul_mul]
          rw [e, trI_add, trI_smul, show Int.neg c = -c from rfl]
          push_cast
          ring
        · intro m hm
          have := hcS m hm
          have := hms m hm
          have h5 : Nat.sub l 10 ≠ m := by change l - 10 ≠ m; omega
          simp only [List.count_cons, List.count_nil, beq_iff_eq, h5, ite_false]
          omega
    · exact key (Or.inl (blt_iff.1 h1))

variable (v)

/-- The sum over the values of an index is the contraction of the word around it. -/
theorem sum_index (σ : ℕ → Fin 4) {m : ℕ} (hm : 20 ≤ m) {A S B : List ℕ} (hA : m ∉ A)
    (hS : m ∉ S) (hB : m ∉ B) :
    ∑ x : Fin 4, sdTraceMetricSign x *
      (prodL v (Function.update σ m x) (A ++ m :: (S ++ m :: B))).trace =
      (contr (prodL v σ S) * prodL v σ (B ++ A)).trace := by
  have hmat : ∀ x, matL v (Function.update σ m x) m = gamma x := fun x => by
    simp [matL, show ¬ m < 10 by omega, show ¬ m < 20 by omega]
  simp only [prodL_append, prodL_cons, hmat, prodL_update v σ _ hA, prodL_update v σ _ hS,
    prodL_update v σ _ hB, contr, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Soundness of the contraction.** -/
theorem trace_run (σ : ℕ → Fin 4) : ∀ (ms : List ℕ), ms.Nodup → (∀ m ∈ ms, 20 ≤ m) →
    GoodK v (fun t => (t.den (matL v σ)).trace) ms σ (run ms)
  | [], _, _ => fun c w t _ => by
    change ((Trie.ins c w t).den (matL v σ)).trace = _
    rw [Trie.den_ins, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rfl
  | m :: ms, hn, h20 => fun c w t hw => by
    have ih := trace_run σ ms (List.nodup_cons.1 hn).2 fun x hx => h20 x (by simp [hx])
    have hms : ∀ x ∈ ms, 20 ≤ x := fun x hx => h20 x (by simp [hx])
    have hm2 := hw m (by simp)
    have hmem : m ∈ w := List.count_pos_iff.1 (by omega)
    obtain ⟨A, w', rfl, hA, hk1⟩ := splitK_eq hmem
    have hA0 := List.count_eq_zero.2 hA
    simp only [List.count_append, List.count_cons_self] at hm2
    have hmem' : m ∈ w' := List.count_pos_iff.1 (by omega)
    obtain ⟨S, B, rfl, hS, hk2⟩ := splitK_eq hmem'
    have hS0 := List.count_eq_zero.2 hS
    simp only [List.count_append, List.count_cons_self] at hm2
    have hB : m ∉ B := List.count_eq_zero.1 (by omega)
    have hc : ∀ x ∈ ms, S.count x + (B ++ A).count x = 2 := by
      intro x hx
      have h1 := hw x (by simp [hx])
      have h2 : m ≠ x := fun e => (List.nodup_cons.1 hn).1 (e ▸ hx)
      simp only [List.count_append, List.count_cons, beq_iff_eq, h2, ite_false] at h1 ⊢
      omega
    have e : trI (m :: ms) σ (fun σ => prodL v σ (A ++ m :: (S ++ m :: B))) =
        trI ms σ fun σ => contr (prodL v σ S) * prodL v σ (B ++ A) := by
      simp only [trI, sumI, sum_index v _ (h20 m (by simp)) hA hS hB]
    have e' : (fun σ => (contr (prodL v σ (B ++ A)) * prodL v σ S).trace) =
        fun σ => (contr (prodL v σ S) * prodL v σ (B ++ A)).trace := by
      funext σ
      simp only [contr, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    change ((splitK m (A ++ m :: (S ++ m :: B)) fun A w' => splitK m w' fun S B =>
      bif Nat.blt (score (rApp B A)) (score S) then expand0 (run ms) S (rApp B A) c t
      else expand0 (run ms) (rApp B A) S c t).den (matL v σ)).trace = _
    rw [hk1, hk2, rApp_eq, e]
    cases Nat.blt (score (B ++ A)) (score S)
    · exact expand0_spec ih hms (B ++ A) S c t hc
    · refine (expand0_spec ih hms S (B ++ A) c t fun x hx => by
        rw [add_comm]; exact hc x hx).trans ?_
      simp only [trI, e']

/-- The value of a job. -/
@[expose] noncomputable def Job.val (J : Job) : ℂ :=
  (J.2.map fun x => (x.1 : ℂ) * sumI J.1 (fun σ => (prodL v σ x.2).trace) fun _ => 0).sum

/-- The indices of a job are distinct, and each of its words contains each of them twice. -/
@[expose] def Job.ok (J : Job) : Bool :=
  decide J.1.Nodup && J.1.all (fun m => decide (20 ≤ m)) &&
    J.2.all fun x => J.1.all fun m => decide (x.2.count m = 2)

theorem trace_runJob (J : Job) (h : J.ok = true) :
    ((runJob J).den (matL v fun _ => 0)).trace = J.val v := by
  obtain ⟨ms, l⟩ := J
  simp only [Job.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, h20⟩, hc⟩ := h
  induction l with
  | nil => simp [runJob, Trie.den, Job.val]
  | cons x l ih =>
    change (((runJob (ms, l)).strict (run ms x.1 x.2)).den _).trace = _
    rw [Trie.strict_eq]
    refine (trace_run v (fun _ => 0) ms hn h20 x.1 x.2 _ (hc x (by simp))).trans ?_
    beta_reduce
    rw [ih fun y hy => hc y (by simp [hy])]
    simp only [Job.val, List.map_cons, List.sum_cons, trI]
    ring

end QED.ThreeLoopE.SetETrace.Check
