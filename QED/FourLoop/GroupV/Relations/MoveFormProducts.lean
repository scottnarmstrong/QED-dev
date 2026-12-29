/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveTestWords

/-!
# Move Form Products

Computes the effect of multiplication by a term or form on the packed polynomial.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

/-- Reads the monomial key of a form term. -/
def stepKey (u : Ft) : ℕ := u.kc.1 / 18446744073709551616
/-- Returns the absolute value of a form term’s coefficient. -/
def gain (u : Ft) : ℕ := u.kc.2.natAbs
/-- Sums the absolute coefficients of the terms of a form. -/
def formMass (f : List Ft) : ℕ := (f.map gain).sum
/-- Asserts that the key field of a form term is aligned above its coefficient bits. -/
def Aligned (u : Ft) : Prop := u.kc.1 = stepKey u * 18446744073709551616

/-- Multiplies a packed term by a form term. -/
def scaleWord (u : Ft) (x : ℕ) : ℕ :=
  match u with
  | .p _ m => word (wordKey x + stepKey u) ((m + 1) * wordPos x) ((m + 1) * wordNeg x)
  | .n _ m => word (wordKey x + stepKey u) ((m + 1) * wordNeg x) ((m + 1) * wordPos x)

private theorem gain_p (k m : ℕ) : gain (.p k m) = m + 1 := by
  change Int.natAbs ((m : ℤ) + 1) = m + 1
  rw [← Nat.cast_succ]
  rfl

private theorem gain_n (k m : ℕ) : gain (.n k m) = m + 1 := by
  change Int.natAbs (-((m : ℤ) + 1)) = m + 1
  rw [Int.natAbs_neg, ← Nat.cast_succ]
  rfl

private theorem scale_digits {u : Ft} {x : ℕ} (h : gain u * wordMass x < 4294967296) :
    wordKey (scaleWord u x) = wordKey x + stepKey u ∧
    wordMass (scaleWord u x) = gain u * wordMass x ∧
    wordCoeff (scaleWord u x) = u.kc.2 * wordCoeff x := by
  have hp := (Nat.mul_le_mul_left (gain u) (Nat.le_add_right (wordPos x) (wordNeg x))).trans_lt h
  have hn := (Nat.mul_le_mul_left (gain u) (Nat.le_add_left (wordNeg x) (wordPos x))).trans_lt h
  cases u with
  | p k m =>
    rw [gain_p] at hp hn ⊢
    obtain ⟨hk, hp', hn'⟩ := word_digits (wordKey x + stepKey (.p k m)) _ _ hp hn
    refine ⟨hk, ?_, ?_⟩
    · simp only [scaleWord, wordMass, hp', hn', Nat.mul_add]
    · simp only [scaleWord, wordCoeff, hp', hn', Ft.kc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  | n k m =>
    rw [gain_n] at hp hn ⊢
    obtain ⟨hk, hp', hn'⟩ := word_digits (wordKey x + stepKey (.n k m)) _ _ hn hp
    refine ⟨hk, ?_, ?_⟩
    · simp only [scaleWord, wordMass, hp', hn', Nat.mul_add]
      omega
    · simp only [scaleWord, wordCoeff, hp', hn', Ft.kc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

private theorem mul1_p_zero (k : ℕ) (l : List ℕ) :
    mul1 (.p k 0) l = l.map fun x => x + k := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (x + k) :: mul1 (.p k 0) l = _
    rw [ih, List.map_cons]

private theorem mul1_p_succ (k m : ℕ) (l : List ℕ) :
    mul1 (.p k (m + 1)) l = l.map fun x => x + k + (x &&& 0xffffffffffffffff) * (m + 1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (x + k + (x &&& 0xffffffffffffffff) * (m + 1)) :: mul1 (.p k (m + 1)) l = _
    rw [ih, List.map_cons]

private theorem mul1_n (k m : ℕ) (l : List ℕ) :
    mul1 (.n k m) l = l.map fun x =>
      ((x >>> 64) <<< 64) + k + (((x &&& 0xffffffff) <<< 32) + ((x &&& 0xffffffffffffffff) >>> 32))
        * (m + 1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ((((x >>> 64) <<< 64) + k +
      (((x &&& 0xffffffff) <<< 32) + ((x &&& 0xffffffffffffffff) >>> 32)) * (m + 1)) ::
        mul1 (.n k m) l) = _
    rw [ih, List.map_cons]

private theorem mul1_map (u : Ft) (l : List ℕ) (hu : Aligned u) :
    mul1 u l = l.map (scaleWord u) := by
  have hword (x : ℕ) := word_parts x
  cases u with
  | p k m =>
    change k = stepKey (.p k m) * 18446744073709551616 at hu
    cases m with
    | zero =>
      rw [mul1_p_zero]
      apply List.map_congr_left
      intro x _
      change x + k = word (wordKey x + stepKey (.p k 0)) (1 * wordPos x) (1 * wordNeg x)
      have hx := hword x
      simp only [one_mul, word, add_mul] at hx ⊢
      omega
    | succ m =>
      rw [mul1_p_succ]
      apply List.map_congr_left
      intro x _
      rw [word_low]
      change x + k + (wordPos x * 4294967296 + wordNeg x) * (m + 1) =
        word (wordKey x + stepKey (.p k (m + 1))) ((m + 1 + 1) * wordPos x)
        ((m + 1 + 1) * wordNeg x)
      calc
        _ = word (wordKey x) (wordPos x) (wordNeg x) +
            stepKey (.p k (m + 1)) * 18446744073709551616 +
              (wordPos x * 4294967296 + wordNeg x) * (m + 1) := by
                rw [word_parts, ← hu]
        _ = _ := by unfold word; ring
  | n k m =>
    change k = stepKey (.n k m) * 18446744073709551616 at hu
    rw [mul1_n]
    apply List.map_congr_left
    intro x _
    rw [word_key_bits, word_neg_bits, word_pos_bits, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    change wordKey x * 18446744073709551616 + k +
      (wordNeg x * 4294967296 + wordPos x) * (m + 1) = _
    conv_lhs => rw [hu]
    unfold scaleWord word
    ring

private theorem mul1_correct {R : Type*} [Ring R] (P : ℕ → Prop) (F : ℕ → R) (u : Ft)
    (l : List ℕ) (hu : Aligned u) (hb : gain u * mass l < 4294967296)
    (hk : GoodKeys (fun k => P (k + stepKey u)) l) :
    mass (mul1 u l) = gain u * mass l ∧
    wordSum (mul1 u l) F = (u.kc.2 : R) * wordSum l (fun k => F (k + stepKey u)) ∧
    GoodKeys P (mul1 u l) := by
  rw [mul1_map _ _ hu]
  induction l with
  | nil => simp [GoodKeys]
  | cons x l ih =>
    have hx : gain u * wordMass x < 4294967296 :=
      (Nat.mul_le_mul_left _ (wordMass_le (List.mem_cons_self (a := x) (l := l)))).trans_lt hb
    obtain ⟨hkey, hmass, hcoeff⟩ := scale_digits hx
    rw [goodKeys_cons] at hk
    simp only [mass_cons, Nat.mul_add] at hb
    obtain ⟨hm, hs, hg⟩ := ih (by omega) hk.2
    simp only [List.map_cons, mass_cons, wordSum_cons, goodKeys_cons, hkey, hmass, hcoeff, hm,
      hs, Int.cast_mul, mul_add, mul_assoc]
    exact ⟨True.intro, True.intro, hk.1, hg⟩

private theorem mulT_cons (u : Ft) (f : List Ft) (l : List ℕ) :
    mulT (u :: f) l = mrg (mul1 u l) (mulT f l) := by
  cases f with
  | nil =>
    change mul1 u l = mrg (mul1 u l) []
    cases mul1 u l <;> rfl
  | cons => rfl

/-- Shows that packed multiplication by a form multiplies the polynomial evaluation. -/
theorem mulT_correct {R : Type*} [Ring R] (P : ℕ → Prop) (F : ℕ → R) (f : List Ft)
    (l : List ℕ) (hu : ∀ u ∈ f, Aligned u) (hb : formMass f * mass l < 4294967296)
    (hk : ∀ u ∈ f, GoodKeys (fun k => P (k + stepKey u)) l) :
    mass (mulT f l) = formMass f * mass l ∧
    wordSum (mulT f l) F =
      (f.map fun u => (u.kc.2 : R) * wordSum l (fun k => F (k + stepKey u))).sum ∧
    GoodKeys P (mulT f l) := by
  induction f with
  | nil => simp [mulT, formMass, GoodKeys]
  | cons u f ih =>
    have hf : formMass (u :: f) * mass l = gain u * mass l + formMass f * mass l :=
      Nat.add_mul _ _ _
    rw [hf] at hb ⊢
    obtain ⟨hm, hs, hg⟩ := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv)) (by omega)
      (fun v hv => hk v (List.mem_cons_of_mem _ hv))
    obtain ⟨hm', hs', hg'⟩ := mul1_correct P F u l (hu u List.mem_cons_self) (by omega)
      (hk u List.mem_cons_self)
    rw [mulT_cons]
    obtain ⟨hmm, hss, hgg⟩ := mrg_correct P F _ _ (by rw [hm', hm]; exact hb) hg' hg
    simp only [hmm, hss, hm, hm', hs, hs', List.map_cons, List.sum_cons, hgg, and_self]

end QED.FourLoop.GroupV.Relations.MoveTestProof
