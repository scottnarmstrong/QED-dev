/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Matrix

/-!
# Another name for an open index

The last two of the six indices are the indices `X = 4` and `Y = 5` of the projector. The same
state may be used with the index `X` and with the index `Y`.

* `moveT`: the code in which the index `p` has the name `q`, for `{p, q} = {4, 5}`;
* `Fits.val_moveT`: its matrix is the matrix of the old code at `β p = β q`.
-/

@[expose] public section

open Finset QED.FourLoop.TraceBlade
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace

/-- The code `c` in which the open index `p` has the name `q`. -/
def moveC (p q c : ℕ) : ℕ :=
  if c.testBit (5 + p) then c + 2 ^ (5 + q) - 2 ^ (5 + p)
  else if dig p c ≤ 5 then c + dig p c * 2 ^ (11 + 4 * q) - dig p c * 2 ^ (11 + 4 * p)
  else c + (dig p c * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * (dig p c - 8))) -
    (dig p c * 2 ^ (11 + 4 * p) + (8 + p) * 2 ^ (11 + 4 * (dig p c - 8)))

/-- One code after the change of the name. -/
noncomputable def moveT {C : Type*} [CommRing C] (p q c : ℕ) : State C := .single (moveC p q c) 1

/-- The two names. -/
def Names (p q : ℕ) : Prop := (p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 4)

/-- No letter stands behind the last two places. -/
theorem pas_last {b p q : ℕ} (h : Names p q) (hb : b.testBit (5 + q) = false) :
    pas false b (5 + p) = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h : b.testBit 10 = false := hb
    have e : List.range' (5 + 4 + 1) (10 - (5 + 4)) = [10] := by decide
    rw [pas, ite_eq_right Bool.false_ne_true, up, e, List.filter_cons, h]
    rfl
  · rfl

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D}
  {ι : R} {P : ℕ → Fin D → R} {β : ℕ → Fin D} {O : Finset ℕ} {b : ℕ} {t : ℕ → ℕ}

/-- One digit more is one factor more. -/
theorem fitVal_update [Invertible (2 : R)] {q : ℕ} (hq : q < 6) (h0 : t q = 0) (x : ℕ) :
    fitVal G ι P β b (Function.update t q x) = tagv ι P β q x • fitVal G ι P β b t := by
  rw [fitVal, fitVal, tags_update hq h0, smul_smul, mul_comm]

section Move

variable (h : Fits O b t) {p q : ℕ} (hpq : Names p q) (hp : p ∈ O) (hq : q ∉ O)
include h hpq hp hq

/-- The new digits. -/
private theorem fits_move : ∃ b' t', Fits (insert q (O.erase p)) b' t' ∧
    moveC p q (enc b t) = enc b' t' ∧
    ((b.testBit (5 + p) = true ∧ t p = 0 ∧ b' = b - 2 ^ (5 + p) + 2 ^ (5 + q) ∧ t' = t) ∨
      (∃ i < 5, b.testBit (5 + p) = false ∧ t p = i + 1 ∧ b' = b ∧
        t' = Function.update (Function.update t p 0) q (i + 1)) ∨
      ∃ r < 6, r ≠ p ∧ r ≠ q ∧ b.testBit (5 + p) = false ∧ t p = 8 + r ∧ t r = 8 + p ∧ b' = b ∧
        t' = Function.update (Function.update (Function.update (Function.update t p 0) r 0) q
          (8 + r)) r (8 + q)) := by
  have hp6 : p < 6 := by rcases hpq with h | h <;> omega
  have hq6 : q < 6 := by rcases hpq with h | h <;> omega
  have hne : p ≠ q := by rcases hpq with h | h <;> omega
  obtain ⟨hqb, hqt⟩ := h.of_notMem hq6 hq
  rw [moveC, testBit_enc h.lt (by omega), dig_enc h.lt h.dig_lt hp6]
  rcases h.cases hp6 hp with ⟨h1, h2⟩ | ⟨h1, ⟨i, hi, h2⟩ | ⟨r, hr, hrp, hrO, h2, h3⟩⟩
  · have h4 := (h.close_bit hp6 h1).open_bit hq6 fun e => hq (mem_of_mem_erase e)
    refine ⟨_, _, h4, ?_, .inl ⟨h1, h2, rfl, rfl⟩⟩
    rw [ite_eq_left h1, enc_add, enc_sub (two_pow_le h1),
      Nat.sub_add_comm ((two_pow_le h1).trans (Nat.le_add_right _ _) : _ ≤ enc b t)]
  · have h4 := h.close_gen hp6 hi h2
    have hq0 : Function.update t p 0 q = 0 := by rw [Function.update_of_ne hne.symm, hqt]
    have h7 : enc b t = enc b (Function.update t p 0) + (i + 1) * 2 ^ (11 + 4 * p) := by
      rw [← enc_update hp6 (Function.update_self p 0 t), Function.update_idem, ← h2,
        Function.update_eq_self]
    refine ⟨b, _, ⟨h.lt, ?_⟩, ?_, .inr (.inl ⟨i, hi, h1, h2, rfl, rfl⟩)⟩
    · intro s hs
      have h5 := h4.slot s hs
      have h6 := h4.slot q hq6
      rw [Slot] at h5 h6 ⊢
      simp only [Function.update_apply, mem_insert, mem_erase] at h5 h6 ⊢
      by_cases e : s = q
      · subst e
        simp only [ite_true, true_or, not_true, false_and, true_and, hqb]
        omega
      · simp only [e, false_or, ite_false] at h5 ⊢
        rcases h5 with h5 | h5 | h5 | h5
        · exact .inl h5
        · exact .inr (.inl h5)
        · exact .inr (.inr (.inl h5))
        · refine .inr (.inr (.inr ?_))
          obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h5
          have e8 : (if s = p then 0 else t s) - 8 ≠ q := fun e8 => hq (e8 ▸ e6.2)
          refine ⟨e1, e2, e3, e4, e5, .inr e6, ?_⟩
          rw [ite_eq_right e8]
          exact e7
    · rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true), h2, ite_eq_left (by omega),
        enc_update hq6 hq0, h7]
      omega
  · have hrq : r ≠ q := fun e => hq (e ▸ hrO)
    have h4 := h.close_pair hp6 hr h2
    have hr0 : Function.update (Function.update t p 0) r 0 p = 0 := by
      rw [Function.update_of_ne hrp.symm, Function.update_self]
    have hq0 : Function.update (Function.update t p 0) r 0 q = 0 := by
      rw [Function.update_of_ne hrq.symm, Function.update_of_ne hne.symm, hqt]
    have h7 : t = Function.update (Function.update (Function.update (Function.update t p 0) r 0) p
        (8 + r)) r (8 + p) := by
      funext s
      by_cases e1 : s = r
      · rw [e1, Function.update_self, h3]
      · by_cases e2 : s = p
        · rw [e2, Function.update_of_ne hrp.symm, Function.update_self, h2]
        · simp only [Function.update_of_ne e1, Function.update_of_ne e2]
    have h8 (y x : ℕ) (hy : y ≠ r) : Function.update (Function.update (Function.update t p 0) r 0) y
        x r = 0 := by rw [Function.update_of_ne hy.symm, Function.update_self]
    have h9 : enc b t = enc b (Function.update (Function.update t p 0) r 0) +
        ((8 + r) * 2 ^ (11 + 4 * p) + (8 + p) * 2 ^ (11 + 4 * r)) := by
      conv_lhs => rw [h7]
      rw [enc_update hr (h8 _ _ hrp.symm), enc_update hp6 hr0, add_assoc]
    refine ⟨b, _, ⟨h.lt, ?_⟩, ?_, .inr (.inr ⟨r, hr, hrp, hrq, h1, h2, h3, rfl, rfl⟩)⟩
    · intro s hs
      have h5 := h.slot s hs
      have h6 := h.slot r hr
      rw [Slot] at h5 h6 ⊢
      simp only [Function.update_apply, mem_insert, mem_erase]
      by_cases e1 : s = r
      · subst e1
        simp only [ite_true, hrq, hrp, h3, false_or, ne_eq, not_false_eq_true, hrO, true_and,
          and_self, not_true, false_and, Nat.add_sub_cancel_left, ite_false] at h6 ⊢
        have e3 : ¬q = s := hrq.symm
        simp only [e3, ite_false, true_or]
        have e4 : b.testBit (5 + s) = false := by
          rcases h.cases hr hrO with h | h
          · omega
          · exact h.1
        simp only [e4]
        exact .inr (.inr ⟨trivial, by omega, by omega, not_false, trivial, trivial⟩)
      · by_cases e2 : s = q
        · subst e2
          simp only [e1, ite_false, ite_true, true_or, not_true, false_and, true_and, hqb,
            Nat.add_sub_cancel_left, hrp, hrO, hrq, ne_eq, not_false_eq_true, and_true, or_true]
          omega
        · by_cases e3 : s = p
          · subst e3
            simp [e1, e2, h1]
          · simp only [e1, e2, e3, ite_false, false_or, ne_eq, not_false_eq_true, true_and]
            rcases h5 with h5 | h5 | h5 | h5
            · exact .inl h5
            · exact .inr (.inl h5)
            · exact .inr (.inr (.inl h5))
            · refine .inr (.inr (.inr ?_))
              obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h5
              have g1 : t s - 8 ≠ q := fun e => hq (e ▸ f6)
              have g2 : t s - 8 ≠ p := fun e => by rw [e, h2] at f7; omega
              have g3 : t s - 8 ≠ r := fun e => by rw [e, h3] at f7; omega
              refine ⟨f1, f2, f3, f4, f5, .inr ⟨g2, f6⟩, ?_⟩
              rw [ite_eq_right g3, ite_eq_right g1, ite_eq_right g3, ite_eq_right g2]
              exact f7
    · rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true), h2, ite_eq_right (by omega),
        Nat.add_sub_cancel_left, enc_update hr (h8 _ _ hrq.symm), enc_update hq6 hq0, h9]
      omega

/-- The code with the new name has the indices with the new name. -/
theorem Fits.good_move : Good (insert q (O.erase p)) (moveC p q (enc b t)) := by
  obtain ⟨b', t', h1, h2, _⟩ := fits_move h hpq hp hq
  exact ⟨b', t', h1, h2⟩

variable [Invertible (2 : R)]

/-- **The matrix with the new name.** -/
theorem Fits.val_moveT : stateVal G ι P β (moveT p q (enc b t)) =
    codeVal G ι P (Function.update β p (β q)) (enc b t) := by
  have hp6 : p < 6 := by rcases hpq with h | h <;> omega
  have hq6 : q < 6 := by rcases hpq with h | h <;> omega
  have hne : p ≠ q := by rcases hpq with h | h <;> omega
  obtain ⟨hqb, hqt⟩ := h.of_notMem hq6 hq
  obtain ⟨b', t', h1, h2, h3⟩ := fits_move h hpq hp hq
  rw [moveT, stateVal_single, one_smul, h2, h1.val]
  rcases h3 with ⟨h4, h5, h6, h7⟩ | ⟨i, hi, h4, h5, h6, h7⟩ | ⟨r, hr, hrp, hrq, h4, h5, h8, h6, h7⟩
  · -- a factor of the blade
    have k1 := h.close_bit hp6 h4
    have k3 : (b - 2 ^ (5 + p)).testBit (5 + q) = false := by
      rw [Fits.bits_sub h4, ite_eq_right hne.symm, hqb]
    have k4 : (b - 2 ^ (5 + p) + 2 ^ (5 + q)).testBit (5 + p) = false := by
      rw [testBit_add k3, ite_eq_right (by omega), testBit_sub h4, ite_eq_left rfl]
    have key (β : ℕ → Fin D) {b' p' q' : ℕ} (hn : Names p' q') (e1 : b'.testBit (5 + p') = true)
        (e2 : b'.testBit (5 + q') = false)
        (e3 : ∀ j, j ≠ 5 + p' → (b - 2 ^ (5 + p)).testBit j = b'.testBit j)
        (e4 : (b - 2 ^ (5 + p)).testBit (5 + p') = false) : fitVal G ι P β b' t =
          fitVal G ι P β (b - 2 ^ (5 + p)) t * G.slash (unitV ι (β p')) -
            tags ι P β t • G.blade (sideCut false (unitV ι (β p'))
              (blade (letters ι P β) (b - 2 ^ (5 + p)))) := by
      have hp' : 5 + p' < 11 := by rcases hn with h | h <;> omega
      have e5 := side_blade_slash G false (unitV ι (β p')) (blade (letters ι P β)
        (b - 2 ^ (5 + p)))
      rw [fitVal, blade_eq_side false hp' e1 e4 e3, pas_last hn e2, pow_zero, one_smul,
        letters_idx, fitVal, smul_mul_assoc, ← smul_sub]
      congr 1
      exact eq_sub_of_add_eq e5.symm
    have hn : Names q p := hpq.symm.imp And.symm And.symm
    rw [h.val, h6, h7, key β hn (by rw [testBit_add k3, ite_eq_left rfl]) k4
      (fun j hj => by rw [testBit_add k3, ite_eq_right hj]) k3,
      key (Function.update β p (β q)) hpq h4 hqb
      (fun j hj => by rw [testBit_sub h4, ite_eq_right hj])
      (by rw [testBit_sub h4, ite_eq_left rfl]),
      k1.val_indep hp6 (notMem_erase p O), k1.tags_indep (notMem_erase p O),
      k1.blade_indep hp6 (notMem_erase p O), Function.update_self]
  · -- the component of a generator
    have k1 := h.close_gen hp6 hi h5
    have hq0 : Function.update t p 0 q = 0 := by rw [Function.update_of_ne hne.symm, hqt]
    have k2 : t = Function.update (Function.update t p 0) p (i + 1) := by
      rw [Function.update_idem, ← h5, Function.update_eq_self]
    rw [h.val, h6, h7, fitVal_update hq6 hq0]
    conv_rhs => rw [k2]
    rw [fitVal_update hp6 (Function.update_self p 0 t), k1.val_indep hp6 (notMem_erase p O),
      tagv_gen _ hi, tagv_gen _ hi, Function.update_self]
  · -- a pair
    have k1 := h.close_pair hp6 hr h5
    have k0 : Function.update (Function.update t p 0) r 0 p = 0 := by
      rw [Function.update_of_ne hrp.symm, Function.update_self]
    have hq0 : Function.update (Function.update t p 0) r 0 q = 0 := by
      rw [Function.update_of_ne hrq.symm, Function.update_of_ne hne.symm, hqt]
    have k2 : t = Function.update (Function.update (Function.update (Function.update t p 0) r 0) p
        (8 + r)) r (8 + p) := by
      funext s
      by_cases e1 : s = r
      · rw [e1, Function.update_self, h8]
      · by_cases e2 : s = p
        · rw [e2, Function.update_of_ne hrp.symm, Function.update_self, h5]
        · simp only [Function.update_of_ne e1, Function.update_of_ne e2]
    have k3 (y x : ℕ) (hy : y ≠ r) : Function.update (Function.update (Function.update t p 0) r 0) y
        x r = 0 := by rw [Function.update_of_ne hy.symm, Function.update_self]
    rw [h.val, h6, h7, fitVal_update hr (k3 _ _ hrq.symm), fitVal_update hq6 hq0]
    conv_rhs => rw [k2]
    rw [fitVal_update hr (k3 _ _ hrp.symm), fitVal_update hp6 k0,
      k1.val_indep hp6 fun e => notMem_erase p O (mem_of_mem_erase e)]
    simp only [tagv_pair, Function.update_self, Function.update_of_ne hrp]

end Move

end QED.FourLoop.LineTrace

end
