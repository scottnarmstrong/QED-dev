/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.CutPole

/-!
# A faster check of the columns that need the order of a pole

`poleCols` reads the affine form of every entry of a column in the table of the forms, to see
whether it contains the second variable. Here the forms with this variable are the bits of one
number `m`. This number is compared with the table once (`maskOk`), and then the check of an entry
is the look-up of one bit (`poleColsK`). The statement that is proved is the same
(`poleCols_of_mask`).
-/

@[expose] public section

open QED.Algebra.CompactCert

namespace QED.DimReg.GaussCert

/-- The bit `i` of `m` is zero. -/
def bitZero (m i : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m i) (nat_lit 1)) (nat_lit 0)

/-- An affine form of the table contains the second variable only if its bit in `m` is one. This is
checked for all numbers below 256; behind the end of the table `Tree.get` gives the last form. -/
noncomputable def maskOk (codes : Tree) (m : ℕ) : Bool :=
  (List.range 256).all fun i => !bitZero m i || Nat.beq (dig (codes.get (fun a => a) i) 32) 32768

/-- The bits of the forms of the first `n` entries in the word `e` are zero. -/
noncomputable def noBit (m n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih e =>
    Bool.rec false (force (eNext e) ih)
      (bitZero m (eCode e))) n

/-- `poleCols` with the bits of `m` in place of the table of the forms. -/
noncomputable def poleColsK (m : ℕ) (ck : ℕ → Bool) (k : ℕ) (cols : Tree) : Bool :=
  cols.all fun w => Bool.rec (ck (relab k (cLab w))) true
    (force (cEnt w) fun e => force (cLen w) fun n => noBit m n e)

theorem affC_of_bitZero {codes : Tree} {m i : ℕ} (hm : maskOk codes m = true) (hi : i < 256)
    (h : bitZero m i = true) : affC (codes.get (fun a => a) i) 32 = 0 := by
  have h1 := List.all_eq_true.1 hm i (List.mem_range.2 hi)
  rw [h, Bool.not_true, Bool.false_or] at h1
  rw [affC, Nat.eq_of_beq_eq_true h1]
  norm_num

theorem ents_of_noBit {codes : Tree} {m : ℕ} (hm : maskOk codes m = true) : ∀ n e : ℕ,
    noBit m n e = true →
      ((ents n e).all fun u => decide (affC (codes.get (fun a => a) u.1) 32 = 0)) = true
  | 0, _, _ => rfl
  | n + 1, e, h => by
    have h0 : (Bool.rec false (force (eNext e) (noBit m n))
      (bitZero m (eCode e)) : Bool) = true := h
    cases h1 : bitZero m (eCode e) with
    | false => rw [h1] at h0; exact absurd h0 Bool.false_ne_true
    | true =>
      rw [h1] at h0
      have h2 : noBit m n (eNext e) = true := by
        rw [← force_eq _ (noBit m n)]; exact h0
      rw [ents, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨affC_of_bitZero hm (Nat.mod_lt _ (by norm_num)) h1, ents_of_noBit hm n _ h2⟩

/-- **The faster check of the columns gives `poleCols`.** -/
theorem poleCols_of_mask {codes : Tree} {m : ℕ} (hm : maskOk codes m = true) {ck : ℕ → Bool}
    {k : ℕ} {cols : Tree} (h : poleColsK m ck k cols = true) :
    poleCols codes ck k cols = true := by
  refine (Tree.all_iff _ _).2 fun w hw => ?_
  have h1 : (Bool.rec (ck (relab k (cLab w))) true
      (force (cEnt w) fun e => force (cLen w) fun n => noBit m n e) : Bool) = true :=
    (Tree.all_iff _ _).1 h w hw
  rw [force_eq, force_eq] at h1
  rw [Bool.or_eq_true]
  cases h2 : noBit m (cLen w) (cEnt w) with
  | false => rw [h2] at h1; exact Or.inr h1
  | true => exact Or.inl (ents_of_noBit hm _ _ h2)

end QED.DimReg.GaussCert
