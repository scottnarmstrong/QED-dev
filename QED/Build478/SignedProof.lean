/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastDot
public import QED.Build478.FastSigned

/-! # Soundness of sparse products with signed operands -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix.Signed

open QED.Algebra.RowCert (Pol2 py)

noncomputable section

/-- Interpret the tagged integer without taking a residue. -/
def value (t x : Nat) : ℤ :=
  if Nat.land t 1 = 0 then (x <<< (t >>> 1) : Nat) else -((x <<< (t >>> 1) : Nat) : ℤ)

theorem neg_value (g : Grid) (x : Nat) :
    ((g.modulus - g.low x : Nat) : ℤ) ≡ -(x : ℤ) [ZMOD g.modulus] := by
  have h := Int.natCast_modEq_iff.mpr (negative_mod g x)
  rw [Nat.cast_add, Nat.cast_zero] at h
  simpa using h.sub_right (x : ℤ)

theorem residue_value (g : Grid) (t x : Nat) :
    (residue g (t,x) : ℤ) ≡ value t x [ZMOD g.modulus] := by
  unfold residue value
  dsimp only
  split
  · exact Int.natCast_modEq_iff.mpr (reduce_mod g _)
  · exact neg_value g _

theorem sign_eq (t u : Nat) :
    (Nat.land t 1 = Nat.land u 1) ↔ (Nat.land t 1 = 0 ↔ Nat.land u 1 = 0) := by
  simp
  omega

theorem times_value (g : Grid) (s x t y : Nat) :
    (times g.modulus (g.modulus - 1) s x t y : ℤ) ≡
      value s x * value t y [ZMOD g.modulus] := by
  let u := x <<< (s >>> 1)
  let v := y <<< (t >>> 1)
  have h : Nat.shiftLeft (Nat.mul x y) (Nat.add (Nat.shiftRight s 1) (Nat.shiftRight t 1)) =
      u * v := by
    change (x * y) <<< ((s >>> 1) + (t >>> 1)) = _
    simp only [u, v, Nat.shiftLeft_eq, pow_add]
    ac_rfl
  unfold times
  simp only [h]
  cases ht : Nat.beq (Nat.land s 1) (Nat.land t 1) with
  | true =>
    have he := (sign_eq s t).mp (Nat.eq_of_beq_eq_true ht)
    change ((u * v : Nat) : ℤ) ≡ _ [ZMOD g.modulus]
    by_cases h1 : Nat.land s 1 = 0
    · simp only [value, ite_eq_left h1, ite_eq_left (he.mp h1), Nat.cast_mul, u, v]
      exact .refl _
    · simp only [value, ite_eq_right h1, ite_eq_right (mt he.mpr h1), neg_mul_neg,
        Nat.cast_mul, u, v]
      exact .refl _
  | false =>
    have hh : ¬(Nat.land s 1 = 0 ↔ Nat.land t 1 = 0) := by
      intro h1
      rw [(sign_eq s t).mpr h1, Nat.beq_refl] at ht
      contradiction
    refine (neg_value g (u*v)).trans ?_
    rw [Nat.cast_mul]
    by_cases h1 : Nat.land s 1 = 0
    · have h2 : Nat.land t 1 ≠ 0 := fun h2 => hh (iff_of_true h1 h2)
      simp only [value, ite_eq_left h1, ite_eq_right h2, mul_neg, u, v]
      exact .refl _
    · have h2 : Nat.land t 1 = 0 := by
        by_contra h2
        exact hh (iff_of_false h1 h2)
      simp only [value, ite_eq_right h1, ite_eq_left h2, neg_mul, u, v]
      exact .refl _

/-- Replace signed left tips by their unsigned residues. -/
def unsigned (g : Grid) : Tree → Tree
  | .empty => .empty
  | .tip t x => .tip 0 (residue g (t,x))
  | .fork a b => .fork (unsigned g a) (unsigned g b)

theorem sum_mod (g : Grid) (a b : Tree) :
    sum g.modulus (g.modulus - 1) a b ≡
    dot g.modulus (g.modulus - 1) (unsigned g a) b [MOD g.modulus] := by
  induction a generalizing b with
  | empty => exact .refl _
  | tip s x =>
    cases b with
    | empty | fork => exact .refl _
    | tip t y =>
      refine Nat.ModEq.trans ?_ (mod_mul g (residue g (s,x)) t y).symm
      apply Int.natCast_modEq_iff.mp
      rw [Nat.cast_mul]
      exact (times_value g s x t y).trans
        ((residue_value g s x).mul (residue_value g t y)).symm
  | fork a c ha hc =>
    cases b with
    | empty | tip => exact .refl _
    | fork l r => exact (ha l).add (hc r)

theorem of_check {g : Grid} {a b : Tree} {y : Nat}
    (h : check a ⟨g.size, b, y⟩ = true) :
    FastMatrix.check (unsigned g a) ⟨g.size, b, y⟩ = true := by
  have e : g.low (sum g.modulus (g.modulus - 1) a b) = y := Nat.eq_of_beq_eq_true h
  rw [low_eq g (sum_mod g a b)] at e
  exact Nat.beq_eq.mpr e

theorem check_of_run {t : Tree} {cs : List Column} (h : run t cs = true) :
    ∀ c ∈ cs, check t c = true := by
  induction cs with
  | nil => simp
  | cons a l ih =>
    change (check t a && run t l) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ha
    · exact ih hb c hmem

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix.Signed

end
