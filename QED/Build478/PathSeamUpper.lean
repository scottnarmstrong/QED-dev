/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.Build478.ClosedUpper
public import QED.FourLoop.GroupV.Path.FormC.Arithmetic
import QED.FourLoop.GroupV.Path.FormC.RowSound

/-! # Change the encoding of the upper terms at the required Laurent depth -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.PathSeam

open QED.FourLoop.GroupV.Path

noncomputable section

/-- Check that two upper slots agree through the required order over their common denominator. -/
def upperSlot (A : Bank) (a b : Term) (g : Grid) : Bool :=
  a.key == b.key && safe a.key && a.den.good A && a.den.fits unit b.den &&
    5 + a.den.pole ≤ g.q && g.equal (a.num.read g) (b.num.read g)

private theorem nearSlot {A : Bank} {a b : Term} {g : Grid}
    (h : upperSlot A a b g = true) : Near (a.val A) (b.val A) := by
  simp only [upperSlot, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  obtain ⟨keys, hs, ha, same, depth, digits⟩ := h
  have hd : a.den.pol A = b.den.pol A := by
    simpa [unit, Den.pol] using fits_pol A same
  have hb : ratio A b.num.pol a.den = ratio A b.num.pol b.den := by
    unfold ratio
    rw [hd]
  have he := P4.equal_sound (P1.num_reads g a.num) (P1.num_reads g b.num) digits
  simpa only [Term.val, Term.coeff, hb, keys] using vanish hs ha depth he

/-- Check a corresponding slot and grid for every term in both lists. -/
def upperSlots (A : Bank) : List Term → List Term → List Grid → Bool
  | a :: as, b :: bs, g :: gs => upperSlot A a b g && upperSlots A as bs gs
  | [], [], [] => true
  | _, _, _ => false

private theorem nearSlots {A : Bank} {xs ys : List Term} {gs : List Grid}
    (h : upperSlots A xs ys gs = true) : Near (value A xs) (value A ys) := by
  induction xs generalizing ys gs with
  | nil =>
    cases ys <;> cases gs <;> simp_all [upperSlots]
    exact near_eq (gen_true fun _ _ => rfl)
  | cons a as ih =>
    cases ys with
    | nil => simp [upperSlots] at h
    | cons b bs =>
      cases gs with
      | nil => simp [upperSlots] at h
      | cons g gs =>
        obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h
        exact ((nearSlot first).and (ih rest)).mono fun z _ _ hh => by
          have ht := hh.1.add hh.2
          rw [add_zero] at ht
          exact ht.congr fun d => by
            change _ = (a.val A d z + value A as d z) - (b.val A d z + value A bs d z)
            abel

/-- Permutations and checked upper slots preserve the vanishing error of the insertion input. -/
theorem upperInput {A : Bank} {S : QED.Algebra.RowCert.Side}
    {source sourceOrder input inputOrder : List Term} {gs : List Grid}
    (closed : LowerJoin.Closed A S source) (a : source.Perm sourceOrder)
    (b : inputOrder.Perm input) (h : upperSlots A sourceOrder inputOrder gs = true) :
    LowerJoin.Closed A S input := by
  have ha : value A source = value A sourceOrder := sum_perm (Term.val A) a
  have hb : value A inputOrder = value A input := sum_perm (Term.val A) b
  change Near _ _ at closed ⊢
  rw [ha] at closed
  rw [← hb]
  exact closed.trans (nearSlots h)

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
