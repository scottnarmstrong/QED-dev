/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.Build478.PathSeamExact
public import QED.Build478.RowEngine
import QED.FourLoop.GroupV.Path.FormC.RowSound

/-! # Transfer exact sector records to the slots required by row insertions -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.PathSeam

open QED.Algebra.RatCert.Replay
open QED.Algebra.RowCert (Pol2)

noncomputable section

/-- Apply the sign selected by a Boolean. -/
def withSign (flip : Bool) (x : Pol2) : Pol2 := if flip then -x else x

/-- The parity of the negative factors in a list with multiplicity. -/
def parity (flip : Nat → Bool) (ids : List Nat) : Bool :=
  ids.foldr (fun i tail => flip i ^^ tail) false

/-- The factor polynomials agree up to the indicated signs. -/
structure FactorMap (A B : Bank) (limit : Nat) (idx : Nat → Nat) (flip : Nat → Bool) : Prop where
  left : ∀ i < limit, (A.f i).pol = withSign (flip i) (B.f (idx i)).pol
  right : ∀ i, (B.f i).pol = (B.f (idx i)).pol

/-- Replace the factor indices of a denominator by their canonical names. -/
def mappedDen (idx : Nat → Nat) (d : Den) : Den := ⟨d.k, d.ids.map idx⟩

private theorem signedMul (a b : Bool) (x y : Pol2) :
    withSign a x * withSign b y = withSign (a ^^ b) (x * y) := by
  cases a <;> cases b
  · rfl
  · exact _root_.mul_neg x y
  · exact _root_.neg_mul x y
  · exact neg_mul_neg x y

private theorem leftDen {A B : Bank} {limit : Nat} {idx : Nat → Nat} {flip : Nat → Bool}
    (banks : FactorMap A B limit idx flip) (d : Den) (bound : ∀ i ∈ d.ids, i < limit) :
    d.pol A = withSign (parity flip d.ids) ((mappedDen idx d).pol B) := by
  have hp (ids : List Nat) (h : ∀ i ∈ ids, i < limit) :
      (ids.map fun i => (A.f i).pol).prod =
        withSign (parity flip ids) (ids.map fun i => (B.f (idx i)).pol).prod := by
    induction ids with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.prod_cons, parity, List.foldr_cons]
      rw [banks.left i (h i (List.mem_cons_self)), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      exact signedMul _ _ _ _
  simp only [Den.pol, mappedDen, List.map_map, Function.comp_def, hp d.ids bound]
  simpa [withSign] using (signedMul false (parity flip d.ids) (d.k : Pol2) _)

private theorem rightDen {A B : Bank} {limit : Nat} {idx : Nat → Nat} {flip : Nat → Bool}
    (banks : FactorMap A B limit idx flip) (d : Den) : d.pol B = (mappedDen idx d).pol B := by
  simp only [Den.pol, mappedDen, List.map_map, Function.comp_def]
  congr 2
  exact List.map_congr_left fun i _ => banks.right i

/-- Check an entire numerator after accounting for the signs of its denominator. -/
def slotCheck (B : Bank) (limit : Nat) (idx : Nat → Nat) (flip : Nat → Bool)
    (a b : Term) (g : Grid) : Bool :=
  a.key == b.key && a.den.ids.all (· < limit) &&
    (mappedDen idx a.den).fits unit (mappedDen idx b.den) &&
    numRows a.num ≤ g.q && numRows b.num ≤ g.q &&
    g.equal (signedRead B g (parity flip a.den.ids) a.num) (b.num.read g)

private theorem slotSound {A B : Bank} {limit : Nat} {idx : Nat → Nat} {flip : Nat → Bool}
    (banks : FactorMap A B limit idx flip) {a b : Term} {g : Grid}
    (h : slotCheck B limit idx flip a b g = true) : a.val A = b.val B := by
  simp only [slotCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, and_assoc] at h
  obtain ⟨keys, bound, den, ar, br, num⟩ := h
  have hd : (mappedDen idx a.den).pol B = (mappedDen idx b.den).pol B := by
    simpa [unit, Den.pol] using fits_pol B den
  have hd' := (leftDen banks a.den bound).trans
    (congrArg (withSign _) (hd.trans (rightDen banks b.den).symm))
  have hn := exactNumerator ar br num
  funext d z
  change (atDZ a.num.pol d z / atDZ (a.den.pol A) d z) * integral a.key d z =
    (atDZ b.num.pol d z / atDZ (b.den.pol B) d z) * integral b.key d z
  rw [keys, hd', ← hn]
  cases parity flip a.den.ids <;> simp [withSign, atDZ, div_neg, neg_div]

/-- Check equal-length lists of corresponding slots at the supplied grid depths. -/
def slotsCheck (B : Bank) (limit : Nat) (idx : Nat → Nat) (flip : Nat → Bool) :
    List Term → List Term → List Grid → Bool
  | a :: as, b :: bs, g :: gs =>
    slotCheck B limit idx flip a b g && slotsCheck B limit idx flip as bs gs
  | [], [], [] => true
  | _, _, _ => false

private theorem slotsSound {A B : Bank} {limit : Nat} {idx : Nat → Nat} {flip : Nat → Bool}
    (banks : FactorMap A B limit idx flip) {xs ys : List Term} {gs : List Grid}
    (h : slotsCheck B limit idx flip xs ys gs = true) : value A xs = value B ys := by
  induction xs generalizing ys gs with
  | nil =>
    cases ys <;> cases gs <;> simp_all [slotsCheck]
    rfl
  | cons a as ih =>
    cases ys with
    | nil => simp [slotsCheck] at h
    | cons b bs =>
      cases gs with
      | nil => simp [slotsCheck] at h
      | cons g gs =>
        obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h
        funext d z
        have hv := congrFun (congrFun (ih rest) d) z
        change a.val A d z + value A as d z = b.val B d z + value B bs d z
        rw [slotSound banks first, hv]

/-- A checked order and exact slot comparison transfer an integral's known value. -/
theorem knownSlots {A B : Bank} {limit : Nat} {idx : Nat → Nat} {flip : Nat → Bool}
    (banks : FactorMap A B limit idx flip) {k : Nat} {xs ordered ys : List Term} {gs : List Grid}
    (known : Known A k xs) (order : xs.Perm ordered)
    (check : slotsCheck B limit idx flip ordered ys gs = true) : Known B k ys := by
  have hp : value A xs = value A ordered := sum_perm (Term.val A) order
  have he := hp.trans (slotsSound banks check)
  exact known.mono fun d z h => h.trans (congrFun (congrFun he d) z)

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
