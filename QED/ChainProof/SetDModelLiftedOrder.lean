/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimRayData

/-!
# Parity and the ray order of lifted closed denominators

The extra factor on a closed line gives a constant, two centered factors,
two time shifts, or one of each. The last choice changes the centered parity.
The recursion computes a lower bound while keeping that parity.
-/

public section

open QED.ChainProof.SetDWard

namespace QED.ChainProof.SetDModel

/-- Twice the valuation increment of a centered factor after radial integration. -/
@[expose] def sdModelCenterOrder (R : SdSoftRay) (i : Fin 8) : ℤ :=
  (R.h i : ℤ) + R.f - 2 * R.u

/-- Twice the valuation increment of a time shift. -/
@[expose] def sdModelShiftOrder (R : SdSoftRay) (i : Fin 8) : ℤ :=
  2 * ((R.s i : ℤ) - R.u)

/-- The four forms of a single added closed denominator. -/
@[expose] def sdModelClosedLiftOrder (R : SdSoftRay) (i : Fin 8) (s : Fin 4) : ℤ :=
  (![0, 2 * sdModelCenterOrder R i, 2 * sdModelShiftOrder R i,
    sdModelCenterOrder R i + sdModelShiftOrder R i] : Fin 4 → ℤ) s

/-- The smaller available order, with an absent parity represented by `none`. -/
@[expose] def sdModelMinOrder : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)

private theorem minOrder_le_left {a : ℤ} (b : Option ℤ) :
    ∃ c, sdModelMinOrder (some a) b = some c ∧ c ≤ a := by
  cases b with
  | none => exact ⟨a, rfl, le_rfl⟩
  | some b => exact ⟨min a b, rfl, min_le_left _ _⟩

private theorem minOrder_le_right (a : Option ℤ) {b : ℤ} :
    ∃ c, sdModelMinOrder a (some b) = some c ∧ c ≤ b := by
  cases a with
  | none => exact ⟨b, rfl, le_rfl⟩
  | some a => exact ⟨min a b, rfl, min_le_right _ _⟩

private theorem even_order_lower (R : SdSoftRay) (i : Fin 8) (s : Fin 4) (hs : s ≠ 3) :
    min 0 (min (2 * sdModelCenterOrder R i) (2 * sdModelShiftOrder R i)) ≤
      sdModelClosedLiftOrder R i s := by
  fin_cases s
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact (hs rfl).elim

/-- The lower order for the extra denominators at the indicated centered parity. -/
@[expose] def sdModelLiftOrder (R : SdSoftRay) : List (Fin 8) → Bool → Option ℤ
  | [], p => if p then none else some 0
  | i :: is, p =>
    sdModelMinOrder
      ((sdModelLiftOrder R is p).map fun x =>
        min 0 (min (2 * sdModelCenterOrder R i) (2 * sdModelShiftOrder R i)) + x)
      ((sdModelLiftOrder R is (!p)).map fun x => sdModelClosedLiftOrder R i 3 + x)

/-- Every choice of extra denominator monomials has order at least the parity minimum. -/
theorem sdModel_liftOrder_le_choices (R : SdSoftRay) (l : List (Fin 8 × Fin 4)) :
    ∃ c, sdModelLiftOrder R (l.map Prod.fst)
        ((l.filter fun t => t.2 == 3).length % 2 == 1) = some c ∧
        c ≤ (l.map fun t => sdModelClosedLiftOrder R t.1 t.2).sum := by
  induction l with
  | nil => exact ⟨0, rfl, le_rfl⟩
  | cons t l ih =>
    rcases t with ⟨i, s⟩
    obtain ⟨a, ha, hoa⟩ := ih
    let p : Bool := ((l.filter fun t => t.2 == 3).length % 2 == 1)
    have hpa : sdModelLiftOrder R (l.map Prod.fst) p = some a := ha
    by_cases hs : s = 3
    · subst s
      have hp : (((l.filter fun t => t.2 == 3).length + 1) % 2 == 1) = !p := by
        dsimp only [p]
        rcases Nat.mod_two_eq_zero_or_one (l.filter fun t => t.2 == 3).length with h | h <;>
          simp [Nat.add_mod, h]
      simp only [List.filter_cons, beq_self_eq_true, ite_true, List.length_cons,
        hp, List.map_cons, List.sum_cons]
      rw [sdModelLiftOrder, Bool.not_not, hpa, Option.map_some]
      obtain ⟨c, hc, hco⟩ := minOrder_le_right
        ((sdModelLiftOrder R (l.map Prod.fst) (!p)).map fun x =>
          min 0 (min (2 * sdModelCenterOrder R i) (2 * sdModelShiftOrder R i)) + x)
        (b := sdModelClosedLiftOrder R i 3 + a)
      exact ⟨c, hc, hco.trans (add_le_add_right hoa _)⟩
    · have hsb : (s == 3) = false := beq_eq_false_iff_ne.mpr hs
      simp only [List.filter_cons, hsb, Bool.false_eq_true, ite_false, List.map_cons,
        List.sum_cons]
      change ∃ c, sdModelLiftOrder R (i :: l.map Prod.fst) p = some c ∧ _
      rw [sdModelLiftOrder, hpa, Option.map_some]
      obtain ⟨c, hc, hco⟩ := minOrder_le_left
        ((sdModelLiftOrder R (l.map Prod.fst) (!p)).map fun x => sdModelClosedLiftOrder R i 3 + x)
        (a := min 0 (min (2 * sdModelCenterOrder R i) (2 * sdModelShiftOrder R i)) + a)
      exact ⟨c, hc, hco.trans (add_le_add (even_order_lower R i s hs) hoa)⟩

end QED.ChainProof.SetDModel
