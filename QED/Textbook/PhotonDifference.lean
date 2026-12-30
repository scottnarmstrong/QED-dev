/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.WardLoop

@[expose] public section

open QED.WickModel QED.PowerCounting QED.PowerCounting.Polarization
open QED.PowerCounting.Frame
open Matrix

namespace QED.Textbook

noncomputable section

variable {t G : ℕ}

/-- The product of vertex-propagator factors, taking the shifted momentum before the second photon
and the unshifted momentum from that photon onward. -/
def markedProduct (L R : Step t G → Mat) : Word t G → Mat
  | [] => 1
  | a :: w => if a.port = some (.inl 1) then R a * (w.map R).prod
      else L a * markedProduct L R w

/-- A word with no second external photon. -/
def unmarked (w : Word t G) : Prop := ∀ a ∈ w, a.port ≠ some (.inl 1)

/-- Sum of products with the second photon at the indicated positions. -/
def markedSum (L R : Step t G → Mat) (U : Words t G) : Mat :=
  (U.map (markedProduct L R)).sum

variable (L R : Step t G → Mat)

private theorem marked_cuts_cons (a : Step t G) (w : Word t G)
    (ha : a.port ≠ some (.inl 1)) :
    markedSum L R (cuts (a :: w)) =
      L a * (R a.probe * (w.map R).prod) + L a * markedSum L R (cuts w) := by
  simp only [cuts, markedSum, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
    markedProduct, ite_eq_right ha, Step.probe, ite_true, List.sum_map_mul_left]

private theorem marked_contacts_cons (a : Step t G) (w : Word t G)
    (ha : a.port ≠ some (.inl 1)) :
    markedSum L R (contacts (a :: w)) =
      (if a.port.isSome then 0 else R a.probe * (w.map R).prod) +
        L a * markedSum L R (contacts w) := by
  cases hp : a.port with
  | none =>
    simp [contacts, hp, markedSum, markedProduct, Step.probe, List.map_map,
      Function.comp_def, List.sum_map_mul_left]
  | some p =>
    have hp' : p ≠ Sum.inl 1 := by simpa [hp] using ha
    simp [contacts, hp, markedSum, markedProduct, hp', List.map_map,
      Function.comp_def, List.sum_map_mul_left]

/-- If the difference of a factor equals an insertion on its line plus the local current at
a kinetic vertex, the difference of the products sums all line insertions and local currents. -/
theorem product_difference (z c : ℂ) (w : Word t G) (hw : unmarked w)
    (h : ∀ a : Step t G, a.port ≠ some (.inl 1) →
      L a - R a = z • (L a * R a.probe +
        (if a.port.isSome then 0 else c • R a.probe))) :
    (w.map L).prod - (w.map R).prod =
      z • (markedSum L R (cuts w) + c • markedSum L R (contacts w)) := by
  induction w with
  | nil => simp [cuts, contacts, markedSum]
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht : unmarked w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.prod_cons]
    rw [marked_cuts_cons L R a w ha, marked_contacts_cons L R a w ha]
    calc
      _ = L a * ((w.map L).prod - (w.map R).prod) +
          (L a - R a) * (w.map R).prod := by noncomm_ring
      _ = _ := by
        rw [ih ht, h a ha]
        cases a.port <;>
          simp [smul_add,
            smul_smul, mul_add, add_mul] <;>
          noncomm_ring

end

end QED.Textbook

end
