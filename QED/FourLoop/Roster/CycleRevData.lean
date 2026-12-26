/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Adapted from QED/TotalProof/FurryRevData.lean (QED-dev, 0a752428).
This version reverses just one closed cycle with odd photon count.
"closed" and "open" in helper names denote the selected cycle and its complement.
-/
module

public import QED.FourLoop.Roster.CycleRevGraph
public import QED.Frozen.Graded.LoopWeight
public import QED.Frozen.Graded.Preserves
import Mathlib.Algebra.BigOperators.Pi

/-!
# Loop number and flavour data under closed-cycle reversal

The number of routing variables is the line count minus the rank of the incidence map,
also for disconnected contractions. Reversal preserves that rank. For the regulator
weight, the cycle setoids are equal, so Lean uses the same quotient representatives.
-/

public section

open QED.WickModel
open QED.TwoLoop.Routing
open QED.TwoLoop.LoopBound (reflTransGen_joined_chords_ends loopCount_add_card_nonChord)

namespace QED.CyclePilot

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}

private def lineInjection (u w : Fin N) (x : Fin 4 → ℝ) (v : Fin N) : Fin 4 → ℝ :=
  (if w = v then x else 0) - (if u = v then x else 0)

private theorem lineInjection_mem_range (C : Contraction nf nA κ)
    (f : Line C) (x : Fin 4 → ℝ) :
    lineInjection f.ends.1 f.ends.2 x ∈
      LinearMap.range ((inflowLin C).comp (extendLin C)) := by
  classical
  have hedge (g : Line C) (hg : ¬ IsChord g) :
      lineInjection g.ends.1 g.ends.2 x ∈
        LinearMap.range ((inflowLin C).comp (extendLin C)) := by
    let Q : {g : Line C // ¬ IsChord g} → Fin 4 → ℝ := Pi.single ⟨g, hg⟩ x
    refine ⟨Q, funext fun v => ?_⟩
    change inflow (extendLin C Q) v = _
    rw [inflow, Finset.sum_eq_single g]
    · simp [Q, lineInjection, extendLin_apply_of_not_isChord Q hg]
    · intro h _ hne
      have hh : extendLin C Q h = 0 := by
        by_cases hc : IsChord h
        · exact extendLin_apply_of_isChord Q hc
        · rw [extendLin_apply_of_not_isChord Q hc]
          exact Pi.single_eq_of_ne (fun he => hne (congrArg Subtype.val he)) _
      simp [hh]
    · simp
  have hmem {u w : Fin N}
      (hpath : Relation.ReflTransGen (Joined C {g | IsChord g}) u w) :
      lineInjection u w x ∈ LinearMap.range ((inflowLin C).comp (extendLin C)) := by
    induction hpath with
    | refl =>
      have hz : lineInjection u u x = 0 := by funext v; exact sub_self _
      rw [hz]
      exact Submodule.zero_mem _
    | @tail b c _ hbc ih =>
      obtain ⟨g, hg, he | he⟩ := hbc
      · have hstep := hedge g hg
        rw [he] at hstep
        convert Submodule.add_mem _ ih hstep using 1
        funext v
        simp only [Pi.add_apply, lineInjection]
        abel
      · have hstep := hedge g hg
        rw [he] at hstep
        convert Submodule.sub_mem _ ih hstep using 1
        funext v
        simp only [Pi.sub_apply, lineInjection]
        abel
  exact hmem (reflTransGen_joined_chords_ends C f)

private theorem range_inflow_eq_range_nonChords (C : Contraction nf nA κ) :
    LinearMap.range (inflowLin C) =
      LinearMap.range ((inflowLin C).comp (extendLin C)) := by
  apply le_antisymm
  · rintro _ ⟨k, rfl⟩
    have h : inflowLin C k = ∑ f : Line C, lineInjection f.ends.1 f.ends.2 (k f) := by
      funext v
      simp [inflowLin, inflow, lineInjection, Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ (fun f _ => lineInjection_mem_range C f (k f))
  · rintro _ ⟨k, rfl⟩
    exact ⟨extendLin C k, rfl⟩

private theorem range_inflow_revOne (C : Contraction nf nA κ) :
    LinearMap.range (inflowLin (revOne C)) = LinearMap.range (inflowLin C) := by
  let c := corrRevOne C
  have h (k : Line (revOne C) → Fin 4 → ℝ) :
      inflowLin C (c.pull k) = inflowLin (revOne C) k :=
    funext fun v => c.inflow_pull k v
  apply le_antisymm
  · rintro _ ⟨k, rfl⟩
    exact ⟨c.pull k, h k⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨c.symm.pull k, funext fun v => c.symm.inflow_pull k v⟩

/-- Reversal preserves the number of independent routing variables. -/
@[simp] theorem loopCount_revOne (C : Contraction nf nA κ) :
    loopCount (revOne C) = loopCount C := by
  have h := finrank_range_inflowLin_comp_extendLin C
  have h' := finrank_range_inflowLin_comp_extendLin (revOne C)
  rw [← range_inflow_eq_range_nonChords] at h h'
  rw [range_inflow_revOne, h] at h'
  have hc := Nat.card_congr (corrRevOne C).line
  have h₁ := loopCount_add_card_nonChord C
  have h₂ := loopCount_add_card_nonChord (revOne C)
  omega

theorem preserves_revOne_iff {F : Type} (Φ : Lepton.Flavors F) (C : Contraction nf nA κ)
    (φ : Graded.Flavoring F κ) :
    Graded.Preserves Φ (revOne C) φ ↔ Graded.Preserves Φ C φ := by
  have hpres {C' : Contraction nf nA κ} (h : Graded.Preserves Φ C' φ) :
      Graded.Preserves Φ (revOne C') φ := by
    intro x
    by_cases hx : onSelected C' x
    · rw [revOne_apply_of_closed C' hx]
      have h' := h (C'.1.1.symm x)
      rw [Equiv.apply_symm_apply] at h'
      exact h'.symm
    · rw [revOne_apply_of_open C' hx]
      exact h x
  exact ⟨fun h => by simpa only [revOne_revOne] using hpres h, hpres⟩

open scoped Classical in
private noncomputable def cycleWeight {F : Type} (Φ : Lepton.Flavors F)
    (φ : Graded.Flavoring F κ) (s : Setoid (Fin nf ⊕ Wick.FermionVertex κ)) : ℝ :=
  ∏ q : {q : Quotient s // ∀ i : Fin nf, Quotient.mk s (.inl i) ≠ q},
    Φ.coeff (Graded.fermionFlavor Φ φ q.1.out)

/-- The regulator weight is unchanged for every flavouring. -/
@[simp] theorem loopWeight_revOne {F : Type} (Φ : Lepton.Flavors F)
    (C : Contraction nf nA κ) (φ : Graded.Flavoring F κ) :
    Graded.loopWeight Φ (revOne C) φ = Graded.loopWeight Φ C φ := by
  have hs : Equiv.Perm.SameCycle.setoid (revOne C).1.1 =
      Equiv.Perm.SameCycle.setoid C.1.1 :=
    Setoid.ext (fun x y => sameCycle_revOne_iff C x y)
  exact congrArg (cycleWeight Φ φ) hs

end QED.CyclePilot

end
