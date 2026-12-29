/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetCoefficient

/-!
# Sets with one crossing photon

`renormalizedMoment_eq_vertexSeries`: if only one photon crosses the external vertex, the division
by the charge changes nothing. A graph of the charge without a crossing photon has no position for
the external vertex, so the charge contributes only its constant term `1`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine MeasureTheory Filter Topology Set
open QED.DimReg.DilVal (orth measurableSet_orth)
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- A larger set has at least as many photons on each side. -/
theorem sideCount_mono (c : Sides) (a : Side) {U T : Finset Photon} (h : U ⊆ T) :
    sideCount c a U ≤ sideCount c a T :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- The numbers on a side add up over a set and its complement. -/
theorem sideCount_sdiff_add (c : Sides) (a : Side) {U T : Finset Photon} (h : U ⊆ T) :
    sideCount c a (T \ U) + sideCount c a U = sideCount c a T := by
  have eq : (T \ U).filter (fun i => c i = a) =
      (T.filter fun i => c i = a) \ (U.filter fun i => c i = a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  unfold sideCount
  rw [eq]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ h)

/-- At each position inside an irreducible word a photon crosses. -/
theorem sideCount_crossing_pos {T : Finset Photon} {w : List Photon} {p : ℕ} {c : Sides}
    (hw : IsIrreducibleWord T w) (hp : IsPosition w (some p))
    (hc : ∀ i ∈ T, c i = sidesAt w p i) : 0 < sideCount c Side.crossing T := by
  obtain ⟨i, hi, h⟩ := hw.2.2.2 p hp.1 hp.2
  apply Finset.card_pos.mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
  rw [hc i hi]
  simp [sidesAt, h]

/-- The positions in the sums over words are positions of the external vertex. -/
theorem isPosition_ofFn {T : Finset Photon} {w : Fin (2*T.card) → Photon} {p : ℕ}
    (hp : p ∈ Finset.Ico 1 (2*T.card)) : IsPosition (List.ofFn w) (some p) := by
  obtain ⟨h, h'⟩ := Finset.mem_Ico.mp hp
  exact ⟨h, by rw [List.length_ofFn]; exact h'⟩

/-- There is no vertex without a crossing photon. -/
theorem bareVertex_eq_zero_of_no_crossing (W : WordValues) (mag : Bool) (d : ℝ) (t : Times) (c :
    Sides)
    (j k : ℕ) {T : Finset Photon} (h : sideCount c Side.crossing T = 0) :
        bareVertex W mag d t c j k T = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  apply Finset.sum_eq_zero
  intro p hp
  exact ite_eq_right fun hc => (sideCount_crossing_pos (Finset.mem_filter.mp hw).2
    (isPosition_ofFn hp) hc).ne' h

/-- A product vanishes if its left factor vanishes on all subsets. -/
theorem mul_eq_zero_of_left (a b : Series) (T : Finset Photon) (ha : ∀ U ⊆ T, a U = 0) :
    Series.mul a b T = 0 := by
  apply Finset.sum_eq_zero
  intro U hU
  rw [ha U (Finset.mem_powerset.mp hU), zero_mul]

/-- Without a crossing photon only the constant term of the vertex is left. -/
theorem vertexSeries_eq_of_no_crossing (W : WordValues) (mag : Bool) (d : ℝ) (t : Times) (c : Sides)
    {T : Finset Photon} (h : sideCount c Side.crossing T = 0) :
    vertexSeries W mag d t c T = (if mag then (0 : Series) else Series.one) T := by
  unfold vertexSeries
  rw [Pi.add_apply, Finset.sum_apply, add_eq_left]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_left
  intro U hU
  exact bareVertex_eq_zero_of_no_crossing _ _ _ _ _ _ _ (Nat.eq_zero_of_le_zero ((sideCount_mono c
      Side.crossing hU).trans_eq h))

/-- Without a crossing photon only the constant term of the inverse charge is left. -/
theorem inv_charge_eq_of_no_crossing (W : WordValues) (d : ℝ) (t : Times) (c : Sides)
    {T : Finset Photon} (h : sideCount c Side.crossing T = 0) :
    Series.inv (vertexSeries W false d t c) T = Series.one T := by
  rw [Series.inv, Finset.sum_apply, Finset.sum_eq_single_of_mem 0 (by decide)]
  · rfl
  · rintro (_ | j) _ hne
    · exact (hne rfl).elim
    rw [Series.pow]
    apply mul_eq_zero_of_left
    intro U hU
    have hz := Nat.eq_zero_of_le_zero ((sideCount_mono c Side.crossing hU).trans_eq h)
    rw [Pi.sub_apply, vertexSeries_eq_of_no_crossing _ _ _ _ _ hz]
    exact sub_self _

/-- **With one crossing photon the renormalized moment is the moment with the mass shifts.** -/
theorem renormalizedMoment_eq_vertexSeries (W : WordValues) (d : ℝ) (t : Times) (c : Sides)
    {T : Finset Photon} (h : sideCount c Side.crossing T = 1) :
    renormalizedMoment W d t c T = vertexSeries W true d t c T := by
  have he : Series.inv (vertexSeries W false d t c) ∅ = 1 := by
    rw [inv_charge_eq_of_no_crossing _ _ _ _ (by simp [sideCount])]
    simp [Series.one]
  unfold renormalizedMoment Series.mul
  rw [Finset.sum_eq_single_of_mem T (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · rw [Finset.sdiff_self, he, mul_one]
  intro U hU hne
  have hs := sideCount_sdiff_add c Side.crossing (Finset.mem_powerset.mp hU)
  by_cases hu : sideCount c Side.crossing U = 0
  · rw [vertexSeries_eq_of_no_crossing _ _ _ _ _ hu]
    simp
  have hz : sideCount c Side.crossing (T \ U) = 0 := by omega
  have hn : T \ U ≠ ∅ := fun h0 => hne (Finset.Subset.antisymm
    (Finset.mem_powerset.mp hU) (Finset.sdiff_eq_empty_iff_subset.mp h0))
  rw [inv_charge_eq_of_no_crossing _ _ _ _ hz, Series.one, ite_eq_right hn, mul_zero]

end

end QED.FourLoop.GroupV

end
