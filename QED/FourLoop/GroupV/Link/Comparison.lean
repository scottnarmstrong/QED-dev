/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Products
public import QED.FourLoop.GroupV.Link.Quotient

/-!
# The comparison of one set, from its parts
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth)
open QED.OpenCatalogue.Routing (Soft)
open MeasureTheory Filter Topology Set
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

private theorem integrableOn_congr_of_agrees {W : WordValues} (h : Reference.Agrees W)
    (s : SetIndex) (m : ℝ) (r : ℝ × ℝ) :
    IntegrableOn (regulatedDensity W s m r) (orth Photon) ↔
      IntegrableOn (regulatedDensity Reference.values s m r) (orth Photon) := by
  have eq : regulatedDensity W s m r =ᵐ[volume.restrict (orth Photon)] regulatedDensity
      Reference.values s m r := by
    filter_upwards [ae_restrict_mem (QED.DimReg.DilVal.measurableSet_orth)] with t ht
    unfold regulatedDensity
    rw [(h.density_and_regulatedValue s).1 t ht]
  exact integrable_congr eq

/-- The value of a set does not depend on the choice of the values of the graphs. -/
private theorem setGraphValue_unique : SetGraphValueUnique := by
  intro s P D Y Y' hy hy'
  have hm : ((setEntries s).map Y.pauli) = (setEntries s).map Y'.pauli :=
    List.map_congr_left fun e he => (hy.1 e he).unique (hy'.1 e he)
  unfold setGraphValue
  rw [← momentUnit_sum, ← momentUnit_sum, hm]
  congr 2
  apply List.map_congr_left
  intro a ha
  have hx := hy.2 a ha
  have hx' := hy'.2 a ha
  have he : a.other.map (entryCoefficient P Y.charge) =
      a.other.map (entryCoefficient P Y'.charge) := by
    apply List.map_congr_left
    intro b hb
    have hval : Y.charge b.2 = Y'.charge b.2 :=
      tendsto_nhds_unique (hx.2 b hb) (hx'.2 b hb)
    unfold entryCoefficient
    rw [hval]
  unfold EntryProduct.value
  rw [he]
  unfold entryCoefficient
  rw [hx.1.unique hx'.1]

/-- All graphs and factors of the set `s` have values. -/
private def HasSetValues (s : SetIndex) : Prop :=
  ∀ P D, Physical P → SetConditions s P D → ∃ Y, IsValueOnSet s P D Y

private theorem hasSetValues_of (h : ExistsValues) (s : SetIndex) : HasSetValues s := by
  intro P D hp _
  obtain ⟨⟨Y, hy⟩, he⟩ := h P D hp
  exact ⟨Y, he Y hy s⟩

/-- **The comparison of the set `s` from the values of its graphs**, for words that agree with the
reference. -/
private theorem setComparison_of {s : SetIndex} (hw : Reference.Agrees Word.wickWords)
    (hn : HasSetCounts s) (hex : HasSetValues s) (hc : RegulatedValueEqQuotient Reference.values s)
    (hr : SetResidual s) (ha : s = 0 → (∀ P X, Physical P → IsOpenLineOnShell P X → ∀ k : ℕ,
        k ≤ 2 → X.d₁ (flavors P).openLine k = X.d₂ (flavors P).openLine k)) : SetComparison s := by
  refine ⟨hn, ?_⟩
  intro P D hp hj
  refine ⟨(integrableOn_congr_of_agrees hw _ _ _).mpr (hc P hp).1, hex P D hp hj, ?_⟩
  intro Y hy
  rw [(hw.density_and_regulatedValue s).2, hr P D hp hj Y hy]
  by_cases h : s = 0
  · have hs : IsOpenLineOnShell P D := by simpa [SetConditions, h] using hj
    have hw2 : D.d₁ electron 2 = D.d₂ electron 2 := ha h P D hp hs 2 le_rfl
    have hd : wardDefect D = 0 := by
      simp [wardDefect, vertexSeries, kineticSeries, countertermCoeff, hw2]
    simp [wardCorrection, hd]
  · simp [h]

private theorem setCoefficient_orderDefect (s : SetIndex) (P : Params) (D : Ct) :
    setCoefficient s (orderDefect P D) = if s = 0 then wardCorrection P D / 256 else 0 := by
  by_cases h : s = 0
  · subst s
    have he : setOrders 0 = {(1,0,3),(1,3,0)} := rfl
    rw [setCoefficient, he]
    simp [orderDefect, wardCorrection]
    ring
  · rw [ite_eq_right h, setCoefficient, Finset.sum_eq_zero, zero_div]
    intro p hp
    have hsig := (mem_setOrders hp).2.2.2.2
    have hi : ∀ u : SetIndex, setType u = (1,0,3) → u = 0 := by decide
    apply ite_eq_right
    rintro (rfl | rfl) <;> exact h (hi _ (hsig.symm.trans (by decide)))

private theorem residual_of {s : SetIndex} (h2 : SetValueIsQuotient s) (h3 : ExistsValues) (h5 :
    QuotientMatches s)
    (hc : RegulatedValueEqQuotient Reference.values s) : SetResidual s := by
  intro P D hp hj Y hy
  obtain ⟨⟨Z, hz⟩, hv⟩ := h3 P D hp
  rw [setGraphValue_unique s P D Y Z hy (hv Z hz s), h2 P hp Z, (hc P hp).2,
      ← setCoefficient_orderDefect s P D]
  unfold setCoefficient
  rw [Finset.sum_congr rfl (fun p h => h5 P D hp hj Z hz p h),
    Finset.sum_add_distrib, add_div]

/-- **The comparison for the sets 2 to 6.** -/
theorem setComparison_of_ne_zero {s : SetIndex} (hs : s ≠ 0) (hw : Reference.Agrees Word.wickWords)
    (hn : HasSetCounts s) (hd : TotalEntryOrders) (hc : RegulatedValueEqQuotient Reference.values s)
    (h3 : GraphSumEqWordSum) (hg : WordSumEq 2) (hm : MassAgrees 2) (h2 : SetValueIsQuotient s) :
        SetComparison s := by
  have hq := exists_values_of h3 hd
  have he : shellOrder s = 2 := ite_eq_right hs
  have h5 := quotientMatches_of (s := s) h3 (he.symm ▸ hm) (he.symm ▸ hg)
  exact setComparison_of hw hn (hasSetValues_of hq s) hc (residual_of h2 hq h5 hc) (fun h => (hs
      h).elim)

/-- **The comparison for set 1**: here `δ₁ = δ₂` at the third level is needed. -/
theorem setComparison_zero_of (hw : Reference.Agrees Word.wickWords)
    (hn : HasSetCounts 0) (hd : TotalEntryOrders) (hc : RegulatedValueEqQuotient Reference.values 0)
    (h3 : GraphSumEqWordSum) (hg : WordSumEq 3) (hm : MassAgrees 3) (h2 :
        SetValueIsQuotient 0) (ha : (∀ P X, Physical P → IsOpenLineOnShell P X → ∀ k : ℕ, k ≤ 2 →
            X.d₁ (flavors P).openLine k = X.d₂ (flavors P).openLine k)) : SetComparison 0 := by
  have hq := exists_values_of h3 hd
  have h5 := quotientMatches_of (s := 0) h3 hm hg
  exact setComparison_of hw hn (hasSetValues_of hq 0) hc (residual_of h2 hq h5 hc) (fun _ => ha)

end

end QED.FourLoop.GroupV.Link
