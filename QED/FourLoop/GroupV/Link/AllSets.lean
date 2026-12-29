/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Agreement
public import QED.FourLoop.GroupV.Link.Renaming
public import QED.FourLoop.GroupV.Link.SideAssignments
public import QED.FourLoop.GroupV.Link.PowerCoefficients
public import QED.FourLoop.GroupV.Link.WordCoefficients
public import QED.FourLoop.GroupV.Link.QuotientCoefficients
public import QED.FourLoop.GroupV.Link.Contacts
public import QED.FourLoop.GroupV.Link.LoopSum
public import QED.FourLoop.GroupV.Link.LowerWard
public import QED.FourLoop.GroupV.Link.ShellValues
public import QED.FourLoop.GroupV.Link.MassSeries
public import QED.FourLoop.GroupV.Link.EnergyDerivative
public import QED.FourLoop.GroupV.Link.WardThirdLevel
public import QED.FourLoop.GroupV.Link.Rotation
public import QED.FourLoop.GroupV.Link.SelfEnergyIntegral
public import QED.FourLoop.GroupV.Link.Charge
public import QED.FourLoop.GroupV.Link.GraphSums
public import QED.FourLoop.GroupV.Link.SideWeights
public import QED.FourLoop.GroupV.Link.CatalogueFacts
public import QED.FourLoop.GroupV.Link.OpenSums
public import QED.FourLoop.GroupV.Link.CatalogueCodes
public import QED.FourLoop.GroupV.Link.GraphCounts
public import QED.FourLoop.GroupV.Link.Comparison
public import QED.FourLoop.GroupV.Link.MomentSums

/-!
# The comparison of the graphs with the regulated integral, for each set of group V
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open Filter Topology MeasureTheory

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- **The value of an entry with counterterms is a sum of values of its word with mass
insertions.** -/
private theorem entryValue_eq_sum : EntryValueEqSum :=
    entryValue_eq_sum_of integrable_jointIntegrand (entryIntegrand_eq_sum_of
        half_shift_le_re_denominator (lineWithContacts_eq_of contact_between_lines))

/-- **The sum over all entries is the series with the mass series in place of the mass
insertions**, times `1 + δ₁`; at order four a term with the difference of `δ₁` and `δ₂` at the
third level is left. -/
private theorem loopSum_eq : LoopSumEq := loopSum_eq_of entryValue_eq_sum (sum_insertionWeight_of
    sum_insertionCoeff) chainWeight_eq

/-- **The coefficients of a product of families are those of the product of the series.** -/
private theorem hasCoefficients_mul : HasCoefficientsMul :=
    hasCoefficients_mul_of splitProduct_integral sidedIntegral_mul
  sum_sidedIntegral_mul timeIntegral_mul sidesOn_union sum_factorial_mul_factorial

/-- A renaming of the photons does not change the value of a placed word: the places of the mass
insertions correspond, and so do the values. -/
private theorem bareValue_rename : BareValueRename := bareValue_rename_of integrable_jointIntegrand

/-- **The bare self-energies and vertices have the momentum integrals of the words as
coefficients.** -/
private theorem hasCoefficients_words : HasCoefficientsWords Reference.values := fun P hP b h =>
  ⟨hasCoefficients_selfEnergy timeIntegral_timeValue bareValue_rename sum_placedWords P hP b h,
      hasCoefficients_vertex timeIntegral_timeValue bareValue_rename sum_placedWords P hP b h⟩

/-- **The coefficients of the powers and of the inverse of a family** are those of the powers and
the inverse of the series. -/
private theorem hasCoefficients_pow_inv : HasCoefficientsPowInv :=
    hasCoefficients_pow_inv_of hasCoefficients_basic hasCoefficients_mul

/-- The substitution of a mass series into the bare self-energy, in terms of coefficients. -/
private theorem hasCoefficients_withMass : HasCoefficientsWithMass Reference.values :=
    hasCoefficients_withMass_of hasCoefficients_basic hasCoefficients_mul hasCoefficients_pow_inv
        hasCoefficients_words

/-- **The mass shift has the coefficients of `bareMassSeries`.** -/
private theorem hasCoefficients_massShift : HasCoefficientsMassShift Reference.values :=
    hasCoefficients_massShift_of hasCoefficients_basic hasCoefficients_withMass

/-- **The vertex after the substitution of the mass shift** has the coefficients `withSideMasses`,
for the magnetic moment and for the charge. -/
private theorem hasCoefficients_vertexSeries : HasCoefficientsVertexSeries Reference.values :=
    hasCoefficients_vertexSeries_of hasCoefficients_basic hasCoefficients_mul
        hasCoefficients_pow_inv hasCoefficients_words hasCoefficients_massShift

/-- **The regulated integral of the set `s` is its coefficient in the quotient of the magnetic
moment and the charge**, and the density is integrable. -/
private theorem regulatedValue_eq_quotient : ∀ s, RegulatedValueEqQuotient Reference.values s :=
    regulatedValue_eq_quotient_of regulatedValue_eq_setCoefficient hasCoefficients_vertexSeries
        hasCoefficients_mul hasCoefficients_pow_inv

/-- The side orders of a graph, read from its code. -/
private theorem entryOrders_of_code : EntryOrdersOfCode :=
    entryOrders_of_code_of (catalogueShape_of catalogue_facts) (catalogueWiring_of
        hasWiring_of_code)

/-- The limit `ε → 0⁺` after the rotation. -/
private theorem tendsto_integral_rotatedIntegrand : TendstoIntegralRotatedIntegrand :=
    tendsto_integral_rotatedIntegrand_of norm_rotatedIntegrand_le integrable_majorant
        physicalValue_eq

/-- **The charge of a graph is the momentum integral of its word.** -/
private theorem isChargeOf_entry : IsChargeOfEntry := isChargeOf_entry_of physicalValue_eq

/-- The codes of the graphs with given side orders are those of the words with counterterms with
these side orders. -/
private theorem codes_entriesWith : CodesEntriesWith :=
    codes_entriesWith_of vertex_codes entryOrders_of_code

/-- The side orders of a graph add up to its order. -/
theorem total_entryOrders : TotalEntryOrders := total_entryOrders_of vertex_codes
    entryOrders_of_code

/-- The graphs of the set `s` are those with the side orders of `s`, in both directions. -/
theorem setEntries_perm : ∀ s, SetEntriesPerm s := setEntries_perm_of vertex_codes
    entryOrders_of_code

/-- **The graphs with given side orders have values**, and their sum is the sum over the words with
counterterms. -/
theorem graphSum_eq_wordSum : GraphSumEqWordSum := graphSum_eq_wordSum_of codes_entriesWith
    (hasProjection_entry_of physicalValue_eq soft_entryVertex isChargeOf_entry)

/-- **The sum over the words with counterterms is the vertex series with the mass series on both
sides**, up to one term in set 1. -/
private theorem wordSum_eq : ∀ h, (h = 2 ∨ h = 3) → WordSumEq h :=
    wordSum_eq_of entryValue_eq_sum (sum_insertionWeight_sides_of sum_insertionCoeff) sideWeight_eq

/-- **The self-energy near the shell** has the limit `ε → 0⁺` given by the sum over all entries,
through order `h`. -/
private theorem tendsto_openSelfEnergy : TendstoOpenSelfEnergy 3 :=
    tendsto_openSelfEnergy_of selfEnergy_codes openSelfEnergy_eq_sum physicalValue_eq
        entrySelfEnergy_eq_integral integral_rotate tendsto_integral_rotatedIntegrand entry_treeCode

/-- **The charge of the vertex at rest** has the limit `ε → 0⁺` given by the sum over all entries,
through order `h`. -/
private theorem tendsto_openVertex : TendstoOpenVertex 3 :=
    tendsto_openVertex_of vertex_codes openVertex_eq_sum isChargeOf_entry entry_treeCode

/-- **The counterterms of the open line in terms of the words**: `δ₁ = δ₂` at the first two levels,
the mass series is `bareMassSeries`, and `1 + δ₁` is the inverse of the charge series. -/
private theorem series_eq_of_conditions : ∀ h, (h = 2 ∨ h = 3) → SeriesEqOfConditions h := by
  intro h hh
  have hle : h ≤ 3 := by omega
  have h1 : TendstoOpenSelfEnergy h := fun P D hP n hn hn' => tendsto_openSelfEnergy P D hP n hn
      (hn'.trans hle)
  have h2 : TendstoOpenVertex h := fun P D hP n hn hn' => tendsto_openVertex P D hP n hn (hn'.trans
      hle)
  exact series_eq_of_conditions_of h hh hasLowerWard_of_conditions
    (massSeries_equation_of h hh hasLowerWard_of_conditions (orderSum_eq_zero_of h hh
        (selfEnergyAtShell_of h1) h2) loopSum_eq) (bareMassSeries_unique_of withMass_congr)

/-- The conditions on the counterterms say that the sums over all entries vanish, through order
`h`. -/
private theorem orderSum_eq_zero : OrderSumEqZero 3 :=
  orderSum_eq_zero_of 3 (.inr rfl) (selfEnergyAtShell_of tendsto_openSelfEnergy) tendsto_openVertex

private theorem openVertex_eq_openField : (∀ P X, Physical P → IsOpenLineOnShell P X → ∀ k : ℕ,
    k ≤ 2 → X.d₁ (flavors P).openLine k = X.d₂ (flavors P).openLine k) :=
  openVertex_eq_openField_of_shell contourShift_bounds half_shift_le_re_denominator
      integrable_majorant integrable_jointIntegrand loopSum_eq hasLowerWard_of_conditions
          tendsto_openSelfEnergy
    orderSum_eq_zero hasDerivAt_line hasDerivAt_selfEnergyIntegrand_of
        norm_selfEnergyIntegrand_sub_le_of hasDerivAt_massJet_of hasDerivAt_orderSum_of
            hasDerivAt_orderSum_zero_of

/-- The comparison for the sets 2 to 6. -/
theorem setComparison_of_ne {s : SetIndex} (hs : s ≠ 0) : SetComparison s :=
  setComparison_of_ne_zero hs Word.reference_agrees_wickWords (hasSetCounts_of (setEntries_length
      s) (setProducts_length s)) total_entryOrders (regulatedValue_eq_quotient s)
          graphSum_eq_wordSum
    (wordSum_eq 2 (.inl rfl)) (massAgrees_of_series (series_eq_of_conditions 2 (.inl rfl)))
    (setValueIsQuotient total_entryOrders (setEntries_perm s))

/-- The comparison for set 1, which also needs the third level of the mass condition. -/
theorem setComparison_zero : SetComparison 0 :=
  setComparison_zero_of Word.reference_agrees_wickWords (hasSetCounts_of (setEntries_length 0)
      (setProducts_length 0)) total_entryOrders (regulatedValue_eq_quotient 0) graphSum_eq_wordSum
    (wordSum_eq 3 (.inr rfl)) (massAgrees_of_series (series_eq_of_conditions 3 (.inr rfl)))
    (setValueIsQuotient total_entryOrders (setEntries_perm 0)) openVertex_eq_openField

/-- **The comparison for each set of group V**: the numbers of its graphs and products; and at
fixed regulators the regulated integral of the set is the sum of the magnetic moments of its graphs
and products. -/
theorem setComparison (s : SetIndex) : SetComparison s := by
  by_cases hs : s = 0
  · exact hs ▸ setComparison_zero
  · exact setComparison_of_ne hs

/-- **The comparison for set 3.** This set has no products. -/
theorem setThreeMatches : SetThreeMatches := by
  have h := setComparison 2
  have he : setProducts 2 = [] := setProducts_eq_nil (by rfl)
  refine ⟨h.1.1, h.1.2.1, ?_, ?_⟩
  · have := List.length_eq_length_filter_add (l := setEntries 2) isBare
    have h1 : ((setEntries 2).filter isBare).length = 40 := h.1.1
    have h2 : ((setEntries 2).filter (fun e => !isBare e)).length = 168 := h.1.2.1
    omega
  · intro P D hP hj
    obtain ⟨hi, ⟨Y, hY⟩, hv⟩ := h.2 P D hP hj
    refine ⟨hi, ⟨Y.pauli, hY.1⟩, fun Z hZ => ⟨?_, ?_⟩⟩
    · exact soft_list_sum hZ
    · have := hv ⟨Z, 0⟩ ⟨hZ, by simp [he]⟩
      rwa [setGraphValue, he, List.map_nil, List.sum_nil, add_zero] at this

end

end QED.FourLoop.GroupV.Link
