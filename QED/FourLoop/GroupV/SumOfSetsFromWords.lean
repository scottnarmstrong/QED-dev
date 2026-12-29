/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainderConditions
public import QED.FourLoop.GroupV.SumOfSets
public import QED.FourLoop.GroupV.SeriesAlgebra

/-!
# The sum of the six sets from other values of the words

`isSumOfSets_of_agrees`: let `W` be word values that agree with the reference values
(`Reference.Agrees`). If at fixed regulators the graphs with one open line are the sum of the six
regulated integrals of `W`, for all counterterms with the conditions of the open line, then
`IsSumOfSets` holds. The identity for `W` is a hypothesis and is not proved here.
-/

@[expose] public section

open QED.WickModel QED.OrderNine MeasureTheory Filter Topology Set
open QED.DimReg.DilVal (orth measurableSet_orth)
open scoped Classical
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.GroupV

noncomputable section

/-- **`W` agrees with the reference values** in four dimensions for all words through total degree
four in photons and mass shifts, and the momentum integrals of the reference values converge. -/
def Reference.Agrees (W : WordValues) : Prop :=
  Reference.IsIntegrable ∧ ∀ t ∈ orth Photon, ∀ T w, IsIrreducibleWord T w →
    (∀ j : ℕ, T.card + j ≤ 4 → ∀ z : ℝ, |z - 1| < 1/32 →
      W.selfEnergyAt 4 t w j z = Reference.values.selfEnergyAt 4 t w j z) ∧
    ∀ p, IsPosition w (some p) → ∀ mag (j k : ℕ), T.card + j + k ≤ 4 →
      W.vertex mag 4 t w p j k = Reference.values.vertex mag 4 t w p j k

/-- In a tag convolution the two factors consume complementary tag sets. -/
private theorem card_add_card_sdiff {T U : Finset Photon} (hU : U ∈ T.powerset) :
    U.card + (T \ U).card = T.card := by
  have hsub := Finset.mem_powerset.mp hU
  rw [Finset.card_sdiff_of_subset hsub, Nat.add_sub_of_le (Finset.card_le_card hsub)]

/-- If the factors have minimum degrees j and k, so does their product at j+k. -/
private theorem mul_eq_zero_below {a b : Series} {j k : ℕ}
    (ha : ∀ T, T.card < j → a T = 0) (hb : ∀ T, T.card < k → b T = 0)
    (T : Finset Photon) (hT : T.card < j + k) : Series.mul a b T = 0 := by
  unfold Series.mul
  refine Finset.sum_eq_zero fun U hU => ?_
  have h := card_add_card_sdiff hU
  by_cases hu : U.card < j
  · rw [ha U hu, zero_mul]
  · rw [hb (T \ U) (by omega), mul_zero]

/-- Bare self-energy coefficients have no empty word. -/
private theorem bareSelfEnergy_empty (W : WordValues) (t : Times) (c : Sides) (a : Side) (j : ℕ) :
    bareSelfEnergy W 4 t c a j ∅ = 0 := by
  simp [bareSelfEnergy, irreducibleWords, IsIrreducibleWord]

/-- Reference matching supplies every self-energy coefficient up to total degree four. -/
private theorem bareSelfEnergy_eq_reference {W : WordValues} (hW : Reference.Agrees W)
    {t : Times} (ht : t ∈ orth Photon) (c : Sides) (a : Side) (j : ℕ) (T : Finset Photon)
    (hT : T.card + j ≤ 4) :
    bareSelfEnergy W 4 t c a j T = bareSelfEnergy Reference.values 4 t c a j T := by
  unfold bareSelfEnergy
  split
  · apply Finset.sum_congr rfl
    intro w hw
    have hproper : IsIrreducibleWord T (List.ofFn w) := (Finset.mem_filter.mp hw).2
    exact (hW.2 t ht T _ hproper).1 j hT 1 (by norm_num)
  · rfl

/-- Reference matching supplies every marked vertex coefficient up to total degree four. -/
private theorem bareVertex_eq_reference {W : WordValues} (hW : Reference.Agrees W)
    {t : Times} (ht : t ∈ orth Photon) (c : Sides) (mag : Bool) (j k : ℕ) (T : Finset Photon)
    (hT : T.card + j + k ≤ 4) :
    bareVertex W mag 4 t c j k T = bareVertex Reference.values mag 4 t c j k T := by
  unfold bareVertex
  apply Finset.sum_congr rfl
  intro w hw
  have hproper : IsIrreducibleWord T (List.ofFn w) := (Finset.mem_filter.mp hw).2
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_Ico.mp hp
  have hlegal : IsPosition (List.ofFn w) (some p) := by
    change 0 < p ∧ p < (List.ofFn w).length
    exact ⟨by omega, by simpa using hp₂⟩
  split
  · exact (hW.2 t ht T _ hproper).2 p hlegal mag j k hT
  · rfl

/-- Mass substitution only reads a jet whose order fits in the remaining tags. -/
private theorem subst_congr_of_low_orders {p q : ℕ → Series} {m : Series}
    (hm : m ∅ = 0) (h : ∀ j T, T.card + j ≤ 4 → p j T = q j T) :
    Series.subst p m = Series.subst q m := by
  funext T
  have hT : T.card ≤ 4 := by simpa using Finset.card_le_univ T
  simp only [Series.subst, Finset.sum_apply, Series.mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro U hU
  have hcard := card_add_card_sdiff hU
  by_cases hfit : U.card + j ≤ 4
  · rw [h j U hfit]
  · rw [pow_eq_zero_of_card_lt hm j (T \ U) (by omega), mul_zero, mul_zero]

/-- Iterating the mass equation preserves vanishing constant term and jet agreement. -/
private theorem massShift_eq_reference {W : WordValues} (hW : Reference.Agrees W)
    {t : Times} (ht : t ∈ orth Photon) (c : Sides) (a : Side) :
    massShift W 4 t c a = massShift Reference.values 4 t c a ∧ massShift W 4 t c a ∅ = 0 := by
  let F (V : WordValues) (m : Series) := -Series.subst (bareSelfEnergy V 4 t c a) m
  have hiter (n : ℕ) :
      (F W)^[n] 0 = (F Reference.values)^[n] 0 ∧ ((F W)^[n] 0) ∅ = 0 := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · unfold F
        rw [← ih.1, subst_congr_of_low_orders ih.2 (bareSelfEnergy_eq_reference hW ht c a)]
      · simp [F, Series.subst, Finset.sum_apply, Series.mul, bareSelfEnergy_empty]
  exact hiter 4

/-- A convolution with a factor of minimum degree j+k only needs low jets. -/
private theorem mul_eq_of_vertex_jets {p q b : Series} {j k : ℕ}
    (hb : ∀ U, U.card < j + k → b U = 0)
    (hpq : ∀ U, U.card + j + k ≤ 4 → p U = q U) : Series.mul p b = Series.mul q b := by
  funext T
  have hT : T.card ≤ 4 := by simpa using Finset.card_le_univ T
  unfold Series.mul
  refine Finset.sum_congr rfl fun U hU => ?_
  have hcard := card_add_card_sdiff hU
  by_cases hfit : U.card + j + k ≤ 4
  · rw [hpq U hfit]
  · rw [hb (T \ U) (by omega), mul_zero, mul_zero]

/-- The two mass powers pay for the two orders of the marked jet. -/
private theorem vertexSeries_eq_reference {W : WordValues} (hW : Reference.Agrees W)
    {t : Times} (ht : t ∈ orth Photon) (c : Sides) (mag : Bool) :
    vertexSeries W mag 4 t c = vertexSeries Reference.values mag 4 t c := by
  obtain ⟨hl, hl₀⟩ := massShift_eq_reference hW ht c Side.before
  obtain ⟨hr, hr₀⟩ := massShift_eq_reference hW ht c Side.after
  have hl₀' := congrFun hl.symm ∅ |>.trans hl₀
  have hr₀' := congrFun hr.symm ∅ |>.trans hr₀
  unfold vertexSeries
  rw [hl, hr]
  apply congrArg (fun f : Series => (if mag then 0 else Series.one) + f)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact mul_eq_of_vertex_jets
    (mul_eq_zero_below (pow_eq_zero_of_card_lt hl₀' j) (pow_eq_zero_of_card_lt hr₀' k))
    (bareVertex_eq_reference hW ht c mag j k)

/-- Matching both readings matches their series quotient. -/
private theorem renormalizedMoment_eq_reference {W : WordValues} (hW : Reference.Agrees W)
    {t : Times} (ht : t ∈ orth Photon) (c : Sides) :
    renormalizedMoment W 4 t c = renormalizedMoment Reference.values 4 t c := by
  unfold renormalizedMoment
  rw [vertexSeries_eq_reference hW ht c true, vertexSeries_eq_reference hW ht c false]

/-- Equality of the colour readings transfers to the sum of one stage. -/
private theorem logDensity_eq_reference {W : WordValues} (hW : Reference.Agrees W)
    {t : Times} (ht : t ∈ orth Photon) (s : SetIndex) :
    logDensity W s 4 t = logDensity Reference.values s 4 t := by
  unfold logDensity
  apply congrArg (fun z : ℂ => (normFactor 4 : ℂ) * z)
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [renormalizedMoment_eq_reference hW ht c]

/-- The reference and matching densities, and therefore their regulated integrals, agree at four. -/
theorem Reference.Agrees.density_and_regulatedValue {W : WordValues} (hW : Reference.Agrees W)
    (s : SetIndex) :
    (∀ t ∈ orth Photon, density W s 4 t = density Reference.values s 4 t) ∧
      regulatedValue W s = regulatedValue Reference.values s := by
  have hdens (t : Times) (ht : t ∈ orth Photon) :
      density W s 4 t = density Reference.values s 4 t := by
    unfold density
    rw [logDensity_eq_reference hW ht s]
  refine ⟨hdens, ?_⟩
  funext m r
  unfold regulatedValue
  apply MeasureTheory.setIntegral_congr_fun QED.DimReg.DilVal.measurableSet_orth
  intro t ht
  unfold regulatedDensity
  rw [hdens t ht]

/-- Apply the regulated sum identity to the remainder using its shell equations. -/
theorem isSumOfSets_of_agrees {W : WordValues} (hW : Reference.Agrees W)
    (hsum : ∀ P X, Physical P → IsOpenLineOnShell P X →
      openValue P X = ∑ s, regulatedValue W s P.m (P.mγ, P.Λ)) : IsSumOfSets := by
  refine ⟨hW.1, fun P D x hP hD hx => ?_⟩
  rw [hsum P (x.remainder D) hP (isOpenLineOnShell_remainder hP hD hx)]
  exact Finset.sum_congr rfl fun s _ =>
    congrFun (congrFun (hW.density_and_regulatedValue s).2 P.m) (P.mγ, P.Λ)

end

end QED.FourLoop.GroupV

end
