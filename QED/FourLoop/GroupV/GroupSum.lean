/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SumOfSets
public import QED.FourLoop.Groups.TotalSplit
public import QED.FourLoop.SetFour.GraphGroupB
public import QED.FourLoop.SetFour.GraphGroupC
public import QED.FourLoop.SetFour.GraphGroupD
public import QED.FourLoop.Results.GroupLimitD
public import QED.FourLoop.Statement.TargetForm
public import QED.FourLoop.Groups.LabelsL

/-!
# The sum of group V and the other groups

* `total_eq_otherAmplitude_add_amplitude`: at fixed regulators the vertex of order `e⁹` is the sum
  of the graphs outside group V and the graphs of group V, for any allocation of the counterterms.
* `isOrderNineCoefficient_add`: values for the groups I to IV and a value for group V add up to the
  coefficient of `(α/π)⁴`.
* `isOrderNineCoefficient_add_sum`: the same with the six sets of group V, under the hypothesis
  `IsSumOfSets`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open Filter Topology Set
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- The raw group V selection is the open-line amplitude. -/
private theorem openSector_eq_shape :
    openSector = shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) := rfl

/-- The dressed and quenched shares together give the two raw group I contributions. -/
private theorem groupI_split {P : Params} {D : Ct} (hp : Physical P) (hD : through P D)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    dressedVertex P D p' p ε + quenchedVertex P D p' p ε =
      shapeAmplitude (fun C g => IsSetIc C g) P D p' p ε +
      shapeAmplitude (fun C g => IsSetId C g) P D p' p ε := by
  rw [dressedVertex_add_quenchedVertex hp hD p' p hε]
  rw [shapeAmplitude_split (fun C g => IsSetIc C g ∨ IsSetId C g) (fun C g => IsSetIc C g)]
  have h {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
      ((IsSetIc C g ∨ IsSetId C g) ∧ IsSetIc C g ↔ IsSetIc C g) ∧
      ((IsSetIc C g ∨ IsSetId C g) ∧ ¬ IsSetIc C g ↔ IsSetId C g) := by
    have := not_isSetIc_and_isSetId (C := C) (g := g)
    tauto
  simp only [h]

/-- Split the fixed-prescription total at arbitrary shares. -/
theorem total_eq_otherAmplitude_add_amplitude (a : Choice) {P : Params} {D : Ct}
    (hp : Physical P) (hD : through P D) (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    total P D p' p ε = otherAmplitude a P D p' p ε + amplitude a P D p' p ε := by
  let x := a P D
  have hsplit :=
      total_split hp.toRegulated hD x.polarization x.dressedLine x.twoLoopPolarization
          x.polarizationChain p' p hε
  rw [raw_Ic, raw_Id_eq_shape, raw_IVa, raw_IVb, raw_IVc, raw_IVd] at hsplit
  change total P D p' p ε = _ at hsplit
  rw [hsplit, otherAmplitude, amplitude, openSector_eq_shape, Allocation.remainder]
  rw [add_assoc (knownPart P D p' p ε), ← groupI_split hp hD p' p hε]
  simp only [add_assoc, x]

/-- Turn a group limit into a block using its prescribed family of counterterms. -/
private theorem partsLimit_block {ι : Type} [Fintype ι] {Sel : ι → Selection}
    {Data : Params → Ct → (ι → Ct) → Prop} {E : Params → Ct → ι → Ct} {A : ℝ}
    (h : IsOrderNinePartsLimit (fun i => Sel i) Data A)
    (hE : ∀ P D, Physical P → through P D → Data P D (E P D)) :
    Block (fun P D p' p ε => ∑ i, shapeAmplitude (Sel i) P (E P D i) p' p ε) A := by
  intro P₀ he hm η hη
  have hCut : Cutoffs P₀ fun P => ∀ D, lower P D → ∀ X, Data P D X →
      ∃ Q > 0, ∀ p' p, OrderNine.shell P₀.m Q p' p →
        (∃ V, IsPartsVertexLimit P X (fun i => Sel i) p' p V) ∧
        ∀ V, IsPartsVertexLimit P X (fun i => Sel i) p' p V →
          test P₀ p' p V (fun z => ‖z - (A : ℂ)‖ < η) := by
    obtain ⟨RM, hRM⟩ := h P₀ he hm η hη
    refine ⟨RM, fun M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ ha hb => ?_⟩
    obtain ⟨δ, hδ, R, hR⟩ := hRM M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ ha hb
    refine ⟨δ, hδ, R, fun mγ Λ hγ hΛ hγ' hΛ' D hD X hX => ?_⟩
    obtain ⟨Q, hQ, hShell⟩ := ((hR mγ Λ hγ hΛ hγ' hΛ' _ rfl).2 D hD).2 X hX
    refine ⟨Q, hQ, ?_⟩
    rintro p' p ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact hShell p' p h₁ h₂ h₃ h₄ h₅ h₆
  apply Cutoffs.zip (ChainPilot.KS.physical he hm) hCut
  rintro P heP hmP ⟨hp, _⟩ hP D hD
  obtain ⟨Q, hQ, h⟩ := hP D hD.lower (E P D) (hE P D hp hD)
  refine ⟨Q, hQ, fun p' p hs => ?_⟩
  obtain ⟨⟨V, hV⟩, hTest⟩ := h p' p (hmP ▸ hs)
  obtain ⟨⟨F, hF⟩, hBound⟩ := hTest V hV
  refine ⟨V, F, ?_, ?_, ?_⟩
  · intro μ i j
    simpa only [Finset.sum_apply, Matrix.sum_apply, shapeAmplitude, flavors] using hV μ i j
  · simpa only [heP, hmP] using hF
  · simpa only [observable, heP] using hBound F hF

/-- Specialize the parts limit to a single graph selection. -/
private theorem singlePart_block {Sel : Selection}
    {Data : Params → Ct → (Unit → Ct) → Prop} {E : Params → Ct → Ct} {A : ℝ}
    (h : IsOrderNinePartsLimit (fun _ : Unit => Sel) Data A)
    (hE : ∀ P D, Physical P → through P D → Data P D (fun _ => E P D)) :
    Block (fun P D => shapeAmplitude Sel P (E P D)) A := by
  simpa only [Finset.univ_unique, Finset.sum_singleton] using partsLimit_block h hE

/-- A group without a replaced counterterm already uses the full block's counterterms. -/
private theorem limit_block {Sel : Selection} {A : ℝ} (h : IsOrderNineLimit Sel A) :
    Block (shapeAmplitude Sel) A :=
  singlePart_block (IsOrderNinePartsLimit.iff_limit.mpr h) (fun _ _ _ _ => rfl)

/-- An electron counterterm share gives a block at any level. -/
private theorem shareLimit_block {k : ℕ} {Sel : Selection}
    {Share : Params → Ct → Triple → Prop} {f : Params → Ct → Triple} {A : ℝ}
    (h : IsOrderNineShareLimitAt k Sel Share A)
    (hf : ∀ P D, Physical P → through P D → Share P D (f P D)) :
    Block (fun P D => shapeAmplitude Sel P (D.withLevel k (fun _ => f P D) (D.d₃ k))) A :=
  singlePart_block ((IsOrderNinePartsLimit.iff_shareLimitAt k).mpr h)
    (fun P D hp hD => ⟨f P D, hf P D hp hD, rfl⟩)

/-- A joint electron and photon counterterm share gives a block. -/
private theorem photonShareLimit_block {Sel : Selection}
    {Share : Params → Ct → Triple × ℝ → Prop} {f : Params → Ct → Triple × ℝ} {A : ℝ}
    (h : IsOrderNinePhotonShareLimit Sel Share A)
    (hf : ∀ P D, Physical P → through P D → Share P D (f P D)) :
    Block (fun P D => shapeAmplitude Sel P (withPhotonShare D (f P D))) A :=
  singlePart_block (IsOrderNinePartsLimit.iff_photonShareLimit.mpr h)
    (fun P D hp hD => ⟨f P D, hf P D hp hD, rfl⟩)

/-- Combine I(a,b) with the blocks at the dressed and quenched shares. -/
private theorem groupI_block {v : OtherValues} (hc : v.Holds) :
    Block (knownPart + dressedVertex + quenchedVertex) (knownValue + v.ic + v.id) := by
  unfold OtherValues.Holds at hc
  obtain ⟨hic, hid, _⟩ := hc
  have bic := photonShareLimit_block (f := dressedShare) hic fun _ _ hp hD =>
    (isDressedVPShareOnShell_iff hp hD.lower _).mpr rfl
  have dressed_eq :
      (fun P D => shapeAmplitude (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
        P (withPhotonShare D (dressedShare P D))) = dressedVertex := by
    funext P D p' p ε
    exact family_isSetIc_or_insertion P D (dressedShare P D) p' p ε
  rw [dressed_eq] at bic
  have bid := photonShareLimit_block (f := quenchedShare) hid fun _ _ hp hD =>
    (isQuenchedVPShareOnShell_iff hp hD.lower _).mpr rfl
  exact (known_block.add bic).add bid

/-- Combine the four group IV blocks. -/
private theorem groupIV_block {v : OtherValues} (hc : v.Holds) :
    Block (shapeAmplitude (fun C g => IsSetIVa C g) + shapeAmplitude (fun C g => IsSetIVb C g) +
      shapeAmplitude (fun C g => IsSetIVc C g) + shapeAmplitude (fun C g => IsSetIVd C g))
      (v.iva + v.ivb + v.ivc + v.ivd) := by
  unfold OtherValues.Holds at hc
  obtain ⟨_, _, _, _, _, _, hiva, hivb, hivc, hivd⟩ := hc
  exact (((limit_block hiva).add (limit_block hivb)).add (limit_block hivc)).add (limit_block hivd)

/-- Combine the group II and III blocks using the chosen allocation. -/
private theorem groupII_III_block {a : Choice} (ha : a.IsOnShell) {v : OtherValues} (hc : v.Holds) :
    Block (fun P D p' p ε =>
      let x := a P D
      shapeAmplitude (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g) P
        (D.withLevel 2 (fun _ => x.twoLoopPolarization) (D.d₃ 2)) p' p ε +
      shapeAmplitude (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g) P
        (D.withLevel 2 (fun _ => x.polarizationChain) (D.d₃ 2)) p' p ε +
      shapeAmplitude (fun C g => IsSetIIb C g ∨ IsLevelOneVPInsertion C g) P
        (atOne D x.polarization) p' p ε +
      ∑ i : GroupIIIPart, shapeAmplitude i.graphs P
        (GroupIIIPart.counterterms D x.polarization x.dressedLine i) p' p ε)
      (v.iia + v.iic + v.iib + v.iii) := by
  unfold OtherValues.Holds at hc
  obtain ⟨_, _, hiia, hiib, hiic, hiii, _⟩ := hc
  have biia := shareLimit_block (f := fun P D => (a P D).twoLoopPolarization)
    (isOrderNineShareLimitAt_two.mpr hiia) fun P D hp hD => (ha P D hp hD).2.1
  have biib := shareLimit_block (f := fun P D => (a P D).polarization)
    hiib fun P D hp hD => (ha P D hp hD).1.1
  have biic := shareLimit_block (f := fun P D => (a P D).polarizationChain)
    (isOrderNineShareLimitAt_two.mpr hiic) fun P D hp hD => (ha P D hp hD).2.2
  have biii := partsLimit_block (Sel := GroupIIIPart.graphs) (Data := IsGroupIIIData)
    (E := fun P D => GroupIIIPart.counterterms D (a P D).polarization (a P D).dressedLine)
    hiii fun P D hp hD => ⟨((a P D).polarization, (a P D).dressedLine), (ha P D hp hD).1, rfl⟩
  exact ((biia.add biic).add biib).add biii

/-- Add the blocks furnished by the other groups in the prescribed sum. -/
theorem block_otherAmplitude {a : Choice} (ha : a.IsOnShell) {v : OtherValues} (hc : v.Holds) :
    Block (otherAmplitude a) v.sum := by
  exact ((groupI_block hc).add (groupIV_block hc)).add (groupII_III_block ha hc)

/-- Use the exact fixed-prescription identity on a right neighbourhood of zero. -/
private theorem group_split (a : Choice) : Split (otherAmplitude a + amplitude a) := by
  intro P₀ he hm
  apply Cutoffs.zip (ChainPilot.KS.physical he hm) (ChainPilot.KS.physical he hm)
  rintro P _ _ ⟨hp, _⟩ _ D hD
  refine ⟨1, one_pos, fun p' p _ => ?_⟩
  exact eventually_nhdsWithin_of_forall fun ε hε =>
      (total_eq_otherAmplitude_add_amplitude a hp hD p' p hε).symm

/-- Combine group V with the other groups to obtain the full coefficient. -/
theorem isOrderNineCoefficient_add {v : OtherValues} {A : ℝ} (hClaims : v.Holds)
    (hV : IsGroupVCoefficient A) : IsOrderNineCoefficient (v.sum + A) := by
  obtain ⟨a, ha⟩ := exists_choice_isOnShell
  have h := (block_otherAmplitude ha hClaims).add ((isGroupVCoefficient_iff _).mp hV |>.2 a ha)
  exact isOrderNineCoefficient_iff_target.mpr
    ((h.total_of_split (group_split a)).target PowerCounting.Origin.available)

/-- **The coefficient from the groups I to IV and the six sets of group V.** The hypothesis
`IsSumOfSets` is not proved here. -/
theorem isOrderNineCoefficient_add_sum {v : SetIndex → ℝ} {u : OtherValues} (hClaims : u.Holds)
    (hAllocation : IsSumOfSets) (hSets : ∀ s, IsGroupVSetCoefficient s (v s)) :
    IsOrderNineCoefficient (u.sum + ∑ s, v s) :=
  isOrderNineCoefficient_add hClaims (isGroupVCoefficient_sum hAllocation hSets)

end

end QED.FourLoop.GroupV

end
