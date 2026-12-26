/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Amplitude
public import QED.FourLoop.Groups.LevelTwoCount
public import QED.FourLoop.Groups.LevelTwoValue
public import QED.FourLoop.Groups.Limits

/-!
# Two forms of the subtraction for the groups II(a) and II(c)

Form 1 (`Groups/Limits.lean`): the sum of the group and of the five graphs with one level-`2`
electron counterterm, where this counterterm is a given triple `s = (d₁, d₂, d_m)`.

Form 2 (`Groups/Amplitude.lean`): the group, plus what the sum of all open-line graphs changes when
`s` is subtracted from the level-`2` electron counterterms.

The two are equal for every triple `s`, all counterterms, all parameters and all momenta, if
`ε > 0`: `family_isSetIIa_or_levelTwo` and `family_isSetIIc_or_levelTwo`. The reasons:
* the graphs of the groups II(a) and II(c) have no counterterm of level `2`;
* an open-line graph with a counterterm of level `2` is one of the five graphs, and its value is
  linear in the coefficients.

The condition `ε > 0` is used only for the linearity: the integral of a sum is the sum of the
integrals if the integrands are integrable, and for `ε > 0` they are. The limit `ε → 0⁺` in the
statements on the groups reads only `ε > 0`.
-/

@[expose] public section

open Complex QED.WickModel QED.OrderNine QED.OrderNine.Campaign

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### The groups II(a) and II(c) have no counterterm of level two -/

theorem six_le_vertexOrder {t : Graded.CtVertex κ} (ht : g t = 2) : 6 ≤ vertexOrder g t.1 := by
  have h2 : 2 ≤ (κ t.1).order := by
    have h := t.2
    revert h
    cases κ t.1 <;> decide
  rw [vertexOrder, dite_eq_left t.2, show g ⟨t.1, t.2⟩ = 2 from ht]
  omega

/-- If some vertices have total order `4` in a graph of order nine, there is no counterterm of
level `2`. -/
theorem level_ne_two (hg : Graded.gradedOrder κ g = 9) (S : Finset (Fin N))
    (hS : ∑ t ∈ S, vertexOrder g t = 4) (t : Graded.CtVertex κ) : g t ≠ 2 := by
  intro ht
  have h6 := six_le_vertexOrder ht
  have htot : ∑ t, vertexOrder g t = 9 := (OpenCatalogue.sum_cost g).trans hg
  by_cases h : t.1 ∈ S
  · have := Finset.single_le_sum (f := vertexOrder g) (fun _ _ => Nat.zero_le _) h
    omega
  · have := Finset.sum_le_univ_sum_of_nonneg (f := vertexOrder g) (s := insert t.1 S)
      fun _ => Nat.zero_le _
    rw [Finset.sum_insert h] at this
    omega

theorem IsSetIIa.level_ne_two (h : IsSetIIa C g) (hg : Graded.gradedOrder κ g = 9)
    (t : Graded.CtVertex κ) : g t ≠ 2 := by
  obtain ⟨s, x, y, t', -, -, he, -⟩ := h
  exact FourLoop.level_ne_two hg _ he.2.2.2.2 t

theorem IsSetIIc.level_ne_two (h : IsSetIIc C g) (hg : Graded.gradedOrder κ g = 9)
    (t : Graded.CtVertex κ) : g t ≠ 2 := by
  classical
  obtain ⟨s, x, y, x', y', t', -, -, he, -, hn, he', -⟩ := h
  refine FourLoop.level_ne_two hg (Finset.univ.filter (SameElement C x.1) ∪
    Finset.univ.filter (SameElement C x'.1)) ?_ t
  rw [Finset.sum_union]
  · have a := he.2.2.2.2
    have b := he'.2.2.2.2
    convert congrArg₂ (· + ·) a b
  · refine Finset.disjoint_left.mpr fun v hv hv' => hn ?_
    exact (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hv').2.symm

/-! ### Sums over graphs -/

/-- The sum of the graphs with the property `S` is the sum over those with and without `T`. -/
theorem shapeAmplitude_split (S T : Selection) (P : Params) (D : Ct) (p' p : Momentum) (ε : ℝ) :
    shapeAmplitude S P D p' p ε =
      shapeAmplitude (fun C g => S C g ∧ T C g) P D p' p ε +
        shapeAmplitude (fun C g => S C g ∧ ¬ T C g) P D p' p ε := by
  classical
  funext μ
  ext i j
  simp only [shapeAmplitude, Pi.add_apply, Graded.familyVertex, Matrix.add_apply, Matrix.of_apply,
    ← mul_add, ← and_assoc]
  refine congrArg _ ?_
  unfold Graded.selectedPart
  simp only [← mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun C => T C g), Finset.filter_filter,
    Finset.filter_filter]

/-- Two shapes that agree on the 1PI graphs of order nine have the same sum of graphs. -/
theorem shapeAmplitude_congr {S T : Selection}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → (S C g ↔ T C g)) :
    shapeAmplitude S = shapeAmplitude T :=
  selected_congr fun C g hg => and_congr_right fun hi => h C g hg hi

/-- The sum of graphs without a counterterm of level `2` does not read this level. -/
theorem shapeAmplitude_only {S : Selection}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → S C g → ∀ t, g t ≠ 2)
    {A B : Ct} (ho : Donor.Only A B) (P : Params) :
    shapeAmplitude S P A = shapeAmplitude S P B := by
  classical
  funext p' p ε μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Matrix.of_apply, Graded.selectedPart]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun C hC => congrArg _ ?_))
  have hC := (Finset.mem_filter.mp hC).2
  exact Donor.congr { P with ε } ho C g (h C g (Finset.mem_filter.mp hg).2 hC.1 hC.2) p' p μ i j

/-- With vanishing coefficients at level `2` the five graphs are zero. -/
theorem shapeAmplitude_levelTwo_zero {A : Ct} (h₁ : ∀ f, A.d₁ f 2 = 0) (h₂ : ∀ f, A.d₂ f 2 = 0)
    (hm : ∀ f, A.dm f 2 = 0) (P : Params) (p' p : Momentum) (ε : ℝ) :
    shapeAmplitude (fun C g => IsLevelTwoInsertion C g) P A p' p ε = 0 := by
  classical
  funext μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Matrix.of_apply, Graded.selectedPart,
    Pi.zero_apply, Matrix.zero_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ => mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun C hC =>
      mul_eq_zero_of_right _ ?_))
  obtain ⟨-, ho, t₀, ht, -⟩ := (Finset.mem_filter.mp hC).2
  have hp : κ t₀.1 ≠ .photonCt := by
    obtain ⟨v, hv, -⟩ := ho t₀.1
    exact hv ▸ v.2
  have hamp (φ : Graded.Flavoring Fields κ) (k : Line C → Momentum) :
      Graded.contractionAmplitude { P with ε } (flavors P) A C φ g (fun _ => p) (fun _ => p' - p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) = 0 := by
    unfold Graded.contractionAmplitude
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
      Finset.sum_eq_zero fun lor _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left
        (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ t₀.1) ?_) _) _)
    simp only [dite_eq_right t₀.2, Subtype.coe_eta, ht, h₁, h₂, hm, mul_zero]
    unfold Wick.vertexFactor
    split
    · exact absurd (by assumption) t₀.2
    · simp
    · simp
    · exact absurd (by assumption) hp
  simp only [Graded.contractionValue, Graded.regulatedAmplitude, hamp, mul_zero,
    Finset.sum_const_zero, TwoLoop.jointEnergyFirstIntegral, MeasureTheory.integral_zero]

/-! ### The five graphs and the open line -/

/-- The change of the sum of all open-line graphs, in terms of the five graphs. -/
theorem openLine_sub {A B : Ct} (ho : Donor.Only A B) (P : Params) (p' p : Momentum) (ε : ℝ)
    (μ i j : Fin 4) :
    shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P A p' p ε μ i j -
        shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P B p' p ε μ i j =
      (1 / I) * (Donor.five { P with ε } A p' p μ i j - Donor.five { P with ε } B p' p μ i j) :=
  Donor.difference ho P p' p μ i j ε

/-- **The five graphs at the triple `s` are the change of the open-line graphs when `s` is
subtracted.** The change is the same for all counterterms `E` with the level-`2` photon counterterm
of `D`. -/
theorem levelTwo_eq_openLine_sub (P : Params) (D E : Ct)
    (hE₃ : E.d₃ 2 = D.d₃ 2) (s : ℝ × ℝ × ℝ) (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => IsLevelTwoInsertion C g) P
        (D.withLevel 2 (fun _ => s) (D.d₃ 2)) p' p ε =
      shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P E p' p ε -
        shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P
          (Donor.remove ⟨s.1, s.2.1, s.2.2⟩ E) p' p ε := by
  let W : Ct := D.withLevel 2 (fun _ => s) (D.d₃ 2)
  let Z : Ct := D.withLevel 2 (fun _ => 0) (D.d₃ 2)
  have hWZ : Donor.Only W Z := fun n hn => by simp [W, Z, Graded.Counterterms.withLevel, hn]
  have hopen (A : Ct) : shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P A p' p ε =
      shapeAmplitude (fun C g => IsLevelTwoInsertion C g) P A p' p ε +
        shapeAmplitude (fun C g => ThreeLoop.IsOpenLineOnly C ∧ ¬ IsLevelTwoInsertion C g)
          P A p' p ε := by
    rw [shapeAmplitude_split _ (fun C g => IsLevelTwoInsertion C g)]
    refine congrArg (· + _) ?_
    exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g _ _ => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩) P) A) p') p) ε
  have hrest := congrFun (congrFun (congrFun (shapeAmplitude_only
    (S := fun C g => ThreeLoop.IsOpenLineOnly C ∧ ¬ IsLevelTwoInsertion C g)
    (fun C g hg hi hs t ht => hs.2 (isLevelTwoInsertion_of_level hg hi hs.1 ht)) hWZ P) p') p) ε
  have hzero := shapeAmplitude_levelTwo_zero (A := Z)
    (fun _ => by simp [Z, Graded.Counterterms.withLevel])
    (fun _ => by simp [Z, Graded.Counterterms.withLevel])
    (fun _ => by simp [Z, Graded.Counterterms.withLevel]) P p' p ε
  have hleft : shapeAmplitude (fun C g => IsLevelTwoInsertion C g) P W p' p ε =
      shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P W p' p ε -
        shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P Z p' p ε := by
    rw [hopen W, hopen Z, hzero, hrest]
    abel
  refine hleft.trans ?_
  have hP : 0 < ({ P with ε } : Params).ε := hε
  funext μ
  ext i j
  rw [Pi.sub_apply, Pi.sub_apply, Matrix.sub_apply, Matrix.sub_apply, openLine_sub hWZ,
    openLine_sub (Donor.only _ E)]
  have hz := five_add { P with ε } hP (A := Z) (B := Z) (E := Z)
    (by simp [levelTwo, Z, Graded.Counterterms.withLevel]) rfl rfl p' p μ i j
  have hs := five_add { P with ε } hP (A := E) (B := Donor.remove ⟨s.1, s.2.1, s.2.2⟩ E) (E := W)
    (by ext <;> simp [levelTwo, W, Donor.remove, Graded.Counterterms.withLevel]) rfl
    (by simp [W, Graded.Counterterms.withLevel, hE₃]) p' p μ i j
  rw [hs, left_eq_add.mp hz]
  ring

/-- The general form of the two bridges, for a group `S` of graphs that are not open-line graphs and
have no counterterm of level `2`. -/
theorem group_or_levelTwo {S : Selection}
    (h₂ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → S C g → ∀ t, g t ≠ 2)
    (hd : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      S C g → ¬ ThreeLoop.IsOpenLineOnly C)
    (P : Params) (D E : Ct) (hE₃ : E.d₃ 2 = D.d₃ 2) (s : ℝ × ℝ × ℝ)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => S C g ∨ IsLevelTwoInsertion C g) P
        (D.withLevel 2 (fun _ => s) (D.d₃ 2)) p' p ε =
      shapeAmplitude S P D p' p ε +
        (shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P E p' p ε -
          shapeAmplitude (fun C _ => ThreeLoop.IsOpenLineOnly C) P
            (Donor.remove ⟨s.1, s.2.1, s.2.2⟩ E) p' p ε) := by
  have ho : Donor.Only (D.withLevel 2 (fun _ => s) (D.d₃ 2)) D := fun n hn => by
    simp [Graded.Counterterms.withLevel, hn]
  rw [← levelTwo_eq_openLine_sub P D E hE₃ s p' p hε,
    ← congrFun (congrFun (congrFun (shapeAmplitude_only h₂ ho P) p') p) ε,
    shapeAmplitude_split _ S]
  refine congrArg₂ _ ?_ ?_
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g _ _ => ⟨fun h => h.2, fun h => ⟨.inl h, h⟩⟩) P) _) p') p) ε
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g _ _ => ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun hs =>
        hd C g hs h.1⟩⟩) P) _) p') p) ε

/-- **Group II(a) with the five level-two graphs at the triple `s`** is group II(a) plus the change
of the open-line graphs when `s` is subtracted from the level-`2` electron counterterms. It holds
for every triple `s`, all counterterms, parameters and momenta, and `ε > 0`. -/
theorem family_isSetIIa_or_levelTwo (P : Params) (D : Ct) (s : ℝ × ℝ × ℝ) (p' p : Momentum)
    {ε : ℝ} (hε : 0 < ε) :
    Graded.familyVertex { P with ε } (electronFlavors P) (D.withLevel 2 (fun _ => s) (D.d₃ 2))
        (fun C g => IsOnePI C ∧ (IsSetIIa C g ∨ IsLevelTwoInsertion C g)) 9 p' p =
      Graded.familyVertex { P with ε } (electronFlavors P) D
          (fun C g => IsOnePI C ∧ IsSetIIa C g) 9 p' p +
        (Graded.familyVertex { P with ε } (electronFlavors P) D
            (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9 p' p -
          Graded.familyVertex { P with ε } (electronFlavors P)
            (Donor.remove ⟨s.1, s.2.1, s.2.2⟩ D)
            (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9 p' p) :=
  group_or_levelTwo (S := fun C g => IsSetIIa C g) (fun _ _ hg _ h => h.level_ne_two hg)
    (fun _ _ h => h.not_openLineOnly) P D D rfl s
    p' p hε

/-- **Group II(c) with the five level-two graphs at the triple `s`.** As for II(a). The open-line
graphs may be taken at `D` with any other triple `r` already subtracted, because their change does
not depend on `r`. -/
theorem family_isSetIIc_or_levelTwo (P : Params) (D : Ct) (s : ℝ × ℝ × ℝ) (r : Donor.Slice)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    Graded.familyVertex { P with ε } (electronFlavors P) (D.withLevel 2 (fun _ => s) (D.d₃ 2))
        (fun C g => IsOnePI C ∧ (IsSetIIc C g ∨ IsLevelTwoInsertion C g)) 9 p' p =
      Graded.familyVertex { P with ε } (electronFlavors P) D
          (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p +
        (Graded.familyVertex { P with ε } (electronFlavors P) (Donor.remove r D)
            (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9 p' p -
          Graded.familyVertex { P with ε } (electronFlavors P)
            (Donor.remove ⟨s.1, s.2.1, s.2.2⟩ (Donor.remove r D))
            (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9 p' p) :=
  group_or_levelTwo (S := fun C g => IsSetIIc C g) (fun _ _ hg _ h => h.level_ne_two hg)
    (fun _ _ h => h.not_openLineOnly) P D (Donor.remove r D) rfl s p' p hε

end QED.FourLoop

end
