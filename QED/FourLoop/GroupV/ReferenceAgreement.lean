/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OneCrossing

/-!
# The density depends only on the values in the comparison

* `density_eq_of_agreesOnSet`, `regulatedValue_eq_of_agreesOnSet`: for a set with one crossing
  photon, word values that agree with the reference values in the sense of `Reference.AgreesOnSet`
  have the same density in four dimensions and the same regulated integral.

The mass shift of one side contains photons of that side only, and each factor of it takes at least
one photon. This limits the orders in the mass shift that occur.
-/

@[expose] public section

open QED.WickModel QED.OrderNine MeasureTheory Filter Topology Set
open QED.DimReg.DilVal (orth measurableSet_orth)
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- All photons of `T` have side `a`. -/
def AllOnSide (c : Sides) (a : Side) (T : Finset Photon) := ∀ i ∈ T, c i = a

/-- The series has nonzero values only at nonempty sets of photons with side `a`. -/
def IsSupportedOn (c : Sides) (a : Side) (x : Series) : Prop :=
  ∀ T, x T ≠ 0 → T.Nonempty ∧ AllOnSide c a T

variable {c : Sides} {a : Side} {x : Series} {T U : Finset Photon}

/-- Two complementary parts on one side. -/
theorem join (h₁ : AllOnSide c a U) (h₂ : AllOnSide c a (T \ U)) : AllOnSide c a T := by
  intro i hi
  by_cases h : i ∈ U
  · exact h₁ i h
  · exact h₂ i (Finset.mem_sdiff.mpr ⟨hi, h⟩)

/-- All photons count for their side. -/
theorem sideCount_eq_card (h : AllOnSide c a T) : sideCount c a T = T.card := by
  rw [sideCount, Finset.filter_eq_self.mpr h]

/-- No photon counts for another side. -/
theorem sideCount_eq_zero (h : AllOnSide c a T) {b : Side} (hne : a ≠ b) : sideCount c b T = 0 := by
  rw [sideCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i hi he => hne ((h i hi).symm.trans he)

/-- A nonzero product has a nonzero term. -/
theorem mul_support {b : Series} (h : Series.mul x b T ≠ 0) :
    ∃ U ⊆ T, x U ≠ 0 ∧ b (T \ U) ≠ 0 := by
  obtain ⟨U, hU, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨U, Finset.mem_powerset.mp hU, mul_ne_zero_iff.mp hn⟩

/-- A nonzero power has photons of one side only, and at least one for each factor. -/
theorem pow_support (hx : IsSupportedOn c a x) {j : ℕ} (h : Series.pow x j T ≠ 0) :
    AllOnSide c a T ∧ Reference.IsMassOrder T.card j := by
  induction j generalizing T with
  | zero =>
    have he : T = ∅ := by
      by_contra hn
      exact h (ite_eq_right hn)
    subst T
    simp [AllOnSide, Reference.IsMassOrder]
  | succ j ih =>
    rw [Series.pow] at h
    obtain ⟨V, hv, h₁, h₂⟩ := mul_support h
    obtain ⟨hp, hm⟩ := hx _ h₁
    obtain ⟨ht, hj, _⟩ := ih h₂
    refine ⟨join hm ht, ?_, fun _ => Nat.succ_pos _⟩
    have := Finset.card_sdiff_add_card_eq_card hv
    have := Finset.card_pos.mpr hp
    omega

/-- The self-energies of one side have photons of that side only. -/
theorem bareSelfEnergy_support (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (a : Side) (j : ℕ) :
    IsSupportedOn c a (bareSelfEnergy W d t c a j) := by
  intro T h
  unfold bareSelfEnergy at h
  split at h
  · rename_i ha
    obtain ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨(Finset.mem_filter.mp hw).2.1, ha⟩
  · exact (h rfl).elim

/-- One step of the equation for the mass shift keeps the side. -/
theorem step_support {p : ℕ → Series} (hp : ∀ j, IsSupportedOn c a (p j))
    (hx : IsSupportedOn c a x) : IsSupportedOn c a (-Series.subst p x) := by
  intro T h
  rw [Pi.neg_apply, neg_ne_zero, Series.subst, Finset.sum_apply] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨V, hv, h₁, h₂⟩ := mul_support hj
  obtain ⟨hp', hs⟩ := hp j _ h₁
  exact ⟨hp'.mono hv, join hs (pow_support hx h₂).1⟩

/-- So do all steps. -/
theorem iter_support {p : ℕ → Series} (hp : ∀ j, IsSupportedOn c a (p j)) (n : ℕ) :
    IsSupportedOn c a ((fun m => -Series.subst p m)^[n] 0) := by
  induction n with
  | zero => exact fun _ h => (h rfl).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_support hp ih

/-- The mass shift of one side has photons of that side only. -/
theorem massShift_support (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (a : Side) :
    IsSupportedOn c a (massShift W d t c a) :=
  iter_support (bareSelfEnergy_support W d t c a) 4

variable {W : WordValues} {s : SetIndex} {t : Times}

/-- The complement supplies j disjoint nonempty factors, so a nonzero
    term never calls a self-energy jet outside the colour budget. -/
theorem step_eq (hw : Reference.AgreesOnSet W s) (hc : IsInSet s c) (ht : t ∈ orth Photon)
    (ha : a = Side.before ∨ a = Side.after) (hx : IsSupportedOn c a x) :
    Series.subst (bareSelfEnergy W 4 t c a) x =
        Series.subst (bareSelfEnergy Reference.values 4 t c a) x := by
  funext T
  simp only [Series.subst, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro U hU
  by_cases h : Series.pow x j (T \ U) = 0
  · rw [h, mul_zero, mul_zero]
  obtain ⟨hside, hj, _⟩ := pow_support hx h
  by_cases hu : ∀ i ∈ U, c i = a
  · have hb : U.card + j ≤ sideCount c a Finset.univ := by
      apply le_trans _ (sideCount_mono c a (Finset.subset_univ T))
      rw [sideCount_eq_card (join hu hside),
          ← Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hU),
        Nat.add_comm U.card]
      exact Nat.add_le_add_right hj _
    unfold bareSelfEnergy
    rw [ite_eq_left hu, ite_eq_left hu]
    congr 1
    apply Finset.sum_congr rfl
    intro w hww
    exact ((hw.2 c hc t ht U _ (Finset.mem_filter.mp hww).2).1 a ha hu j hb).2
  · simp [bareSelfEnergy, hu]

/-- The two mass shifts are equal. -/
theorem massShift_eq (hw : Reference.AgreesOnSet W s) (hc : IsInSet s c) (ht : t ∈ orth Photon)
    (ha : a = Side.before ∨ a = Side.after) :
    massShift W 4 t c a = massShift Reference.values 4 t c a := by
  suffices h : ∀ n : ℕ,
      (fun m => -Series.subst (bareSelfEnergy W 4 t c a) m)^[n] 0 =
      (fun m => -Series.subst (bareSelfEnergy Reference.values 4 t c a) m)^[n] 0 from h 4
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact congrArg Neg.neg (step_eq hw hc ht ha
      (iter_support (bareSelfEnergy_support Reference.values 4 t c a) n))

/-- The powers of the two mass shifts next to a vertex. -/
def sideFactors (W : WordValues) (t : Times) (c : Sides) (j k : ℕ) :=
  Series.mul (Series.pow (massShift W 4 t c Side.before) j) (Series.pow (massShift W 4 t c
      Side.after) k)

/-- A nonzero term has orders in the two mass shifts that the photons on the two sides allow. -/
theorem isMassOrder_of_sideFactors {j k : ℕ} (hn : sideFactors W t c j k T ≠ 0) :
    Reference.IsMassOrder (sideCount c Side.before T) j ∧
        Reference.IsMassOrder (sideCount c Side.after T) k := by
  obtain ⟨V, hv, h₁, h₂⟩ := mul_support hn
  obtain ⟨hl, hj⟩ := pow_support (massShift_support W 4 t c Side.before) h₁
  obtain ⟨hr, hk⟩ := pow_support (massShift_support W 4 t c Side.after) h₂
  rw [← sideCount_sdiff_add c Side.before hv, ← sideCount_sdiff_add c Side.after hv,
    sideCount_eq_zero hr (show Side.after ≠ Side.before by decide), sideCount_eq_card hl,
        sideCount_eq_card hr,
    sideCount_eq_zero hl (show Side.before ≠ Side.after by decide), zero_add, add_zero]
  exact ⟨hj, hk⟩

/-- The vertices agree at these orders. -/
theorem vertex_eq (hw : Reference.AgreesOnSet W s) (hc : IsInSet s c) (ht : t ∈ orth Photon)
    {j k : ℕ} (hj : Reference.IsMassOrder (sideCount c Side.before (Finset.univ \ T)) j)
    (hk : Reference.IsMassOrder (sideCount c Side.after (Finset.univ \ T)) k) :
    bareVertex W true 4 t c j k T = bareVertex Reference.values true 4 t c j k T := by
  apply Finset.sum_congr rfl
  intro w hww
  apply Finset.sum_congr rfl
  intro p hp
  split
  · rename_i h
    exact ((hw.2 c hc t ht T _ (Finset.mem_filter.mp hww).2).2 p
      (isPosition_ofFn hp) h j k hj hk).2
  · rfl

/-- The moments with the mass shifts agree. -/
theorem vertexSeries_eq (hw : Reference.AgreesOnSet W s) (hc : IsInSet s c) (ht : t ∈ orth Photon) :
    vertexSeries W true 4 t c Finset.univ = vertexSeries Reference.values true 4 t c Finset.univ :=
        by
  have hl := massShift_eq hw hc ht (Or.inl (rfl : Side.before = Side.before))
  have hr := massShift_eq hw hc ht (Or.inr (rfl : Side.after = Side.after))
  simp only [vertexSeries, hl, hr, Pi.add_apply, Finset.sum_apply]
  refine congrArg (fun z : ℂ => (0 : Series) Finset.univ + z) ?_
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro U _
  change bareVertex W true 4 t c j k U * sideFactors Reference.values t c j k (Finset.univ \ U) =
    bareVertex Reference.values true 4 t c j k U *
        sideFactors Reference.values t c j k (Finset.univ \ U)
  by_cases hn : sideFactors Reference.values t c j k (Finset.univ \ U) = 0
  · rw [hn, mul_zero, mul_zero]
  obtain ⟨hj, hk⟩ := isMassOrder_of_sideFactors hn
  rw [vertex_eq hw hc ht hj hk]

/-- The renormalized moments agree. -/
theorem renormalizedMoment_eq (hw : Reference.AgreesOnSet W s) (hc : IsInSet s c) (ht :
    t ∈ orth Photon) :
    renormalizedMoment W 4 t c Finset.univ =
        renormalizedMoment Reference.values 4 t c Finset.univ := by
  have h : sideCount c Side.crossing Finset.univ = 1 := (congrArg Prod.fst hc).trans hw.1
  rw [renormalizedMoment_eq_vertexSeries _ _ _ _ h, renormalizedMoment_eq_vertexSeries _ _ _ _ h]
  exact vertexSeries_eq hw hc ht

/-- **Word values that agree with the reference on a set with one crossing photon give the same
density.** -/
theorem density_eq_of_agreesOnSet (hw : Reference.AgreesOnSet W s) (ht : t ∈ orth Photon) :
    density W s 4 t = density Reference.values s 4 t := by
  unfold density logDensity
  refine congrArg (fun z : ℂ => (normFactor 4 : ℂ) * z / ((∏ i, t i : ℝ) : ℂ)) ?_
  apply Finset.sum_congr rfl
  intro c _
  split
  · rename_i hc
    exact renormalizedMoment_eq hw hc ht
  · rfl

/-- **Word values that agree with the reference on a set with one crossing photon give the same
regulated integral.** -/
theorem regulatedValue_eq_of_agreesOnSet {W : WordValues} {s : SetIndex}
    (hw : Reference.AgreesOnSet W s) :
    regulatedValue W s = regulatedValue Reference.values s := by
  funext m r
  apply MeasureTheory.setIntegral_congr_fun measurableSet_orth
  intro t ht
  rw [regulatedDensity, regulatedDensity, density_eq_of_agreesOnSet hw ht]

end

end QED.FourLoop.GroupV

end
