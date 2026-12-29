/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.ProductCoefficients

/-!
# The coefficients of the mass shift and of the vertex with this shift
-/

@[expose] public section

open QED.WickModel (Params)
open QED.ChainPilot.KS (Physical)
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The total of orders on one side is the order on this side. -/
private theorem deg_mono (side : Side) (n : ℕ) : SideOrders.total (oneSided side n) = n := by
  by_cases hs : side = Side.before <;> simp [oneSided, SideOrders.total, hs]

/-- Orders on the same side add up. -/
private theorem mono_add (side : Side) (m n : ℕ) :
    oneSided side m + oneSided side n = oneSided side (m + n) := by
  by_cases hs : side = Side.before <;> simp [oneSided, hs]

/-- At orders on one side, the product of two series on this side is the product in one variable. -/
private theorem star_liftSide_at_mono (side : Side) (a b : Coefficients) (n : ℕ) :
    OrderSeries.mul (onSide side a) (onSide side b) (oneSided side n) = convolution a b n := by
  by_cases hs : side = Side.before <;>
    simp [OrderSeries.mul, SideOrders.below, convolution, onSide, oneSided, SideOrders.total, hs,
        Finset.range_one]

/-- The lift sends one-variable convolution to convolution on the same side. -/
private theorem star_liftSide (side : Side) (a b : Coefficients) :
    OrderSeries.mul (onSide side a) (onSide side b) = onSide side (convolution a b) := by
  funext p
  by_cases hp : p = oneSided side (SideOrders.total p)
  · obtain ⟨n, rfl⟩ : ∃ n, p = oneSided side n := ⟨SideOrders.total p, hp⟩
    simpa [onSide, deg_mono] using star_liftSide_at_mono side a b n
  · rw [onSide, ite_eq_right hp, OrderSeries.mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    by_cases hside : r = oneSided side (SideOrders.total r)
    · have hcomp : p - r ≠ oneSided side (SideOrders.total (p - r)) := by
        intro hc
        have hsum : oneSided side (SideOrders.total r + SideOrders.total (p - r)) = p := calc
          _ = oneSided side (SideOrders.total r) + oneSided side (SideOrders.total (p - r)) :=
              (mono_add side _ _).symm
          _ = r + (p - r) := congrArg₂ (· + ·) hside.symm hc.symm
          _ = p := add_tsub_cancel_of_le (mem_sub_iff.mp hr)
        have hd := congrArg SideOrders.total hsum
        rw [deg_mono] at hd
        exact hp (hsum.symm.trans (congrArg (oneSided side) hd))
      simp [onSide, hcomp]
    · simp [onSide, hside]

/-- The unit series in one variable gives the unit series. -/
private theorem liftSide_unit (side : Side) : onSide side unitCoefficients = OrderSeries.one := by
  funext p
  have hm : oneSided side 0 = (0 : SideOrders) := by
    by_cases hs : side = Side.before <;> simp [oneSided, hs, Prod.zero_eq_mk]
  by_cases hp : p = 0
  · simp [hp, onSide, unitCoefficients, OrderSeries.one, show SideOrders.total (0 : SideOrders) =
      0 from rfl, hm]
  · have hd : SideOrders.total p ≠ 0 := by
      rcases p with ⟨z, l, r⟩
      change z + l + r ≠ 0
      intro h
      obtain ⟨rfl, rfl, rfl⟩ : z = 0 ∧ l = 0 ∧ r = 0 := by omega
      exact hp rfl
    simp [onSide, unitCoefficients, OrderSeries.one, hp, hd]

/-- The lift intertwines the two convolution powers. -/
private theorem iter_liftSide (side : Side) (a : Coefficients) (j : ℕ) :
    OrderSeries.pow (onSide side a) j = onSide side (convolutionPower a j) := by
  induction j with
  | zero => exact (liftSide_unit side).symm
  | succ j ih => rw [OrderSeries.pow, convolutionPower, ih, star_liftSide]

/-- A finite sum can be taken before or after lifting to a side. -/
private theorem liftSide_sum {ι : Type*} (side : Side) (s : Finset ι) (f : ι → Coefficients) :
    onSide side (∑ i ∈ s, f i) = ∑ i ∈ s, onSide side (f i) := by
  funext p
  by_cases hp : p = oneSided side (SideOrders.total p)
  · simp only [onSide, ite_eq_left hp, Finset.sum_apply]
  · simp [onSide, hp, Finset.sum_apply]

/-- Negation commutes with lifting to a side. -/
private theorem liftSide_neg (side : Side) (a : Coefficients) :
    onSide side (-a) = -(onSide side a) := by
  funext p
  by_cases hp : p = oneSided side (SideOrders.total p)
  · simp only [onSide, ite_eq_left hp, Pi.neg_apply]
  · simp [onSide, hp]

/-- A placed word for a self-energy has no external vertex. -/
private theorem named_none {T : Finset Photon} {u : PlacedWord} (hu : u ∈ placedWords false T) :
    u.p = none := by
  obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
  simpa [places] using hp

/-- A word without an external vertex has no insertions after it. -/
private theorem self_jets_empty {u : PlacedWord} (hu : u.p = none) {j k : ℕ} (hk : k ≠ 0) :
    u.massOrders j k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := (Finset.mem_filter.mp (show a ∈ Reference.massOrders u.sites u.cut j k from ha)).2.2.2
  have hc : u.cut = u.sites.length := by simp [PlacedWord.cut, hu]
  have hlt (i : Fin u.sites.length) : ¬ u.sites.length ≤ i.val := Nat.not_le.mpr i.isLt
  simp only [hc, hlt, ite_false, Finset.sum_const_zero] at h
  exact hk h.symm

/-- For a self-energy all mass insertions count as insertions before the external vertex. -/
private theorem self_jet (P : Params) (d : ℕ) :
    massJet P .self 1 d = massJetSplit P .self 1 d 0 := by
  funext n
  simp only [massJet, Finset.sum_apply]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    have hk : d - j ≠ 0 := by omega
    unfold massJetSplit
    split
    · refine Finset.sum_eq_zero fun u hu => ?_
      have hp := named_none (Finset.mem_filter.mp hu).1
      rw [self_jets_empty hp hk, Finset.sum_empty]
    · rfl
  · simp

/-- The coefficients of a finite sum are the sums of the coefficients. -/
private theorem reads_sum {ι : Type*} {P : Params} (h04 : HasCoefficientsBasic) (hP : Physical P)
    (b : SideOrders) (s : Finset ι) (f : ι → SidedSeries) (a : ι → OrderSeries)
    (hs : ∀ i ∈ s, HasCoefficients P b 1 4 (f i) (a i)) :
    HasCoefficients P b 1 4 (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  obtain ⟨_, hzero, hadd, _, _⟩ := h04 P hP b
  induction s using Finset.induction_on with
  | empty => simpa using hzero
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact hadd 1 4 _ _ _ _ (hs i (Finset.mem_insert_self i s))
        (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

/-- The power `j` of the mass shift starts at order `j`. -/
private theorem reads_side_power (h06 : HasCoefficientsPowInv) {P : Params} (hP : Physical P)
    {b : SideOrders} {side : Side} {f : SidedSeries} {a : Coefficients}
    (hf : HasCoefficients P b 1 4 f (onSide side a)) (j : ℕ) :
    HasCoefficients P b j 4 (sidedPow f j) (onSide side (convolutionPower a j)) := by
  simpa only [Nat.mul_one, iter_liftSide] using (h06 P hP b).1 1 f (onSide side a) hf j

/-- The substitution of a mass series into the bare self-energy, in terms of coefficients; from the
statements it depends on. -/
theorem hasCoefficients_withMass_of : HasCoefficientsBasic → HasCoefficientsMul →
    HasCoefficientsPowInv → HasCoefficientsWords Reference.values →
        HasCoefficientsWithMass Reference.values := by
  intro h04 h05 h06 h08 P hP b hb side hside f a _ hf
  obtain ⟨_, _, _, hneg, hmono⟩ := h04 P hP b
  have hterms (j : ℕ) (hj : j ∈ Finset.range 5) :
      HasCoefficients P b 1 4 (sidedMul (selfEnergyTerm Reference.values side j) (sidedPow f j))
        (onSide side (convolution (massJet P .self 1 j) (convolutionPower a j))) := by
    have hj4 : j ≤ 4 := Finset.mem_range_succ_iff.mp hj
    have hs := (h08 P hP b hb).1 side hside j hj4
    have hprod := h05 P hP b 1 j (4 - j) 4 4 _ _ _ _ hs
      (reads_side_power h06 hP hf j) (by omega) (by omega)
    refine hmono (1 + j) 4 1 4 _ _ (by omega) le_rfl ?_
    simpa only [star_liftSide, ← self_jet P j] using hprod
  have hr := hneg 1 4 _ _ (reads_sum h04 hP b _ _ _ hterms)
  have hcol :
      -(∑ j ∈ Finset.range 5, sidedMul (selfEnergyTerm Reference.values side j) (sidedPow f j)) =
        (fun c t => -Series.subst (bareSelfEnergy Reference.values 4 t c side) (f c t)) := by
    funext c t
    simp only [Pi.neg_apply, Finset.sum_apply, sidedMul, selfEnergyTerm, sidedPow, Series.subst]
  rw [hcol, ← liftSide_sum, ← liftSide_neg] at hr
  exact hr

/-- The zero series in one variable gives the zero series. -/
private theorem liftSide_zero (side : Side) : onSide side 0 = 0 := by
  funext p
  simp [onSide]

/-- There are no words without photons, so the mass series has no constant term. -/
private theorem mass_update_at_zero (P : Params) (a : Coefficients) :
    (-withMass P .self 1 a) 0 = 0 := by
  have hfirst : firstPhotons 0 = ∅ := by simp [firstPhotons]
  have hkeys : representatives false 0 = ∅ := by
    simp [representatives, hfirst, placedWords, irreducibleWords, IsIrreducibleWord]
  have hjet (d : ℕ) : massJet P .self 1 d 0 = 0 := by
    rw [self_jet]
    simp [massJetSplit, isVertex, hkeys]
  simp [withMass, Finset.sum_apply, convolution, Finset.range_one, hjet]

/-- The mass shift has the coefficients of `bareMassSeries`; from the statements it depends on. -/
theorem hasCoefficients_massShift_of : HasCoefficientsBasic →
    HasCoefficientsWithMass Reference.values → HasCoefficientsMassShift Reference.values := by
  intro h04 h09 P hP b hb side hside
  let update : Coefficients → Coefficients := fun a => -withMass P .self 1 a
  let massIter (n : ℕ) : SidedSeries := fun c t =>
    (fun m : Series => -Series.subst (bareSelfEnergy Reference.values 4 t c side) m)^[n] 0
  have hiter (n : ℕ) : (update^[n] 0) 0 = 0 ∧
      HasCoefficients P b 1 4 (massIter n) (onSide side (update^[n] 0)) := by
    induction n with
    | zero =>
        change (0 : Coefficients) 0 = 0 ∧ HasCoefficients P b 1 4 0 (onSide side 0)
        rw [liftSide_zero]
        exact ⟨rfl, (h04 P hP b).2.1⟩
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨mass_update_at_zero P _, ?_⟩
        simpa only [massIter, Function.iterate_succ_apply'] using
          h09 P hP b hb side hside (massIter n) (update^[n] 0) ih.1 ih.2
  exact (hiter 4).2

/-- The vertex after the substitution of the mass shift has the coefficients `withSideMasses`, for
the magnetic moment and for the charge; from the statements it depends on. -/
theorem hasCoefficients_vertexSeries_of : HasCoefficientsBasic → HasCoefficientsMul →
    HasCoefficientsPowInv → HasCoefficientsWords Reference.values →
        HasCoefficientsMassShift Reference.values → HasCoefficientsVertexSeries Reference.values :=
            by
  intro h04 h05 h06 h08 h10 P hP b hb
  obtain ⟨hone, _, hadd, _, hmono⟩ := h04 P hP b
  let massOn (side : Side) : SidedSeries := fun c t => massShift Reference.values 4 t c side
  let term (m : Bool) (j k : ℕ) : SidedSeries :=
    sidedMul (vertexTerm Reference.values m j k) (sidedMul (sidedPow (massOn Side.before) j)
        (sidedPow (massOn Side.after) k))
  have hleft := h10 P hP b hb Side.before (Or.inl rfl)
  have hright := h10 P hP b hb Side.after (Or.inr rfl)
  have hterms (m : Bool) (j k : ℕ) (hj : j ∈ Finset.range 5) (hk : k ∈ Finset.range 5) :
      HasCoefficients P b 1 4 (term m j k)
        (OrderSeries.mul (vertexJet P m j k) (OrderSeries.mul (onSide Side.before (convolutionPower
            (bareMassSeries P) j))
          (onSide Side.after (convolutionPower (bareMassSeries P) k)))) := by
    have hmass := h05 P hP b j k 4 4 4 _ _ _ _
      (reads_side_power h06 hP hleft j) (reads_side_power h06 hP hright k) (by omega) (by omega)
    have hvertex := (h08 P hP b hb).2 m j k
      (Finset.mem_range_succ_iff.mp hj) (Finset.mem_range_succ_iff.mp hk)
    have hprod := h05 P hP b 1 (j + k) (4 - (j + k)) 4 4 _ _ _ _
      hvertex hmass (by omega) (by omega)
    exact hmono (1 + (j + k)) 4 1 4 _ _ (by omega) le_rfl hprod
  have hfolded (m : Bool) : HasCoefficients P b 1 4
      (∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5, term m j k) (withSideMasses P m) := by
    unfold withSideMasses
    refine reads_sum h04 hP b _ _ _ (fun j hj => ?_)
    exact reads_sum h04 hP b _ _ _ (fun k hk => hterms m j k hj hk)
  have hreading (m : Bool) :
      (fun c t => GroupV.vertexSeries Reference.values m 4 t c) =
        (fun _ _ => if m then 0 else Series.one) +
          ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5, term m j k := by
    funext c t
    simp only [GroupV.vertexSeries, Pi.add_apply, Finset.sum_apply, term, sidedMul, vertexTerm,
        sidedPow, massOn]
  constructor
  · rw [hreading true]
    change HasCoefficients P b 1 4 (0 + _) (withSideMasses P true)
    rw [zero_add]
    exact hfolded true
  · rw [hreading false]
    exact hadd 0 4 _ _ _ _ hone (hmono 1 4 0 4 _ _ (Nat.zero_le 1) le_rfl (hfolded false))

end

end QED.FourLoop.GroupV.Link
