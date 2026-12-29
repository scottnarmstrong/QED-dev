/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The coefficients of powers and of the inverse, and the regulated integral of a set
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth mem_orth measurableSet_orth)
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- Each factor raises the first order by `l`; the coefficients hold through order four. -/
private theorem reads_powers (h05 : HasCoefficientsMul) {P : Params} (hP : Physical P)
    {b : SideOrders} (hone : HasCoefficients P b 0 4 (fun _ _ => Series.one) OrderSeries.one)
    {l : ℕ} {f : SidedSeries} {a : OrderSeries} (hf : HasCoefficients P b l 4 f a) (j : ℕ) :
    HasCoefficients P b (j * l) 4 (sidedPow f j) (OrderSeries.pow a j) := by
  induction j with
  | zero =>
    have hpow : sidedPow f 0 = (fun _ _ => Series.one) := by
      funext c t
      simp only [sidedPow, Series.pow]
    rw [Nat.zero_mul, hpow, OrderSeries.pow]
    exact hone
  | succ j ih =>
    rw [Nat.succ_mul, Nat.add_comm (j * l) l]
    exact h05 P hP b l (j * l) 4 4 4 f (sidedPow f j) a (OrderSeries.pow a j) hf ih
      (Nat.le_add_right 4 (j * l)) (Nat.le_add_right 4 l)

/-- The coefficients of the powers and of the inverse of a family are those of the powers and the
inverse of the series; from the statements it depends on. -/
theorem hasCoefficients_pow_inv_of : HasCoefficientsBasic → HasCoefficientsMul →
    HasCoefficientsPowInv := by
  intro h04 h05 P hP b
  obtain ⟨hone, hzero, hadd, hneg, hmono⟩ := h04 P hP b
  refine ⟨fun _ _ _ hf => reads_powers h05 hP hone hf, ?_⟩
  intro f a hf
  let g : SidedSeries := (fun _ _ => Series.one) - f
  let d : OrderSeries := OrderSeries.one - a
  have hg : HasCoefficients P b 0 4 g d := by
    simpa only [g, d, sub_eq_add_neg] using
      hadd 0 4 (fun _ _ => Series.one) (-f) OrderSeries.one (-a) hone (hneg 0 4 f a hf)
  have hsum (n : ℕ) : HasCoefficients P b 0 4 (∑ j ∈ Finset.range n, sidedPow g j)
      (∑ j ∈ Finset.range n, OrderSeries.pow d j) := by
    induction n with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using hmono 1 4 0 4 0 0 (by decide) le_rfl
          hzero
    | succ n ih =>
      have hp : HasCoefficients P b 0 4 (sidedPow g n) (OrderSeries.pow d n) := by
        simpa only [Nat.mul_zero] using reads_powers h05 hP hone hg n
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact hadd 0 4 _ _ _ _ ih hp
  have hinv : sidedInv f = ∑ j ∈ Finset.range 5, sidedPow g j := by
    funext c t
    simp only [sidedInv, Series.inv, Finset.sum_apply, sidedPow, g, Pi.sub_apply]
  rw [hinv, OrderSeries.inv]
  exact hsum 5

/-- The two side orders of a set are in increasing order, and the total order is four. -/
private theorem signature_bounds (s : SetIndex) :
    (setType s).2.1 ≤ (setType s).2.2 ∧ SideOrders.total (setType s) = 4 := by
  fin_cases s <;> decide

/-- An assignment of sides belongs to a set exactly if its side orders are those of the set, in one
of the two directions. -/
private theorem belongs_iff_profile_mem (s : SetIndex) (c : Sides) :
    IsInSet s c ↔ ordersOf c Finset.univ ∈ setOrders s := by
  let p := ordersOf c Finset.univ
  rcases hs : setType s with ⟨z, l, r⟩
  have hle : l ≤ r := by simpa only [hs] using (signature_bounds s).1
  have hdirs : setOrders s = {(z, l, r), (z, r, l)} := by simp only [setOrders, hs]
  change (p.1, min p.2.1 p.2.2, max p.2.1 p.2.2) = setType s ↔ p ∈ setOrders s
  rw [hs, hdirs, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases le_total p.2.1 p.2.2 with horder | horder
    · rw [min_eq_left horder, max_eq_right horder] at h
      exact Or.inl h
    · rw [min_eq_right horder, max_eq_left horder] at h
      exact Or.inr (congrArg (fun q : SideOrders => (q.1, q.2.2, q.2.1)) h)
  · rintro (h | h)
    · simp only [h, min_eq_left hle, max_eq_right hle]
    · simp only [h, min_eq_right hle, max_eq_left hle]

/-- In both directions the side orders of a set have the total four. -/
private theorem deg_of_dir {s : SetIndex} {p : SideOrders} (hp : p ∈ setOrders s) :
    SideOrders.total p = 4 := by
  rcases hs : setType s with ⟨z, l, r⟩
  have hdeg : SideOrders.total (z, l, r) = 4 := by simpa only [hs] using (signature_bounds s).2
  simp only [setOrders, hs, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact hdeg
  · simpa only [SideOrders.total, Nat.add_right_comm z l r] using hdeg

/-- Every assignment of sides belongs to `sidesOn` for all four photons. -/
private theorem full_palette : sidesOn (Finset.univ : Finset Photon) = Finset.univ := by
  ext c
  simp [sidesOn]

/-- The sum over the assignments of sides, ordered by their side orders. -/
private theorem totals_by_profile (P : Params) (s : SetIndex) (f : SidedSeries) :
    (∑ c ∈ Finset.univ with IsInSet s c, timeIntegral P Finset.univ (fun t => f c t Finset.univ)) =
      ∑ p ∈ setOrders s, sidedIntegral P Finset.univ p f := by
  have hmaps (c : Sides) (hc : c ∈ Finset.univ.filter (IsInSet s)) :
      ordersOf c Finset.univ ∈ setOrders s :=
    (belongs_iff_profile_mem s c).mp (Finset.mem_filter.mp hc).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun c => timeIntegral P Finset.univ (fun t => f c t Finset.univ))]
  apply Finset.sum_congr rfl
  intro p hp
  unfold sidedIntegral
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext c
  simp only [full_palette, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun hc => ⟨(belongs_iff_profile_mem s c).mpr (by rwa [hc]), hc⟩⟩

/-- The Schwinger parameters on the set of all photons are functions on the four photons. -/
private def fullClockEquiv : PhotonTimes (Finset.univ : Finset Photon) ≃ᵐ Times :=
  MeasurableEquiv.piCongrLeft (fun _ : Photon => ℝ) (Equiv.subtypeUnivEquiv Finset.mem_univ)

/-- For all four photons the extension of the parameters only changes the index type. -/
private theorem fullClockEquiv_apply (u : PhotonTimes (Finset.univ : Finset Photon)) :
    fullClockEquiv u = extendTimes Finset.univ u := by
  funext i
  let e : ↥(Finset.univ : Finset Photon) ≃ Photon := Equiv.subtypeUnivEquiv Finset.mem_univ
  change MeasurableEquiv.piCongrLeft (fun _ : Photon => ℝ) e u (e ⟨i, Finset.mem_univ i⟩) =
    extendTimes Finset.univ u i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp only [extendTimes, Finset.mem_univ, dite_eq_left]

/-- Positivity in every coordinate is invariant under reindexing. -/
private theorem fullClock_orth :
    Set.preimage fullClockEquiv (orth Photon) = orth (↥(Finset.univ : Finset Photon)) := by
  ext u
  simp only [Set.mem_preimage, mem_orth, fullClockEquiv_apply, extendTimes, Finset.mem_univ,
      dite_eq_left]
  exact ⟨fun h i => h i.val, fun h i => h ⟨i, Finset.mem_univ i⟩⟩

/-- This change of the index type preserves the volume on the positive parameters. -/
private theorem fullClock_preserving :
    MeasurePreserving fullClockEquiv (volume.restrict (orth (↥(Finset.univ : Finset Photon))))
      (volume.restrict (orth Photon)) := by
  rw [← fullClock_orth]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Photon => ℝ)
    (Equiv.subtypeUnivEquiv Finset.mem_univ)).restrict_preimage measurableSet_orth

/-- The sum of the integrands over the assignments of sides that belong to the set. -/
private def localColourSum (P : Params) (s : SetIndex) (f : SidedSeries) (u :
    PhotonTimes (Finset.univ : Finset Photon)) : ℂ :=
  ∑ c ∈ Finset.univ with IsInSet s c, regulated P Finset.univ (fun t => f c t Finset.univ) u

/-- For positive parameters the regulated integrand is the normalized sum over these assignments. -/
private theorem regulated_as_colours (P : Params) (s : SetIndex) (f : SidedSeries) (W : WordValues)
    (hAnswer : ∀ c, IsInSet s c → ∀ t ∈ orth Photon, renormalizedMoment W 4 t c Finset.univ =
        f c t Finset.univ) :
    Set.EqOn (regulatedDensity W s P.m (P.mγ, P.Λ) ∘ fullClockEquiv)
      (fun u => (normFactor 4 : ℂ) * localColourSum P s f u) (orth (↥(Finset.univ :
          Finset Photon))) := by
  intro u hu
  have ht : fullClockEquiv u ∈ orth Photon := by
    change u ∈ Set.preimage fullClockEquiv (orth Photon)
    rwa [fullClock_orth]
  have hsum : (∑ c : Sides, if IsInSet s c then renormalizedMoment W 4 (fullClockEquiv u) c
      Finset.univ else 0) =
      ∑ c ∈ Finset.univ with IsInSet s c, f c (fullClockEquiv u) Finset.univ := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl (fun c hc => hAnswer c (Finset.mem_filter.mp hc).2 _ ht)
  simp only [Function.comp_apply, regulatedDensity, density, logDensity, hsum]
  simp only [fullClockEquiv_apply, localColourSum, regulated, ← Finset.mul_sum, regulatorFactor,
      Complex.ofReal_div]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- The integral of this sum, with the factorials for each triple of side orders. -/
private theorem local_colour_integral (P : Params) (s : SetIndex) (f : SidedSeries) (a :
    OrderSeries)
    (hRead : ∀ b ∈ setOrders s, HasCoefficients P b 1 4 f a) :
    IntegrableOn (localColourSum P s f) (orth (↥(Finset.univ : Finset Photon))) ∧
      (∫ u in orth (↥(Finset.univ : Finset Photon)), localColourSum P s f u) =
        24 * ∑ p ∈ setOrders s, a p := by
  have hcard : (Finset.univ : Finset Photon).card = 4 := by simp
  have hInt (c : Sides) (hc : c ∈ Finset.univ.filter (IsInSet s)) :
      IntegrableOn (regulated P Finset.univ (fun t => f c t Finset.univ))
        (orth (↥(Finset.univ : Finset Photon))) := by
    have hp := (belongs_iff_profile_mem s c).mp (Finset.mem_filter.mp hc).2
    exact (((hRead _ hp).2.2 Finset.univ hcard.le).1 c le_rfl).1
  have hfac : ((Finset.univ : Finset Photon).card.factorial : ℂ) = 24 := by norm_num [hcard,
      Nat.factorial]
  have hSlice (p : SideOrders) (hp : p ∈ setOrders s) : sidedIntegral P Finset.univ p f =
      24 * a p := by
    rw [← hfac]
    exact ((hRead p hp).2.2 Finset.univ hcard.le).2 p le_rfl ((deg_of_dir hp).trans hcard.symm)
  constructor
  · exact integrable_finsetSum _ hInt
  · unfold localColourSum
    rw [integral_finsetSum _ hInt]
    change (∑ c ∈ Finset.univ with IsInSet s c, timeIntegral P Finset.univ (fun t => f c t
        Finset.univ)) =
      24 * ∑ p ∈ setOrders s, a p
    rw [totals_by_profile, Finset.mul_sum]
    exact Finset.sum_congr rfl hSlice

/-- At dimension four the exponent in the normalization is zero. -/
private theorem normFactor_four : (normFactor 4 : ℂ) = 1 / (24 * 256) := by
  have hexp : 4 * (2 - (4 : ℝ) / 2) = 0 := by norm_num
  norm_num [normFactor, hexp, Real.rpow_zero, Complex.ofReal_div]

/-- If a family has the coefficients `a` and equals the renormalized magnetic moment on the set
`s`, then the regulated integral of the set is `setCoefficient s a`. -/
theorem regulatedValue_eq_setCoefficient : RegulatedValueEqSetCoefficient := by
  intro P _ s f a hRead W hAnswer
  have hEq := regulated_as_colours P s f W hAnswer
  obtain ⟨hInt, hSum⟩ := local_colour_integral P s f a hRead
  have horth : MeasurableSet (orth (↥(Finset.univ : Finset Photon))) := measurableSet_orth
  constructor
  · apply (fullClock_preserving.integrable_comp_emb fullClockEquiv.measurableEmbedding).mp
    exact (integrableOn_congr_fun hEq horth).mpr (Integrable.const_mul hInt _)
  · calc
      regulatedValue W s P.m (P.mγ, P.Λ) =
          ∫ u in orth (↥(Finset.univ : Finset Photon)), regulatedDensity W s P.m (P.mγ,
              P.Λ) (fullClockEquiv u) :=
        (fullClock_preserving.integral_comp' _).symm
      _ = ∫ u in orth (↥(Finset.univ : Finset Photon)), (normFactor 4 :
          ℂ) * localColourSum P s f u :=
        setIntegral_congr_fun horth hEq
      _ = setCoefficient s a := by
        rw [integral_const_mul, hSum, normFactor_four, setCoefficient]
        ring

end

end QED.FourLoop.GroupV.Link
