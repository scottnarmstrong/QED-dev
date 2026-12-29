/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Projection
public import QED.FourLoop.GroupV.SoftLimit.ReadingLimit
public import QED.FourLoop.GroupV.SoftLimit.Series

/-!
# One soft crossing photon in the reading

`scaledReading_sub_erase_isBigO`: a soft crossing photon can be deleted from the reading. It leaves
the factor `softWeight`, and the error is of the order of the scale.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section

/-! ### Crossing coordinates -/

/-- The set `Z` as the photon `i` and the others. -/
private def insertEquiv {Z : Finset Photon} {i : Photon} (hi : i ∈ Z) :
    Unit ⊕ ↥(Z.erase i) ≃ Z where
  toFun := Sum.elim (fun _ => ⟨i, hi⟩) (fun l => ⟨l, Finset.mem_of_mem_erase l.2⟩)
  invFun l := if h : l.1 = i then .inl () else .inr ⟨l, Finset.mem_erase.mpr ⟨h, l.2⟩⟩
  left_inv := by
    rintro (⟨⟩ | l)
    · simp
    · simp [Finset.ne_of_mem_erase l.2]
  right_inv l := by
    dsimp
    split
    · next h => exact Subtype.ext h.symm
    · rfl

/-- A family on `Z` as the value at `i` and a family on the others. -/
private def joinEquiv {Z : Finset Photon} {i : Photon} (hi : i ∈ Z) (E : Type) [MeasurableSpace E] :
    E × (Z.erase i → E) ≃ᵐ (Z → E) :=
  ((MeasurableEquiv.funUnique Unit E).symm.prodCongr (MeasurableEquiv.refl _)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ ↥(Z.erase i) => E)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Z => E) (insertEquiv hi)))

/-- This identification keeps the volume. -/
private theorem measurePreserving_joinEquiv {Z : Finset Photon} {i : Photon} (hi : i ∈ Z) (E : Type)
    [MeasureSpace E] [SigmaFinite (volume : Measure E)] :
    MeasurePreserving (joinEquiv hi E) volume volume := by
  exact
    ((volume_measurePreserving_piCongrLeft (fun _ : Z => E) (insertEquiv hi)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Unit ⊕ ↥(Z.erase i) => E))).comp
      (((volume_preserving_funUnique Unit E).symm (MeasurableEquiv.funUnique Unit E)).prod
        (MeasurePreserving.id _))

/-- The value of the joined family at the photon `i` and at the others. -/
private theorem joinEquiv_apply {Z : Finset Photon} {i : Photon} (hi : i ∈ Z) {E :
    Type} [MeasurableSpace E]
    (x : E × (Z.erase i → E)) (l : Unit ⊕ ↥(Z.erase i)) :
    joinEquiv hi E x (insertEquiv hi l) = Sum.elim (fun _ => x.1) x.2 l := by
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Z => E)
    (insertEquiv hi) (Sum.elim (fun _ => x.1) x.2) l

/-- A product over `Z` as the factor of `i` and the product over the others. -/
private theorem prod_joinEquiv {Z : Finset Photon} {i : Photon} (hi : i ∈ Z)
    {E M : Type} [MeasurableSpace E] [CommMonoid M]
    (f : Photon → E → M) (x : E × (Z.erase i → E)) :
    (∏ l : Z, f l (joinEquiv hi E x l)) = f i x.1 * ∏ l : Z.erase i, f l (x.2 l) := by
  rw [← (insertEquiv hi).prod_comp (fun l : Z => f l (joinEquiv hi E x l)),
    Fintype.prod_sum_type, Fintype.prod_unique]
  simp only [joinEquiv_apply, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The joined family, extended by zero, is the extended family of the others with the value at `i`
changed. -/
private theorem extendByZero_joinEquiv {Z : Finset Photon} {i : Photon} (hi : i ∈ Z) {E : Type}
    [MeasurableSpace E] [Zero E] (x : E × (Z.erase i → E)) :
    extendByZero (joinEquiv hi E x) = Function.update (extendByZero x.2) i x.1 := by
  funext l
  by_cases hli : l = i
  · subst l
    simp only [extendByZero, hi, dite_true, Function.update_self]
    exact joinEquiv_apply hi x (Sum.inl ())
  · rw [Function.update_of_ne hli]
    by_cases hl : l ∈ Z
    · have he : l ∈ Z.erase i := Finset.mem_erase.mpr ⟨hli, hl⟩
      simp only [extendByZero, hl, he, dite_true]
      exact joinEquiv_apply hi x (Sum.inr ⟨l, he⟩)
    · have he : l ∉ Z.erase i := fun h => hl (Finset.mem_of_mem_erase h)
      simp [extendByZero, hl, he]

/-- The crossing photons without the photon `i`. -/
private theorem photonsOfKind_erase (c : Sides) (T : Finset Photon) (i : Photon) :
    photonsOfKind c (T.erase i) Side.crossing = (photonsOfKind c T Side.crossing).erase i :=
        Finset.filter_erase _ _ _

/-- The density contains the square of the scale. -/
private theorem photonDensity_scale {D : ℕ} [NeZero D] (s t : ℝ) (x : Fin D → ℝ) :
    photonDensity ⟨s, t⟩ x = photonDensity ⟨1, t⟩ x * (s : ℂ)^2 := by
  simp only [photonDensity, one_pow, one_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-! ### Readings after erasure -/

section Reading

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- A half word does not depend on the momentum of a photon that is not in it. -/
private theorem halfWordIntegral_update (K : LineAlgebra D A) (t u : Times) (x :
    MomentumSample D) (v : Photon → A)
    (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5) {i : Photon} (hi : i ∉ w) (p :
        Fin D → ℝ) :
    halfWordIntegral K t u (Function.update x i p) v U w a = halfWordIntegral K t u x v U w a := by
  have hMom (y : U → Fin D → ℝ) (e : Fin w.length) :
      (∑ l : Photon, if (w.take (e.val + 1)).count l = 1 then
        scaledMomentum (u l) (if hl : l ∈ U then y ⟨l, hl⟩ else Function.update x i p l) else 0) =
      ∑ l : Photon, if (w.take (e.val + 1)).count l = 1 then
        scaledMomentum (u l) (if hl : l ∈ U then y ⟨l, hl⟩ else x l) else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l = i
    · subst l
      have hc : (w.take (e.val + 1)).count i = 0 :=
        List.count_eq_zero_of_not_mem (fun h => hi (List.mem_of_mem_take h))
      simp [hc]
    · simp only [Function.update_of_ne hl]
  simp only [halfWordIntegral, hMom]

/-- A half does not depend on the momentum of a photon that is not in it. -/
private theorem halfSeries_update (K : LineAlgebra D A) (t u : Times) (x : MomentumSample D) (Z B :
    Finset Photon)
    (v : Photon → A) {i : Photon} (hiZ : i ∉ Z) (hiB : i ∉ B) (p : Fin D → ℝ) :
    halfSeries K t u (Function.update x i p) Z B v = halfSeries K t u x Z B v := by
  unfold halfSeries
  split
  · rfl
  · refine Finset.sum_congr rfl fun U hU => ?_
    refine Finset.sum_congr rfl fun f hf => ?_
    have hw : (List.ofFn f).toFinset = Z ∪ U := (Finset.mem_filter.mp hf).2.1
    have hiw : i ∉ List.ofFn f := by
      intro hi
      have hm : i ∈ Z ∪ U := hw ▸ List.mem_toFinset.mpr hi
      exact (Finset.mem_union.mp hm).elim hiZ (fun hiU => hiB (Finset.mem_powerset.mp hU hiU))
    simp only [halfWordIntegral_update K t u x v U _ _ hiw p]

/-- The projection of the halves does not depend on the momentum of a photon that is not in them.
-/
private theorem projectedHalves_update (R : GammaRep D A) (mag : Bool) (t u : Times) (c :
    Sides) (T : Finset Photon)
    (x : MomentumSample D) (ν : Photon → Fin D) {i : Photon} (hi : i ∉ T) (p : Fin D → ℝ) :
    projectedHalves R mag t u c T (Function.update x i p) ν = projectedHalves R mag t u c T x ν :=
        by
  have hn (a : Side) : i ∉ photonsOfKind c T a := fun h => hi (Finset.mem_filter.mp h).1
  have h {B : Type} [NormedRing B] [NormedAlgebra ℂ B] (K : LineAlgebra D B) (a : Side) (v :
      Photon → B) :=
    halfSeries_update K t u x _ _ v (hn Side.crossing) (hn a) p
  simp only [projectedHalves, halfBefore, halfBehind, h]

/-- Without a crossing photon only the charge of the tree is left. -/
private theorem projectedHalves_of_no_crossing [FiniteDimensional ℂ A] (hD : Even D)
    (R : GammaRep D A) (mag : Bool) (t u : Times)
    (c : Sides) (T : Finset Photon) (hZ : photonsOfKind c T Side.crossing = ∅) (x :
        MomentumSample D) (ν : Photon → Fin D) :
    projectedHalves R mag t u c T x ν = if mag = false ∧ T = ∅ then 1 else 0 := by
  by_cases hT : T = ∅
  · subst T
    obtain ⟨_, _, hred, htr⟩ :=
      GammaRep.projection_eq_trace_shell hD R (fun _ => 1) (fun _ => 1) 1 1 (fun _ _ => by simp)
    cases mag
    · have hc : projectedHalves R false t u c ∅ x ν =
        -1 / 4 * R.trace (R.lines.shellProj * (Complex.I • R.gamma 0)) := by
        simp only [projectedHalves, projection, Bool.false_eq_true, ite_false, photonsOfKind,
            Finset.filter_empty,
          halfSeries, ite_true, MulOpposite.unop_one, mul_one]
      rw [hc, htr]
      norm_num
    · simp [projectedHalves, projection, halfBefore, halfBehind, halfSeries, photonsOfKind, hred,
        ← Pi.zero_def]
  · have hs : photonsOfKind c T Side.before ≠ ∅ ∨ photonsOfKind c T Side.after ≠ ∅ := by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hall : ∀ k : Side, k = Side.crossing ∨ k = Side.before ∨ k = Side.after := by decide
      rcases hall (c i) with hz | hl | hr
      · have hz' : i ∈ photonsOfKind c T Side.crossing := Finset.mem_filter.mpr ⟨hi, hz⟩
        simp [hZ] at hz'
      · exact Or.inl (Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨hi, hl⟩))
      · exact Or.inr (Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨hi, hr⟩))
    rcases hs with hl | hr
    · simp [projectedHalves, projection, GammaRep.momentTrace, halfBefore, halfSeries, hZ, hT, hl]
    · simp [projectedHalves, projection, GammaRep.momentTrace, halfBehind, halfSeries, hZ, hT, hr]

/-- The readings with `n` crossing photons are the integrals of `readingIntegrand`. -/
private def IsIntegralOfHalves (R : GammaRep D A) (mag : Bool) (n : ℕ) : Prop :=
  ∀ t ∈ orth Photon, ∀ u ∈ unitScales, ∀ c T, (photonsOfKind c T Side.crossing).card = n →
    Integrable (readingIntegrand R mag t u c T) ∧
    scaledSeries D t u (fun w => vertexSeries wickWords mag D w c) T =
      ∫ x, readingIntegrand R mag t u c T x

/-- Without a crossing photon the reading is an integral over a point. -/
private theorem vertexSeries_eq_integral_of_no_crossing [FiniteDimensional ℂ A] (hD : Even D)
    (R : GammaRep D A) (mag : Bool) :
    IsIntegralOfHalves R mag 0 := by
  intro t _ u _ c T hc
  have hZ : photonsOfKind c T Side.crossing = ∅ := Finset.card_eq_zero.mp hc
  let : IsEmpty (↥(photonsOfKind c T Side.crossing)) :=
      ⟨fun l => Finset.notMem_empty l.1 (hZ ▸ l.2)⟩
  let k : ℂ := if mag = false ∧ T = ∅ then 1 else 0
  have hfun : readingIntegrand R mag t u c T = fun _ => k := by
    funext x
    simp only [readingIntegrand, projectedHalves_of_no_crossing hD R mag t u c T hZ,
        Fintype.prod_empty,
      Fintype.sum_unique, one_mul, k]
  rw [hfun, Measure.volume_pi_eq_dirac (0 : photonsOfKind c T Side.crossing → Fin D → ℝ)]
  refine ⟨integrable_const k, ?_⟩
  rw [integral_dirac]
  dsimp only [scaledSeries]
  rw [reading_of_no_crossing wickWords (D : ℝ) _ c T mag hZ]
  by_cases h : mag = false ∧ T = ∅
  · simp [h.1, h.2, k]
  · simp [h, k]

end Reading

/-! ### The pointwise error on the product space -/

section Error

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The weights of the photons `Z` times the sum of `F` over their indices. -/
private def crossingIntegrand (t u : Times) (Z : Finset Photon) (F : MomentumSample D → (Photon →
    Fin D) → ℂ)
    (x : Z → Fin D → ℝ) : ℂ :=
  (∏ l : Z, photonDensity ⟨u l, t l⟩ (x l)) * ∑ ν : Z → Fin D, F (extendByZero x) (extendByZero ν)

/-- The reading without the photon `i` as an integral over the other crossing photons. -/
private theorem vertexSeries_erase_eq_integral (R : GammaRep D A) (mag : Bool) {n : ℕ}
    (hBA : IsIntegralOfHalves R mag n)
    {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (c : Sides) (T : Finset Photon)
    (hc : (photonsOfKind c T Side.crossing).card = n + 1) {i : Photon} (hi :
        i ∈ photonsOfKind c T Side.crossing) :
    Integrable (crossingIntegrand t u ((photonsOfKind c T Side.crossing).erase i) (projectedHalves
        R mag t u c (T.erase i))) ∧
      scaledSeries (D : ℝ) t u (fun w => vertexSeries wickWords mag (D : ℝ) w c) (T.erase i) =
        ∫ x, crossingIntegrand t u ((photonsOfKind c T Side.crossing).erase i) (projectedHalves R
            mag t u c (T.erase i)) x := by
  have he : (photonsOfKind c (T.erase i) Side.crossing).card = n := by
    rw [photonsOfKind_erase, Finset.card_erase_of_mem hi, hc, Nat.add_sub_cancel]
  have h := hBA t ht u hu c (T.erase i) he
  change Integrable (crossingIntegrand t u (photonsOfKind c (T.erase i) Side.crossing)
    (projectedHalves R mag t u c (T.erase i))) ∧
      scaledSeries (D : ℝ) t u (fun w => vertexSeries wickWords mag (D : ℝ) w c) (T.erase i) =
        ∫ x, crossingIntegrand t u (photonsOfKind c (T.erase i) Side.crossing)
          (projectedHalves R mag t u c (T.erase i)) x at h
  rw [photonsOfKind_erase] at h
  exact h

/-- The integrand of the factor of a soft crossing photon. -/
private def softKernel (s : ℝ) (p : Fin D → ℝ) : ℂ :=
  photonDensity ⟨1, s⟩ p / (scaledMomentum 1 p 0) ^ 2

/-- The difference that `GammaRep.HasPhotonDeletion` bounds. -/
private def deletionError (R : GammaRep D A) (mag : Bool) (t u : Times) (c : Sides) (T :
    Finset Photon)
    (τ : ℝ) (x : MomentumSample D) (ν : Photon → Fin D) (i : Photon) : ℂ :=
  (τ : ℂ) ^ 2 * (∑ μ, projectedHalves R mag t u c T x (Function.update ν i μ)) -
    (scaledMomentum 1 (x i) 0 ^ 2)⁻¹ * projectedHalves R mag t u c (T.erase i) x ν

/-- The integrand of the reading minus the product of `softKernel` and the integrand without the
photon `i`. -/
private def deletionIntegrand (R : GammaRep D A) (mag : Bool) (t u : Times) (c : Sides) (T :
    Finset Photon)
    {i : Photon} (hi : i ∈ photonsOfKind c T Side.crossing) (x : (Fin D →
        ℝ) × ((photonsOfKind c T Side.crossing).erase i → Fin D → ℝ)) : ℂ :=
  readingIntegrand R mag t u c T (joinEquiv hi _ x) -
    softKernel (t i) x.1 *
      crossingIntegrand t u ((photonsOfKind c T Side.crossing).erase i) (projectedHalves R mag t u
          c (T.erase i)) x.2

/-- The integrand of the difference as a sum of `deletionError` over the indices of the other
crossing photons. -/
private theorem deletionIntegrand_eq (R : GammaRep D A) (mag : Bool) (t : Times) (S :
    Finset Photon) (τ : ℝ)
    (c : Sides) (T : Finset Photon) {i : Photon} (hi : i ∈ photonsOfKind c T Side.crossing) (hiS :
        i ∈ S)
    (x : (Fin D → ℝ) × ((photonsOfKind c T Side.crossing).erase i → Fin D → ℝ)) :
    let u := softScales S τ
    let y := extendByZero (joinEquiv hi _ x)
    deletionIntegrand R mag t u c T hi x =
      (photonDensity ⟨1, t i⟩ x.1 * ∏ l : (photonsOfKind c T Side.crossing).erase i,
          photonDensity ⟨u l, t l⟩ (x.2 l)) *
        ∑ ν : (photonsOfKind c T Side.crossing).erase i → Fin D,
          deletionError R mag t u c T τ y (extendByZero ν) i := by
  let Z := photonsOfKind c T Side.crossing
  let W := Z.erase i
  let u := softScales S τ
  let y := extendByZero (joinEquiv hi _ x)
  have hsum :
      (∑ ν : Z → Fin D, projectedHalves R mag t u c T y (extendByZero ν)) =
        ∑ ν : W → Fin D, ∑ μ : Fin D, projectedHalves R mag t u c T y (Function.update
            (extendByZero ν) i μ) := by
    rw [← (joinEquiv hi (Fin D)).toEquiv.sum_comp (fun ν => projectedHalves R mag t u c T y
        (extendByZero ν)),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
    exact congrArg (projectedHalves R mag t u c T y) (extendByZero_joinEquiv hi (μ, ν))
  have hremove (ν : W → Fin D) :
      projectedHalves R mag t u c (T.erase i) (extendByZero x.2) (extendByZero ν) =
        projectedHalves R mag t u c (T.erase i) y (extendByZero ν) := by
    dsimp only [y]
    rw [extendByZero_joinEquiv, projectedHalves_update R mag t u c (T.erase i) _ _
        (Finset.notMem_erase i T)]
  have hy : y i = x.1 := by simp [y, extendByZero_joinEquiv]
  have hden : photonDensity ⟨u i, t i⟩ x.1 = photonDensity ⟨1, t i⟩ x.1 * (τ : ℂ) ^ 2 := by
    simpa only [u, softScales, ite_eq_left hiS] using photonDensity_scale τ (t i) x.1
  change (∏ l : Z, photonDensity ⟨u l, t l⟩ (joinEquiv hi _ x l)) *
      (∑ ν : Z → Fin D, projectedHalves R mag t u c T y (extendByZero ν)) -
        softKernel (t i) x.1 * ((∏ l : W, photonDensity ⟨u l, t l⟩ (x.2 l)) *
          ∑ ν : W → Fin D, projectedHalves R mag t u c (T.erase i) (extendByZero x.2)
              (extendByZero ν)) =
    (photonDensity ⟨1, t i⟩ x.1 * ∏ l : W, photonDensity ⟨u l, t l⟩ (x.2 l)) *
      ∑ ν : W → Fin D, deletionError R mag t u c T τ y (extendByZero ν) i
  rw [prod_joinEquiv hi (fun l p => photonDensity ⟨u l, t l⟩ p) x, hden, hsum]
  simp_rw [hremove]
  simp only [softKernel, deletionError, hy, Finset.sum_sub_distrib, ← Finset.mul_sum,
    div_eq_mul_inv]
  ring

/-- The weight of the joined family, with the scale `1` for the photon `i`. -/
private theorem crossingWeight_joinEquiv (t u : Times) {Z : Finset Photon} {i : Photon} (hi :
    i ∈ Z) (N : ℕ)
    (x : (Fin D → ℝ) × (Z.erase i → Fin D → ℝ)) :
    crossingWeight t (Function.update u i 1) Z N (joinEquiv hi _ x) =
      (‖photonDensity ⟨1, t i⟩ x.1‖ * ∏ l : Z.erase i, ‖photonDensity ⟨u l, t l⟩ (x.2 l)‖) *
        aspectWeight Z (extendByZero (joinEquiv hi _ x)) N := by
  let u' := Function.update u i 1
  have hprod : (∏ l : Z.erase i, ‖photonDensity ⟨u' l, t l⟩ (x.2 l)‖) =
      ∏ l : Z.erase i, ‖photonDensity ⟨u l, t l⟩ (x.2 l)‖ := by
    refine Finset.prod_congr rfl fun l _ => ?_
    change ‖photonDensity ⟨Function.update u i 1 l, t l⟩ (x.2 l)‖ = _
    rw [Function.update_of_ne (Finset.ne_of_mem_erase l.2)]
  change crossingWeight t u' Z N (joinEquiv hi _ x) = _
  rw [crossingWeight, prod_joinEquiv hi (fun l p => ‖photonDensity ⟨u' l, t l⟩ p‖) x, hprod,
    aspectWeight_extendByZero, show u' i = 1 from Function.update_self i 1 u]

/-- The bound of the integrand of the difference. -/
private theorem norm_deletionIntegrand_le (R : GammaRep D A) (mag : Bool) (t : Times) (S :
    Finset Photon)
    (c : Sides) (T : Finset Photon) {n : ℕ} (hc : (photonsOfKind c T Side.crossing).card = n + 1)
    {i : Photon} (hi : i ∈ photonsOfKind c T Side.crossing) (hiS : i ∈ S) {C τ : ℝ} {N : ℕ}
    (hdel : ∀ (y : MomentumSample D) (ν : Photon → Fin D),
      ‖deletionError R mag t (softScales S τ) c T τ y ν i‖ *
        (∏ l ∈ (photonsOfKind c T Side.crossing).erase i, (softScales S τ l)^2) ≤
          τ * C * aspectWeight (photonsOfKind c T Side.crossing) y N)
    (x : (Fin D → ℝ) × ((photonsOfKind c T Side.crossing).erase i → Fin D → ℝ)) :
    let u := softScales S τ
    ‖deletionIntegrand R mag t u c T hi x‖ * (∏ l ∈ (photonsOfKind c T Side.crossing).erase i,
        u l ^ 2) ≤
      ((D : ℝ) ^ n * (τ * C)) *
        crossingWeight t (Function.update u i 1) (photonsOfKind c T Side.crossing) N (joinEquiv hi
            _ x) := by
  let Z := photonsOfKind c T Side.crossing
  let W := Z.erase i
  let u := softScales S τ
  let y := extendByZero (joinEquiv hi _ x)
  let p := ∏ l ∈ W, u l ^ 2
  let F (ν : W → Fin D) := deletionError R mag t u c T τ y (extendByZero ν) i
  let K := (D : ℝ) ^ n * (τ * C)
  have hW : W.card = n := by
    change (Z.erase i).card = n
    rw [Finset.card_erase_of_mem hi, show Z.card = n + 1 from hc, Nat.add_sub_cancel]
  have hcard : Fintype.card (W → Fin D) = D ^ n := by
    simp [Fintype.card_pi, Finset.prod_const, hW]
  have hsum : ‖∑ ν, F ν‖ * p ≤ K * aspectWeight Z y N := by
    calc
      _ ≤ (∑ ν, ‖F ν‖) * p :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Finset.prod_nonneg fun l _ => sq_nonneg (u l))
      _ = ∑ ν, ‖F ν‖ * p := Finset.sum_mul _ _ _
      _ ≤ ∑ _ν : W → Fin D, τ * C * aspectWeight Z y N :=
        Finset.sum_le_sum fun ν _ => hdel y (extendByZero ν)
      _ = _ := by simp [hcard, nsmul_eq_mul, K, mul_assoc]
  let b := ‖photonDensity ⟨1, t i⟩ x.1‖ * ∏ l : W, ‖photonDensity ⟨u l, t l⟩ (x.2 l)‖
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  change ‖deletionIntegrand R mag t u c T hi x‖ * p ≤ K * _
  calc
    _ = b * (‖∑ ν, F ν‖ * p) := by
      rw [deletionIntegrand_eq R mag t S τ c T hi hiS x, norm_mul, norm_mul, Complex.norm_prod,
          mul_assoc]
    _ ≤ b * (K * aspectWeight Z y N) := mul_le_mul_of_nonneg_left hsum hb
    _ = _ := by rw [crossingWeight_joinEquiv]; exact mul_left_comm _ _ _

end Error

/-! ### Integration and the soft limit -/

/-- Without the photon `i` in `S` its scale is `1`. -/
private theorem softScales_erase (S : Finset Photon) (i : Photon) (τ : ℝ) :
    softScales (S.erase i) τ = Function.update (softScales S τ) i 1 := by
  funext l
  by_cases hl : l = i
  · subst l
    simp [softScales]
  · simp [softScales, hl]

/-- The product of the squares of the scales, with the scale `1` for the photon `i`. -/
private theorem prod_update_one_sq {Z : Finset Photon} {i : Photon} (hi : i ∈ Z) (u : Times) :
    (∏ l ∈ Z, (Function.update u i 1 l)^2) = ∏ l ∈ Z.erase i, u l ^ 2 := by
  rw [← Finset.prod_erase_mul Z (fun l => (Function.update u i 1 l)^2) hi,
    Function.update_self, one_pow, mul_one]
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

section Integral

/-- The integral of a function minus a product. -/
private theorem integral_sub_mul {X Y Z : Type}
    [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    (e : X × Y ≃ᵐ Z) (he : MeasurePreserving e volume volume) {F : Z → ℂ} {K : X → ℂ} {G : Y → ℂ}
    (hF : Integrable F) (hK : Integrable K) (hG : Integrable G) :
    (∫ x, F (e x) - K x.1 * G x.2) = (∫ x, F x) - (∫ y, K y) * ∫ x, G x := by
  have hF' : Integrable (F ∘ e) := he.integrable_comp_of_integrable hF
  calc
    _ = (∫ x, F (e x)) - ∫ x : X × Y, K x.1 * G x.2 := integral_sub hF' (hK.mul_prod hG)
    _ = _ := congrArg₂ (· - ·) (he.integral_comp' F) (integral_prod_mul K G)

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The integral of the difference is the reading minus the factor times the reading without the
photon `i`. -/
private theorem integral_deletionIntegrand (R : GammaRep D A) (mag : Bool) {n : ℕ}
    (hBA : IsIntegralOfHalves R mag (n + 1)) (hBAred : IsIntegralOfHalves R mag n)
    {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (c : Sides) (T : Finset Photon)
    (hc : (photonsOfKind c T Side.crossing).card = n + 1) {i : Photon} (hi :
        i ∈ photonsOfKind c T Side.crossing) :
    (∫ x, deletionIntegrand R mag t u c T hi x) =
      scaledSeries (D : ℝ) t u (fun w => vertexSeries wickWords mag (D : ℝ) w c) T -
        softWeight (D : ℝ) t i *
          scaledSeries (D : ℝ) t u (fun w => vertexSeries wickWords mag (D : ℝ) w c) (T.erase i) :=
              by
  let F := readingIntegrand R mag t u c T
  let G := crossingIntegrand t u ((photonsOfKind c T Side.crossing).erase i) (projectedHalves R mag
      t u c (T.erase i))
  let K := softKernel (D := D) (t i)
  obtain ⟨hF, hFval⟩ := hBA t ht u hu c T hc
  obtain ⟨hG, hGval⟩ := vertexSeries_erase_eq_integral R mag hBAred ht hu c T hc hi
  have hK : Integrable K ∧ (∫ y, K y) = softWeight (D : ℝ) t i :=
    integral_photonDensity_div_sq D (t i) (mem_orth.mp ht i)
  calc
    _ = (∫ x, F x) - (∫ y, K y) * ∫ x, G x :=
      integral_sub_mul (joinEquiv hi _) (measurePreserving_joinEquiv hi _) hF hK.1 hG
    _ = _ := congrArg₂ (· - ·) hFval.symm (congrArg₂ (· * ·) hK.2 hGval.symm)

/-- The bound of the integral of the difference. -/
private theorem norm_integral_deletionIntegrand_le (R : GammaRep D A) (mag : Bool) (t u :
    Times) (c : Sides) (T : Finset Photon)
    {i : Photon} (hi : i ∈ photonsOfKind c T Side.crossing) (hu : u ∈ unitScales)
    {n N : ℕ} {C M τ : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hWeight : Integrable (crossingWeight (D := D) t (Function.update u i 1) (photonsOfKind c T
        Side.crossing) N))
    (hMoment : (∫ x, crossingWeight (D := D) t (Function.update u i 1) (photonsOfKind c T
        Side.crossing) N x) ≤
      M * ∏ l ∈ (photonsOfKind c T Side.crossing).erase i, u l ^ 2)
    (hPoint : ∀ x, ‖deletionIntegrand R mag t u c T hi x‖ * (∏ l ∈ (photonsOfKind c T
        Side.crossing).erase i, u l ^ 2) ≤
      ((D : ℝ) ^ n * (τ * C)) *
        crossingWeight t (Function.update u i 1) (photonsOfKind c T Side.crossing) N (joinEquiv hi
            _ x)) :
    ‖∫ x, deletionIntegrand R mag t u c T hi x‖ ≤ ((D : ℝ) ^ n * C * M) * τ := by
  let p := ∏ l ∈ (photonsOfKind c T Side.crossing).erase i, u l ^ 2
  let K := (D : ℝ) ^ n * (τ * C)
  let weight := crossingWeight (D := D) t (Function.update u i 1) (photonsOfKind c T Side.crossing)
      N
  let e := joinEquiv hi (Fin D → ℝ)
  have hp : 0 < p := Finset.prod_pos fun l _ => pow_pos (mem_orth.mp hu.2 l) _
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (Nat.cast_nonneg D) _) (mul_nonneg hτ hC)
  have he : MeasurePreserving e volume volume := measurePreserving_joinEquiv hi (Fin D → ℝ)
  have hInt : ‖∫ x, (p : ℂ) * deletionIntegrand R mag t u c T hi x‖ ≤
      ∫ x, K * weight (e x) := by
    refine norm_integral_le_of_norm_le ((he.integrable_comp_of_integrable hWeight).const_mul K)
      (Eventually.of_forall fun x => ?_)
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
        mul_comm p] using hPoint x
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    integral_const_mul, he.integral_comp' weight] at hInt
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ K * ∫ x, weight x := hInt
    _ ≤ K * (M * p) := mul_le_mul_of_nonneg_left hMoment hK
    _ = _ := by dsimp only [K]; ring

end Integral

section

/-- **One soft crossing photon is deleted** from the reading. -/
theorem scaledReading_sub_erase_isBigO (n m : ℕ) (t : Times) (ht : t ∈ orth Photon)
    (S : Finset Photon) (c : Sides) (T : Finset Photon)
    (hc : (photonsOfKind c T Side.crossing).card = n + 1) (i : Photon) (hi : i ∈ T ∩ S)
    (hic : c i = Side.crossing) (mag : Bool) :
    let f := scaledReading wickWords mag c t S (evenDim m)
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun τ => f τ T - softWeight (evenDim m) t i * f τ (T.erase i)) (fun τ : ℝ => τ) := by
  have hiZ : i ∈ photonsOfKind c T Side.crossing :=
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hi).1, hic⟩
  have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
  let D : ℕ := 4 + 2 * m
  have hD : 4 ≤ D := by dsimp [D]; omega
  let : NeZero D := ⟨by omega⟩
  have hEven : Even D := ⟨2 + m, by dsimp [D]; omega⟩
  have hcast : (D : ℝ) = evenDim m := by simp [D, evenDim, Nat.cast_add, Nat.cast_mul]
  obtain ⟨A, hring, halg, hfin, ⟨R⟩⟩ := exists_gammaRep D
  let := hring
  let := halg
  let := hfin
  have hDelete := (GammaRep.halves_bounds hEven hD R).2.2
  have hBA {k : ℕ} (hk : k ≠ 0) : IsIntegralOfHalves R mag k := fun t ht u hu c T hT =>
    GammaRep.reading_eq_integral_halves hEven R k (Nat.one_le_iff_ne_zero.mpr hk) mag t ht u hu c T
      hT
  have hBAred : IsIntegralOfHalves R mag n := by
    by_cases hn : n = 0
    · subst n
      exact vertexSeries_eq_integral_of_no_crossing hEven R mag
    · exact hBA hn
  obtain ⟨C, N, hC, hDel⟩ := hDelete t ht
  obtain ⟨M, _, hWeight⟩ := integral_prod_photonDensity_le D t ht N
  change Asymptotics.IsBigO (𝓝[>] 0)
    (fun τ => scaledReading wickWords mag c t S (evenDim m) τ T -
      softWeight (evenDim m) t i * scaledReading wickWords mag c t S (evenDim m) τ (T.erase i))
          (fun τ : ℝ => τ)
  rw [← hcast]
  refine Asymptotics.IsBigO.of_bound ((D : ℝ) ^ n * C * M) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ
  let u := softScales S τ
  have hu : u ∈ unitScales := softScales_mem S hτ
  obtain ⟨hW, hWval⟩ :=
    hWeight (softScales (S.erase i) τ) (softScales_mem (S.erase i) hτ) (photonsOfKind c T
        Side.crossing)
  rw [softScales_erase] at hW hWval
  rw [prod_update_one_sq hiZ] at hWval
  change ‖scaledReading wickWords mag c t S (D : ℝ) τ T -
    softWeight (D : ℝ) t i * scaledReading wickWords mag c t S (D : ℝ) τ (T.erase i)‖ ≤
      ((D : ℝ) ^ n * C * M) * ‖τ‖
  rw [Real.norm_eq_abs, abs_of_pos hτ.1, scaledReading,
    rescaledSeries_eq_scaledSeries _ t S _ T hτ.1,
    rescaledSeries_eq_scaledSeries _ t S _ (T.erase i) hτ.1,
    ← integral_deletionIntegrand R mag (hBA n.succ_ne_zero) hBAred ht hu c T hc hiZ]
  apply norm_integral_deletionIntegrand_le R mag t u c T hiZ hu hτ.1.le hC.le hW hWval
  intro x
  apply norm_deletionIntegrand_le R mag t S c T hc hiZ hiS
  intro y ν
  exact hDel S τ hτ c T mag y ν i (Finset.mem_inter.mpr ⟨hiZ, hiS⟩)

end

end

end

end QED.FourLoop.GroupV.SoftLimit
