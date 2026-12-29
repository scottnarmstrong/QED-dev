/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.HalfPairs
public import QED.FourLoop.GroupV.SoftLimit.PairIntegral

/-!
# The reading as an integral over the crossing photons

* `GammaRep.reading_eq_integral_halves`: the renormalized charge or magnetic moment with the photons
  `T`, at given scales, is an integral over the momenta of the crossing photons, if there is one.
  The integrand is the projection of the two halves; each half is the sum over all half words on its
  side of the external vertex, with the masses subtracted.

`PairIntegral` has this for one word. The rest is a comparison of two finite sums:

* An irreducible word with an external vertex is a pair of half words with the same crossing photons
  (`HalfPairs.sum_positionedWords`), and the unit points of the mass insertions are distributed over
  the two halves independently (`HalfPairs.sum_insertUnits_markedHalves`).
* The mass of one side only has photons of this side (`isSupportedOnSide_massShift`), so the photons
  that are not in the word belong to the masses of their own side (`mul_pow_massShift`).
* The projection is bilinear in the two halves, so the integrand is a sum over the same pairs
  (`readingIntegrand_eq_pairSum`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg QED.DimReg.DilVal MeasureTheory Set
open QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep WordPair HalfPairs

/-! ### The masses of the two sides -/

/-- All photons of `T` have the kind `a`. -/
private def IsOnSide (c : Sides) (a : Side) (T : Finset Photon) := ∀ i ∈ T, c i = a

/-- The series is zero for each set of photons that is empty or has a photon of another kind. -/
private def IsSupportedOnSide (c : Sides) (a : Side) (m : Series) : Prop :=
  ∀ U, m U ≠ 0 → U.Nonempty ∧ IsOnSide c a U

/-- A set of photons has one kind if a part and the rest have it. -/
private theorem isOnSide_of_sdiff {c : Sides} {a : Side} {T U : Finset Photon}
    (h₁ : IsOnSide c a U) (h₂ : IsOnSide c a (T \ U)) : IsOnSide c a T := by
  intro i hi
  by_cases h : i ∈ U
  · exact h₁ i h
  · exact h₂ i (Finset.mem_sdiff.mpr ⟨hi, h⟩)

/-- If a product of series is not zero, there is a part of the photons with two factors that are not
zero. -/
private theorem exists_ne_zero_of_mul_ne_zero {x y : Series} {T : Finset Photon}
    (h : Series.mul x y T ≠ 0) :
    ∃ U ⊆ T, x U ≠ 0 ∧ y (T \ U) ≠ 0 := by
  obtain ⟨U, hU, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨U, Finset.mem_powerset.mp hU, mul_ne_zero_iff.mp hn⟩

/-- A power of such a series needs at least one photon for each factor, and all of them have the
kind `a`. -/
private theorem isOnSide_of_pow_ne_zero {c : Sides} {a : Side} {x : Series}
    (hx : IsSupportedOnSide c a x) {j : ℕ} {T : Finset Photon} (h : Series.pow x j T ≠ 0) :
    IsOnSide c a T ∧ j ≤ T.card := by
  induction j generalizing T with
  | zero =>
    have he : T = ∅ := by
      by_contra hn
      exact h (ite_eq_right hn)
    subst T
    simp [IsOnSide]
  | succ j ih =>
    rw [Series.pow] at h
    obtain ⟨V, hv, h₁, h₂⟩ := exists_ne_zero_of_mul_ne_zero h
    obtain ⟨hp, hm⟩ := hx _ h₁
    obtain ⟨ht, hj⟩ := ih h₂
    refine ⟨isOnSide_of_sdiff hm ht, ?_⟩
    have := Finset.card_sdiff_add_card_eq_card hv
    have := Finset.card_pos.mpr hp
    omega

/-- The self-energy on one side has only photons of this side. -/
private theorem isSupportedOnSide_bareSelfEnergy (W : WordValues) (d : ℝ) (t : Times) (c : Sides)
    (a : Side) (j : ℕ) :
    IsSupportedOnSide c a (bareSelfEnergy W d t c a j) := by
  intro T h
  unfold bareSelfEnergy at h
  split at h
  · rename_i ha
    obtain ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨(Finset.mem_filter.mp hw).2.1, ha⟩
  · exact (h rfl).elim

/-- One step of the recursion for the mass keeps this property. -/
private theorem isSupportedOnSide_neg_subst {c : Sides} {a : Side} {p : ℕ → Series}
    {x : Series} (hp : ∀ j, IsSupportedOnSide c a (p j)) (hx : IsSupportedOnSide c a x) :
    IsSupportedOnSide c a (-Series.subst p x) := by
  intro T h
  rw [Pi.neg_apply, neg_ne_zero, Series.subst, Finset.sum_apply] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨V, hv, h₁, h₂⟩ := exists_ne_zero_of_mul_ne_zero hj
  obtain ⟨hp', hs⟩ := hp j _ h₁
  exact ⟨hp'.mono hv, isOnSide_of_sdiff hs (isOnSide_of_pow_ne_zero hx h₂).1⟩

/-- So do all steps. -/
private theorem isSupportedOnSide_iterate {c : Sides} {a : Side} {p : ℕ → Series}
    (hp : ∀ j, IsSupportedOnSide c a (p j)) (n : ℕ) :
    IsSupportedOnSide c a ((fun m => -Series.subst p m)^[n] 0) := by
  induction n with
  | zero => exact fun _ h => (h rfl).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isSupportedOnSide_neg_subst hp ih

/-- **The mass of one side** has only photons of this side. -/
private theorem isSupportedOnSide_massShift (W : WordValues) (d : ℝ) (t : Times) (c : Sides)
    (a : Side) :
    IsSupportedOnSide c a (massShift W d t c a) :=
  isSupportedOnSide_iterate (isSupportedOnSide_bareSelfEnergy W d t c a) 4

/-- A power at `T` depends only on the values of the series on the parts of `T`. -/
private theorem pow_congr_of_subset {S : Finset Photon} {x y : Series} (h : ∀ U ⊆ S, x U = y U)
    (j : ℕ) {T : Finset Photon} (hT : T ⊆ S) : Series.pow x j T = Series.pow y j T := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih =>
    simp only [Series.pow, Series.mul]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [h U ((Finset.mem_powerset.mp hU).trans hT), ih (Finset.sdiff_subset.trans hT)]

/-- If all photons are on one side, the mass is the one in `sideMass`. -/
private theorem massShift_eq_before {W : WordValues} {d : ℝ} {t : Times} {c : Sides} {a : Side}
    {S : Finset Photon} (hS : IsOnSide c a S) :
    ∀ T ⊆ S, massShift W d t c a T = massShift W d t (fun _ => Side.before) Side.before T := by
  unfold massShift Series.massSolution
  generalize 4 = n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro T hT
    simp only [Function.iterate_succ_apply', Pi.neg_apply, Series.subst, Finset.sum_apply,
        Series.mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun V hV => ?_
    have hVS := (Finset.mem_powerset.mp hV).trans hT
    have hm : ∀ i ∈ V, c i = a := fun i hi => hS i (hVS hi)
    exact congrArg₂ (· * ·) (by simp only [bareSelfEnergy, ite_eq_left hm, imp_true_iff, ite_true])
      (pow_congr_of_subset ih j (show T \ V ⊆ S from Finset.sdiff_subset.trans hT))

/-- The photons with the times `t` and the scales `u`. -/
private def photonsAt (t u : Times) (i : Photon) : ScaledPhoton := ⟨u i, t i⟩

/-- The factor of the scales for two sets of photons. -/
private theorem scaleFactor_union (P : Photon → ScaledPhoton) (D : ℕ) {S T : Finset Photon}
    (h : Disjoint S T) :
    scaleFactor P D (S ∪ T) = scaleFactor P D S * scaleFactor P D T := by
  rw [scaleFactor, Finset.prod_union h, Complex.ofReal_mul]
  rfl

/-- The factor of the scales for a part of the photons and the rest. -/
private theorem scaleFactor_eq_mul_sdiff (P : Photon → ScaledPhoton) (D : ℕ) {T U : Finset Photon}
    (hU : U ⊆ T) :
    scaleFactor P D T = scaleFactor P D U * scaleFactor P D (T \ U) := by
  rw [← scaleFactor_union P D Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU]

/-- The factor of the scales goes into a power of a series. -/
private theorem scaleFactor_mul_pow (P : Photon → ScaledPhoton) (D : ℕ) (m : Series) (j : ℕ)
    (T : Finset Photon) :
    scaleFactor P D T * Series.pow m j T = Series.pow (fun U => scaleFactor P D U * m U) j T := by
  induction j generalizing T with
  | zero =>
    by_cases h : T = ∅
    · simp [Series.pow, Series.one, h, scaleFactor]
    · simp [Series.pow, Series.one, h]
  | succ j ih =>
    simp only [Series.pow, Series.mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [← ih, scaleFactor_eq_mul_sdiff P D (Finset.mem_powerset.mp hU)]
    ring

/-- The powers of the mass with the scales are the powers of `sideMass`. -/
private theorem scaleFactor_mul_pow_massShift {D : ℕ} {t u : Times} {c : Sides} {a : Side}
    {S : Finset Photon} (hS : IsOnSide c a S) (j : ℕ) :
    scaleFactor (photonsAt t u) D S *
        Series.pow (massShift wickWords D (scaledTimes (photonsAt t u)) c a) j S =
      Series.pow (sideMass D t u) j S := by
  rw [scaleFactor_mul_pow]
  apply pow_congr_of_subset _ j (Finset.Subset.refl _)
  intro T hT
  change _ * _ = _ * massShift wickWords D (scaledTimes (photonsAt t u)) (fun _ => Side.before)
      Side.before T
  rw [massShift_eq_before hS T hT]
  rfl

/-- The series `sideMass` is zero for the empty set. -/
private theorem isSupportedOnSide_sideMass (D : ℕ) (t u : Times) :
    IsSupportedOnSide (fun _ => Side.before) Side.before (sideMass D t u) := by
  intro T h
  exact isSupportedOnSide_massShift wickWords D (scaledTimes (photonsAt t u)) (fun _ => Side.before)
      Side.before T
    (mul_ne_zero_iff.mp h).2

/-- The photons of one kind outside `U`. -/
private theorem photonsOfKind_sdiff (c : Sides) (T U : Finset Photon) (a : Side) :
    photonsOfKind c (T \ U) a = photonsOfKind c T a \ photonsOfKind c U a := by
  ext i
  simp only [photonsOfKind, Finset.mem_sdiff, Finset.mem_filter]
  tauto

/-- A part of the photons has fewer photons of each kind. -/
private theorem photonsOfKind_mono {T U : Finset Photon} (hU : U ⊆ T) (c : Sides) (a : Side) :
    photonsOfKind c U a ⊆ photonsOfKind c T a := by
  intro i hi
  obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hU hi, ha⟩

/-- A part with all crossing photons has the same crossing photons. -/
private theorem photonsOfKind_crossing_eq {c : Sides} {T U : Finset Photon}
    (hU : U ⊆ T) (hZ : photonsOfKind c T Side.crossing ⊆ U) :
    photonsOfKind c U Side.crossing = photonsOfKind c T Side.crossing := by
  refine le_antisymm (photonsOfKind_mono hU c Side.crossing) ?_
  intro i hi
  exact Finset.mem_filter.mpr ⟨hZ hi, (Finset.mem_filter.mp hi).2⟩

/-- Outside `U` no photon crosses if `U` has all crossing photons. -/
private theorem photonsOfKind_crossing_sdiff_eq_empty {c : Sides} {T U : Finset Photon}
    (hU : U ⊆ T) :
    photonsOfKind c (T \ U) Side.crossing = ∅ ↔ photonsOfKind c T Side.crossing ⊆ U := by
  rw [photonsOfKind_sdiff, Finset.sdiff_eq_empty_iff_subset]
  refine ⟨fun h => h.trans (photonsOfKind_subset c U Side.crossing), fun h => ?_⟩
  rw [photonsOfKind_crossing_eq hU h]

/-- Without crossing photons, those that are not before the external vertex are behind it. -/
private theorem sdiff_photonsOfKind_before {c : Sides} {S : Finset Photon}
    (h : photonsOfKind c S Side.crossing = ∅) :
    S \ photonsOfKind c S Side.before = photonsOfKind c S Side.after := by
  have hs := photonsOfKind_union c S
  rw [h, Finset.empty_union] at hs
  nth_rw 1 [← hs]
  exact Finset.union_sdiff_cancel_left (disjoint_photonsOfKind (by decide : Side.before ≠
      Side.after))

/-- The photons of one kind in a set whose photons all have the kind `b`. -/
private theorem photonsOfKind_of_isOnSide {c : Sides} {S : Finset Photon} {a b : Side}
    (h : IsOnSide c b S) :
    photonsOfKind c S a = if b = a then S else ∅ := by
  ext i
  by_cases hi : i ∈ S
  · by_cases ha : b = a <;> simp [photonsOfKind, hi, h i hi, ha]
  · by_cases ha : b = a <;> simp [photonsOfKind, hi, ha]

/-- The crossing photons with the photons of the two sides. -/
private def joinSupport (Z L R : Finset Photon) : Finset Photon := Z ∪ (L ∪ R)

/-- The photons of each kind in this set. -/
private theorem photonsOfKind_joinSupport {c : Sides} {T L R : Finset Photon}
    (hL : L ⊆ photonsOfKind c T Side.before) (hR : R ⊆ photonsOfKind c T Side.after) :
    joinSupport (photonsOfKind c T Side.crossing) L R ⊆ T ∧
        photonsOfKind c (joinSupport (photonsOfKind c T Side.crossing) L R) Side.crossing =
        photonsOfKind c T Side.crossing ∧
      photonsOfKind c (joinSupport (photonsOfKind c T Side.crossing) L R) Side.before = L ∧
          photonsOfKind c (joinSupport (photonsOfKind c T Side.crossing) L R) Side.after = R := by
  have hzT := photonsOfKind_subset c T Side.crossing
  have hsub : joinSupport (photonsOfKind c T Side.crossing) L R ⊆ T :=
    Finset.union_subset hzT (Finset.union_subset
      (hL.trans (photonsOfKind_subset c T _)) (hR.trans (photonsOfKind_subset c T _)))
  have monoZ : IsOnSide c Side.crossing (photonsOfKind c T Side.crossing) :=
      fun _ hi => (Finset.mem_filter.mp hi).2
  have monoL : IsOnSide c Side.before L := fun i hi => (Finset.mem_filter.mp (hL hi)).2
  have monoR : IsOnSide c Side.after R := fun i hi => (Finset.mem_filter.mp (hR hi)).2
  refine ⟨hsub, ?_, ?_, ?_⟩
  all_goals
    unfold joinSupport
    simp only [photonsOfKind, Finset.filter_union]
    change photonsOfKind c (photonsOfKind c T Side.crossing) _ ∪
        (photonsOfKind c L _ ∪ photonsOfKind c R _) = _
    simp [photonsOfKind_of_isOnSide monoZ, photonsOfKind_of_isOnSide monoL,
        photonsOfKind_of_isOnSide monoR, Side.crossing, Side.before, Side.after]
  rfl

/-- The sets with all crossing photons are given by their photons on the two sides. -/
private theorem sum_supports_eq {M : Type} [AddCommMonoid M] {c : Sides} {T : Finset Photon}
    (F : Finset Photon → M) :
    (∑ U ∈ T.powerset with photonsOfKind c T Side.crossing ⊆ U, F U) =
      ∑ L ∈ (photonsOfKind c T Side.before).powerset, ∑ R ∈ (photonsOfKind c T Side.after).powerset,
          F (joinSupport (photonsOfKind c T Side.crossing) L R) := by
  rw [← Finset.sum_product']
  let s := T.powerset.filter (fun U => photonsOfKind c T Side.crossing ⊆ U)
  let S := (photonsOfKind c T Side.before).powerset ×ˢ (photonsOfKind c T Side.after).powerset
  let split (U : Finset Photon) := (photonsOfKind c U Side.before, photonsOfKind c U Side.after)
  let join (V : Finset Photon × Finset Photon) :=
    joinSupport (photonsOfKind c T Side.crossing) V.1 V.2
  have hj (V) (hV : V ∈ S) := photonsOfKind_joinSupport
    (Finset.mem_powerset.mp (Finset.mem_product.mp hV).1)
    (Finset.mem_powerset.mp (Finset.mem_product.mp hV).2)
  have hjoin_split (U) (hU : U ∈ s) : join (split U) = U := by
    obtain ⟨hsub, hzU⟩ := Finset.mem_filter.mp hU
    change joinSupport (photonsOfKind c T Side.crossing) (photonsOfKind c U Side.before)
        (photonsOfKind c U Side.after) = U
    rw [joinSupport, ← photonsOfKind_crossing_eq (Finset.mem_powerset.mp hsub) hzU,
        photonsOfKind_union]
  refine Finset.sum_bij' (fun U _ => split U) (fun V _ => join V) ?_ ?_ hjoin_split ?_ ?_
  · intro U hU
    have hu := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (photonsOfKind_mono hu c Side.before),
      Finset.mem_powerset.mpr (photonsOfKind_mono hu c Side.after)⟩
  · intro V hV
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hj V hV).1, Finset.subset_union_left⟩
  · intro V hV
    exact Prod.ext (hj V hV).2.2.1 (hj V hV).2.2.2
  · intro U hU
    change F U = F (join (split U))
    rw [hjoin_split U hU]

/-- **The masses of the two sides together**: each photon belongs to the mass of its own side. -/
private theorem mul_pow_massShift (W : WordValues) (d : ℝ) (t : Times) (c : Sides)
    (j k : ℕ) (S : Finset Photon) :
    Series.mul (Series.pow (massShift W d t c Side.before) j)
        (Series.pow (massShift W d t c Side.after) k) S =
      if photonsOfKind c S Side.crossing = ∅ then
        Series.pow (massShift W d t c Side.before) j (photonsOfKind c S Side.before) *
          Series.pow (massShift W d t c Side.after) k (photonsOfKind c S Side.after)
      else 0 := by
  let l := Series.pow (massShift W d t c Side.before) j
  let r := Series.pow (massShift W d t c Side.after) k
  have hs (V : Finset Photon) (hV : V ⊆ S) (h : l V * r (S \ V) ≠ 0) :
      photonsOfKind c S Side.crossing = ∅ ∧ V = photonsOfKind c S Side.before := by
    have ⟨hl, hr⟩ := mul_ne_zero_iff.mp h
    have hL := (isOnSide_of_pow_ne_zero (isSupportedOnSide_massShift W d t c Side.before) hl).1
    have hR := (isOnSide_of_pow_ne_zero (isSupportedOnSide_massShift W d t c Side.after) hr).1
    constructor
    · apply Finset.filter_eq_empty_iff.mpr
      intro i hi he
      by_cases hm : i ∈ V
      · exact (by decide : Side.before ≠ Side.crossing) ((hL i hm).symm.trans he)
      · exact (by decide : Side.after ≠
            Side.crossing) ((hR i (Finset.mem_sdiff.mpr ⟨hi, hm⟩)).symm.trans he)
    · ext i
      refine ⟨fun hi => Finset.mem_filter.mpr ⟨hV hi, hL i hi⟩, fun hi => ?_⟩
      obtain ⟨hiS, hcl⟩ := Finset.mem_filter.mp hi
      by_contra hn
      exact (by decide : Side.before ≠
          Side.after) (hcl.symm.trans (hR i (Finset.mem_sdiff.mpr ⟨hiS, hn⟩)))
  change (∑ V ∈ S.powerset, l V * r (S \ V)) = _
  split
  · rename_i he
    rw [Finset.sum_eq_single_of_mem (photonsOfKind c S Side.before)
      (Finset.mem_powerset.mpr (photonsOfKind_subset c S Side.before))]
    · rw [sdiff_photonsOfKind_before he]
    · intro V hV hne
      by_contra hn
      exact hne (hs V (Finset.mem_powerset.mp hV) hn).2
  · rename_i he
    apply Finset.sum_eq_zero
    intro V hV
    by_contra hn
    exact he (hs V (Finset.mem_powerset.mp hV) hn).1

/-! ### The reading as a sum over pairs of half words -/

/-- The word with the half `h` before the external vertex and the half `g` behind it. -/
private def fullWord (h g : List (Point 4)) : List (Point 4) := h ++ [.external] ++ g.reverse

/-- The photons of this word are those of the two halves. -/
private theorem wordPhotons_fullWord (h g : List (Point 4)) :
    wordPhotons (fullWord h g) = wordPhotons h ∪ wordPhotons g := by
  ext i
  simp [fullWord, wordPhotons]

/-- The magnetic moment or the charge of a pair of half words, with the times and the scales of its
photons. -/
private def scaledWordReading (P : Photon → ScaledPhoton) (D : ℕ) (mag : Bool)
    (h g : List (Point 4)) : ℂ :=
  let v := fullWord h g
  scaleFactor P D (wordPhotons v) *
      (((∏ i ∈ wordPhotons v, scaledTimes P i) *
      (if mag then pauliReading v D (scaledTimes P) else chargeReading v D (scaledTimes P)) : ℝ) :
      ℂ)

/-- The value of a word with mass insertions as a sum over the unit points of the two halves. -/
private theorem scaleFactor_mul_vertex (P : Photon → ScaledPhoton) (D : ℕ) (mag : Bool) {c : Sides}
    {U : Finset Photon} {w : List Photon} {p : ℕ} (hw : IsIrreducibleWord U w)
    (hp : 0 < p ∧ p < w.length) (hc : ∀ i ∈ U, c i = sidesAt w p i) (j k : ℕ) :
    scaleFactor P D U * wickWords.vertex mag D (scaledTimes P) w p j k =
      ∑ a ∈ unitCounts (w.take p).length j, ∑ b ∈ unitCounts (w.drop p).reverse.length k,
        scaledWordReading P D mag (halfWithUnits (w.take p) a)
        (halfWithUnits (w.drop p).reverse b) := by
  let l := w.take p
  let r := (w.drop p).reverse
  have hp' : l.length = p := by simpa [l] using hp.2.le
  have hw' : l ++ r.reverse = w := by simp [l, r]
  have hmark : markedHalves l r = markedWord w (some p) := by rw [markedHalves, hw', hp']
  have hlr := isHalfOn_take_drop hw hp.1 hp.2 hc
  have hsupport (a : Fin l.length → Fin 5) (b : Fin r.length → Fin 5) :
      wordPhotons (fullWord (halfWithUnits l a) (halfWithUnits r b)) = U := by
    rw [wordPhotons_fullWord, wordPhotons_halfWithUnits, wordPhotons_halfWithUnits, hlr.1.support,
        hlr.2.support]
    calc
      (photonsOfKind c U Side.crossing ∪ photonsOfKind c U Side.before) ∪
        (photonsOfKind c U Side.crossing ∪ photonsOfKind c U Side.after) =
          photonsOfKind c U Side.crossing ∪
              (photonsOfKind c U Side.before ∪ photonsOfKind c U Side.after) := by
        ext i
        simp only [Finset.mem_union]
        tauto
      _ = U := photonsOfKind_union c U
  change scaleFactor P D U * (((∏ i ∈ w.toFinset, scaledTimes P i) *
    ∑ a ∈ Reference.massOrders (markedWord w (some p)) p j k,
      (if mag then pauliReading (insertUnits (markedWord w (some p)) a) D (scaledTimes P)
        else chargeReading (insertUnits (markedWord w (some p)) a) D (scaledTimes P)) : ℝ) : ℂ) =
    ∑ a ∈ unitCounts l.length j, ∑ b ∈ unitCounts r.length k,
      scaledWordReading P D mag (halfWithUnits l a) (halfWithUnits r b)
  rw [hw.2.1, ← hmark, ← hp', sum_insertUnits_markedHalves l r j k
      (fun v => if mag then pauliReading v D (scaledTimes P) else chargeReading v D
      (scaledTimes P))]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [scaledWordReading, Complex.ofReal_mul, Complex.ofReal_prod]
  rw [hsupport a b]
  rfl

/-- The vertex without subtraction as a sum over pairs of half words with unit points. -/
private theorem scaleFactor_mul_bareVertex (P : Photon → ScaledPhoton) (D : ℕ) (mag : Bool)
    {c : Sides} {U Z L R : Finset Photon} (hz : photonsOfKind c U Side.crossing = Z)
    (hne : Z.Nonempty) (hl : photonsOfKind c U Side.before = L)
    (hr : photonsOfKind c U Side.after = R) (j k : ℕ) :
    scaleFactor P D U * bareVertex wickWords mag D (scaledTimes P) c j k U =
      ∑ f ∈ halfWords Z L, ∑ g ∈ halfWords Z R,
        ∑ a ∈ unitCounts (List.ofFn f).length j, ∑ b ∈ unitCounts (List.ofFn g).length k,
          scaledWordReading P D mag (halfWithUnits (List.ofFn f) a)
          (halfWithUnits (List.ofFn g) b) := by
  subst Z
  subst L
  subst R
  unfold bareVertex
  rw [← Finset.sum_product', ← Finset.sum_filter, Finset.mul_sum]
  change (∑ fp ∈ positionedWords c U, scaleFactor P D U *
    wickWords.vertex mag D (scaledTimes P) (List.ofFn fp.1) fp.2 j k) = _
  rw [← sum_positionedWords hne (fun l r =>
    ∑ a ∈ unitCounts l.length j, ∑ b ∈ unitCounts r.length k,
      scaledWordReading P D mag (halfWithUnits l a) (halfWithUnits r b))]
  refine Finset.sum_congr rfl fun fp hfp => ?_
  obtain ⟨hw, hp, hc⟩ := mem_positionedWords.mp hfp
  exact scaleFactor_mul_vertex P D mag hw hp hc j k

/-! ### One finite sum for the reading and for the integrand -/

/-- A term of a half: the side photons of the word, the word, and the numbers of unit points. -/
private abbrev HalfTerm (Z : Finset Photon) :=
  Σ U : Finset Photon, Σ f : Fin (Z.card + 2 * U.card) → Photon, Fin (List.ofFn f).length → Fin 5

/-- The terms of the half with side photons in `B`. -/
private def halfTerms (Z : Finset Photon) (B : Finset Photon) : Finset (HalfTerm Z) :=
  B.powerset.sigma fun U => (halfWords Z U).sigma fun _ => Finset.univ

/-- The half word with unit points of a term. -/
private def termWord {Z : Finset Photon} (i : HalfTerm Z) : List (Point 4) :=
  halfWithUnits (List.ofFn i.2.1) i.2.2

/-- The number of all unit points. -/
private def unitCount {n : ℕ} (a : Fin n → Fin 5) : ℕ := ∑ e, (a e).val

/-- The coefficient of a term: the photons that are not in the word are in the masses. -/
private def termCoeff {Z : Finset Photon} (D : ℕ) (t u : Times) (B : Finset Photon)
    (i : HalfTerm Z) : ℂ :=
  Series.pow (sideMass D t u) (unitCount i.2.2) (B \ i.1)

/-- The sum over all pairs of terms of the two halves, with their coefficients. -/
private def pairSum (D : ℕ) (t u : Times) (Z : Finset Photon) (L R : Finset Photon)
    (F : List (Point 4) → List (Point 4) → ℂ) : ℂ :=
  ∑ i ∈ halfTerms Z L, ∑ j ∈ halfTerms Z R,
    termCoeff D t u L i * termCoeff D t u R j * F (termWord i) (termWord j)

/-- The word of a term is a half word, and its side photons are in `B`. -/
private theorem of_mem_halfTerms {Z : Finset Photon} {B : Finset Photon} {i : HalfTerm Z}
    (hi : i ∈ halfTerms Z B) :
    i.1 ⊆ B ∧ IsHalfOn Z i.1 (List.ofFn i.2.1) := by
  unfold halfTerms at hi
  exact ⟨Finset.mem_powerset.mp (Finset.mem_sigma.mp hi).1,
    mem_halfWords_iff.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hi).2).1⟩

/-- A sum over the values of a function and over the points with this value is one sum over all
points. -/
private theorem sum_range_filter {X M : Type} [Fintype X] [AddCommMonoid M] (order : X → ℕ)
    (F : ℕ → X → M) (hF : ∀ x, 5 ≤ order x → F (order x) x = 0) :
    (∑ j ∈ Finset.range 5, ∑ x : X with order x = j, F j x) =
      ∑ x, F (order x) x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (order x)]
  · simp
  · intro k _ hne
    simp [Ne.symm hne]
  · intro hk
    rw [ite_eq_left rfl]
    exact hF x (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h)))

/-- A power of the mass with more factors than photons is zero. -/
private theorem pow_sideMass_eq_zero {D : ℕ} {t u : Times} {S : Finset Photon} {j : ℕ}
    (h : S.card < j) : Series.pow (sideMass D t u) j S = 0 := by
  by_contra hn
  exact (Nat.not_le_of_gt h) (isOnSide_of_pow_ne_zero (isSupportedOnSide_sideMass D t u) hn).2

/-- There are at most four photons. -/
private theorem card_le_four (S : Finset Photon) : S.card ≤ 4 :=
  (Finset.card_le_univ S).trans (by decide)

/-- The sum over the numbers of insertions and their distributions is a sum over all distributions.
The coefficients are zero for more than four insertions. -/
private theorem sum_unitCounts_eq (D : ℕ) (t u : Times) (L R : Finset Photon) (n m : ℕ)
    (F : (Fin n → Fin 5) → (Fin m → Fin 5) → ℂ) :
    (∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
      ∑ a ∈ unitCounts n j, ∑ b ∈ unitCounts m k,
        Series.pow (sideMass D t u) j L * Series.pow (sideMass D t u) k R * F a b) =
      ∑ a, ∑ b, Series.pow (sideMass D t u) (unitCount a) L *
        Series.pow (sideMass D t u) (unitCount b) R * F a b := by
  let C := fun j k => Series.pow (sideMass D t u) j L * Series.pow (sideMass D t u) k R
  change (∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
    ∑ a ∈ unitCounts n j, ∑ b ∈ unitCounts m k, C j k * F a b) = _
  calc
    _ = ∑ j ∈ Finset.range 5, ∑ a ∈ unitCounts n j, ∑ k ∈ Finset.range 5,
          ∑ b ∈ unitCounts m k, C j k * F a b :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ j ∈ Finset.range 5, ∑ a ∈ unitCounts n j, ∑ b, C j (unitCount b) * F a b := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
      exact sum_range_filter unitCount (fun k b => C j k * F a b) fun b hb => by
        have h := pow_sideMass_eq_zero (D := D) (t := t) (u := u) ((card_le_four R).trans_lt
          (lt_of_lt_of_le (by decide : 4 < 5) hb))
        simp [C, h]
    _ = _ := by
      exact sum_range_filter unitCount (fun j a => ∑ b, C j (unitCount b) * F a b) fun a ha => by
        have h := pow_sideMass_eq_zero (D := D) (t := t) (u := u) ((card_le_four L).trans_lt
          (lt_of_lt_of_le (by decide : 4 < 5) ha))
        simp [C, h]

/-- The scaled reading as a sum over the photons in the word. The word has all crossing photons. -/
private theorem scaledSeries_vertexSeries_eq (D : ℕ) (mag : Bool) (t u : Times)
    {c : Sides} {T : Finset Photon} (hz : (photonsOfKind c T Side.crossing).Nonempty) :
    scaledSeries D t u (fun v => vertexSeries wickWords mag D v c) T =
      ∑ U ∈ T.powerset with photonsOfKind c T Side.crossing ⊆ U, ∑ j ∈ Finset.range 5,
          ∑ k ∈ Finset.range 5,
        (Series.pow (sideMass D t u) j
          (photonsOfKind c T Side.before \ photonsOfKind c U Side.before) *
          Series.pow (sideMass D t u) k
              (photonsOfKind c T Side.after \ photonsOfKind c U Side.after)) *
        (scaleFactor (photonsAt t u) D U *
          bareVertex wickWords mag D (scaledTimes (photonsAt t u)) c j k U) := by
  let P := photonsAt t u
  let d : ℝ := D
  let V := bareVertex wickWords mag d (scaledTimes P) c
  let M (a : Side) := massShift wickWords d (scaledTimes P) c a
  have hT : T ≠ ∅ := (hz.mono (photonsOfKind_subset c T Side.crossing)).ne_empty
  have hconst : (if mag then (0 : Series) else Series.one) T = 0 := by
    cases mag <;> simp [Series.one, hT]
  change scaleFactor P D T * ((if mag then (0 : Series) else Series.one) T +
    ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
      ∑ U ∈ T.powerset, V j k U * Series.mul (Series.pow (M Side.before) j)
      (Series.pow (M Side.after) k) (T \ U)) = _
  rw [hconst, zero_add, Finset.sum_filter]
  simp_rw [Finset.mul_sum, Finset.sum_comm (s := Finset.range 5) (t := T.powerset)]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hsub := Finset.mem_powerset.mp hU
  by_cases h : photonsOfKind c T Side.crossing ⊆ U
  · rw [ite_eq_left h]
    have htail := (photonsOfKind_crossing_sdiff_eq_empty hsub).mpr h
    have hScale := scaleFactor_eq_mul_sdiff P D (photonsOfKind_subset c (T \ U) Side.before)
    rw [sdiff_photonsOfKind_before htail] at hScale
    have hl : IsOnSide c Side.before (photonsOfKind c (T \ U) Side.before) :=
        fun _ hi => (Finset.mem_filter.mp hi).2
    have hr : IsOnSide c Side.after (photonsOfKind c (T \ U) Side.after) :=
        fun _ hi => (Finset.mem_filter.mp hi).2
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow_massShift, ite_eq_left htail, scaleFactor_eq_mul_sdiff P D hsub, hScale,
      ← photonsOfKind_sdiff c T U Side.before, ← photonsOfKind_sdiff c T U Side.after,
      ← scaleFactor_mul_pow_massShift (t := t) (u := u) hl j,
      ← scaleFactor_mul_pow_massShift (t := t) (u := u) hr k]
    ring
  · rw [ite_eq_right h]
    have htail : photonsOfKind c (T \ U) Side.crossing ≠ ∅ :=
      fun he => h ((photonsOfKind_crossing_sdiff_eq_empty hsub).mp he)
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    rw [mul_pow_massShift, ite_eq_right htail, mul_zero, mul_zero]

/-- The order of four finite sums. -/
private theorem sum_comm_pairs {I₁ I₂ I₃ I₄ M : Type} [AddCommMonoid M]
    (s₁ : Finset I₁) (s₂ : Finset I₂) (s₃ : Finset I₃) (s₄ : Finset I₄)
    (F : I₁ → I₂ → I₃ → I₄ → M) :
    (∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄, F i j k l) =
      ∑ k ∈ s₃, ∑ l ∈ s₄, ∑ i ∈ s₁, ∑ j ∈ s₂, F i j k l := by
  calc
    _ = ∑ i ∈ s₁, ∑ k ∈ s₃, ∑ j ∈ s₂, ∑ l ∈ s₄, F i j k l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k ∈ s₃, ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ l ∈ s₄, F i j k l := Finset.sum_comm
    _ = ∑ k ∈ s₃, ∑ i ∈ s₁, ∑ l ∈ s₄, ∑ j ∈ s₂, F i j k l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- **The scaled reading** is the sum over the pairs of half words. -/
private theorem scaledSeries_vertexSeries_eq_pairSum (D : ℕ) (mag : Bool) (t u : Times) {c : Sides}
    {T : Finset Photon} (hz : (photonsOfKind c T Side.crossing).Nonempty) :
    scaledSeries D t u (fun v => vertexSeries wickWords mag D v c) T =
      pairSum D t u (photonsOfKind c T Side.crossing) (photonsOfKind c T Side.before)
          (photonsOfKind c T Side.after) (scaledWordReading (photonsAt t u) D mag) := by
  let Z := photonsOfKind c T Side.crossing
  let L := photonsOfKind c T Side.before
  let R := photonsOfKind c T Side.after
  let F := scaledWordReading (photonsAt t u) D mag
  let m := sideMass D t u
  let s (A : Finset Photon) := halfWords Z A
  have he : (∑ A ∈ L.powerset, ∑ B ∈ R.powerset, ∑ f ∈ s A, ∑ g ∈ s B,
      ∑ a : Fin (List.ofFn f).length → Fin 5, ∑ b : Fin (List.ofFn g).length → Fin 5,
        Series.pow m (unitCount a) (L \ A) * Series.pow m (unitCount b) (R \ B) *
          F (halfWithUnits (List.ofFn f) a) (halfWithUnits (List.ofFn g) b)) =
        pairSum D t u Z L R F := by
    unfold pairSum halfTerms termCoeff termWord
    simp only [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm (s := R.powerset) (t := s A)]
    refine Finset.sum_congr rfl fun f _ => ?_
    trans ∑ B ∈ R.powerset, ∑ a : Fin (List.ofFn f).length → Fin 5, ∑ g ∈ s B,
      ∑ b : Fin (List.ofFn g).length → Fin 5,
        Series.pow m (unitCount a) (L \ A) * Series.pow m (unitCount b) (R \ B) *
          F (halfWithUnits (List.ofFn f) a) (halfWithUnits (List.ofFn g) b)
    · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    · exact Finset.sum_comm
  rw [scaledSeries_vertexSeries_eq D mag t u hz, sum_supports_eq, ← he]
  refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
  obtain ⟨_, hZ, hL, hR⟩ := photonsOfKind_joinSupport (Finset.mem_powerset.mp hA)
      (Finset.mem_powerset.mp hB)
  simp_rw [scaleFactor_mul_bareVertex _ _ mag hZ hz hL hR, hL, hR]
  simp only [Finset.mul_sum]
  rw [sum_comm_pairs (Finset.range 5) (Finset.range 5) (s A) (s B)
    (fun j k f g => ∑ a ∈ unitCounts (List.ofFn f).length j,
      ∑ b ∈ unitCounts (List.ofFn g).length k,
        Series.pow m j (L \ A) * Series.pow m k (R \ B) *
        F (halfWithUnits (List.ofFn f) a) (halfWithUnits (List.ofFn g) b))]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  exact sum_unitCounts_eq D t u (L \ A) (R \ B) _ _ (fun a b =>
    F (halfWithUnits (List.ofFn f) a) (halfWithUnits (List.ofFn g) b))

/-! ### Half words with unit points as integrals -/

/-- The product along a word in which each line is a function of the photons before it. The list
`pre` has the photons before the word. -/
private def pointProduct {B : Type} [Monoid B] (S : List Photon → B) (G : Point 4 → B)
    (pre : List Photon) (w : List (Point 4)) : B :=
  (List.ofFn fun p : Fin w.length =>
    S (pre ++ ((w.take (p.val + 1)).filterMap photonAt)) * G (w.get p)).reverse.prod

/-- The first point of the word gives the last two factors. -/
private theorem pointProduct_cons {B : Type} [Monoid B] (S : List Photon → B) (G : Point 4 → B)
    (pre : List Photon) (q : Point 4) (w : List (Point 4)) :
    pointProduct S G pre (q :: w) =
      pointProduct S G (pre ++ [q].filterMap photonAt) w *
        (S (pre ++ [q].filterMap photonAt) * G q) := by
  cases q <;>
    simp [pointProduct, List.ofFn_succ, List.take_succ_cons, List.filterMap_cons,
      photonAt, List.append_assoc]

/-- Unit points repeat the same line. -/
private theorem pointProduct_units {B : Type} [Monoid B] (S : List Photon → B) (G : Point 4 → B)
    (hG : G .unit = 1) (pre : List Photon) (w : List (Point 4)) (n : ℕ) :
    pointProduct S G pre (List.replicate n .unit ++ w) =
      pointProduct S G pre w * S pre ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, pointProduct_cons]
    simp [List.filterMap_cons, photonAt, hG, ih, pow_succ, mul_assoc]

/-- The product along a half word with a power of each line. -/
private def powerProduct {B : Type} [Monoid B] (S : List Photon → B) (M : Photon → B)
    (pre w : List Photon) (a : Fin w.length → Fin 5) : B :=
  (List.ofFn fun p : Fin w.length =>
    S (pre ++ w.take (p.val + 1)) ^ ((a p).val + 1) * M (w.get p)).reverse.prod

/-- The first photon gives the last two factors. -/
private theorem powerProduct_cons {B : Type} [Monoid B] (S : List Photon → B) (M : Photon → B)
    (pre : List Photon) (i : Photon) (w : List Photon) (a : Fin (i :: w).length → Fin 5) :
    powerProduct S M pre (i :: w) a =
      powerProduct S M (pre ++ [i]) w (fun e => a e.succ) *
        (S (pre ++ [i]) ^ ((a 0).val + 1) * M i) := by
  simp [powerProduct, List.ofFn_succ, List.take_succ_cons, List.append_assoc]

/-- The unit points give the powers of the lines. -/
private theorem pointProduct_halfWithUnits {B : Type} [Monoid B] (S : List Photon → B)
    (G : Point 4 → B) (hG : G .unit = 1) (pre w : List Photon) (a : Fin w.length → Fin 5) :
    pointProduct S G pre (halfWithUnits w a) = powerProduct S (fun i => G (.photon i)) pre w a := by
  induction w generalizing pre with
  | nil => simp [halfWithUnits, pointProduct, powerProduct]
  | cons i w ih =>
    rw [halfWithUnits_cons, pointProduct_cons]
    rw [show [Point.photon i].filterMap photonAt = [i] from rfl]
    rw [pointProduct_units S G hG, ih, powerProduct_cons, pow_succ]
    simp only [mul_assoc]

section HalfSum

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

omit [NormedAlgebra ℂ 𝔄] in
/-- The matrix of a word with one more point at the end. -/
private theorem wordMatrix_concat (a : List (Point 4)) (p : Point 4) (L : ℕ → 𝔄) (G : Point 4 → 𝔄) :
    wordMatrix (a ++ [p]) L G =
      G p * (List.ofFn fun e : Fin a.length => L e * G a[e.val]).reverse.prod := by
  let f : Fin (a ++ [p]).length → 𝔄 :=
    fun e => (if e.val < lineCount (a ++ [p]) then L e.val else 1) * G (a ++ [p])[e]
  change (List.ofFn f).reverse.prod = _
  have hlen : (a ++ [p]).length = a.length + 1 := by simp
  rw [List.ofFn_congr hlen f, List.ofFn_succ']
  have hgap : lineCount (a ++ [p]) = a.length := by simp [lineCount]
  have hlast : f (Fin.cast hlen.symm (Fin.last a.length)) = G p := by
    simp only [f, Fin.val_cast, Fin.val_last, hgap, lt_irrefl, ite_false, one_mul]
    change G (getElem (a ++ [p]) a.length (by simp)) = G p
    rw [List.getElem_append_right (le_refl a.length)]
    simp
  have hhead (e : Fin a.length) :
      f (Fin.cast hlen.symm e.castSucc) = L e * G a[e.val] := by
    simp only [f, Fin.val_cast, Fin.val_castSucc, hgap, e.isLt, ite_true]
    change L e * G (getElem (a ++ [p]) e.val (by simp)) = L e * G a[e.val]
    rw [List.getElem_append_left e.isLt]
  simp only [hhead, hlast, List.concat_eq_append, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.prod_cons]

/-- The sum of the momenta of the photons with one end in `w`. -/
private def openMomentum (ξ : Photon → Momentum D) (w : List Photon) : Momentum D :=
  ∑ i : Photon, if w.count i = 1 then ξ i else 0

omit [NeZero D] [NormedAlgebra ℂ 𝔄] in
/-- The matrix of a half word with unit points has the powers of its lines. -/
private theorem wordMatrix_halfWithUnits (T : LineAlgebra D 𝔄) (ξ : Photon → Momentum D)
    (G : Point 4 → 𝔄) (hu : G .unit = 1) (hp : G .external = 1) (w : List Photon)
    (a : Fin w.length → Fin 5) :
    wordMatrix (halfWithUnits w a ++ [.external])
      (fun e => T.line (∑ i ∈ photonsOver (halfWithUnits w a ++ [.external]) e, ξ i)) G =
      powerProduct (fun p => T.line (openMomentum ξ p)) (fun i => G (.photon i)) [] w a := by
  rw [wordMatrix_concat, hp, one_mul, ← pointProduct_halfWithUnits _ G hu]
  unfold pointProduct
  apply congrArg (fun f : Fin (halfWithUnits w a).length → 𝔄 => (List.ofFn f).reverse.prod)
  funext e
  simp only [List.nil_append, openMomentum, count_filterMap_photonAt, photonsOver,
      Finset.sum_filter,
    List.take_append_of_le_length (Nat.succ_le_of_lt e.isLt), List.get_eq_getElem]

/-- A half word with mass insertions is the side integral of the word with unit points. -/
private theorem halfWordIntegral_eq_sideIntegral (T : LineAlgebra D 𝔄) (t u : Times)
    (x : MomentumSample D) (v : Photon → 𝔄) {Z U : Finset Photon} {w : List Photon}
    (hd : Disjoint Z U) (hw : IsHalfOn Z U w) (a : Fin w.length → Fin 5) :
    halfWordIntegral T t u x v U w a = sideIntegral T t u x Z (halfWithUnits w a) v := by
  rw [sideIntegral, sidePhotons_halfWithUnits hw hd, skeletonIntegral, halfWordIntegral]
  apply integral_congr_ae
  filter_upwards [] with y
  apply congrArg (fun b : 𝔄 => (∏ i : U, photonDensity ⟨u i, t i⟩ (y i)) • b)
  refine Finset.sum_congr rfl fun r _ => ?_
  let G : Point 4 → 𝔄 := fun p => match p with
    | .photon i => if h : i ∈ U then T.gamma (r ⟨i, h⟩) else v i
    | _ => 1
  change powerProduct (fun p => T.line (openMomentum (photonFlow u x U y) p))
      (fun i => G (.photon i)) [] w a =
    wordMatrix (halfWithUnits w a ++ [.external])
      (fun e => T.line (0 + ∑ i ∈ photonsOver (halfWithUnits w a ++ [.external]) e,
        photonFlow u x U y i)) G
  simpa only [zero_add] using (wordMatrix_halfWithUnits T (photonFlow u x U y) G rfl rfl w a).symm

/-- **A half** is the sum of the side integrals of its terms. -/
private theorem halfSeries_eq_sum (T : LineAlgebra D 𝔄) (t u : Times) (x : MomentumSample D)
    (v : Photon → 𝔄) {Z B : Finset Photon} (hz : Z.Nonempty) (hd : Disjoint Z B) :
    halfSeries T t u x Z B v =
      ∑ i ∈ halfTerms Z B, termCoeff D t u B i • sideIntegral T t u x Z (termWord i) v := by
  rw [halfSeries, ite_eq_right hz.ne_empty]
  simp only [halfTerms, Finset.sum_sigma, termCoeff, termWord]
  refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun f hf => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdU := hd.mono_right (Finset.mem_powerset.mp hU)
  change (if unitCount a ≤ (B \ U).card then
    Series.pow (sideMass D t u) (unitCount a) (B \ U) • halfWordIntegral T t u x v U (List.ofFn f) a
    else 0) = _
  by_cases hj : unitCount a ≤ (B \ U).card
  · rw [ite_eq_left hj, halfWordIntegral_eq_sideIntegral T t u x v hdU (mem_halfWords_iff.mp hf)]
  · rw [ite_eq_right hj, pow_sideMass_eq_zero (Nat.lt_of_not_ge hj), zero_smul]

end HalfSum

/-! ### The integrand as the same sum -/

section Projection

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The projection of the two halves, summed over the indices of the crossing photons, as a bilinear
form. -/
private def crossingForm {Z : Finset Photon} (R : GammaRep D 𝔄) (mag : Bool) (d : ℂ) :
    ((Z → Fin D) → HalfData D 𝔄) →ₗ[ℂ] ((Z → Fin D) → HalfData D 𝔄ᵐᵒᵖ) →ₗ[ℂ] ℂ :=
  d • ∑ ν : Z → Fin D, (projectionBilinear R mag).flip.compl₁₂ (LinearMap.proj ν) (LinearMap.proj ν)

/-- The value of this form. -/
private theorem crossingForm_apply {Z : Finset Photon} (R : GammaRep D 𝔄) (mag : Bool) (d : ℂ)
    (X : (Z → Fin D) → HalfData D 𝔄) (Y : (Z → Fin D) → HalfData D 𝔄ᵐᵒᵖ) :
    crossingForm R mag d X Y = d * ∑ ν, projectionBilinear R mag (Y ν) (X ν) := by
  simp [crossingForm, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The side integral of one half word and its derivatives. -/
private def termData (R : GammaRep D 𝔄) (t u : Times) (x : MomentumSample D) (Z : Finset Photon)
    (w : List (Point 4)) (ν : Photon → Fin D) : HalfData D 𝔄 :=
  (sideIntegral R.lines t u x Z w (fun i => R.gamma (ν i)),
    fun j => (sideIntegral (R.dualLines j) t u x Z w (fun i => .inl (R.gamma (ν i)))).snd)

/-- A half and its derivatives. -/
private def seriesData (R : GammaRep D 𝔄) (t u : Times) (x : MomentumSample D) (Z B : Finset Photon)
    (ν : Photon → Fin D) :
    HalfData D 𝔄 :=
  (halfSeries R.lines t u x Z B (fun i => R.gamma (ν i)),
    fun j => (halfSeries (R.dualLines j) t u x Z B (fun i => .inl (R.gamma (ν i)))).snd)

/-- A half and its derivatives as a sum over the terms. -/
private theorem seriesData_eq_sum (R : GammaRep D 𝔄) (t u : Times) (x : MomentumSample D)
    {Z B : Finset Photon} (hz : Z.Nonempty) (hd : Disjoint Z B) (ν : Photon → Fin D) :
    seriesData R t u x Z B ν =
      ∑ i ∈ halfTerms Z B, termCoeff D t u B i • termData R t u x Z (termWord i) ν := by
  apply Prod.ext
  · change (seriesData R t u x Z B ν).1 = LinearMap.fst ℂ 𝔄 (Fin D → 𝔄) _
    rw [map_sum]
    simpa only [seriesData, termData, map_smul, LinearMap.fst_apply] using
      halfSeries_eq_sum R.lines t u x (fun i => R.gamma (ν i)) hz hd
  · funext j
    change (seriesData R t u x Z B ν).2 j = derivativeComponent 𝔄 j _
    rw [map_sum]
    simp only [map_smul, derivativeComponent, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.proj_apply, seriesData, termData]
    have he := halfSeries_eq_sum (R.dualLines j) t u x (fun i => .inl (R.gamma (ν i))) hz hd
    have hs := congrArg (⇑(dualSecond (𝔄 := 𝔄))) he
    simp only [map_sum, map_smul] at hs
    simpa only [dualSecond_apply] using hs

/-- For two single words this form is the integrand of `GammaRep.pairIntegrand`. -/
private theorem crossingForm_termData (R : GammaRep D 𝔄) (mag : Bool) (t u : Times)
    (Z : Finset Photon) (h g : List (Point 4)) (x : Z → Fin D → ℝ) :
    crossingForm (Z := Z) R mag (∏ i : Z, photonDensity ⟨u i, t i⟩ (x i))
      (fun ν => termData R t u (extendByZero x) Z h (extendByZero ν))
      (fun ν => termData R.opposite t u (extendByZero x) Z g (extendByZero ν)) =
        pairIntegrand R mag t u Z h g x := by
  rw [crossingForm_apply]
  refine congrArg ((∏ i : Z, photonDensity ⟨u i, t i⟩ (x i)) * ·) ?_
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact projectionBilinear_apply R mag _ _

/-- **The integrand of the reading** is the sum over the pairs of half words. -/
private theorem readingIntegrand_eq_pairSum (R : GammaRep D 𝔄) (mag : Bool) (t u : Times)
    {c : Sides} {T : Finset Photon} (hz : (photonsOfKind c T Side.crossing).Nonempty) :
    readingIntegrand R mag t u c T = fun x =>
      pairSum D t u (photonsOfKind c T Side.crossing) (photonsOfKind c T Side.before)
          (photonsOfKind c T Side.after)
        (fun h g => pairIntegrand R mag t u (photonsOfKind c T Side.crossing) h g x) := by
  funext x
  let Z := photonsOfKind c T Side.crossing
  let L := photonsOfKind c T Side.before
  let B := photonsOfKind c T Side.after
  let ξ := extendByZero x
  let d := ∏ i : Z, photonDensity ⟨u i, t i⟩ (x i)
  let X (ν : Z → Fin D) := seriesData R t u ξ Z L (extendByZero ν)
  let Y (ν : Z → Fin D) := seriesData R.opposite t u ξ Z B (extendByZero ν)
  have hX : X = ∑ i ∈ halfTerms Z L, termCoeff D t u L i •
      fun ν => termData R t u ξ Z (termWord i) (extendByZero ν) := by
    funext ν
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    exact seriesData_eq_sum R t u ξ hz (disjoint_photonsOfKind (by decide : Side.crossing ≠
        Side.before)) (extendByZero ν)
  have hY : Y = ∑ i ∈ halfTerms Z B, termCoeff D t u B i •
      fun ν => termData R.opposite t u ξ Z (termWord i) (extendByZero ν) := by
    funext ν
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    exact seriesData_eq_sum R.opposite t u ξ hz (disjoint_photonsOfKind (by decide : Side.crossing ≠
        Side.after)) (extendByZero ν)
  calc
    readingIntegrand R mag t u c T x = crossingForm R mag d X Y := by
      rw [crossingForm_apply]
      refine congrArg (d * ·) (Finset.sum_congr rfl fun ν _ => ?_)
      exact (projectionBilinear_apply R mag (Y ν) (X ν)).symm
    _ = _ := by
      rw [hX, hY]
      simp only [pairSum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := halfTerms Z B) (t := halfTerms Z L)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [crossingForm_termData]
      ring

end Projection

section Integrals

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The integral of the sum over the pairs of half words. -/
private theorem integral_pairSum [FiniteDimensional ℂ 𝔄] (hD : Even D) (R : GammaRep D 𝔄)
    {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    {Z L B : Finset Photon} (hz : Z.Nonempty) (hL : Disjoint Z L) (hB : Disjoint Z B)
    (hLB : Disjoint L B) (mag : Bool) :
    let f := fun x => pairSum D t u Z L B (fun h g => pairIntegrand R mag t u Z h g x)
    Integrable f ∧ pairSum D t u Z L B (scaledWordReading (photonsAt t u) D mag) = ∫ x, f x := by
  have hpair (i) (hi : i ∈ halfTerms Z L) (j) (hj : j ∈ halfTerms Z B) :
      Integrable (pairIntegrand R mag t u Z (termWord i) (termWord j)) ∧
        scaledWordReading (photonsAt t u) D mag (termWord i) (termWord j) =
          ∫ x, pairIntegrand R mag t u Z (termWord i) (termWord j) x := by
    obtain ⟨hiS, hiW⟩ := of_mem_halfTerms hi
    obtain ⟨hjS, hjW⟩ := of_mem_halfTerms hj
    have hd : Disjoint (sidePhotons Z (termWord i)) (sidePhotons Z (termWord j)) := by
      unfold termWord
      rw [sidePhotons_halfWithUnits hiW (hL.mono_right hiS),
          sidePhotons_halfWithUnits hjW (hB.mono_right hjS)]
      exact hLB.mono hiS hjS
    exact R.word_eq_integral_halves hD t ht u hu Z hz (termWord i) (termWord j)
      (isHalfWordOn_halfWithUnits hiW _) (isHalfWordOn_halfWithUnits hjW _) hd mag
  let g (i j : HalfTerm Z) (x : Z → Fin D → ℝ) :=
    (termCoeff D t u L i * termCoeff D t u B j) *
      pairIntegrand R mag t u Z (termWord i) (termWord j) x
  have hg (i) (hi : i ∈ halfTerms Z L) (j) (hj : j ∈ halfTerms Z B) : Integrable (g i j) :=
    (hpair i hi j hj).1.const_mul _
  have hsum (i) (hi : i ∈ halfTerms Z L) : Integrable (fun x => ∑ j ∈ halfTerms Z B, g i j x) :=
    integrable_finsetSum _ (hg i hi)
  change Integrable (fun x => ∑ i ∈ halfTerms Z L, ∑ j ∈ halfTerms Z B, g i j x) ∧
    pairSum D t u Z L B (scaledWordReading (photonsAt t u) D mag) =
      ∫ x, ∑ i ∈ halfTerms Z L, ∑ j ∈ halfTerms Z B, g i j x
  refine ⟨integrable_finsetSum _ hsum, ?_⟩
  rw [integral_finsetSum _ hsum]
  unfold pairSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (hg i hi)]
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only [g]
  rw [(hpair i hi j hj).2, integral_const_mul]

/-- **The reading is an integral over the crossing photons** of a projection of the two halves. -/
theorem GammaRep.reading_eq_integral_halves [FiniteDimensional ℂ 𝔄] (hD : Even D) (R : GammaRep D 𝔄)
    (n : ℕ) (hn : 1 ≤ n) (mag : Bool) (t : Times) (ht : t ∈ orth Photon) (u : Times)
    (hu : u ∈ unitScales) (c : Sides) (T : Finset Photon)
    (hT : (photonsOfKind c T Side.crossing).card = n) :
    Integrable (readingIntegrand R mag t u c T) ∧
    scaledSeries D t u (fun w => vertexSeries wickWords mag D w c) T =
      ∫ x, readingIntegrand R mag t u c T x := by
  have hz : (photonsOfKind c T Side.crossing).Nonempty := Finset.card_pos.mp (by omega)
  rw [readingIntegrand_eq_pairSum R mag t u hz, scaledSeries_vertexSeries_eq_pairSum D mag t u hz]
  exact integral_pairSum hD R ht hu hz
    (disjoint_photonsOfKind (by decide : Side.crossing ≠ Side.before))
    (disjoint_photonsOfKind (by decide : Side.crossing ≠ Side.after))
    (disjoint_photonsOfKind (by decide : Side.before ≠ Side.after)) mag

end Integrals

end

end QED.FourLoop.GroupV.SoftLimit

end
