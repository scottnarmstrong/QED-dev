/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.FaceDefinitions
import QED.FourLoop.GroupV.SeriesAlgebra

/-!
# The ring of the series, and the end of a sum over words

A series has one coefficient for each set of photons. With `Series.mul`, the sum over the
splittings of a set into two parts, the series form a commutative ring with the unit `Series.one`.

* `Series.ring_laws`: the laws of this ring together with those of `Series.awayFrom`.
* `Series.mul_left_cancel`: a factor `1 - a` with `a ∅ = 0` can be cancelled.
* `hardSideSeries_no_photons`, `hardVertexSeries_no_photons`: the sums of the hard words if no
  photon is hard.
* `mem_wordsUpTo`: `wordsUpTo n` contains exactly the words with at most `n` points.
* `restSum_empty`: after a cut without open photons only the empty word is left.
-/

@[expose] public section

open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-! ### The laws of the product -/

/-- The product is commutative: a set and its complement change places. -/
theorem Series.mul_comm (a b : Series) : Series.mul a b = Series.mul b a := by
  funext T
  unfold Series.mul
  refine Finset.sum_nbij' (fun U => T \ U) (fun U => T \ U)
    (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset) ?_ ?_ ?_
  · exact fun U hU => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)
  · exact fun U hU => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)
  · intro U hU
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU), _root_.mul_comm]

/-- The product is associative: both sides are sums over the splittings into three parts. -/
theorem Series.mul_assoc (a b c : Series) :
    Series.mul (Series.mul a b) c = Series.mul a (Series.mul b c) := by
  funext T
  simp only [Series.mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma' T.powerset (fun V : Finset Photon => V.powerset),
    Finset.sum_sigma' T.powerset (fun U : Finset Photon => (T \ U).powerset)]
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 \ p.2⟩) (fun p => ⟨p.1 ∪ p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨V, U⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff_left U hp.1⟩
  · rintro ⟨U, V⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨Finset.union_subset hp.1 (hp.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨V, U⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    simp [Finset.union_sdiff_of_subset hp.2]
  · rintro ⟨U, V⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    have hd : Disjoint V U := (Finset.subset_sdiff.mp hp.2).2
    simp [Finset.union_sdiff_cancel_left hd.symm]
  · rintro ⟨V, U⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    have hRest : (T \ U) \ (V \ U) = T \ V := by
      rw [sdiff_sdiff]
      change T \ (U ∪ V \ U) = T \ V
      rw [Finset.union_sdiff_of_subset hp.2]
    simp [hRest, _root_.mul_assoc]

/-- `Series.one` is the unit. -/
theorem Series.one_mul (a : Series) : Series.mul Series.one a = a := by
  funext T
  rw [Series.mul, Finset.sum_eq_single ∅]
  · simp [Series.one]
  · intro U _ hU
    simp [Series.one, hU]
  · simp

/-- The product with a sum of two series on the right. -/
theorem Series.mul_add (a b c : Series) :
    Series.mul a (b + c) = Series.mul a b + Series.mul a c := by
  funext T
  simp only [Series.mul, Pi.add_apply, _root_.mul_add, Finset.sum_add_distrib]

/-- The product with a sum of two series on the left. -/
theorem Series.add_mul (a b c : Series) :
    Series.mul (a + b) c = Series.mul a c + Series.mul b c := by
  funext T
  simp only [Series.mul, Pi.add_apply, _root_.add_mul, Finset.sum_add_distrib]

/-- The product with a difference on the left. -/
theorem Series.sub_mul (a b c : Series) :
    Series.mul (a - b) c = Series.mul a c - Series.mul b c := by
  funext T
  simp only [Series.mul, Pi.sub_apply, _root_.sub_mul, Finset.sum_sub_distrib]

/-- The product with a difference on the right. -/
theorem Series.mul_sub (a b c : Series) :
    Series.mul a (b - c) = Series.mul a b - Series.mul a c := by
  funext T
  simp only [Series.mul, Pi.sub_apply, _root_.mul_sub, Finset.sum_sub_distrib]

/-- The product with a negative series on the right. -/
theorem Series.mul_neg (a b : Series) : Series.mul a (-b) = -Series.mul a b := by
  funext T
  simp only [Series.mul, Pi.neg_apply, _root_.mul_neg, Finset.sum_neg_distrib]

/-- The product with zero on the left. -/
theorem Series.zero_mul (a : Series) : Series.mul 0 a = 0 := by
  funext T
  simp [Series.mul]

/-- The product with zero on the right. -/
theorem Series.mul_zero (a : Series) : Series.mul a 0 = 0 := by
  funext T
  simp [Series.mul]

/-- The product with a finite sum of series on the right. -/
theorem Series.mul_sum {α : Type} (a : Series) (s : Finset α) (f : α → Series) :
    Series.mul a (∑ j ∈ s, f j) = ∑ j ∈ s, Series.mul a (f j) := by
  funext T
  simp only [Series.mul, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The product with a multiple of a series on the right. -/
theorem Series.mul_scale (a b : Series) (r : ℂ) :
    Series.mul a (Series.scale r b) = Series.scale r (Series.mul a b) := by
  funext T
  simp only [Series.mul, Series.scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => mul_left_comm _ _ _

/-- The coefficient of a product at the empty set. -/
theorem Series.mul_apply_empty (a b : Series) : Series.mul a b ∅ = a ∅ * b ∅ := by
  simp [Series.mul]

/-- A product with the series of one photon removes this photon from the set. -/
theorem Series.single_mul_apply (i : Photon) (b : Series) (T : Finset Photon) :
    Series.mul (Series.single i) b T = if i ∈ T then b (T.erase i) else 0 := by
  unfold Series.mul
  by_cases hi : i ∈ T
  · rw [Finset.sum_eq_single {i}]
    · simp [Series.single, hi, Finset.sdiff_singleton_eq_erase]
    · intro U _ hU
      simp [Series.single, hU]
    · simp [Finset.singleton_subset_iff, hi]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hne : U ≠ {i} := by
      rintro rfl
      exact hi (Finset.mem_powerset.mp hU (Finset.mem_singleton_self i))
    simp [Series.single, hne]

/-- There are only four photons, so the fifth power of a series with `a ∅ = 0` is zero. -/
theorem Series.pow_five_eq_zero (a : Series) (ha : a ∅ = 0) : Series.pow a 5 = 0 := by
  funext T
  have hCard : T.card ≤ 4 := by simpa using Finset.card_le_univ T
  exact pow_eq_zero_of_card_lt ha 5 T (Nat.lt_succ_of_le hCard)

/-- **A factor `1 - a` with `a ∅ = 0` can be cancelled.** -/
theorem Series.mul_left_cancel (a b c : Series) (ha : a ∅ = 0)
    (h : Series.mul (Series.one - a) b = Series.mul (Series.one - a) c) : b = c := by
  have hInv : Series.mul (Series.inv (Series.one - a)) (Series.one - a) = Series.one := by
    rw [Series.mul_comm]
    exact Series.mul_inv (by simp [Series.one, ha])
  have h' := congrArg (Series.mul (Series.inv (Series.one - a))) h
  simpa only [← Series.mul_assoc, hInv, Series.one_mul] using h'

/-! ### The part without the photons of a set -/

/-- The part away from `S` of a product. -/
theorem Series.awayFrom_mul (S : Finset Photon) (a b : Series) :
    Series.awayFrom S (Series.mul a b) =
      Series.mul (Series.awayFrom S a) (Series.awayFrom S b) := by
  funext T
  by_cases hd : Disjoint T S
  · simp only [Series.awayFrom, ite_eq_left hd, Series.mul]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [ite_eq_left (hd.mono_left (Finset.mem_powerset.mp hU)),
      ite_eq_left (hd.mono_left Finset.sdiff_subset)]
  · simp only [Series.awayFrom, ite_eq_right hd, Series.mul]
    symm
    refine Finset.sum_eq_zero fun U hU => ?_
    by_cases hU' : Disjoint U S
    · have hRest : ¬ Disjoint (T \ U) S := by
        intro hRest
        apply hd
        rw [← Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hU)]
        exact Finset.disjoint_union_left.mpr ⟨hRest, hU'⟩
      rw [ite_eq_right hRest, MulZeroClass.mul_zero]
    · rw [ite_eq_right hU', MulZeroClass.zero_mul]

/-- The part away from `S` of the unit is the unit. -/
theorem Series.awayFrom_one (S : Finset Photon) :
    Series.awayFrom S Series.one = Series.one := by
  funext T
  by_cases hT : T = ∅ <;> simp [Series.awayFrom, Series.one, hT]

/-- The part away from `S` of zero is zero. -/
theorem Series.awayFrom_zero (S : Finset Photon) : Series.awayFrom S 0 = 0 := by
  funext T
  simp [Series.awayFrom]

/-- The part away from `S` of a sum of two series. -/
theorem Series.awayFrom_add (S : Finset Photon) (a b : Series) :
    Series.awayFrom S (a + b) = Series.awayFrom S a + Series.awayFrom S b := by
  funext T
  by_cases h : Disjoint T S <;> simp [Series.awayFrom, h]

/-- The part away from `S` of a negative series. -/
theorem Series.awayFrom_neg (S : Finset Photon) (a : Series) :
    Series.awayFrom S (-a) = -Series.awayFrom S a := by
  funext T
  by_cases h : Disjoint T S <;> simp [Series.awayFrom, h]

/-- The part away from `S` of a multiple of a series. -/
theorem Series.awayFrom_scale (S : Finset Photon) (r : ℂ) (a : Series) :
    Series.awayFrom S (Series.scale r a) = Series.scale r (Series.awayFrom S a) := by
  funext T
  by_cases h : Disjoint T S <;> simp [Series.awayFrom, Series.scale, h]

/-- The part away from `S` of a finite sum of series. -/
theorem Series.awayFrom_sum {α : Type} (S : Finset Photon) (s : Finset α) (f : α → Series) :
    Series.awayFrom S (∑ i ∈ s, f i) = ∑ i ∈ s, Series.awayFrom S (f i) := by
  funext T
  by_cases h : Disjoint T S <;> simp [Series.awayFrom, h, Finset.sum_apply]

/-- The part away from `S` of the series of one photon. -/
theorem Series.awayFrom_single (S : Finset Photon) (i : Photon) :
    Series.awayFrom S (Series.single i) = if i ∈ S then 0 else Series.single i := by
  funext T
  by_cases h : T = {i}
  · subst T
    by_cases hi : i ∈ S <;> simp [Series.awayFrom, Series.single, hi]
  · by_cases hi : i ∈ S <;> simp [Series.awayFrom, Series.single, h, hi]

/-- **The laws of the series**: a commutative ring, in which the fifth power of a series without
constant term is zero. The part away from a set of photons respects the product. -/
theorem Series.ring_laws :
    (∀ a b : Series, Series.mul a b = Series.mul b a) ∧
    (∀ a b c : Series, Series.mul (Series.mul a b) c = Series.mul a (Series.mul b c)) ∧
    (∀ a : Series, Series.mul Series.one a = a) ∧
    (∀ a b c : Series, Series.mul a (b + c) = Series.mul a b + Series.mul a c) ∧
    (∀ a : Series, a ∅ = 0 → Series.pow a 5 = 0) ∧
    (∀ S (a b : Series), Series.awayFrom S (Series.mul a b) =
      Series.mul (Series.awayFrom S a) (Series.awayFrom S b)) ∧
    (∀ S, Series.awayFrom S Series.one = Series.one) ∧
    ∀ a b c : Series, a ∅ = 0 →
      Series.mul (Series.one - a) b = Series.mul (Series.one - a) c → b = c :=
  ⟨Series.mul_comm, Series.mul_assoc, Series.one_mul, Series.mul_add, Series.pow_five_eq_zero,
    Series.awayFrom_mul, Series.awayFrom_one, Series.mul_left_cancel⟩

/-- No word is irreducible without photons. -/
theorem irreducibleWords_empty : irreducibleWords (∅ : Finset Photon) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact Finset.not_nonempty_empty (Finset.mem_filter.mp hw).2.1

end

end QED.FourLoop.GroupV

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-! ### The sums of the hard words without photons -/

/-- The sum of the hard words of one side has no term without photons. -/
theorem hardSideSeries_empty (f : LineFunction) (S : Finset Photon) (c : Sides) (a : Side) :
    hardSideSeries f S c a ∅ = 0 := by
  simp only [hardSideSeries, irreducibleWords_empty, Finset.sum_empty, ite_self]

/-- The term without photons of the hard vertex is `1`. -/
theorem hardVertexSeries_empty (D : BlockNumbers) (S : Finset Photon) (c : Sides) :
    hardVertexSeries D S c ∅ = 1 := by
  simp only [hardVertexSeries, Pi.add_apply, Finset.empty_subset, ite_true, irreducibleWords_empty,
    Finset.sum_empty, add_zero, Series.one]

/-- If no photon is hard, the sum of the hard words of one side is zero. -/
theorem hardSideSeries_no_photons (f : LineFunction) (c : Sides) (a : Side) :
    hardSideSeries f ∅ c a = 0 := by
  funext T
  by_cases h : T = ∅
  · subst T
    exact hardSideSeries_empty f ∅ c a
  · simp [hardSideSeries, h]

/-- If no photon is hard, the hard vertex is `1`. -/
theorem hardVertexSeries_no_photons (D : BlockNumbers) (c : Sides) :
    hardVertexSeries D ∅ c = Series.one := by
  funext T
  by_cases h : T = ∅ <;> simp [hardVertexSeries, h, irreducibleWords_empty]

/-! ### The words with a bounded number of points -/

/-- Every point is in the finite set `allPoints`. -/
theorem mem_allPoints (x : Point 4) : x ∈ allPoints := by
  cases x <;> simp [allPoints]

/-- **`wordsUpTo n` contains the words with at most `n` points.** -/
theorem mem_wordsUpTo {n : ℕ} {v : PhotonWord} : v ∈ wordsUpTo n ↔ v.length ≤ n := by
  induction n generalizing v with
  | zero => simp [wordsUpTo]
  | succ n ih =>
    cases v <;> simp [wordsUpTo, ih, mem_allPoints, Finset.mem_image, Finset.mem_product,
      Prod.exists]

/-! ### The end of a sum over words -/

/-- After a cut without open photons only the empty word can stand. -/
private theorem isRestWord_empty_iff (c : Sides) (a : Side) (q κ : Bool) (U : Finset Photon)
    (v : PhotonWord) :
    IsRestWord c a false ∅ q κ U v ↔ v = [] ∧ U = ∅ ∧ q = false ∧ κ = false := by
  constructor
  · rintro ⟨_, _, hPhotons, hExternal, hTransfer, hPrefix, _, _⟩
    have hv : v = [] := by
      cases v with
      | nil => rfl
      | cons x xs =>
        have h := hPrefix 0 (by simp) (by simp)
        simp [openAfter] at h
    subst v
    have hU : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simpa [hi] using hPhotons i
    have hq : q = false := by
      cases q with
      | false => rfl
      | true => simp at hExternal
    have hκ : κ = false := by
      cases κ with
      | false => rfl
      | true => simp at hTransfer
    exact ⟨rfl, hU, hq, hκ⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [IsRestWord]

/-- The words behind a cut without open photons, as a finite set. -/
private theorem filter_isRestWord_empty (n : ℕ) (c : Sides) (a : Side) (q κ : Bool)
    (U : Finset Photon) :
    (wordsUpTo n).filter (IsRestWord c a false ∅ q κ U) =
      if U = ∅ ∧ q = false ∧ κ = false then {[]} else ∅ := by
  by_cases h : U = ∅ ∧ q = false ∧ κ = false
  · rw [ite_eq_left h]
    ext v
    simp only [Finset.mem_filter, isRestWord_empty_iff, h, and_true, Finset.mem_singleton]
    refine ⟨And.right, ?_⟩
    rintro rfl
    exact ⟨mem_wordsUpTo.mpr (Nat.zero_le n), rfl⟩
  · rw [ite_eq_right h, Finset.filter_eq_empty_iff]
    intro v _ hv
    exact h ((isRestWord_empty_iff c a q κ U v).mp hv).2

/-- **The end of a word**: after a cut without open photons, only the empty word is left. -/
theorem restSum_empty (D : BlockNumbers) (S : Finset Photon) (c : Sides) (a : Side)
    (m : Side → Series) (q κ : Bool) (V : PhotonWord → ℂ) :
    restSum D S c a m false ∅ q κ V =
      if q = false ∧ κ = false then Series.scale (V []) Series.one else 0 := by
  funext T
  by_cases h : q = false ∧ κ = false
  · rw [ite_eq_left h]
    obtain ⟨rfl, rfl⟩ := h
    unfold restSum
    rw [Finset.sum_eq_single ∅]
    · rw [filter_isRestWord_empty, ite_eq_left ⟨rfl, rfl, rfl⟩, Finset.sum_singleton]
      simp [transferSign, blocksFrom, contractBlocks, unitMasses, Series.pow, Series.scale]
    · intro U _ hU
      rw [filter_isRestWord_empty, ite_eq_right (fun h' => hU h'.1), Finset.sum_empty]
    · simp
  · rw [ite_eq_right h]
    unfold restSum
    apply Finset.sum_eq_zero
    intro U _
    rw [filter_isRestWord_empty, ite_eq_right (fun h' => h h'.2), Finset.sum_empty]

end

end QED.FourLoop.GroupV.Word

end
