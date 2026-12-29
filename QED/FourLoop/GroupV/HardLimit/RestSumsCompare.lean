/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.FaceDefinitions
import QED.FourLoop.GroupV.HardLimit.RestSumsStep
import QED.FourLoop.GroupV.HardLimit.SeriesLaws

/-!
# Comparison with the words without hard photons

* `restSum_eq_awayFrom`: behind the external vertex, the sum over words with hard photons is the sum
  without them if the mass shifts are changed. Before the external vertex there is a factor.
* `restSum_eq_awayFrom_beginning`: the same for the words from the beginning.

Both sums have the same recursion in the first block, and the number of the points that are left
becomes smaller in each step.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- Two factors of a product change places. -/
private theorem series_mul_swap (comm : ∀ a b : Series, Series.mul a b = Series.mul b a)
    (assoc : ∀ a b d : Series, Series.mul (Series.mul a b) d = Series.mul a (Series.mul b d))
    (a b d : Series) :
    Series.mul a (Series.mul b d) = Series.mul b (Series.mul a d) := by
  rw [← assoc, comm a b, assoc]

/-- The coefficient of a product for `T` depends only on the coefficients for the subsets of `T`. -/
private theorem mul_congr_at {a b d : Series} {T : Finset Photon}
    (h : ∀ U ⊆ T, b U = d U) : Series.mul a b T = Series.mul a d T := by
  exact Finset.sum_congr rfl fun U _ => by rw [h (T \ U) Finset.sdiff_subset]

/-- If the first factor has no constant term, only smaller sets matter in the second one. -/
private theorem mul_congr_at_of_zero {a b d : Series} {T : Finset Photon} (ha : a ∅ = 0)
    (h : ∀ U ⊆ T, U.card < T.card → b U = d U) : Series.mul a b T = Series.mul a d T := by
  refine Finset.sum_congr rfl fun U hU => ?_
  by_cases he : U = ∅
  · simp [he, ha]
  · have hsub := Finset.mem_powerset.mp hU
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have hle := Finset.card_le_card hsub
    have hlt : (T \ U).card < T.card := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    rw [h (T \ U) Finset.sdiff_subset hlt]

/-- A factor `1 - a` can be cancelled for one set if the coefficients for the smaller sets agree. -/
private theorem cancel_at (one_mul : ∀ a : Series, Series.mul Series.one a = a)
    {a b d : Series} {T : Finset Photon} (ha : a ∅ = 0)
    (hsmall : ∀ U ⊆ T, U.card < T.card → b U = d U)
    (h : Series.mul (Series.one - a) b T = Series.mul (Series.one - a) d T) : b T = d T := by
  simp only [Series.sub_mul, one_mul, Pi.sub_apply] at h
  rw [mul_congr_at_of_zero ha hsmall] at h
  exact sub_left_inj.mp h

/-- Sums over words for given open photons and with or without the transfer point. -/
private abbrev Tail := Finset Photon → Bool → (PhotonWord → ℂ) → Series

/-- The terms of the recursion with a loose photon or with the transfer point. -/
private def looseSum (S : Finset Photon) (c : Sides) (k : Side) (q : Bool) (Y : Tail)
    (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ) : Series :=
  (∑ i ∈ (S ∪ O)ᶜ, if c i = k ∨ (q = true ∧ c i = Side.crossing) then
    Series.mul (Series.single i) (Y (insert i O) κ (consValue V (.photon i))) else 0) +
  (∑ i ∈ O, if q = true → c i = Side.before then Y (O.erase i) κ (consValue V (.photon i)) else 0) +
  (if κ then Series.scale (if q then -1 / 2 else 1 / 2) (Y O false (consValue V .transfer)) else 0)

/-- The terms of the recursion without the external vertex. -/
private def sameSide (S : Finset Photon) (c : Sides) (k : Side) (q : Bool) (M : Series) (Y : Tail)
    (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ) : Series :=
  Series.mul M (Y O κ (consValue V .unit)) + looseSum S c k q Y O κ V

/-- The part away from the hard photons: the terms with a hard photon are left out. -/
private theorem awayFrom_looseSum
    (names_mul : ∀ S (a b : Series), Series.awayFrom S (Series.mul a b) =
      Series.mul (Series.awayFrom S a) (Series.awayFrom S b))
    (S : Finset Photon) (c : Sides) (k : Side) (q : Bool) (Y : Tail) (O : Finset Photon) (κ : Bool)
    (V : PhotonWord → ℂ) :
    Series.awayFrom S (looseSum ∅ c k q Y O κ V) =
      looseSum S c k q (fun U t W => Series.awayFrom S (Y U t W)) O κ V := by
  simp only [looseSum, Finset.empty_union, Series.awayFrom_add, Series.awayFrom_sum,
      apply_ite (Series.awayFrom S),
    Series.awayFrom_zero, Series.awayFrom_scale, names_mul, Series.awayFrom_single]
  suffices h :
      (∑ i ∈ Oᶜ, if c i = k ∨ (q = true ∧ c i = Side.crossing) then
        Series.mul (if i ∈ S then 0 else Series.single i)
            (Series.awayFrom S (Y (insert i O) κ (consValue V (.photon i))))
        else 0) =
      (∑ i ∈ (S ∪ O)ᶜ, if c i = k ∨ (q = true ∧ c i = Side.crossing) then
        Series.mul (Series.single i)
            (Series.awayFrom S (Y (insert i O) κ (consValue V (.photon i)))) else 0) by rw [h]
  have hsub : (S ∪ O)ᶜ ⊆ Oᶜ := by
    intro i hi
    exact Finset.mem_compl.mpr fun hO => Finset.mem_compl.mp hi (Finset.mem_union_right _ hO)
  refine (Finset.sum_subset hsub ?_).symm.trans (Finset.sum_congr rfl ?_)
  · intro i hi hn
    have hiS : i ∈ S := by
      by_contra hS
      exact hn (Finset.mem_compl.mpr (Finset.notMem_union.mpr ⟨hS, Finset.mem_compl.mp hi⟩))
    simp [hiS, Series.zero_mul]
  · intro i hi
    have hiS : i ∉ S := fun hS => Finset.mem_compl.mp hi (Finset.mem_union_left _ hS)
    rw [ite_eq_right hiS]

/-- The part away from the hard photons of the terms without the external vertex. -/
private theorem awayFrom_sameSide
    (names_mul : ∀ S (a b : Series), Series.awayFrom S (Series.mul a b) =
      Series.mul (Series.awayFrom S a) (Series.awayFrom S b))
    (S : Finset Photon) (c : Sides) (k : Side) (q : Bool) (M : Series) (Y : Tail)
    (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ) :
    Series.awayFrom S (sameSide ∅ c k q M Y O κ V) =
      sameSide S c k q (Series.awayFrom S M) (fun U t W => Series.awayFrom S (Y U t W)) O κ V := by
  simp only [sameSide, Series.awayFrom_add, names_mul, awayFrom_looseSum names_mul]

/-- A common factor can be taken into these terms. -/
private theorem mul_sameSide
    (comm : ∀ a b : Series, Series.mul a b = Series.mul b a)
    (assoc : ∀ a b d : Series, Series.mul (Series.mul a b) d = Series.mul a (Series.mul b d))
    (add : ∀ a b d : Series, Series.mul a (b + d) = Series.mul a b + Series.mul a d)
    (F : Series) (S : Finset Photon) (c : Sides) (k : Side) (q : Bool) (M : Series) (Y : Tail)
    (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ) :
    Series.mul F (sameSide S c k q M Y O κ V) =
      sameSide S c k q M (fun U t W => Series.mul F (Y U t W)) O κ V := by
  have hnm (i : Photon) (b : Series) : Series.mul F (Series.mul (Series.single i) b) =
      Series.mul (Series.single i) (Series.mul F b) :=
    series_mul_swap comm assoc F (Series.single i) b
  simp only [sameSide, looseSum, add, Series.mul_sum, apply_ite (Series.mul F),
    Series.mul_zero, Series.mul_scale, hnm, series_mul_swap comm assoc F M]

/-- The number of the points that are still to come, without the unit points. -/
private def remaining (q κ : Bool) (O T : Finset Photon) : ℕ :=
  2 * T.card + O.card + (if q then 1 else 0) + (if κ then 1 else 0)

/-- These terms contain only sums with fewer points. -/
private theorem sameSide_congr (S : Finset Photon) (c : Sides) (k : Side) (q : Bool) {M : Series}
    (hM : M ∅ = 0) (Y Z : Tail) (O T : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ)
    (hOS : Disjoint O S) (hOT : Disjoint O T)
    (h : ∀ (O' T' : Finset Photon) (κ' : Bool) (V' : PhotonWord → ℂ), Disjoint O' S →
      Disjoint O' T' → remaining q κ' O' T' < remaining q κ O T → Y O' κ' V' T' = Z O' κ' V' T') :
    sameSide S c k q M Y O κ V T = sameSide S c k q M Z O κ V T := by
  have hMass : Series.mul M (Y O κ (consValue V .unit)) T =
      Series.mul M (Z O κ (consValue V .unit)) T := by
    apply mul_congr_at_of_zero hM
    intro U hU hcard
    apply h O U κ _ hOS (hOT.mono_right hU)
    unfold remaining
    omega
  have hOpen :
      (∑ i ∈ (S ∪ O)ᶜ, if c i = k ∨ (q = true ∧ c i = Side.crossing) then
        Series.mul (Series.single i) (Y (insert i O) κ (consValue V (.photon i))) else 0) T =
      (∑ i ∈ (S ∪ O)ᶜ, if c i = k ∨ (q = true ∧ c i = Side.crossing) then
        Series.mul (Series.single i) (Z (insert i O) κ (consValue V (.photon i))) else 0) T := by
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hc : c i = k ∨ (q = true ∧ c i = Side.crossing)
    · simp only [ite_eq_left hc, Series.single_mul_apply]
      by_cases hTi : i ∈ T
      · simp only [ite_eq_left hTi]
        have hiS : i ∉ S := fun hm => Finset.mem_compl.mp hi (Finset.mem_union_left _ hm)
        have hiO : i ∉ O := fun hm => Finset.mem_compl.mp hi (Finset.mem_union_right _ hm)
        have hOT' : Disjoint (insert i O) (T.erase i) :=
          Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase i T,
            hOT.mono_right (Finset.erase_subset i T)⟩
        apply h (insert i O) (T.erase i) κ _ (Finset.disjoint_insert_left.mpr ⟨hiS, hOS⟩) hOT'
        have hcard := Finset.card_erase_lt_of_mem hTi
        unfold remaining
        rw [Finset.card_insert_of_notMem hiO]
        omega
      · simp only [ite_eq_right hTi]
    · simp only [ite_eq_right hc]
  have hClose :
      (∑ i ∈ O, if q = true → c i =
        Side.before then Y (O.erase i) κ (consValue V (.photon i)) else 0) T =
      (∑ i ∈ O, if q = true → c i =
        Side.before then Z (O.erase i) κ (consValue V (.photon i)) else 0) T := by
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hc : q = true → c i = Side.before
    · simp only [ite_eq_left hc]
      have herase := Finset.erase_subset i O
      apply h (O.erase i) T κ _ (hOS.mono_left herase) (hOT.mono_left herase)
      have hcard := Finset.card_erase_lt_of_mem hi
      unfold remaining
      omega
    · simp only [ite_eq_right hc]
  have hTransfer :
      (if κ then Series.scale (if q then -1 / 2 else 1 /
        2) (Y O false (consValue V .transfer)) else 0) T =
      (if κ then Series.scale (if q then -1 / 2 else 1 /
        2) (Z O false (consValue V .transfer)) else 0) T := by
    cases κ
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true, Series.scale]
      congr 1
      exact h O T false _ hOS hOT (by simp [remaining])
  simp only [sameSide, looseSum, Pi.add_apply, hMass, hOpen, hClose, hTransfer]

/-- The recursion at a cut with open photons. -/
private def cutRecursion (S : Finset Photon) (c : Sides) (a : Side) (C M : Bool → Series)
    (P : Series) (Y : Bool → Tail) : Prop :=
  ∀ (q : Bool) (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ), Disjoint O S → O.Nonempty →
    (q = true → a = Side.after) → ∀ T, Disjoint O T →
    Series.mul (C q) (Y q O κ V) T =
      (Series.mul (C q) (sameSide S c (currentSide a q) q (M q) (Y q) O κ V) +
        if q = true ∧ ∀ i ∈ O, c i = Side.crossing then
          Series.mul (Series.mul (C q) P) (Y false O κ (consValue V .external)) else 0) T

/-- The recursion and the values without open photons determine the sums. -/
private theorem cut_unique (one_mul : ∀ b : Series, Series.mul Series.one b = b)
    (S : Finset Photon) (c : Sides) (a : Side) (A M : Bool → Series) (P : Series)
    (Y Z : Bool → Tail) (hA : ∀ q, A q ∅ = 0) (hM : ∀ q, M q ∅ = 0)
    (hEnd : ∀ q κ V, Y q ∅ κ V = Z q ∅ κ V)
    (hY : cutRecursion S c a (fun q => Series.one - A q) M P Y)
    (hZ : cutRecursion S c a (fun q => Series.one - A q) M P Z) :
    ∀ (q κ : Bool) (O T : Finset Photon) (V : PhotonWord → ℂ), Disjoint O S → Disjoint O T →
      (q = true → a = Side.after) → Y q O κ V T = Z q O κ V T := by
  have main (n : ℕ) :
      ∀ (q κ : Bool) (O T : Finset Photon) (V : PhotonWord → ℂ), Disjoint O S → Disjoint O T →
        (q = true → a = Side.after) → remaining q κ O T = n → Y q O κ V T = Z q O κ V T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q κ O T V hOS hOT hqa hn
      have smaller (q' κ' : Bool) (O' T' : Finset Photon) (V' : PhotonWord → ℂ)
          (hS : Disjoint O' S) (hT : Disjoint O' T') (hqa' : q' = true → a = Side.after)
          (hlt : remaining q' κ' O' T' < remaining q κ O T) :
          Y q' O' κ' V' T' = Z q' O' κ' V' T' :=
        ih _ (hlt.trans_eq hn) q' κ' O' T' V' hS hT hqa' rfl
      by_cases hO : O.Nonempty
      · apply cancel_at one_mul (hA q)
        · intro U hU hcard
          apply smaller q κ O U V hOS (hOT.mono_right hU) hqa
          unfold remaining
          omega
        · rw [hY q O κ V hOS hO hqa T hOT, hZ q O κ V hOS hO hqa T hOT]
          have hStep : ∀ U ⊆ T,
              sameSide S c (currentSide a q) q (M q) (Y q) O κ V U =
                sameSide S c (currentSide a q) q (M q) (Z q) O κ V U := by
            intro U hU
            have hcard := Finset.card_le_card hU
            have hle : remaining q κ O U ≤ remaining q κ O T := by
              unfold remaining
              omega
            apply sameSide_congr S c (currentSide a q) q (hM q) (Y q) (Z q) O U κ V hOS
              (hOT.mono_right hU)
            intro O' T' κ' V' hS hT hlt
            exact smaller q κ' O' T' V' hS hT hqa (hlt.trans_le hle)
          simp only [Pi.add_apply, mul_congr_at (a := Series.one - A q) hStep]
          by_cases hp : q = true ∧ ∀ i ∈ O, c i = Side.crossing
          · simp only [ite_eq_left hp]
            congr 1
            apply mul_congr_at
            intro U hU
            apply smaller false κ O U _ hOS (hOT.mono_right hU) (by simp)
            have hcard := Finset.card_le_card hU
            simp only [remaining, hp.1, Bool.false_eq_true, ite_false, ite_true]
            omega
          · simp only [ite_eq_right hp]
      · have hEmpty : O = ∅ := Finset.not_nonempty_iff_eq_empty.mp hO
        subst O
        exact congrFun (hEnd q κ V) T
  intro q κ O T V hOS hOT hqa
  exact main _ q κ O T V hOS hOT hqa rfl

/-- The sums with hard photons satisfy `cutRecursion` if they get the factor `C` before the external
vertex. -/
private theorem scale_hard (S : Finset Photon) (c : Sides) (a : Side) (C M : Bool → Series)
    (P : Series) (Y : Bool → Tail)
    (hY : ∀ (q : Bool) (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ), Disjoint O S →
      O.Nonempty → (q = true → a = Side.after) → ∀ T, Disjoint O T →
      Series.mul (C q) (Y q O κ V) T =
      (Series.mul (C q) (sameSide S c (currentSide a q) q (M q) (Y q) O κ V) + if q = true ∧
      ∀ i ∈ O, c i = Side.crossing then Series.mul P (Y false O κ (consValue V .external)) else 0)
      T) :
    cutRecursion S c a C M P (fun q O κ V =>
        Series.mul (if q then C q else Series.one) (Y q O κ V)) := by
  obtain ⟨hComm, hAssoc, hOne, hAdd, _⟩ := Series.ring_laws
  intro q O κ V hOS hO hqa T hOT
  let F (t : Bool) : Series := if t then C t else Series.one
  let L (t : Bool) : Tail := fun U j W => Series.mul (F t) (Y t U j W)
  let B : Series := sameSide S c (currentSide a q) q (M q) (Y q) O κ V
  let J : Series := if q = true ∧ ∀ i ∈ O, c i = Side.crossing then
      Series.mul P (Y false O κ (consValue V .external)) else 0
  have hExternal : Series.mul (F q) J =
      if q = true ∧ ∀ i ∈ O, c i = Side.crossing then
        Series.mul (Series.mul (C q) P) (L false O κ (consValue V .external)) else 0 := by
    by_cases h : q = true ∧ ∀ i ∈ O, c i = Side.crossing
    · have hF : F q = C q := by simp [F, h.1]
      have hL : L false O κ (consValue V .external) = Y false O κ (consValue V .external) := hOne _
      simp only [J, ite_eq_left h, hF, ← hAssoc, hL]
    · simp only [J, ite_eq_right h, Series.mul_zero]
  change Series.mul (C q) (Series.mul (F q) (Y q O κ V)) T = _
  calc
    _ = Series.mul (F q) (Series.mul (C q) (Y q O κ V)) T :=
      congrFun (series_mul_swap hComm hAssoc _ _ _) T
    _ = Series.mul (F q) (Series.mul (C q) B + J) T :=
      mul_congr_at fun U hU => hY q O κ V hOS hO hqa U (hOT.mono_right hU)
    _ = _ := by
      rw [hAdd, series_mul_swap hComm hAssoc (F q) (C q), mul_sameSide hComm hAssoc hAdd, hExternal]

/-- The sums without hard photons satisfy `cutRecursion` if they get the factor `P` before the
external vertex. -/
private theorem scale_projected (S : Finset Photon) (c : Sides) (a : Side) (C M : Bool → Series)
    (P : Series) (Z : Bool → Tail)
    (hZ : ∀ (q : Bool) (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ), Disjoint O S →
      O.Nonempty → (q = true → a = Side.after) → ∀ T, Disjoint O T →
      Z q O κ V T = (sameSide S c (currentSide a q) q (M q) (Z q) O κ V + if q = true ∧ ∀ i ∈ O,
      c i = Side.crossing then Z false O κ (consValue V .external) else 0) T) :
    cutRecursion S c a C M P (fun q O κ V =>
        Series.mul (if q then P else Series.one) (Z q O κ V)) := by
  obtain ⟨hComm, hAssoc, hOne, hAdd, _⟩ := Series.ring_laws
  intro q O κ V hOS hO hqa T hOT
  let G (t : Bool) : Series := if t then P else Series.one
  let N (t : Bool) : Tail := fun U j W => Series.mul (G t) (Z t U j W)
  let B : Series := sameSide S c (currentSide a q) q (M q) (Z q) O κ V
  let J : Series := if q = true ∧ ∀ i ∈ O, c i =
    Side.crossing then Z false O κ (consValue V .external) else 0
  have hExternal : Series.mul (Series.mul (C q) (G q)) J =
      if q = true ∧ ∀ i ∈ O, c i = Side.crossing then
        Series.mul (Series.mul (C q) P) (N false O κ (consValue V .external)) else 0 := by
    by_cases h : q = true ∧ ∀ i ∈ O, c i = Side.crossing
    · have hG : G q = P := by simp [G, h.1]
      have hN : N false O κ (consValue V .external) = Z false O κ (consValue V .external) := hOne _
      simp only [J, ite_eq_left h, hG, hN]
    · simp only [J, ite_eq_right h, Series.mul_zero]
  change Series.mul (C q) (Series.mul (G q) (Z q O κ V)) T = _
  calc
    _ = Series.mul (Series.mul (C q) (G q)) (Z q O κ V) T := congrFun (hAssoc _ _ _).symm T
    _ = Series.mul (Series.mul (C q) (G q)) (B + J) T :=
      mul_congr_at fun U hU => hZ q O κ V hOS hO hqa U (hOT.mono_right hU)
    _ = _ := by
      rw [hAdd, hAssoc (C q) (G q) B, mul_sameSide hComm hAssoc hAdd, hExternal]

/-- The recursion of the sum with hard photons times `1 - A`, by the equation for the mass shift. -/
private theorem hard_at (D : BlockNumbers) (hD : HasWardIdentity D) (S : Finset Photon) (c : Sides)
    (a : Side) (m : Side → Series) (hm : ∀ k, m k ∅ = 0) (q : Bool) (M : Series) (O : Finset Photon)
    (κ : Bool) (V : PhotonWord → ℂ) (hOS : Disjoint O S) (hO : O.Nonempty)
    (hqa : q = true → a = Side.after) (T : Finset Photon) (hOT : Disjoint O T)
    (hM : let k := currentSide a q; Series.mul (Series.one - hardSideSeries D.a S c k) M =
      hardSideSeries D.a S c k + hardSideSeries D.b S c k +
      Series.mul (Series.one + hardSideSeries D.g S c k) (m k)) :
    let Y (t : Bool) : Tail := fun U j W => restSum D S c a m false U t j W
    let C := Series.one - hardSideSeries D.a S c (currentSide a q)
    Series.mul C (Y q O κ V) T =
      (Series.mul C (sameSide S c (currentSide a q) q M (Y q) O κ V) +
        if q = true ∧ ∀ i ∈ O, c i = Side.crossing then
          Series.mul (hardVertexSeries D S c) (Y false O κ (consValue V .external)) else 0) T := by
  obtain ⟨_, hAssoc, hOne, hAdd, _⟩ := Series.ring_laws
  let Y (t : Bool) : Tail := fun U j W => restSum D S c a m false U t j W
  let k := currentSide a q; let A := hardSideSeries D.a S c k
  let C := Series.one - A
  let J : Series := if q = true ∧ ∀ i ∈ O, c i = Side.crossing then
    Series.mul (hardVertexSeries D S c) (Y false O κ (consValue V .external)) else 0
  have hx : Y q O κ V T =
      (Series.mul A (Y q O κ V) + Series.mul (Series.mul C M) (Y q O κ (consValue V .unit)) +
        Series.mul C (looseSum S c k q (Y q) O κ V) + J) T := by
    rw [show Series.mul C M = _ from hM]
    simpa only [Y, A, C, k, J, looseSum, Bool.false_eq_true, ite_false, sub_zero] using
      restSum_first_block D hD S c a m hm false O q κ V hOS (by simp) hqa (Or.inr hO) T hOT
  have hLeft : Series.mul C (Y q O κ V) = Y q O κ V - Series.mul A (Y q O κ V) := by
    simp only [C, Series.sub_mul, hOne]
  change Series.mul C (Y q O κ V) T = (Series.mul C (sameSide S c k q M (Y q) O κ V) + J) T
  rw [hLeft, sameSide, hAdd, ← hAssoc C M]
  simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
  rw [hx]
  abel

/-- The recursion of the sum without hard photons. -/
private theorem empty_at (D : BlockNumbers) (hD : HasWardIdentity D)
    (c : Sides) (a : Side) (μ : Side → Series) (hμ : ∀ k, μ k ∅ = 0)
    (q : Bool) (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ) (hO : O.Nonempty)
    (hqa : q = true → a = Side.after) (T : Finset Photon) (hOT : Disjoint O T) :
    let Y (t : Bool) : Tail := fun U j W => restSum D ∅ c a μ false U t j W
    Y q O κ V T =
      (sameSide ∅ c (currentSide a q) q (μ (currentSide a q)) (Y q) O κ V +
        if q = true ∧ ∀ i ∈ O, c i =
            Side.crossing then Y false O κ (consValue V .external) else 0) T := by
  obtain ⟨_, _, hOne, _⟩ := Series.ring_laws
  simpa only [sameSide, looseSum, Bool.false_eq_true, ite_false, hardSideSeries_no_photons,
    hardVertexSeries_no_photons, Series.zero_mul, zero_add, add_zero, sub_zero, hOne] using
    restSum_first_block D hD ∅ c a μ hμ false O q κ V (by simp) (by simp) hqa (Or.inr hO) T hOT

/-- The part away from the hard photons satisfies the same recursion. -/
private theorem projected_at (D : BlockNumbers) (hD : HasWardIdentity D)
    (S : Finset Photon) (c : Sides) (a : Side) (μ : Side → Series) (hμ : ∀ k, μ k ∅ = 0)
    (q : Bool) (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ) (hO : O.Nonempty)
    (hqa : q = true → a = Side.after) (T : Finset Photon) (hOT : Disjoint O T) :
    let Z (t : Bool) : Tail := fun U j W => Series.awayFrom S (restSum D ∅ c a μ false U t j W)
    Z q O κ V T =
      (sameSide S c (currentSide a q) q (Series.awayFrom S (μ (currentSide a q))) (Z q) O κ V +
        if q = true ∧ ∀ i ∈ O, c i =
            Side.crossing then Z false O κ (consValue V .external) else 0) T := by
  have hAlgebra := Series.ring_laws
  obtain ⟨_, _, _, _, _, hNames, _⟩ := hAlgebra
  let Y (t : Bool) : Tail := fun U j W => restSum D ∅ c a μ false U t j W
  let B := sameSide ∅ c (currentSide a q) q (μ (currentSide a q)) (Y q) O κ V
  let J : Series := if q = true ∧ ∀ i ∈ O, c i =
    Side.crossing then Y false O κ (consValue V .external) else 0
  have h : Y q O κ V T = (B + J) T := empty_at D hD c a μ hμ q O κ V hO hqa T hOT
  have hProjected : Series.awayFrom S (Y q O κ V) T = Series.awayFrom S (B + J) T := by
    simp only [Series.awayFrom, h]
  change Series.awayFrom S (Y q O κ V) T = _
  simp only [hProjected, Series.awayFrom_add, B, awayFrom_sameSide hNames, J,
      apply_ite (Series.awayFrom S),
    Series.awayFrom_zero, Y]

/-- **Comparison behind a cut**, by induction on the number of the points. Behind the external
vertex the sum with hard photons is the part away from the hard photons of the sum without them;
before the external vertex there are the factors `1 - A` and the hard vertex. -/
theorem restSum_eq_awayFrom (D : BlockNumbers) (hD : HasWardIdentity D) (S : Finset Photon)
    (c : Sides) (a : Side) (m μ : Side → Series) (hm : ∀ k, m k ∅ = 0 ∧ μ k ∅ = 0)
    (hRelation : ∀ k, k = a ∨ k = Side.before →
      Series.mul (Series.one - hardSideSeries D.a S c k) (Series.awayFrom S (μ k)) =
      hardSideSeries D.a S c k + hardSideSeries D.b S c k +
      Series.mul (Series.one + hardSideSeries D.g S c k) (m k))
    (O : Finset Photon) (κ : Bool) (V : PhotonWord → ℂ) (hOS : Disjoint O S) (T : Finset Photon)
    (hOT : Disjoint O T) :
    restSum D S c a m false O false κ V T =
        Series.awayFrom S (restSum D ∅ c a μ false O false κ V) T ∧
    (a = Side.after → Series.mul (Series.one -
      hardSideSeries D.a S c Side.before) (restSum D S c a m false O true κ V) T =
      Series.mul (hardVertexSeries D S c) (Series.awayFrom S (restSum D ∅ c a μ false O true κ V))
          T) := by
  have hAlgebra := Series.ring_laws
  obtain ⟨_, _, hOne, _, _, _, hNamesOne, _⟩ := hAlgebra
  let A (q : Bool) := hardSideSeries D.a S c (currentSide a q)
  let C (q : Bool) := Series.one - A q
  let M (q : Bool) := Series.awayFrom S (μ (currentSide a q))
  let P := hardVertexSeries D S c
  let Y (q : Bool) : Tail := fun O κ V => restSum D S c a m false O q κ V
  let Z (q : Bool) : Tail := fun O κ V => Series.awayFrom S (restSum D ∅ c a μ false O q κ V)
  let L (q : Bool) : Tail := fun O κ V => Series.mul (if q then C q else Series.one) (Y q O κ V)
  let N (q : Bool) : Tail := fun O κ V => Series.mul (if q then P else Series.one) (Z q O κ V)
  have hL : cutRecursion S c a C M P L := by
    apply scale_hard S c a C M P Y
    intro q O κ V hOS hO hqa T hOT
    exact hard_at D hD S c a m (fun k => (hm k).1) q (M q) O κ V hOS hO hqa T hOT
      (hRelation (currentSide a q) (by cases q <;> simp [currentSide]))
  have hN : cutRecursion S c a C M P N := by
    apply scale_projected S c a C M P Z
    intro q O κ V _ hO hqa T hOT
    exact projected_at D hD S c a μ (fun k => (hm k).2) q O κ V hO hqa T hOT
  have hEnd (q κ : Bool) (V : PhotonWord → ℂ) : L q ∅ κ V = N q ∅ κ V := by
    change Series.mul (if q then C q else Series.one) (restSum D S c a m false ∅ q κ V) =
      Series.mul (if q then P else Series.one) (Series.awayFrom S (restSum D ∅ c a μ false ∅ q κ V))
    rw [restSum_empty D S c a m q κ V, restSum_empty D ∅ c a μ q κ V]
    cases q <;> cases κ <;> simp [hOne, Series.awayFrom_scale, hNamesOne, Series.awayFrom_zero,
        Series.mul_zero]
  have hA (q : Bool) : A q ∅ = 0 := hardSideSeries_empty D.a S c (currentSide a q)
  have hM (q : Bool) : M q ∅ = 0 := by
    simp [M, Series.awayFrom, (hm (currentSide a q)).2]
  have h := cut_unique hOne S c a A M P L N hA hM hEnd hL hN
  constructor
  · simpa only [L, N, Bool.false_eq_true, ite_false, hOne, Y, Z] using
      h false κ O T V hOS hOT (by simp)
  · intro ha
    simpa only [L, N, ite_true, C, A, currentSide, Y, Z, P] using
      h true κ O T V hOS hOT (fun _ => ha)

/-- A multiple of zero is zero. -/
private theorem scale_zero_series (r : ℂ) : Series.scale r 0 = 0 := by
  funext T
  simp [Series.scale]

/-- A product with a constant series. -/
private theorem mul_scale_one (f : Series) (r : ℂ) :
    Series.mul f (Series.scale r Series.one) = Series.scale r f := by
  obtain ⟨hComm, _, hOne, _⟩ := Series.ring_laws
  rw [hComm f (Series.scale r Series.one)]
  funext T
  simp only [Series.mul, Series.scale, mul_assoc, ← Finset.mul_sum]
  exact congrArg (r * ·) (congrFun (hOne f) T)

/-- The terms of the recursion at the beginning of a word with a loose photon. -/
private def firstPhotons (S : Finset Photon) (allowed : Photon → Prop) (F : Photon → Series) :
    Series :=
  ∑ i ∈ Sᶜ, if allowed i then Series.mul (Series.single i) (F i) else 0

/-- These terms need the sums only for one open photon. -/
private theorem firstPhotons_congr {S : Finset Photon} {allowed : Photon → Prop}
    {F G : Photon → Series} (h : ∀ i ∈ Sᶜ, ∀ T, Disjoint ({i} : Finset Photon) T → F i T = G i T) :
    firstPhotons S allowed F = firstPhotons S allowed G := by
  unfold firstPhotons
  apply Finset.sum_congr rfl
  intro i hi
  by_cases ha : allowed i
  · simp only [ite_eq_left ha]
    funext T
    by_cases hit : i ∈ T
    · simp only [Series.single_mul_apply, ite_eq_left hit]
      exact h i hi (T.erase i) (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i T))
    · simp [Series.single_mul_apply, hit]
  · simp [ha]

/-- The part away from the hard photons of these terms. -/
private theorem awayFrom_firstPhotons (S : Finset Photon) (allowed : Photon → Prop)
    (F : Photon → Series) :
    Series.awayFrom S (firstPhotons ∅ allowed F) =
        firstPhotons S allowed (fun i => Series.awayFrom S (F i)) := by
  obtain ⟨_, _, _, _, _, hRestrict, _⟩ := Series.ring_laws
  have hNm (i : Photon) : Series.awayFrom S (Series.single i) =
      if i ∈ S then 0 else Series.single i := by
    funext T
    by_cases hT : T = {i} <;> by_cases hi : i ∈ S <;> simp [Series.awayFrom, Series.single, hT, hi]
  have hs : Finset.univ.filter (· ∈ Sᶜ) = Sᶜ := by
    ext i
    simp
  unfold firstPhotons
  rw [Series.awayFrom_sum, Finset.compl_empty, ← hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> by_cases ha : allowed i <;>
    simp [ha, Finset.mem_compl, hi, hRestrict, hNm, Series.awayFrom_zero, Series.zero_mul]

/-- A common factor can be taken into these terms. -/
private theorem mul_firstPhotons (p : Series) (S : Finset Photon) (allowed : Photon → Prop)
    (F : Photon → Series) :
    Series.mul p (firstPhotons S allowed F) =
        firstPhotons S allowed (fun i => Series.mul p (F i)) := by
  obtain ⟨hComm, hAssoc, _, hAdd, _⟩ := Series.ring_laws
  have hSum (s : Finset Photon) (f : Photon → Series) :
      Series.mul p (∑ i ∈ s, f i) = ∑ i ∈ s, Series.mul p (f i) := by
    rw [← Finset.sum_map_toList s f, ← Finset.sum_map_toList s (fun i => Series.mul p (f i))]
    induction s.toList with
    | nil => simp [Series.mul_zero]
    | cons i is ih => simp only [List.map_cons, List.sum_cons, hAdd, ih]
  unfold firstPhotons
  rw [hSum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : allowed i
  · simp only [ite_eq_left ha]
    rw [← hAssoc, hComm p (Series.single i), hAssoc]
  · simp [ha, Series.mul_zero]

/-- The recursion at the beginning of a word of a self-energy. -/
private theorem start_self
    {D : BlockNumbers} (hD : HasWardIdentity D) (S : Finset Photon) (c : Sides) (a : Side)
    (m : Side → Series) (hm : ∀ k, m k ∅ = 0) (V : PhotonWord → ℂ) :
    restSum D S c a m true ∅ false false (selfEnergyEnd V) =
      hardSideSeries D.a S c a + hardSideSeries D.b S c a +
          Series.mul (hardSideSeries D.g S c a) (m a) +
        Series.mul (Series.one - hardSideSeries D.a S c a)
          (firstPhotons S (fun i => c i = a)
            (fun i => restSum D S c a m false {i} false false
              (consValue (selfEnergyEnd V) (.photon i)))) := by
  obtain ⟨hComm, _, hOne, _⟩ := Series.ring_laws
  have hRight (f : Series) : Series.mul f Series.one = f := (hComm f Series.one).trans (hOne f)
  have hEmpty : restSum D S c a m false ∅ false false (selfEnergyEnd V) = 0 := by
    rw [restSum_empty D S c a m false false (selfEnergyEnd V)]
    funext T
    simp [selfEnergyEnd, Series.scale]
  have hUnit : restSum D S c a m false ∅ false false (consValue (selfEnergyEnd V) .unit) =
      Series.one := by
    rw [restSum_empty D S c a m false false (consValue (selfEnergyEnd V) .unit)]
    funext T
    simp [consValue, selfEnergyEnd, Series.scale]
  funext T
  have h := restSum_first_block D hD S c a m hm true ∅ false false (selfEnergyEnd V)
    (by simp) (by simp) (by simp) (Or.inl rfl) T (by simp)
  simpa [currentSide, hEmpty, hUnit, hRight, Series.mul_zero, firstPhotons] using h

/-- The recursion at the beginning of a word with the external vertex. -/
private theorem start_vertex
    {D : BlockNumbers} (hD : HasWardIdentity D) (S : Finset Photon) (c : Sides)
    (m : Side → Series) (hm : ∀ k, m k ∅ = 0) (κ : Bool) (V : PhotonWord → ℂ) :
    restSum D S c Side.after m true ∅ true κ V =
      (if κ then 0 else Series.scale (V [.external]) (hardVertexSeries D S c - Series.one)) +
        Series.mul (Series.one - hardSideSeries D.a S c Side.before)
          (firstPhotons S (fun i => c i = Side.before ∨ c i = Side.crossing)
            (fun i => restSum D S c Side.after m false {i} true κ (consValue V (.photon i)))) := by
  have hEmpty (κ' : Bool) (W : PhotonWord → ℂ) : restSum D S c Side.after m false ∅ true κ' W =
      0 := by
    simpa using restSum_empty D S c Side.after m true κ' W
  have hExternal : restSum D S c Side.after m false ∅ false κ (consValue V .external) =
      if κ then 0 else Series.scale (V [.external]) Series.one := by
    rw [restSum_empty D S c Side.after m false κ (consValue V .external)]
    cases κ <;> rfl
  rw [add_comm (if κ then 0 else Series.scale (V [.external]) (hardVertexSeries D S c -
      Series.one))]
  funext T
  have h := restSum_first_block D hD S c Side.after m hm true ∅ true κ V
    (by simp) (by simp) (by simp) (Or.inl rfl) T (by simp)
  cases κ <;> simpa [currentSide, hEmpty, hExternal, Series.mul_zero, scale_zero_series,
      mul_scale_one,
    firstPhotons] using h

/-- **Comparison from the beginning.** For a self-energy the hard words are added; for the words
with the external vertex the hard vertex is a factor. -/
theorem restSum_eq_awayFrom_beginning (D : BlockNumbers) (hD : HasWardIdentity D)
    (S : Finset Photon) (c : Sides) (a : Side) (m μ : Side → Series)
    (hm : ∀ k, m k ∅ = 0 ∧ μ k ∅ = 0)
    (hMass : ∀ k, k = a ∨ k = Side.before →
      Series.mul (Series.one - hardSideSeries D.a S c k) (Series.awayFrom S (μ k)) =
      hardSideSeries D.a S c k + hardSideSeries D.b S c k +
      Series.mul (Series.one + hardSideSeries D.g S c k) (m k)) :
    (∀ V, restSum D S c a m true ∅ false false (selfEnergyEnd V) =
      hardSideSeries D.a S c a + hardSideSeries D.b S c a +
          Series.mul (hardSideSeries D.g S c a) (m a) +
        Series.mul (Series.one - hardSideSeries D.a S c a)
            (Series.awayFrom S (restSum D ∅ c a μ true ∅ false false (selfEnergyEnd V)))) ∧
    (a = Side.after → ∀ κ V, restSum D S c a m true ∅ true κ V =
      (if κ then 0 else Series.scale (V [.external]) (hardVertexSeries D S c - Series.one)) +
        Series.mul (hardVertexSeries D S c)
            (Series.awayFrom S (restSum D ∅ c a μ true ∅ true κ V))) := by
  have hCut := restSum_eq_awayFrom D hD S c a m μ hm hMass
  have hm₀ (k : Side) : m k ∅ = 0 := (hm k).1
  have hμ₀ (k : Side) : μ k ∅ = 0 := (hm k).2
  have hOne : ∀ f : Series, Series.mul Series.one f = f := Series.ring_laws.2.2.1
  constructor
  · intro V
    have hPhotons := firstPhotons_congr (S := S) (allowed := fun i => c i = a)
      (F := fun i => restSum D S c a m false {i} false false
        (consValue (selfEnergyEnd V) (.photon i)))
      (G := fun i => Series.awayFrom S
        (restSum D ∅ c a μ false {i} false false (consValue (selfEnergyEnd V) (.photon i))))
      (fun i hi T hT => (hCut {i} false (consValue (selfEnergyEnd V) (.photon i))
        (Finset.disjoint_singleton_left.mpr (Finset.mem_compl.mp hi)) T hT).1)
    rw [start_self hD S c a m hm₀ V, start_self hD ∅ c a μ hμ₀ V]
    simp only [hardSideSeries_no_photons, Series.zero_mul, add_zero, zero_add, sub_zero, hOne,
      awayFrom_firstPhotons, hPhotons]
  · rintro rfl κ V
    have hPhotons := firstPhotons_congr (S := S) (allowed := fun i => c i = Side.before ∨
        c i = Side.crossing)
      (F := fun i => Series.mul (Series.one - hardSideSeries D.a S c Side.before)
        (restSum D S c Side.after m false {i} true κ (consValue V (.photon i))))
      (G := fun i => Series.mul (hardVertexSeries D S c)
        (Series.awayFrom S (restSum D ∅ c Side.after μ false {i} true κ (consValue V (.photon i)))))
      (fun i hi T hT => (hCut {i} κ (consValue V (.photon i))
        (Finset.disjoint_singleton_left.mpr (Finset.mem_compl.mp hi)) T hT).2 rfl)
    rw [start_vertex hD S c m hm₀ κ V, start_vertex hD ∅ c μ hμ₀ κ V]
    simp only [hardSideSeries_no_photons, hardVertexSeries_no_photons, sub_self, scale_zero_series,
        ite_self,
      zero_add, sub_zero, hOne, awayFrom_firstPhotons, mul_firstPhotons, hPhotons]

end

end QED.FourLoop.GroupV.Word

end
