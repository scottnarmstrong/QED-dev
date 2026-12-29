/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Scales
public import QED.FourLoop.GroupV.SoftLimit.SelfEnergySum
public import QED.FourLoop.GroupV.SoftLimit.Skeleton

/-!
# Bounds of a self-energy

The proper self-energy on a set `B` of photons is a finite sum of skeleton integrals. The skeleton
has the photons of a part `U` of `B`, and the photons of `B` that are not in `U` are in the dressed
lines between its points.

* `LineAlgebra.hasSelfEnergyBounds`: if the dressed lines on all smaller sets have their bounds, the
  self-energy on `B` has its bounds. It is continuous also at zero, it has bounded differences, and
  it is smaller by the scale of each photon of `B`. The mass has the same gain.

For a photon of the skeleton the gain comes from the count of the scales (`Scales`). For a photon in
a dressed line it comes from the bound of this line, which is better by the scale of the photon and
worse by one height.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

/-- The letters of a word in which each photon of `U` occurs twice. -/
private abbrev PhotonLetters (U : Finset Photon) := Fin (2 * U.card) → Photon
/-- A set of photons for each gap of such a word. -/
private abbrev Filling (U : Finset Photon) := Fin (2 * U.card - 1) → Finset Photon

/-- The word of points with these letters. -/
private def letterPoints {U : Finset Photon} (f : PhotonLetters U) : List (Point 4) :=
  (List.ofFn f).map Point.photon

/-- There are at most four photons. -/
private theorem card_le_four (U : Finset Photon) : U.card ≤ 4 := by
  simpa using Finset.card_le_univ U

/-- The height of a strip is not negative. -/
private theorem stripHeight_nonneg (B : Finset Photon) : 0 ≤ stripHeight B := by
  unfold stripHeight
  have h : (B.card : ℝ) ≤ 4 := by exact_mod_cast card_le_four B
  linarith

/-- The word has at most eight points. -/
private theorem length_letterPoints_le {U : Finset Photon} (f : PhotonLetters U) :
    (letterPoints f).length ≤ 8 := by
  simp only [letterPoints, List.length_map, List.length_ofFn]
  have := card_le_four U
  omega

/-- The number of lines of the word is the number of gaps in a filling. -/
private theorem lineCount_letterPoints {U : Finset Photon} (f : PhotonLetters U) :
    lineCount (letterPoints f) = 2 * U.card - 1 := by
  simp [lineCount, letterPoints]

/-- The words in the sum of the self-energy are irreducible. -/
private theorem isIrreducibleWord_ofFn {U : Finset Photon} {f : PhotonLetters U}
    (hf : f ∈ irreducibleWords U) :
    IsIrreducibleWord U (List.ofFn f) :=
  (Finset.mem_filter.mp hf).2

/-- The photons of an irreducible word on `U` are the photons of `U`. -/
private theorem filter_photon_mem {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w) :
    (Finset.univ.filter fun i => Point.photon i ∈ w.map Point.photon) = U := by
  ext i
  rw [← hw.2.1]
  simp

/-- Over each line of an irreducible word on `U` there is a photon, and all of them are in `U`. -/
private theorem photonsOver_nonempty_subset {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w) :
    ∀ e < lineCount (w.map Point.photon), (photonsOver (w.map Point.photon) e).Nonempty ∧
      photonsOver (w.map Point.photon) e ⊆ U := by
  intro e he
  have hph : Function.Injective (Point.photon : Photon → Point 4) := by
    intro i j h
    cases h
    rfl
  have hmem (i : Photon) : i ∈ photonsOver (w.map Point.photon) e ↔
      (w.take (e + 1)).count i = 1 := by
    simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, ← List.map_take,
      List.count_map_of_injective _ _ hph]
  simp only [lineCount, List.length_map] at he
  obtain ⟨j, _, hj⟩ := hw.2.2.2 (e + 1) (by omega) (by omega)
  refine ⟨⟨j, (hmem j).2 hj⟩, ?_⟩
  intro i hi
  have hc := (hmem i).1 hi
  have hm : i ∈ w.take (e + 1) := List.count_pos_iff.mp (by rw [hc]; exact Nat.zero_lt_one)
  rw [← hw.2.1, List.mem_toFinset]
  exact List.mem_of_mem_take hm

/-- The dressed line in a gap has fewer photons than `B`, and its strip has room for the photons of
the skeleton. -/
private theorem filling_ssubset {B U : Finset Photon} (hUB : U ⊆ B) (hU : U.Nonempty)
    {X : Filling U} (hX : X ∈ gapFillings (2 * U.card - 1) (B \ U))
    (j : Fin (2 * U.card - 1)) :
    X j ⊂ B ∧ stripHeight B + (U.card : ℝ) / 16 ≤ stripHeight (X j) := by
  have hunion := (Finset.mem_filter.mp hX).2.2
  have hsub : X j ⊆ B \ U := by
    intro i hi
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
  have hcard := Finset.card_le_card hsub
  have hadd := Finset.card_sdiff_add_card_eq_card hUB
  have hpos := Finset.card_pos.mpr hU
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub.trans Finset.sdiff_subset, ?_⟩, ?_⟩
  · intro heq
    rw [heq] at hcard
    omega
  · have h : ((X j).card : ℝ) + (U.card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast (show (X j).card + U.card ≤ B.card by omega)
    unfold stripHeight
    linarith

/-- A photon that is not in the skeleton is in one of the gaps. -/
private theorem exists_mem_filling {B U : Finset Photon} {X : Filling U}
    (hX : X ∈ gapFillings (2 * U.card - 1) (B \ U)) {i : Photon} (hi : i ∈ B \ U) :
    ∃ j, i ∈ X j := by
  have hunion := (Finset.mem_filter.mp hX).2.2
  rw [← hunion] at hi
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
  exact ⟨j, hj⟩

/-- The largest scale over a line is positive, and it is the scale of a photon over this line. -/
private theorem topScale_pos {u : Times} (hu : u ∈ unitScales) {v : List (Point 4)} {e : ℕ}
    (he : (photonsOver v e).Nonempty) :
    0 < topScale u v e ∧ ∃ i ∈ photonsOver v e, topScale u v e = u i := by
  have hpos : ∀ i, 0 < u i := mem_orth.mp hu.2
  have hle (i : Photon) (hi : i ∈ photonsOver v e) : u i ≤ topScale u v e :=
    (Finset.le_fold_max (u i)).mpr (Or.inr ⟨i, hi, le_rfl⟩)
  obtain ⟨j, hj⟩ := he
  have hp := (hpos j).trans_le (hle j hj)
  refine ⟨hp, ?_⟩
  rcases (Finset.le_fold_max (topScale u v e)).mp
      (show topScale u v e ≤ (photonsOver v e).fold max 0 u from le_rfl) with h | ⟨i, hi, h⟩
  · exact (not_le_of_gt hp h).elim
  · exact ⟨i, hi, h.antisymm (hle i hi)⟩

/-- The product of the squares of the scales, divided by the product of the largest scales over the
lines. -/
private def scaleRatio (u : Times) (U : Finset Photon) (v : List (Point 4)) : ℝ :=
  (∏ i ∈ U, u i ^ 2) / ∏ e ∈ Finset.range (lineCount v), topScale u v e

/-- For a skeleton this ratio is at most the scale of each photon, and at most the largest scale
over each line. -/
private theorem scaleRatio_le {u : Times} (hu : u ∈ unitScales) {U : Finset Photon}
    {w : List Photon} (hw : IsIrreducibleWord U w) (hs : IsSkeleton (w.map Point.photon)) :
    let v := w.map Point.photon
    (∀ i ∈ U, scaleRatio u U v ≤ u i) ∧
      ∀ e < lineCount v, 0 < topScale u v e ∧ scaleRatio u U v ≤ topScale u v e := by
  let v := w.map Point.photon
  have hden : 0 < ∏ e ∈ Finset.range (lineCount v), topScale u v e :=
    Finset.prod_pos fun e he => (topScale_pos hu
        (photonsOver_nonempty_subset hw e (Finset.mem_range.mp he)).1).1
  have hgain (i : Photon) (hi : i ∈ U) : scaleRatio u U v ≤ u i :=
    (div_le_iff₀ hden).2 ((prod_sq_le_prod_topScale u hu).1 U w hw hs i hi)
  refine ⟨hgain, ?_⟩
  intro e he
  obtain ⟨hp, i, hi, hmax⟩ := topScale_pos hu (photonsOver_nonempty_subset hw e he).1
  exact ⟨hp, (hgain i ((photonsOver_nonempty_subset hw e he).2 hi)).trans_eq hmax.symm⟩

/-- So the ratio pays for one inverse height, which a difference costs. -/
private theorem scaleRatio_mul_sum_le {u : Times} {U : Finset Photon} {v : List (Point 4)}
    (hgap : ∀ e < lineCount v, 0 < topScale u v e ∧ scaleRatio u U v ≤ topScale u v e) :
    scaleRatio u U v * (∑ e ∈ Finset.range (lineCount v), 1 / topScale u v e) ≤
        (lineCount v : ℝ) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.range (lineCount v), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨hp, hr⟩ := hgap e (Finset.mem_range.mp he)
      rw [mul_one_div]
      exact (div_le_one hp).2 hr
    _ = _ := by simp

section Estimates

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The aspect is at least one in the strip and at zero. -/
private theorem one_le_aspect_of_stripOrZero {h : ℝ} {K : Momentum D} (hK : IsInStripOrZero h K) :
    1 ≤ aspect K := by
  rcases hK with rfl | hK
  · simp [aspect]
  · exact le_add_of_nonneg_right (div_nonneg (norm_nonneg K) hK.1.le)

/-- A larger constant and a larger power give a larger bound. -/
private theorem mul_pow_le_mul_pow {c C a : ℝ} {n N : ℕ} (hc : c ≤ C) (hC : 0 ≤ C)
    (ha : 1 ≤ a) (hn : n ≤ N) : c * a ^ n ≤ C * a ^ N :=
  mul_le_mul hc (pow_le_pow_right₀ ha hn) (pow_nonneg (zero_le_one.trans ha) _) hC

/-- The bounds of a dressed line on `X` that a skeleton needs: size, differences, and a gain for
each photon of `X`. -/
private def HasLineBounds (L : Momentum D → A) (h C : ℝ) (N : ℕ) (u : Times) (X : Finset Photon) :
    Prop :=
  IsLineBounded L h 0 C N ∧ IsLineLipschitz L h C N ∧
    ∀ K, IsInStrip h K → ∀ i ∈ X, ‖L K‖ * height K ^ 2 ≤ C * aspect K ^ N * u i

/-- One constant and one power are enough for the dressed lines on all sets smaller than `B`. -/
private theorem exists_uniform_hasLineBounds {T : LineAlgebra D A} {B : Finset Photon} {t : Times}
    (htime : t ∈ orth Photon) (hGest : ∀ X, X ⊂ B → HasDressedLineBounds T X) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ u ∈ unitScales, ∀ X ⊂ B,
      HasLineBounds (dressedLine T t u X) (stripHeight X) C N u X := by
  let Small := {X : Finset Photon // X ⊂ B}
  have hlocal (X : Small) := hGest X.1 X.2 t htime
  choose c n hc hlocal using hlocal
  let C : ℝ := 1 + ∑ X : Small, c X
  let N : ℕ := ∑ X : Small, n X
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun X _ => (hc X).le)
  refine ⟨C, N, hC, ?_⟩
  intro u hu X hX
  let Y : Small := ⟨X, hX⟩
  have hcC : c Y ≤ C := calc
    _ ≤ ∑ Z : Small, c Z := Finset.single_le_sum (fun Z _ => (hc Z).le) (Finset.mem_univ Y)
    _ ≤ C := le_add_of_nonneg_left zero_le_one
  have hnN : n Y ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ Y)
  obtain ⟨hb, hl, hg⟩ := hlocal Y u hu
  have hpos := zero_le_one.trans hC
  refine ⟨⟨hb.1, ?_⟩, ?_, ?_⟩
  · intro K hK hlow
    exact (hb.2 K hK hlow).trans (mul_pow_le_mul_pow hcC hpos
        (one_le_aspect_of_stripOrZero (Or.inr hK)) hnN)
  · intro K K' hK hK'
    have ha := one_le_mul_of_one_le_of_one_le (one_le_aspect_of_stripOrZero (Or.inr hK))
        (one_le_aspect_of_stripOrZero (Or.inr hK'))
    exact (hl K K' hK hK').trans
      (mul_le_mul_of_nonneg_right (mul_pow_le_mul_pow hcC hpos ha hnN) (norm_nonneg _))
  · intro K hK i hi
    exact ((hg K hK).1 i hi).trans
      (mul_le_mul_of_nonneg_right (mul_pow_le_mul_pow hcC hpos
        (one_le_aspect_of_stripOrZero (Or.inr hK)) hnN)
        ((mem_orth.mp hu.2) i).le)

omit [NormedAlgebra ℂ A] in
/-- The bounds of a line hold in every lower strip. -/
private theorem HasLineBounds.mono {L : Momentum D → A} {h h' C : ℝ} {N : ℕ} {u : Times}
    {X : Finset Photon} (hh' : h ≤ h') (hL : HasLineBounds L h' C N u X) :
    HasLineBounds L h C N u X := by
  refine ⟨⟨hL.1.1.mono (fun _ hK => isInStrip_mono hh' hK), ?_⟩, ?_, ?_⟩
  · exact fun K hK => hL.1.2 K (isInStrip_mono hh' hK)
  · exact fun K K' hK hK' => hL.2.1 K K' (isInStrip_mono hh' hK) (isInStrip_mono hh' hK')
  · exact fun K hK => hL.2.2 K (isInStrip_mono hh' hK)

omit [NormedAlgebra ℂ A] in
/-- Above a positive height the bound with the gain `a` and one more height is a better bound of the
size. -/
private theorem isLineBounded_of_gain {L : Momentum D → A} {h c b a : ℝ} {N : ℕ}
    (hb : 0 < b) (hcont : ContinuousOn L {K | IsInStrip h K})
    (hgain : ∀ K, IsInStrip h K → ‖L K‖ * height K ^ 2 ≤ c * aspect K ^ N * a) :
    IsLineBounded L h (b / 16) (c * (16 * a / b)) N := by
  refine ⟨hcont, ?_⟩
  intro K hK hlow
  have hd : 0 < b / 16 := div_pos hb (by norm_num)
  calc
    _ ≤ (c * aspect K ^ N * a) / (b / 16) := by
      apply (le_div_iff₀ hd).2
      calc
        _ ≤ (‖L K‖ * height K) * height K :=
          mul_le_mul_of_nonneg_left hlow (mul_nonneg (norm_nonneg _) hK.1.le)
        _ = ‖L K‖ * height K ^ 2 := by rw [pow_two, mul_assoc]
        _ ≤ _ := hgain K hK
    _ = _ := by rw [div_div_eq_mul_div]; simp only [div_eq_mul_inv]; ring

/-- The bounds of a skeleton integral for a closed word at zero transfer, with the ratio of the
scales as a factor. -/
private theorem exists_skeletonIntegral_bounds (T : LineAlgebra D A) {t : Times}
    (htime : t ∈ orth Photon) (N : ℕ) :
    ∃ (c : ℝ) (P : ℕ), 0 < c ∧ ∀ u ∈ unitScales, ∀ {U : Finset Photon} (f : PhotonLetters U),
        f ∈ irreducibleWords U →
      let v := letterPoints f
      ∀ (h : ℝ) (L : ℕ → Momentum D → A) (a : ℕ → ℝ), 0 ≤ h →
      (∀ e < lineCount v, 0 ≤ a e ∧
        IsLineBounded (L e) (h + (U.card : ℝ) / 16) (topScale u v e / 16) (a e) N) →
      let F := fun K => skeletonIntegral T t u 0 U K v L 0
      ContinuousOn F {K | IsInStripOrZero h K} ∧ ∀ K, IsInStripOrZero h K →
        ‖F K‖ ≤ c * aspect K ^ P * (scaleRatio u U v * ∏ e ∈ Finset.range (lineCount v), a e) ∧
        ((∀ e < lineCount v, IsLineLipschitz (L e) (h + (U.card : ℝ) / 16) (a e) N) → ∀ K',
        IsInStripOrZero h K' →
          ‖F K - F K'‖ ≤ c * (aspect K * aspect K') ^ P * ‖K - K'‖ *
            (∏ e ∈ Finset.range (lineCount v), a e) *
            (scaleRatio u U v * ∑ e ∈ Finset.range (lineCount v), 1 / topScale u v e)) := by
  obtain ⟨c, P, hc, hA⟩ := T.norm_skeletonIntegral_le t htime N
  refine ⟨c, P, hc, ?_⟩
  intro u hu U f hf v h L a hh ha
  have hp := isIrreducibleWord_ofFn hf
  have hnames : (Finset.univ.filter fun i => Point.photon i ∈ v) = U := filter_photon_mem hp
  have hout : outerPhotons v U = ∅ := by simp [outerPhotons, hnames]
  have hcover (e : ℕ) (he : e < lineCount v) : (photonsOver v e).Nonempty :=
      (photonsOver_nonempty_subset hp e he).1
  have hraw := hA u hu 0 v U ((length_letterPoints_le f).trans (by decide))
    (by simp [hout]) hcover h L a 0 hh
  simp only [hnames, hout, Finset.prod_empty, mul_one] at hraw
  obtain ⟨hcont, hbound⟩ := hraw ha
  refine ⟨hcont, ?_⟩
  intro K hK
  obtain ⟨_, hb, hd⟩ := hbound K hK
  constructor
  · calc
      _ ≤ _ := hb
      _ = _ := by
        rw [Finset.prod_div_distrib, scaleRatio]
        simp only [div_eq_mul_inv]
        ring
  · intro hl K' hK'
    calc
      _ ≤ _ := hd hl K' hK'
      _ = _ := by
        rw [Finset.prod_div_distrib, scaleRatio, mul_pow]
        simp only [div_eq_mul_inv]
        ring

/-- A product of equal factors in which one factor has an additional number. -/
private theorem prod_mul_ite {s : Finset ℕ} {e : ℕ} (he : e ∈ s) (C d : ℝ) :
    (∏ j ∈ s, C * (if j = e then d else 1)) = C ^ s.card * d := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  calc
    _ = (if e = e then d else 1) :=
      Finset.prod_eq_single_of_mem e he (fun j _ hne => ite_eq_right hne)
    _ = d := ite_eq_left rfl

/-- One term of the self-energy: a skeleton with dressed lines. -/
private def fillingTerm (T : LineAlgebra D A) (t u : Times) {U : Finset Photon}
    (f : PhotonLetters U) (X : Filling U) (K : Momentum D) : A :=
  skeletonIntegral T t u 0 U K (letterPoints f) (gapLines T t u _ X) 0

/-- Continuity, size and differences of a self-energy on `B`, with a gain for each photon of `B`. -/
private def HasTermBounds (B : Finset Photon) (u : Times) (C : ℝ) (P : ℕ)
    (F : Momentum D → A) : Prop :=
  ContinuousOn F {K | IsInStripOrZero (stripHeight B) K} ∧ ∀ K, IsInStripOrZero (stripHeight B) K →
    (∀ i ∈ B, ‖F K‖ ≤ C * aspect K ^ P * u i) ∧
    ∀ K', IsInStripOrZero (stripHeight B) K' → ‖F K - F K'‖ ≤
    C * (aspect K * aspect K') ^ P * ‖K - K'‖

/-- The dressed line in a gap has its bounds in the strip of the skeleton. -/
private theorem hasLineBounds_gapLines {T : LineAlgebra D A} {t u : Times} {B U : Finset Photon}
    (hUB : U ⊆ B) (hU : U.Nonempty) {X : Filling U} (hX : X ∈ gapFillings (2 * U.card - 1) (B \ U))
    {C : ℝ} {N : ℕ} (hG : ∀ Y ⊂ B, HasLineBounds (dressedLine T t u Y) (stripHeight Y) C N u Y)
    (j : Fin (2 * U.card - 1)) :
    HasLineBounds (gapLines T t u _ X j) (stripHeight B + (U.card : ℝ) / 16) C N u (X j) := by
  obtain ⟨hsub, hroom⟩ := filling_ssubset hUB hU hX j
  simpa only [gapLines, dite_eq_left j.isLt] using HasLineBounds.mono hroom (hG (X j) hsub)

/-- A photon in the dressed line of a gap gives its scale as a factor: the constant of this gap is
smaller. -/
private theorem exists_gap_constants {T : LineAlgebra D A} {t u : Times} {B U : Finset Photon}
    {f : PhotonLetters U} {X : Filling U} {C : ℝ} {N : ℕ} (hC : 0 ≤ C) {i : Photon} (hi : 0 ≤ u i)
    (j : Fin (2 * U.card - 1)) (hj : i ∈ X j)
    (hG : ∀ j : Fin (2 * U.card - 1), HasLineBounds (gapLines T t u _ X j) (stripHeight B +
      (U.card : ℝ) / 16) C N u (X j))
    (hgap : ∀ e < lineCount (letterPoints f), 0 < topScale u (letterPoints f) e ∧
      scaleRatio u U (letterPoints f) ≤ topScale u (letterPoints f) e) :
    let v := letterPoints f
    ∃ a : ℕ → ℝ,
      (∀ e < lineCount v, 0 ≤ a e ∧
      IsLineBounded (gapLines T t u _ X e) (stripHeight B + (U.card : ℝ) / 16)
        (topScale u v e / 16) (a e) N) ∧
      scaleRatio u U v * (∏ e ∈ Finset.range (lineCount v), a e) ≤ 16 * C ^ lineCount v * u i := by
  let v := letterPoints f
  let H := stripHeight B + (U.card : ℝ) / 16
  let d := 16 * u i / topScale u v j
  have hjv : (j : ℕ) < lineCount v := by simpa only [v, lineCount_letterPoints] using j.isLt
  obtain ⟨htop, hratio⟩ := hgap j hjv
  have hsharp : IsLineBounded (gapLines T t u _ X j) H (topScale u v j / 16) (C * d) N :=
    isLineBounded_of_gain htop (hG j).1.1 fun K hK => (hG j).2.2 K hK i hj
  let a (e : ℕ) := C * (if e = (j : ℕ) then d else 1)
  refine ⟨a, ?_, ?_⟩
  · intro e he
    by_cases hej : e = (j : ℕ)
    · subst e
      have haj : a (j : ℕ) = C * d := by simp [a]
      rw [haj]
      exact ⟨by dsimp [d]; positivity, hsharp⟩
    · have he' : e < 2 * U.card - 1 := by simpa only [v, lineCount_letterPoints] using he
      have hb := (hG ⟨e, he'⟩).1
      simpa only [a, ite_eq_right hej, mul_one] using
        (show 0 ≤ C ∧ IsLineBounded (gapLines T t u _ X e) H (topScale u v e / 16) C N from
          ⟨hC, hb.1, fun K hK _ => hb.2 K hK hK.1.le⟩)
  · change scaleRatio u U v * (∏ e ∈ Finset.range (lineCount v), a e) ≤ _
    rw [show (∏ e ∈ Finset.range (lineCount v), a e) = C ^ lineCount v * d by
      simpa only [Finset.card_range] using prod_mul_ite (Finset.mem_range.mpr hjv) C d]
    calc
      _ = (16 * C ^ lineCount v * u i) * (scaleRatio u U v / topScale u v j) := by
        dsimp [d]
        simp only [div_eq_mul_inv]
        ring
      _ ≤ (16 * C ^ lineCount v * u i) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one htop).2 hratio) (by positivity)
      _ = _ := mul_one _

/-- **The bounds of one term**, with constants for all terms. -/
private theorem exists_fillingTerm_bounds {T : LineAlgebra D A} {B : Finset Photon}
    (hGest : ∀ X, X ⊂ B → HasDressedLineBounds T X) {t : Times} (htime : t ∈ orth Photon) :
    ∃ (M : ℝ) (P : ℕ), 0 < M ∧ ∀ u ∈ unitScales, ∀ {U : Finset Photon}, U ⊆ B →
      ∀ (f : PhotonLetters U), f ∈ irreducibleWords U → IsSkeleton (letterPoints f) →
      ∀ (X : Filling U), X ∈ gapFillings (2 * U.card - 1) (B \ U) →
      HasTermBounds B u M P (fillingTerm T t u f X) := by
  obtain ⟨C, N, hC, hG⟩ := exists_uniform_hasLineBounds htime hGest
  obtain ⟨c, P, hc, hclosed⟩ := exists_skeletonIntegral_bounds T htime N
  have hCpos := zero_lt_one.trans_le hC
  let M := c * (16 * C ^ 7)
  refine ⟨M, P, by dsimp [M]; positivity, ?_⟩
  intro u hu U hUB f hf hs X hX
  let v := letterPoints f
  let L := gapLines T t u _ X
  let H := stripHeight B + (U.card : ℝ) / 16
  have hp := isIrreducibleWord_ofFn hf
  have hgaps (j : Fin (2 * U.card - 1)) : HasLineBounds (L j) H C N u (X j) :=
    hasLineBounds_gapLines hUB hp.1 hX (hG u hu) j
  have hplain (e : ℕ) (he : e < lineCount v) :
      0 ≤ C ∧ IsLineBounded (L e) H (topScale u v e / 16) C N := by
    have he' : e < 2 * U.card - 1 := by simpa only [v, lineCount_letterPoints] using he
    have hb := (hgaps ⟨e, he'⟩).1
    exact ⟨hCpos.le, hb.1, fun K hK _ => hb.2 K hK hK.1.le⟩
  have hlips (e : ℕ) (he : e < lineCount v) : IsLineLipschitz (L e) H C N := by
    have he' : e < 2 * U.card - 1 := by simpa only [v, lineCount_letterPoints] using he
    exact (hgaps ⟨e, he'⟩).2.1
  have hclosedFor a := hclosed u hu f hf (stripHeight B) L a (stripHeight_nonneg B)
  obtain ⟨hcont, hplainEst⟩ := hclosedFor (fun _ => C) hplain
  obtain ⟨hcore, hgap⟩ := scaleRatio_le hu hp hs
  have hn : lineCount v ≤ 7 := by
    have hv : v.length ≤ 8 := length_letterPoints_le f
    unfold lineCount
    omega
  have hpow : C ^ lineCount v ≤ C ^ 7 := pow_le_pow_right₀ hC hn
  refine ⟨hcont, ?_⟩
  intro K hK
  constructor
  · intro i hi
    have hui : 0 ≤ u i := ((mem_orth.mp hu.2) i).le
    have hasp := zero_le_one.trans (one_le_aspect_of_stripOrZero hK)
    suffices Hgain : ∃ a : ℕ → ℝ,
        (∀ e < lineCount v, 0 ≤ a e ∧ IsLineBounded (L e) H (topScale u v e / 16) (a e) N) ∧
        scaleRatio u U v * (∏ e ∈ Finset.range (lineCount v), a e) ≤ 16 * C ^ lineCount v * u i by
      obtain ⟨a, ha, hgain⟩ := Hgain
      calc
        _ ≤ c * aspect K ^ P * (scaleRatio u U v * ∏ e ∈ Finset.range (lineCount v), a e) :=
          ((hclosedFor a ha).2 K hK).1
        _ ≤ c * aspect K ^ P * (16 * C ^ lineCount v * u i) :=
          mul_le_mul_of_nonneg_left hgain (by positivity)
        _ ≤ c * aspect K ^ P * (16 * C ^ 7 * u i) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hui)
            (by positivity)
        _ = M * aspect K ^ P * u i := by dsimp [M]; ring
    by_cases hiU : i ∈ U
    · refine ⟨fun _ => C, hplain, ?_⟩
      simp only [Finset.prod_const, Finset.card_range]
      calc
        _ ≤ u i * C ^ lineCount v :=
          mul_le_mul_of_nonneg_right (hcore i hiU) (by positivity)
        _ = C ^ lineCount v * u i := mul_comm _ _
        _ ≤ 16 * C ^ lineCount v * u i :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (by positivity) (by norm_num)) hui
    · obtain ⟨j, hj⟩ := exists_mem_filling hX (Finset.mem_sdiff.mpr ⟨hi, hiU⟩)
      exact exists_gap_constants (f := f) hCpos.le hui j hj hgaps hgap
  · intro K' hK'
    have ha := zero_le_one.trans (one_le_aspect_of_stripOrZero hK)
    have ha' := zero_le_one.trans (one_le_aspect_of_stripOrZero hK')
    have hrate := (scaleRatio_mul_sum_le hgap).trans (show (lineCount v : ℝ) ≤
        7 by exact_mod_cast hn)
    let p := c * (aspect K * aspect K') ^ P * ‖K - K'‖
    have hpp : 0 ≤ p := by dsimp [p]; positivity
    calc
      _ ≤ p * C ^ lineCount v * (scaleRatio u U v * ∑ e ∈ Finset.range (lineCount v),
          1 / topScale u v e) := by
        simpa only [fillingTerm, p, L, v, Finset.prod_const, Finset.card_range] using
          (hplainEst K hK).2 hlips K' hK'
      _ ≤ p * C ^ lineCount v * 7 :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
      _ ≤ p * C ^ 7 * 16 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hpp) (by norm_num) (by norm_num) (by positivity)
      _ = M * (aspect K * aspect K') ^ P * ‖K - K'‖ := by dsimp [p, M]; ring

/-- The photons of the skeleton, its letters, and the photons in the gaps. -/
private abbrev TermIndex := Σ U : Finset Photon, PhotonLetters U × Filling U

/-- The terms of the self-energy on `B`. -/
private def termIndices (B : Finset Photon) : Finset TermIndex :=
  B.powerset.sigma fun U =>
    ((irreducibleWords U).filter fun f => IsSkeleton (letterPoints f)).product
      (gapFillings (2 * U.card - 1) (B \ U))

/-- The self-energy as one finite sum over the terms. -/
private theorem properSelfEnergy_eq_sum_fillingTerm [CompleteSpace A] {T : LineAlgebra D A}
    (hT : T.IsRegular) {t u : Times} (htime : t ∈ orth Photon) (hu : u ∈ unitScales)
    {B : Finset Photon} {K : Momentum D} (hK : IsInStripOrZero (stripHeight B) K) :
    properSelfEnergy T t u B K = ∑ a ∈ termIndices B, fillingTerm T t u a.2.1 a.2.2 K := by
  rw [T.properSelfEnergy_eq_sum_skeletonIntegral hT t htime u hu B K hK]
  simp only [termIndices, Finset.sum_sigma, fillingTerm, letterPoints]
  apply Finset.sum_congr rfl
  intro U _
  symm
  exact Finset.sum_product
    ((irreducibleWords U).filter fun f => IsSkeleton ((List.ofFn f).map Point.photon))
    (gapFillings (2 * U.card - 1) (B \ U))
    (fun a => skeletonIntegral T t u 0 U K ((List.ofFn a.1).map Point.photon) (gapLines T t u _ a.2)
      0)

omit [NeZero D] [NormedAlgebra ℂ A] in
/-- The norm of a finite sum with a common bound of the terms. -/
private theorem norm_sum_le_card_mul {ι : Type} {s : Finset ι} {f : ι → A} {c : ℝ}
    (hf : ∀ j ∈ s, ‖f j‖ ≤ c) : ‖∑ j ∈ s, f j‖ ≤ (s.card : ℝ) * c := calc
  _ ≤ ∑ j ∈ s, ‖f j‖ := norm_sum_le _ _
  _ ≤ ∑ _ ∈ s, c := Finset.sum_le_sum hf
  _ = _ := by simp

/-- The bounds of the self-energy from the bounds of its terms. -/
private theorem exists_properSelfEnergy_bounds [CompleteSpace A] {T : LineAlgebra D A}
    (hT : T.IsRegular) {B : Finset Photon} (hGest : ∀ X, X ⊂ B → HasDressedLineBounds T X)
    {t : Times} (htime : t ∈ orth Photon) :
    ∃ (M : ℝ) (P : ℕ), 0 < M ∧ ∀ u ∈ unitScales,
      HasTermBounds B u M P (properSelfEnergy T t u B) := by
  obtain ⟨C, P, hC, hterms⟩ := exists_fillingTerm_bounds hGest htime
  let s := termIndices B
  let M := ((s.card : ℝ) + 1) * C
  have hM : 0 < M := by dsimp [M]; positivity
  have hle : (s.card : ℝ) * C ≤ M :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC.le
  refine ⟨M, P, hM, ?_⟩
  intro u hu
  let F (a : TermIndex) := fillingTerm T t u a.2.1 a.2.2
  have hbound (a : TermIndex) (ha : a ∈ s) : HasTermBounds B u C P (F a) := by
    rcases a with ⟨U, f, X⟩
    have hm := Finset.mem_sigma.mp ha
    have hp := Finset.mem_product.mp hm.2
    have hf := Finset.mem_filter.mp hp.1
    exact hterms u hu (Finset.mem_powerset.mp hm.1) f hf.1 hf.2 X hp.2
  have hsum (K : Momentum D) (hK : IsInStripOrZero (stripHeight B) K) :
      properSelfEnergy T t u B K = ∑ a ∈ s, F a K :=
          properSelfEnergy_eq_sum_fillingTerm hT htime hu hK
  refine ⟨?_, fun K hK => ⟨?_, ?_⟩⟩
  · exact (continuousOn_finsetSum s fun a ha => (hbound a ha).1).congr hsum
  · intro i hi
    rw [hsum K hK]
    have hUi : 0 ≤ u i := ((mem_orth.mp hu.2) i).le
    have ha := zero_le_one.trans (one_le_aspect_of_stripOrZero hK)
    calc
      _ ≤ (s.card : ℝ) * (C * aspect K ^ P * u i) :=
        norm_sum_le_card_mul fun a ha => ((hbound a ha).2 K hK).1 i hi
      _ = ((s.card : ℝ) * C) * aspect K ^ P * u i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (pow_nonneg ha _)) hUi
  · intro K' hK'
    rw [hsum K hK, hsum K' hK', ← Finset.sum_sub_distrib]
    have ha := zero_le_one.trans (one_le_aspect_of_stripOrZero hK)
    have ha' := zero_le_one.trans (one_le_aspect_of_stripOrZero hK')
    calc
      _ ≤ (s.card : ℝ) * (C * (aspect K * aspect K') ^ P * ‖K - K'‖) :=
        norm_sum_le_card_mul fun a ha => ((hbound a ha).2 K hK).2 K' hK'
      _ = ((s.card : ℝ) * C) * (aspect K * aspect K') ^ P * ‖K - K'‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (by positivity)) (norm_nonneg _)

/-- On the mass shell the mass is at most the self-energy at rest. -/
private theorem norm_sideMass_le {T : LineAlgebra D A} (hh : T.shellProj ≠ 0) (hShell : IsOnShell T)
    {t u : Times} (htime : t ∈ orth Photon) (hu : u ∈ unitScales) (B : Finset Photon) :
    ‖sideMass D t u B‖ ≤ ‖properSelfEnergy T t u B 0‖ := by
  let m := sideMass D t u B
  let F := properSelfEnergy T t u B 0
  have hsum : T.shellProj * F + m • T.shellProj = 0 := by
    simpa only [F, m, subtractedSelfEnergy, mul_add, mul_smul_comm,
        mul_one] using (hShell t htime u hu B).1
  have heq : m • T.shellProj = -(T.shellProj * F) := by
    calc
      _ = -(T.shellProj * F) + (T.shellProj * F + m • T.shellProj) := by
        rw [← add_assoc, neg_add_cancel, zero_add]
      _ = _ := by rw [hsum, add_zero]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hh)
  calc
    ‖m‖ * ‖T.shellProj‖ = ‖m • T.shellProj‖ := (norm_smul m T.shellProj).symm
    _ = ‖T.shellProj * F‖ := by rw [heq, norm_neg]
    _ ≤ ‖T.shellProj‖ * ‖F‖ := norm_mul_le _ _
    _ = ‖F‖ * ‖T.shellProj‖ := mul_comm _ _

/-- **Self-energies**: bounds from the dressed lines on smaller supports. -/
theorem LineAlgebra.hasSelfEnergyBounds [CompleteSpace A] (T : LineAlgebra D A) (hT : T.IsRegular)
    (hshell : IsOnShell T) (B : Finset Photon) (hG : ∀ X, X ⊂ B → HasDressedLineBounds T X) :
    HasSelfEnergyBounds T B := by
  intro t htime
  obtain ⟨C, P, hC, hproper⟩ := exists_properSelfEnergy_bounds hT hG htime
  refine ⟨C, P, hC, ?_⟩
  intro u hu
  have hF := hproper u hu
  refine ⟨?_, hF.1, hF.2⟩
  intro i hi
  have h0 := (hF.2 0 (Or.inl rfl)).1 i hi
  exact (norm_sideMass_le hT.2.1 hshell htime hu B).trans (by simpa [aspect] using h0)

end Estimates

end

end QED.FourLoop.GroupV.SoftLimit

end
