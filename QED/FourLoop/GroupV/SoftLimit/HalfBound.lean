/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.HalfSum
public import QED.FourLoop.GroupV.SoftLimit.Scales
public import QED.FourLoop.GroupV.SoftLimit.Skeleton

/-!
# Bounds of the halves

The sum of all words on one side of the external vertex is bounded by a constant times the inverse
scales of the crossing photons, and by powers of their aspects. There is a gain if a side photon is
small: its scale divided by the smallest scale of the crossing photons. The premise is the bound of
the dressed lines, `LineAlgebra.HasDressedLineBounds`.

* `LineAlgebra.hasHalfBounds`: the bound `LineAlgebra.HasHalfBounds`.

A half is a finite sum of skeletons with dressed lines in the gaps
(`LineAlgebra.halfSeries_eq_sum_skeletonIntegral`). Each skeleton has the size of
`LineAlgebra.norm_skeletonIntegral_le`, and `prod_sq_le_prod_topScale` counts the scales. The small
photon is a photon of the skeleton, or it is in one of the gaps, and then the dressed line there has
the gain.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

/-- The points of a half word, with the external vertex at the end. -/
private abbrev halfWordPoints {n : ℕ} (f : Fin n → Photon) : List (Point 4) :=
  (List.ofFn f).map Point.photon ++ [.external]

/-- The photons of a half word are its crossing photons and its side photons. -/
private theorem wordPhotons_halfWordPoints {Z U : Finset Photon}
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) :
    wordPhotons (halfWordPoints f) = Z ∪ U := by
  rw [← (Finset.mem_filter.mp hf).2.1]
  ext i
  simp [wordPhotons, halfWordPoints]

/-- The photons that are not integrated are the crossing photons. -/
private theorem outerPhotons_halfWordPoints {Z U : Finset Photon}
    {f : Fin (Z.card + 2 * U.card) → Photon} (hZU : Disjoint Z U) (hf : f ∈ halfWords Z U) :
    outerPhotons (halfWordPoints f) U = Z := by
  change wordPhotons (halfWordPoints f) \ U = Z
  rw [wordPhotons_halfWordPoints hf]
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun h => h.1.resolve_right h.2, fun hi => ⟨Or.inl hi, Finset.disjoint_left.mp hZU hi⟩⟩

/-- A photon occurs as often in the word of points as in the list of photons. -/
private theorem count_map_photon (w : List Photon) (i : Photon) :
    ((w.map Point.photon : List (Point 4)).count (.photon i)) = w.count i := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [List.count_cons, ih]

/-- A crossing photon occurs once. -/
private theorem count_crossing_eq_one {Z U : Finset Photon} {f : Fin (Z.card + 2 * U.card) → Photon}
    (hf : f ∈ halfWords Z U) {i : Photon} (hi : i ∈ Z) :
    (halfWordPoints f).count (.photon i) = 1 := by
  rw [halfWordPoints, List.count_append, count_map_photon, (Finset.mem_filter.mp hf).2.2.1 i hi]
  simp

/-- There is one line behind each photon, also behind the last one. -/
private theorem lineCount_halfWordPoints {n : ℕ} (f : Fin n → Photon) :
    lineCount (halfWordPoints f) = n := by
  simp [halfWordPoints, lineCount]

/-- Four photons give at most eight lines. -/
private theorem lineCount_halfWordPoints_le {Z U : Finset Photon} (hZU : Disjoint Z U)
    (f : Fin (Z.card + 2 * U.card) → Photon) : lineCount (halfWordPoints f) ≤ 8 := by
  have hcard : (Z ∪ U).card ≤ 4 := by simpa using Finset.card_le_univ (Z ∪ U)
  rw [Finset.card_union_of_disjoint hZU] at hcard
  rw [lineCount_halfWordPoints]
  omega

/-- Each line of a half word has an open photon. -/
private theorem photonsOver_halfWordPoints_nonempty {Z U : Finset Photon}
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) {e : ℕ}
    (he : e < lineCount (halfWordPoints f)) : (photonsOver (halfWordPoints f) e).Nonempty := by
  have hp : e + 1 ≤ (List.ofFn f).length := by
    simpa only [List.length_ofFn, lineCount_halfWordPoints] using Nat.succ_le_of_lt he
  have hm : e + 1 ≤ ((List.ofFn f).map Point.photon : List (Point 4)).length := by simpa using hp
  obtain ⟨i, _, hi⟩ := (Finset.mem_filter.mp hf).2.2.2.2 (e + 1) (Nat.succ_pos e) hp
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [halfWordPoints, List.take_append_of_le_length hm, ← List.map_take, count_map_photon, hi]

/-- A photon over a line is a photon of the word. -/
private theorem photonsOver_subset_wordPhotons (w : List (Point 4)) (e : ℕ) :
    photonsOver w e ⊆ wordPhotons w := by
  intro i hi
  have hc := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, List.mem_of_mem_take (List.count_pos_iff.mp (hc ▸ Nat.zero_lt_one))⟩

/-- The scale of a photon over a line is at most the largest scale. -/
private theorem scale_le_topScale {u : Times} {w : List (Point 4)} {e : ℕ} {i : Photon}
    (hi : i ∈ photonsOver w e) : u i ≤ topScale u w e :=
  (Finset.le_fold_max (s := photonsOver w e) (f := u) (b := 0) (u i)).mpr (Or.inr ⟨i, hi, le_rfl⟩)

/-- A positive largest scale is the scale of a photon over the line. -/
private theorem exists_scale_eq_topScale {u : Times} {w : List (Point 4)} {e : ℕ}
    (hp : 0 < topScale u w e) : ∃ i ∈ photonsOver w e, u i = topScale u w e := by
  rcases (Finset.le_fold_max (s := photonsOver w e) (f := u) (b :=
    0) (topScale u w e)).mp le_rfl with
    h | ⟨i, hi, hle⟩
  · exact (hp.not_ge h).elim
  · exact ⟨i, hi, (scale_le_topScale hi).antisymm hle⟩

/-- A filling of the gaps uses all the given photons. -/
private theorem biUnion_of_mem_gapFillings {n : ℕ} {B : Finset Photon} {X : Fin n → Finset Photon}
    (hX : X ∈ gapFillings n B) : Finset.univ.biUnion X = B :=
  (Finset.mem_filter.mp hX).2.2

/-- The strip of a dressed line has room for all photons of the skeleton. -/
private theorem card_div_le_stripHeight {Z U B X : Finset Photon}
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) (hZB : Disjoint Z B)
    (hX : X ⊆ B \ U) : (wordPhotons (halfWordPoints f)).card / (16 : ℝ) ≤ stripHeight X := by
  have hdis : Disjoint (Z ∪ U) X := by
    refine Finset.disjoint_left.mpr fun i hi hx => ?_
    have ⟨hib, hiu⟩ := Finset.mem_sdiff.mp (hX hx)
    exact (Finset.mem_union.mp hi).elim (fun hiz => Finset.disjoint_left.mp hZB hiz hib) hiu
  have hcard : ((Z ∪ U) ∪ X).card ≤ 4 := by
    simpa using Finset.card_le_univ ((Z ∪ U) ∪ X)
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hsum : ((Z ∪ U).card : ℝ) + X.card ≤ 4 := by exact_mod_cast hcard
  rw [wordPhotons_halfWordPoints hf, stripHeight]
  linarith only [hsum]

/-- The gain for the largest scale over one line. Either this scale is at least `r`, or it is the
scale of a side photon. -/
private theorem mul_le_topScale_mul {u : Times} {Z U : Finset Photon}
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) {e : ℕ}
    (htop : 0 < topScale u (halfWordPoints f) e) {p q r : ℝ} (hp : 0 ≤ p) (hbase : p ≤ q)
    (hside : ∀ i ∈ U, p * r ≤ u i * q) (hrZ : ∀ l ∈ Z, r ≤ u l) :
    p * r ≤ topScale u (halfWordPoints f) e * q := by
  by_cases hr : r ≤ topScale u (halfWordPoints f) e
  · calc
      p * r ≤ p * topScale u (halfWordPoints f) e := mul_le_mul_of_nonneg_left hr hp
      _ ≤ q * topScale u (halfWordPoints f) e := mul_le_mul_of_nonneg_right hbase htop.le
      _ = _ := mul_comm _ _
  · obtain ⟨i, hi, heq⟩ := exists_scale_eq_topScale htop
    have hin := photonsOver_subset_wordPhotons _ _ hi
    rw [wordPhotons_halfWordPoints hf] at hin
    have hiU : i ∈ U := (Finset.mem_union.mp hin).resolve_left fun hiZ => hr (heq ▸ hrZ i hiZ)
    rw [← heq]
    exact hside i hiU

section Lines

variable {D : ℕ} [NeZero D]

/-- The aspect is at least one if the height is not negative. -/
private theorem one_le_aspect {K : Momentum D} (hK : 0 ≤ height K) : 1 ≤ aspect K :=
  le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hK)

/-- The weight of the aspects is not negative. -/
private theorem aspectWeight_nonneg (Z : Finset Photon) (x : MomentumSample D) (N : ℕ) :
    0 ≤ aspectWeight Z x N := by
  refine pow_nonneg (Finset.prod_nonneg fun i _ => ?_) _
  exact zero_le_one.trans (one_le_aspect (height_add_scaledMomentum D 1 (x i) zero_lt_one).2.1.1.le)

variable {𝔅 : Type} [NormedRing 𝔅]

/-- The bound of a line holds in a smaller strip. -/
private theorem isLineBounded_restrict {L : Momentum D → 𝔅} {h h' low C : ℝ} {N : ℕ}
    (hh : h ≤ h') (hL : IsLineBounded L h' 0 C N) : IsLineBounded L h low C N := by
  refine ⟨hL.1.mono fun _ hK => isInStrip_mono hh hK, ?_⟩
  intro K hK _
  exact hL.2 K (isInStrip_mono hh hK) hK.1.le

/-- A bound with the square of the height gives a smaller coefficient above the height `q / 16`. -/
private theorem isLineBounded_gain {L : Momentum D → 𝔅} {h h' q C s : ℝ} {N : ℕ}
    (hh : h ≤ h') (hq : 0 < q) (hL : IsLineBounded L h' 0 C N)
    (hG : ∀ K, IsInStrip h' K → ‖L K‖ * height K ^ 2 ≤ (C / 16) * aspect K ^ N * s) :
    IsLineBounded L h (q / 16) (C * (s / q)) N := by
  refine ⟨hL.1.mono fun _ hK => isInStrip_mono hh hK, ?_⟩
  intro K hK hlow
  apply le_of_mul_le_mul_right _ (show 0 < q / 16 by positivity)
  calc
    (‖L K‖ * height K) * (q / 16) ≤ (‖L K‖ * height K) * height K :=
      mul_le_mul_of_nonneg_left hlow (mul_nonneg (norm_nonneg _) hK.1.le)
    _ = ‖L K‖ * height K ^ 2 := by ring
    _ ≤ (C / 16) * aspect K ^ N * s := hG K (isInStrip_mono hh hK)
    _ = (C * (s / q) * aspect K ^ N) * (q / 16) := by field_simp [hq.ne']

variable [NormedAlgebra ℂ 𝔅]

/-- The dressed lines have one constant and one power of the aspect for all sets of photons. -/
private theorem exists_common_line_bound {T : LineAlgebra D 𝔅}
    (hline : ∀ B, HasDressedLineBounds T B) {t : Times} (ht : t ∈ orth Photon) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ u ∈ unitScales, ∀ B : Finset Photon,
      IsLineBounded (dressedLine T t u B) (stripHeight B) 0 C N ∧
      ∀ K, IsInStrip (stripHeight B) K → ∀ i ∈ B,
        ‖dressedLine T t u B K‖ * height K ^ 2 ≤ (C / 16) * aspect K ^ N * u i := by
  choose c n hc hline using fun B : Finset Photon => hline B t ht
  let C : ℝ := 1 + ∑ B : Finset Photon, 16 * c B
  let N : ℕ := Finset.univ.sup n
  have hC : 1 ≤ C := le_add_of_nonneg_right
    (Finset.sum_nonneg fun B _ => mul_nonneg (by norm_num) (hc B).le)
  have hcC (B : Finset Photon) : 16 * c B ≤ C := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (Finset Photon)))
      (f := fun X => 16 * c X) (fun X _ => mul_nonneg (by norm_num) (hc X).le) (Finset.mem_univ B)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have grow (B : Finset Photon) {K : Momentum D} (hK : 0 ≤ height K) {d : ℝ} (hd : c B ≤ d) :
      c B * aspect K ^ n B ≤ d * aspect K ^ N := by
    have hn : n B ≤ N := Finset.le_sup (f := n) (Finset.mem_univ B)
    have hAsp := one_le_aspect hK
    exact mul_le_mul hd (pow_le_pow_right₀ hAsp hn)
      (pow_nonneg (zero_le_one.trans hAsp) _) ((hc B).le.trans hd)
  refine ⟨C, N, hC, ?_⟩
  intro u hu B
  obtain ⟨hb, _, hg⟩ := hline B u hu
  refine ⟨⟨hb.1, ?_⟩, ?_⟩
  · intro K hK hnonneg
    exact (hb.2 K hK hnonneg).trans (grow B hnonneg (by linarith only [hcC B, hc B]))
  · intro K hK i hi
    exact ((hg K hK).1 i hi).trans (mul_le_mul_of_nonneg_right
      (grow B hK.1.le (by linarith only [hcC B])) (mem_orth.mp hu.2 i).le)

end Lines

/-- A gain in one gap is one more factor in the product of the coefficients. -/
private theorem prod_coeff_with_gain {n e : ℕ} (he : e < n) (C k : ℝ) :
    (∏ j ∈ Finset.range n, C * (if j = e then k else 1)) = C ^ n * k := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_ite_eq_of_mem' _ _ _ (Finset.mem_range.mpr he)]

/-- An inequality between the products of the scales cancels the denominators of the lines. -/
private theorem mul_le_of_scale_le {value W p z r coeff q b : ℝ}
    (hvalue : value ≤ W * p * (coeff / q)) (hW : 0 ≤ W) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hc : 0 ≤ coeff) (hq : 0 < q) (hscale : p * z * r ≤ b * q) :
    value * z * r ≤ W * coeff * b := by
  calc
    _ ≤ (W * p * (coeff / q)) * z * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvalue hz) hr
    _ = (W * coeff) * (p * z * r / q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mpr hscale) (mul_nonneg hW hc)

/-- The half words that are skeletons. -/
private abbrev halfSkeletons (Z U : Finset Photon) :=
  (halfWords Z U).filter fun f => IsSkeleton (halfWordPoints f)

/-- The size `c` of a half, and the gain for a small side photon. -/
private abbrev HasHalfSize (u : Times) (Z B : Finset Photon) (Y c : ℝ) : Prop :=
  Y ≤ c ∧ ∀ i ∈ B, ∀ r > 0, (∀ l ∈ Z, r ≤ u l) → Y * r ≤ c * u i

/-- One skeleton has the size of a half, by the count of the scales. -/
private theorem hasHalfSize_of_scales {u : Times} (hu : u ∈ unitScales)
    {Z B U : Finset Photon} {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfSkeletons Z U)
    (hZU : Disjoint Z U) {X : Fin (Z.card + 2 * U.card) → Finset Photon}
    (hX : X ∈ gapFillings (Z.card + 2 * U.card) (B \ U))
    {C W value : ℝ} (hC : 1 ≤ C) (hW : 0 ≤ W) :
    let w := halfWordPoints f
    let p := ∏ i ∈ U, u i ^ 2
    let z := ∏ i ∈ Z, u i
    let q := ∏ e ∈ Finset.range (lineCount w), topScale u w e
    value ≤ W * p * (C ^ lineCount w / q) →
    (∀ (e : Fin (Z.card + 2 * U.card)) (i : Photon), i ∈ X e →
      value ≤ W * p * (C ^ lineCount w * (u i / topScale u w e) / q)) →
    HasHalfSize u Z B (value * z) (W * C ^ 8) := by
  intro w p z q hplain hfilled
  obtain ⟨hf, hsk⟩ := Finset.mem_filter.mp hf
  have hprod := (prod_sq_le_prod_topScale u hu).2 Z U hZU f hf hsk
  have hu_pos (i : Photon) : 0 < u i := mem_orth.mp hu.2 i
  have ht_pos (e : ℕ) (he : e < lineCount w) : 0 < topScale u w e := by
    obtain ⟨i, hi⟩ := photonsOver_halfWordPoints_nonempty hf he
    exact (hu_pos i).trans_le (scale_le_topScale hi)
  have hq : 0 < q := Finset.prod_pos fun e he => ht_pos e (Finset.mem_range.mp he)
  have hz : 0 ≤ z := Finset.prod_nonneg fun i _ => (hu_pos i).le
  have hp : 0 ≤ p := Finset.prod_nonneg fun i _ => sq_nonneg (u i)
  have hpow : C ^ lineCount w ≤ C ^ 8 := pow_le_pow_right₀ hC (lineCount_halfWordPoints_le hZU f)
  have hC0 := zero_le_one.trans hC
  have pay {r b d : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hd : 0 ≤ d)
      (hv : value ≤ W * p * (C ^ lineCount w * d / q)) (hs : p * z * r ≤ b * q) :
      value * z * r ≤ (W * C ^ 8) * (d * b) := by
    calc
      _ ≤ W * (C ^ lineCount w * d) * b :=
        mul_le_of_scale_le hv hW hz hr (mul_nonneg (pow_nonneg hC0 _) hd) hq hs
      _ = (W * C ^ lineCount w) * (d * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hW) (mul_nonneg hd hb)
  constructor
  · simpa only [mul_one, one_mul] using
      (pay zero_le_one zero_le_one zero_le_one (by simpa only [mul_one] using hplain)
        (by simpa only [mul_one, one_mul] using hprod.1) : value * z * 1 ≤ (W * C ^ 8) * (1 * 1))
  · intro i hi r hr hrZ
    by_cases hiU : i ∈ U
    · have hv := pay hr.le (hu_pos i).le zero_le_one
        (by simpa only [mul_one] using hplain) (hprod.2 i hiU r hr hrZ)
      simpa only [one_mul] using hv
    · have hiX : i ∈ Finset.univ.biUnion X :=
        (biUnion_of_mem_gapFillings hX).symm ▸ Finset.mem_sdiff.mpr ⟨hi, hiU⟩
      obtain ⟨e, _, hie⟩ := Finset.mem_biUnion.mp hiX
      have he : (e : ℕ) < lineCount w := by simpa only [w, lineCount_halfWordPoints] using e.isLt
      have htop := ht_pos e he
      have hs := mul_le_topScale_mul hf htop (mul_nonneg hp hz) hprod.1
        (fun l hl => hprod.2 l hl r hr hrZ) hrZ
      have hv := pay hr.le htop.le (div_nonneg (hu_pos i).le htop.le) (hfilled e i hie) hs
      simpa only [div_mul_cancel₀ _ htop.ne'] using hv

section Halves

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]

/-- One skeleton with dressed lines in its gaps. -/
private abbrev halfTerm (T : LineAlgebra D 𝔅) (t u : Times) (x : MomentumSample D)
    (U : Finset Photon) {n : ℕ} (f : Fin n → Photon) (X : Fin n → Finset Photon) (v : Photon → 𝔅) :
    𝔅 :=
  skeletonIntegral T t u x U 0 (halfWordPoints f) (gapLines T t u n X) v

/-- The aspects and the matrices of the crossing photons. -/
private abbrev outerWeight (Z : Finset Photon) (x : MomentumSample D) (v : Photon → 𝔅) (N : ℕ) :
    ℝ :=
  aspectWeight Z x N * ∏ i ∈ Z, ‖v i‖

/-- Each skeleton with dressed lines has the size of a half, with one constant for all of them. -/
private theorem hasHalfSize_halfTerm {T : LineAlgebra D 𝔅} (hline : ∀ B, HasDressedLineBounds T B)
    {t : Times} (ht : t ∈ orth Photon) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ u ∈ unitScales, ∀ (x : MomentumSample D) (Z B : Finset Photon) (v : Photon → 𝔅),
        Disjoint Z B →
      ∀ U ∈ B.powerset, ∀ f ∈ halfSkeletons Z U,
      ∀ X ∈ gapFillings (Z.card + 2 * U.card) (B \ U),
        HasHalfSize u Z B (‖halfTerm T t u x U f X v‖ * ∏ i ∈ Z, u i)
          (C * outerWeight Z x v N) := by
  obtain ⟨G, n, hG, hlines⟩ := exists_common_line_bound hline ht
  have hGpos : 0 < G := zero_lt_one.trans_le hG
  obtain ⟨C, N, hC, hA⟩ := T.norm_skeletonIntegral_le t ht n
  refine ⟨C * G ^ 8, N, mul_pos hC (pow_pos hGpos _), ?_⟩
  intro u hu x Z B v hZB U hU f hf X hX
  let w := halfWordPoints f
  let L := gapLines T t u (Z.card + 2 * U.card) X
  let W := C * outerWeight Z x v N
  let p := ∏ i ∈ U, u i ^ 2
  let q := ∏ e ∈ Finset.range (lineCount w), topScale u w e
  let h : ℝ := (wordPhotons w).card / 16
  obtain ⟨hfW, _⟩ := Finset.mem_filter.mp hf
  have hZU : Disjoint Z U := hZB.mono_right (Finset.mem_powerset.mp hU)
  have hout : outerPhotons w U = Z := outerPhotons_halfWordPoints hZU hfW
  have hlen : w.length ≤ 9 := by
    have hgap := lineCount_halfWordPoints_le hZU f
    simpa only [w, halfWordPoints, List.length_append, List.length_map, List.length_ofFn,
      List.length_cons, List.length_nil, Nat.zero_add] using Nat.succ_le_succ
        (by simpa only [lineCount_halfWordPoints] using hgap)
  have hcovers (e : ℕ) (he : e < lineCount w) : (photonsOver w e).Nonempty :=
      photonsOver_halfWordPoints_nonempty hfW he
  have hW : 0 ≤ W := mul_nonneg hC.le <| mul_nonneg (aspectWeight_nonneg Z x N)
    (Finset.prod_nonneg fun i _ => norm_nonneg (v i))
  have hroom (e : Fin (Z.card + 2 * U.card)) : h ≤ stripHeight (X e) := by
    apply card_div_le_stripHeight hfW hZB
    intro i hi
    rw [← biUnion_of_mem_gapFillings hX]
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hi⟩
  have hL (e : Fin (Z.card + 2 * U.card)) : L e = dressedLine T t u (X e) := by
    simp [L, gapLines, e.isLt]
  have ordinary (e : Fin (Z.card + 2 * U.card)) :
      IsLineBounded (L e) h (topScale u w e / 16) G n :=
    hL e ▸ isLineBounded_restrict (hroom e) (hlines u hu (X e)).1
  have hzero (c : ℕ → ℝ) (hc : ∀ e < lineCount w,
      0 ≤ c e ∧ IsLineBounded (L e) h (topScale u w e / 16) (c e) n) :
      ‖halfTerm T t u x U f X v‖ ≤ W * p * ((∏ e ∈ Finset.range (lineCount w), c e) / q) := by
    have hcount : ∀ i ∈ outerPhotons w U, w.count (.photon i) = 1 := by
      rw [hout]
      exact fun i hi => count_crossing_eq_one hfW hi
    have est := hA u hu x w U hlen hcount hcovers 0 L c v le_rfl
      (by simpa only [zero_add, h, wordPhotons] using hc)
    have H := (est.2 0 (Or.inl rfl)).2.1
    have ha0 : aspect (0 : Momentum D) = 1 := by simp [aspect]
    simpa only [hout, ha0, one_mul, Finset.prod_div_distrib, W, p, q, outerWeight, aspectWeight,
      mul_assoc, mul_left_comm, mul_comm] using H
  have hplain : ‖halfTerm T t u x U f X v‖ ≤ W * p * (G ^ lineCount w / q) := by
    simpa only [Finset.prod_const, Finset.card_range] using
      hzero (fun _ => G) (fun e he => ⟨hGpos.le,
        ordinary ⟨e, by simpa only [w, lineCount_halfWordPoints] using he⟩⟩)
  have hfilled (e : Fin (Z.card + 2 * U.card)) (i : Photon) (hi : i ∈ X e) :
      ‖halfTerm T t u x U f X v‖ ≤ W * p * (G ^ lineCount w * (u i / topScale u w e) / q) := by
    have he : (e : ℕ) < lineCount w := by simpa only [w, lineCount_halfWordPoints] using e.isLt
    obtain ⟨j, hj⟩ := hcovers e he
    have htop := (mem_orth.mp hu.2 j).trans_le (scale_le_topScale hj)
    have hgain : IsLineBounded (L e) h (topScale u w e / 16) (G * (u i / topScale u w e)) n := by
      rw [hL e]
      exact isLineBounded_gain (hroom e) htop (hlines u hu (X e)).1
        (fun K hK => (hlines u hu (X e)).2 K hK i hi)
    let c (j : ℕ) := G * (if j = (e : ℕ) then u i / topScale u w e else 1)
    have hc (j : ℕ) (hj : j < lineCount w) : 0 ≤ c j ∧
        IsLineBounded (L j) h (topScale u w j / 16) (c j) n := by
      by_cases hj' : j = (e : ℕ)
      · subst j
        have hce : c e = G * (u i / topScale u w e) := by simp [c]
        rw [hce]
        exact ⟨mul_nonneg hGpos.le (div_nonneg (mem_orth.mp hu.2 i).le htop.le), hgain⟩
      · simp only [c, ite_eq_right hj', mul_one]
        exact ⟨hGpos.le, ordinary ⟨j, by simpa only [w, lineCount_halfWordPoints] using hj⟩⟩
    have hv := hzero c hc
    change ‖halfTerm T t u x U f X v‖ ≤
      W * p * ((∏ j ∈ Finset.range (lineCount w), G *
        (if j = (e : ℕ) then u i / topScale u w e else 1)) / q) at hv
    simpa only [prod_coeff_with_gain he] using hv
  have hv := hasHalfSize_of_scales hu hf hZU hX hG hW hplain hfilled
  rw [show W * G ^ 8 = (C * G ^ 8) * outerWeight Z x v N by dsimp only [W]; ring] at hv
  exact hv

omit [NormedAlgebra ℂ 𝔅] in
/-- The size passes to a finite sum. -/
private theorem hasHalfSize_sum {ι : Type} (s : Finset ι) {F : ι → 𝔅} {c : ι → ℝ}
    {u : Times} {Z B : Finset Photon} {a W : ℝ} (ha : 0 ≤ a)
    (h : ∀ j ∈ s, HasHalfSize u Z B (‖F j‖ * a) (c j * W)) :
    HasHalfSize u Z B (‖∑ j ∈ s, F j‖ * a) ((∑ j ∈ s, c j) * W) := by
  have hnorm : ‖∑ j ∈ s, F j‖ * a ≤ ∑ j ∈ s, ‖F j‖ * a := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) ha
  constructor
  · rw [Finset.sum_mul]
    exact hnorm.trans (Finset.sum_le_sum fun j hj => (h j hj).1)
  · intro i hi r hr hrZ
    calc
      _ ≤ (∑ j ∈ s, ‖F j‖ * a) * r := mul_le_mul_of_nonneg_right hnorm hr.le
      _ ≤ ((∑ j ∈ s, c j) * W) * u i := by
        simp only [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj => (h j hj).2 i hi r hr hrZ

/-- The constant `C`, counted once for each skeleton and each filling of its gaps. -/
private abbrev coeffSum (Z B : Finset Photon) (C : ℝ) : ℝ :=
  ∑ U ∈ B.powerset, ∑ _f ∈ halfSkeletons Z U,
    ∑ _X ∈ gapFillings (Z.card + 2 * U.card) (B \ U), C

/-- **The bound of the halves.** -/
theorem LineAlgebra.hasHalfBounds [CompleteSpace 𝔅] (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (h : ∀ B, T.HasDressedLineBounds B) : T.HasHalfBounds := by
  intro t ht
  obtain ⟨C, N, hC, hterms⟩ := hasHalfSize_halfTerm h ht
  have hcoeff (Z B : Finset Photon) : 0 ≤ coeffSum Z B C :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC.le
  let K : ℝ := (1 + ‖(1 : 𝔅)‖) + ∑ Z : Finset Photon, ∑ B : Finset Photon, coeffSum Z B C
  have hK : 1 + ‖(1 : 𝔅)‖ ≤ K := le_add_of_nonneg_right
    (Finset.sum_nonneg fun Z _ => Finset.sum_nonneg fun B _ => hcoeff Z B)
  have hKpos : 0 < K := (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).trans_le hK
  have hlarge (Z B : Finset Photon) : coeffSum Z B C ≤ K := calc
    _ ≤ ∑ B' : Finset Photon, coeffSum Z B' C :=
      Finset.single_le_sum (fun B' _ => hcoeff Z B') (Finset.mem_univ B)
    _ ≤ ∑ Z' : Finset Photon, ∑ B' : Finset Photon, coeffSum Z' B' C :=
      Finset.single_le_sum (fun Z' _ => Finset.sum_nonneg fun B' _ => hcoeff Z' B')
        (Finset.mem_univ Z)
    _ ≤ K := le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg _))
  refine ⟨K, N, hKpos, ?_⟩
  intro u hu x Z B hZB v
  change HasHalfSize u Z B (‖halfSeries T t u x Z B v‖ * ∏ i ∈ Z, u i)
    (K * aspectWeight Z x N * ∏ i ∈ Z, ‖v i‖)
  rw [mul_assoc]
  by_cases hZ : Z = ∅
  · subst Z
    by_cases hB : B = ∅
    · subst B
      simpa only [halfSeries, ite_true, Finset.prod_empty, mul_one, aspectWeight, one_pow,
        HasHalfSize, Finset.notMem_empty, false_implies, implies_true, and_true] using
        (le_add_of_nonneg_left zero_le_one : ‖(1 : 𝔅)‖ ≤ 1 + ‖(1 : 𝔅)‖).trans hK
    · simp only [halfSeries, ite_true, ite_eq_right hB, norm_zero, Finset.prod_empty, zero_mul,
        aspectWeight, one_pow, mul_one, HasHalfSize]
      exact ⟨hKpos.le, fun i _ _ _ _ => mul_nonneg hKpos.le (mem_orth.mp hu.2 i).le⟩
  · have ha : 0 ≤ ∏ i ∈ Z, u i := Finset.prod_nonneg fun i _ => (mem_orth.mp hu.2 i).le
    have hy : HasHalfSize u Z B (‖halfSeries T t u x Z B v‖ * ∏ i ∈ Z, u i)
        (coeffSum Z B C * outerWeight Z x v N) := by
      rw [T.halfSeries_eq_sum_skeletonIntegral hT t ht u hu x Z B
        (Finset.nonempty_iff_ne_empty.mpr hZ) hZB v]
      refine hasHalfSize_sum _ ha fun U hU => ?_
      refine hasHalfSize_sum _ ha fun f hf => ?_
      exact hasHalfSize_sum _ ha (hterms u hu x Z B v hZB U hU f hf)
    have hW : 0 ≤ outerWeight Z x v N := mul_nonneg (aspectWeight_nonneg Z x N)
      (Finset.prod_nonneg fun i _ => norm_nonneg (v i))
    have hkw := mul_le_mul_of_nonneg_right (hlarge Z B) hW
    exact ⟨hy.1.trans hkw, fun i hi r hr hrZ =>
      (hy.2 i hi r hr hrZ).trans (mul_le_mul_of_nonneg_right hkw (mem_orth.mp hu.2 i).le)⟩

end Halves

end

end QED.FourLoop.GroupV.SoftLimit
