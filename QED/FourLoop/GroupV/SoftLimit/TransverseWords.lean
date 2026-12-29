/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Counting
public import QED.FourLoop.GroupV.SoftLimit.Skeleton

/-!
# Terms of a half with a gain from the counting of soft gaps

Soft photons have the scale `τ`, hard ones the scale one.

* `transverse_bound`: a transverse vertex is at most linear in the aspect ratio of its momentum.
* `easy_terms`: a term gains a factor `τ` if it has fewer soft gaps than soft photon ends, or if a
  soft photon lies on a line over which there is a hard photon.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The momenta of the photons of `U`. -/
abbrev Samples (D : ℕ) (U : Finset Photon) := U → Fin D → ℝ

/-- The sum of the scaled momenta of the photons of `s`. -/
def momenta (u : Times) (z : MomentumSample D) (s : Finset Photon) : Momentum D :=
  ∑ a ∈ s, scaledMomentum (u a) (z a)

/-- The product of the aspect ratios of the photons of `s` at scale one. -/
def aspectProd (z : MomentumSample D) (s : Finset Photon) : ℝ :=
  ∏ a ∈ s, aspect (scaledMomentum 1 (z a))

/-- The scales `softScales S τ` lie in `(0, 1]`. -/
theorem scales_inside {S : Finset Photon} {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    softScales S τ ∈ unitScales := by
  refine ⟨fun a => ⟨?_, ?_⟩, mem_orth.mpr ?_⟩
  · by_cases ha : a ∈ S <;> simp [softScales, ha, hτ.1.le]
  · by_cases ha : a ∈ S <;> simp [softScales, ha, hτ.2]
  · intro a
    by_cases ha : a ∈ S <;> simp [softScales, ha, hτ.1]

/-- The scales are positive. -/
theorem softScales_pos {S : Finset Photon} {τ : ℝ} (hτ : 0 < τ) (a : Photon) :
    0 < softScales S τ a := by
  by_cases ha : a ∈ S <;> simp [softScales, ha, hτ]

/-- The scales are at most one. -/
theorem softScales_le_one {S : Finset Photon} {τ : ℝ} (hτ : τ ≤ 1) (a : Photon) :
    softScales S τ a ≤ 1 := by
  by_cases ha : a ∈ S <;> simp [softScales, ha, hτ]

/-- There are at most four photons. -/
theorem card_photons_le (s : Finset Photon) : s.card ≤ 4 :=
  (Finset.card_le_univ s).trans_eq (by simp [Photon])

/-- The aspect ratio of a photon is at least one. -/
theorem one_le_aspect_scaled (z : Fin D → ℝ) : 1 ≤ aspect (scaledMomentum 1 z) := by
  have hp := (height_add_scaledMomentum D 1 z zero_lt_one).2.1.1.le
  unfold aspect
  linarith [div_nonneg (norm_nonneg (scaledMomentum 1 z)) hp]

/-- The product of the aspect ratios is at least one. -/
theorem one_le_aspectProd (z : MomentumSample D) (s : Finset Photon) : 1 ≤ aspectProd z s :=
  Finset.one_le_prod₀ fun a _ => one_le_aspect_scaled (z a)

/-- The product of the aspect ratios grows with the set of photons. -/
theorem aspectProd_mono (z : MomentumSample D) {r s : Finset Photon} (h : r ⊆ s) :
    aspectProd z r ≤ aspectProd z s :=
  Finset.prod_le_prod_of_subset_of_one_le₀ h
    (fun a _ => (zero_le_one.trans (one_le_aspect_scaled (z a)))) (fun a _ _ =>
        one_le_aspect_scaled (z a))

/-- A sum of momenta adds their heights and multiplies the aspect bounds. -/
theorem scaledMomentum_data (u : Times) (hu : ∀ a, 0 < u a)
    (z : MomentumSample D) (s : Finset Photon) :
    IsInStripOrZero (∑ a ∈ s, u a / 16) (momenta u z s) ∧
    height (momenta u z s) = ∑ a ∈ s, u a / 16 ∧ aspect (momenta u z s) ≤ aspectProd z s := by
  induction s using Finset.induction_on with
  | empty => simp [momenta, aspectProd, height, aspect, IsInStripOrZero]
  | @insert a s ha ih =>
    obtain ⟨hs, hh, hp⟩ := ih
    have hn : 0 ≤ ∑ j ∈ s, u j / 16 :=
      Finset.sum_nonneg fun j _ => div_nonneg (hu j).le (by norm_num)
    obtain ⟨_, _, hstrip, hheight, hasp⟩ :=
      (height_add_scaledMomentum D (u a) (z a) (hu a)).2.2.2 _ _ hn hs
    simp only [momenta, aspectProd, Finset.sum_insert ha, Finset.prod_insert ha] at ⊢
    change IsInStripOrZero (u a / 16 + ∑ j ∈ s, u j / 16) (scaledMomentum (u a) (z a) +
        momenta u z s) ∧
      height (scaledMomentum (u a) (z a) + momenta u z s) = u a / 16 + ∑ j ∈ s, u j / 16 ∧
      aspect (scaledMomentum (u a) (z a) + momenta u z s) ≤ aspect (scaledMomentum 1 (z a)) *
          aspectProd z s
    rw [add_comm (scaledMomentum (u a) (z a)), add_comm (u a / 16)]
    refine ⟨Or.inr hstrip, hheight.trans (congrArg (· + u a / 16) hh), hasp.trans ?_⟩
    rw [mul_comm (aspect (scaledMomentum 1 (z a)))]
    exact mul_le_mul_of_nonneg_right hp (zero_le_one.trans (one_le_aspect_scaled (z a)))

/-- The sum of the momenta of `s.card` photons, at least one, lies in the strip of height `s.card /
16` and in any higher one. -/
theorem momentum_strip (u : Times) (hu : ∀ a, 0 < u a)
    (hu' : ∀ a, u a ≤ 1) (z : MomentumSample D) {s : Finset Photon} (hs : s.Nonempty) {h : ℝ}
    (hh : (s.card : ℝ) / 16 ≤ h) : IsInStrip h (momenta u z s) := by
  obtain ⟨hstrip, hheight, _⟩ := scaledMomentum_data u hu z s
  have hpos : 0 < ∑ a ∈ s, u a / 16 :=
    Finset.sum_pos (fun a _ => div_pos (hu a) (by norm_num)) hs
  have hle : (∑ a ∈ s, u a / 16) ≤ (s.card : ℝ) / 16 := by
    rw [← Finset.sum_div]
    gcongr
    simpa using (Finset.sum_le_sum fun (a : Photon) (_ : a ∈ s) => hu' a)
  refine ⟨hheight ▸ hpos, hheight ▸ hle.trans hh, ?_⟩
  rcases hstrip with he | hs
  · rw [he] at hheight
    have hz : height (0 : Momentum D) = 0 := by simp [height]
    linarith
  · exact hs.2.2

/-- A set containing a unit-scale photon has height at least `1/16`. -/
theorem momentum_height_ge {S : Finset Photon} {τ : ℝ} (hτ : 0 < τ)
    (z : MomentumSample D) {s : Finset Photon} {a : Photon} (ha : a ∈ s) :
    softScales S τ a / 16 ≤ height (momenta (softScales S τ) z s) := by
  rw [(scaledMomentum_data _ (softScales_pos hτ) z s).2.1]
  exact Finset.single_le_sum (fun a _ => div_nonneg (softScales_pos (S :=
      S) hτ a).le (by norm_num)) ha

/-- The aspect ratio of a sum of momenta is at most the product of the aspect ratios. -/
theorem aspect_momenta_le (u : Times) (hu : ∀ a, 0 < u a)
    (z : MomentumSample D) {s r : Finset Photon} (hs : s ⊆ r) :
        aspect (momenta u z s) ≤ aspectProd z r :=
  (scaledMomentum_data u hu z s).2.2.trans (aspectProd_mono z hs)

/-- The norm of a sum of soft momenta is at most `τ` times the product of the aspect ratios. -/
theorem momentum_small {S : Finset Photon} {τ : ℝ} (hτ : 0 < τ)
    (z : MomentumSample D) {s r : Finset Photon} (hsS : s ⊆ S) (hsr : s ⊆ r) :
    ‖momenta (softScales S τ) z s‖ ≤ τ * aspectProd z r := by
  obtain ⟨hstrip, hh, _⟩ := scaledMomentum_data _ (softScales_pos (S := S) hτ) z s
  rcases hstrip with hz | hp
  · simpa only [hz, norm_zero] using mul_nonneg hτ.le (zero_le_one.trans (one_le_aspectProd z r))
  have hsum : (∑ a ∈ s, softScales S τ a / 16) = (s.card : ℝ) * (τ / 16) := by
    calc
      _ = ∑ _ ∈ s, τ / 16 := Finset.sum_congr rfl fun a ha => by simp [softScales, hsS ha]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (s.card : ℝ) ≤ 4 := by exact_mod_cast card_photons_le s
  have hht : height (momenta (softScales S τ) z s) ≤ τ := by rw [hh, hsum]; nlinarith
  let K := momenta (softScales S τ) z s
  have hn : ‖K‖ ≤ aspect K * height K := by
    rw [aspect, add_mul, div_mul_cancel₀ _ hp.1.ne']
    linarith [hp.1]
  exact hn.trans ((mul_le_mul (aspect_momenta_le _ (softScales_pos hτ) z hsr) hht hp.1.le
    (zero_le_one.trans (one_le_aspectProd z r))).trans_eq (mul_comm _ _))

/-- The disjoint soft and hard pieces sum to the original momentum. -/
theorem momentum_sdiff (u : Times) (z : MomentumSample D) (s r : Finset Photon) :
    momenta u z s - momenta u z (s ∩ r) = momenta u z (s \ r) := by
  have h := Finset.sum_sdiff (f := fun a => scaledMomentum (u a) (z a))
    (Finset.inter_subset_left (s₁ := s) (s₂ := r))
  have hr : s \ (s ∩ r) = s \ r := by ext a; simp
  rw [hr] at h
  unfold momenta
  exact sub_eq_of_eq_add h.symm

/-- The norm of a transverse vertex is at most a constant times the aspect ratio of its momentum.
-/
theorem transverse_bound (R : GammaRep D A) :
    ∃ C : ℝ, 0 < C ∧ ∀ j μ (x : Fin D → ℝ),
      ‖transverseVertex R j μ (scaledMomentum 1 x)‖ ≤ C * aspect (scaledMomentum 1 x) := by
  let c := ∑ ν, ‖R.gamma ν‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨4 * c + 1, by linarith, ?_⟩
  intro j μ x
  let κ := scaledMomentum 1 x
  have hn (ν : Fin D) : ‖κ ν‖ ≤ ‖κ‖ := norm_le_pi_norm κ ν
  have hg (ν : Fin D) : ‖R.gamma ν‖ ≤ c := Finset.single_le_sum
    (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have hs : ‖R.slash κ‖ ≤ ‖κ‖ * c := calc
    ‖R.slash κ‖ ≤ ∑ ν, ‖κ ν • R.gamma ν‖ := norm_sum_le _ _
    _ ≤ ∑ ν, ‖κ‖ * ‖R.gamma ν‖ := by
      apply Finset.sum_le_sum
      intro ν _
      rw [norm_smul]
      gcongr
      exact hn ν
    _ = _ := by rw [Finset.mul_sum]
  have h₁ : ‖(Complex.I * κ 0) • R.gamma μ‖ ≤ ‖κ‖ * c := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
    gcongr <;> first | exact hn _ | exact hg _
  have h₂ : ‖(if μ = 0 then Complex.I else 0) • R.slash κ‖ ≤ ‖κ‖ * c := by
    by_cases h : μ = 0
    · simpa only [ite_eq_left h, norm_smul, Complex.norm_I, one_mul] using hs
    · simp [h, mul_nonneg (norm_nonneg _) hc]
  have h₃ : ‖κ j • R.gamma μ‖ ≤ ‖κ‖ * c := by
    rw [norm_smul]
    gcongr <;> first | exact hn _ | exact hg _
  have h₄ : ‖(if μ = j then R.slash κ else 0)‖ ≤ ‖κ‖ * c := by
    split_ifs <;> simp [hs, mul_nonneg (norm_nonneg _) hc]
  have hh := (height_add_scaledMomentum D 1 x zero_lt_one).1
  have hκ : ‖κ‖ ≤ aspect κ := by
    norm_num [aspect, κ, hh]
    linarith [norm_nonneg κ]
  calc
    _ ≤ ‖(Complex.I * κ 0) • R.gamma μ - (if μ = 0 then Complex.I else 0) • R.slash κ‖ +
        ‖κ j • R.gamma μ - (if μ = j then R.slash κ else 0)‖ := by
        simpa only [transverseVertex, TrivSqZeroExt.norm_inl, TrivSqZeroExt.norm_inr] using
          (norm_add_le (TrivSqZeroExt.inl ((Complex.I * κ 0) • R.gamma μ -
            (if μ = 0 then Complex.I else 0) • R.slash κ) : Dual A)
            (TrivSqZeroExt.inr (κ j • R.gamma μ - (if μ = j then R.slash κ else 0))))
    _ ≤ 4 * c * ‖κ‖ := by
      linarith [norm_sub_le ((Complex.I * κ 0) • R.gamma μ)
        ((if μ = 0 then Complex.I else 0) • R.slash κ),
        norm_sub_le (κ j • R.gamma μ) (if μ = j then R.slash κ else 0)]
    _ ≤ (4 * c + 1) * aspect κ :=
      mul_le_mul (by linarith) hκ (norm_nonneg _) (by linarith)

/-- The photon ends of a half, and then the external vertex. -/
abbrev wordPoints (w : List Photon) : List (Point 4) :=
    w.map Word.Point.photon ++ [Word.Point.external]

/-- The photons of a half are the crossing ones and the side ones. -/
theorem wordPhotons_wordPoints {Z U : Finset Photon} {f : Fin (Z.card + 2 * U.card) → Photon}
    (hf : f ∈ halfWords Z U) : wordPhotons (wordPoints (List.ofFn f)) = Z ∪ U := by
  ext a
  have h := (Finset.mem_filter.mp hf).2.1
  simpa [wordPhotons, List.mem_map, eq_comm] using (Finset.ext_iff.mp h a)

/-- The photons over a line belong to the word. -/
theorem photonsOver_subset_wordPhotons {w : List (Point 4)} {e : ℕ} :
    photonsOver w e ⊆ wordPhotons w := by
  intro a ha
  have h := (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_of_mem_take (i := e + 1) ?_⟩
  exact List.count_pos_iff.mp (by rw [h]; decide)

/-- The number of lines of a half. -/
theorem lineCount_wordPoints {Z U : Finset Photon} (f : Fin (Z.card + 2 * U.card) → Photon) :
    lineCount (wordPoints (List.ofFn f)) = Z.card + 2 * U.card := by simp [lineCount]

/-- A half has at most nine points. -/
theorem length_wordPoints_le {Z U : Finset Photon} (hZU : Disjoint Z U)
    (f : Fin (Z.card + 2 * U.card) → Photon) : (wordPoints (List.ofFn f)).length ≤ 9 := by
  simp only [List.length_append, List.length_map, List.length_ofFn, List.length_singleton]
  have h := card_photons_le (Z ∪ U)
  rw [Finset.card_union_of_disjoint hZU] at h
  omega

/-- Different photons have different ends. -/
theorem photon_injective : Function.Injective (Word.Point.photon : Photon → Point 4) := by
  intro a b h
  exact Word.Point.photon.inj h

/-- The photons of a half that are not integrated are the crossing ones. -/
theorem outerPhotons_wordPoints {Z U : Finset Photon} (hZU : Disjoint Z U)
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) :
    outerPhotons (wordPoints (List.ofFn f)) U = Z := by
  change wordPhotons (wordPoints (List.ofFn f)) \ U = Z
  rw [wordPhotons_wordPoints hf, Finset.union_sdiff_cancel_right hZU]

/-- Every line of a half has a photon over it, and every crossing photon ends once in the half. -/
theorem halfWord_data {Z U : Finset Photon} (hZU : Disjoint Z U)
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) :
    let w := wordPoints (List.ofFn f)
    (∀ a ∈ outerPhotons w U, w.count (.photon a) = 1) ∧ ∀ e < lineCount w,
        (photonsOver w e).Nonempty := by
  obtain ⟨_, ho, _, hp⟩ := (Finset.mem_filter.mp hf).2
  dsimp only
  constructor
  · rw [outerPhotons_wordPoints hZU hf]
    intro a ha
    rw [List.count_append, List.count_map_of_injective _ _ photon_injective]
    simpa using ho a ha
  · intro e he
    have he' : e + 1 ≤ (List.ofFn f).length := by
      rw [List.length_ofFn]
      exact Nat.succ_le_of_lt (by simpa only [lineCount_wordPoints] using he)
    obtain ⟨a, _, ha⟩ := hp (e + 1) (Nat.zero_lt_succ e) he'
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [List.take_append_of_le_length (by simpa only [List.length_map] using he'), ← List.map_take,
      List.count_map_of_injective _ _ photon_injective, ha]

/-- The photons in a gap of a half are not photons of its word. -/
theorem disjoint_wordPhotons_gap {Z B U : Finset Photon} (hZB : Disjoint Z B)
    {X : Finset Photon} (hX : X ⊆ B \ U) {f : Fin (Z.card + 2 * U.card) → Photon}
    (hf : f ∈ halfWords Z U) : Disjoint (wordPhotons (wordPoints (List.ofFn f))) X := by
  rw [wordPhotons_wordPoints hf]
  refine Finset.disjoint_left.mpr ?_
  intro a ha hx
  obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp (hX hx)
  rcases Finset.mem_union.mp ha with hz | hu
  · exact Finset.disjoint_left.mp hZB hz hb
  · exact hn hu

/-- The photons in one gap are among those to be distributed. -/
theorem gapFilling_subset {n : ℕ} {J : Finset Photon} {X : Fin n → Finset Photon}
    (hX : X ∈ gapFillings n J) (e : Fin n) : X e ⊆ J := by
  rw [← (Finset.mem_filter.mp hX).2.2]
  exact Finset.subset_biUnion_of_mem X (Finset.mem_univ e)

/-- The photons outside `X` leave room in the strip of a line dressed with `X`. -/
theorem card_div_le_stripHeight {J X : Finset Photon} (h : Disjoint J X) : (J.card :
    ℝ) / 16 ≤ stripHeight X := by
  have hcard := card_photons_le (J ∪ X)
  rw [Finset.card_union_of_disjoint h] at hcard
  have h' : (J.card : ℝ) + X.card ≤ 4 := by exact_mod_cast hcard
  unfold stripHeight
  linarith

/-- The largest scale over a line is `τ` at the soft gaps, and one at the others. -/
theorem top_scales {S : Finset Photon} {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    {w : List (Point 4)} {e : ℕ} (he : e < lineCount w) (hc : (photonsOver w e).Nonempty) :
    topScale (softScales S τ) w e = if e ∈ softGaps w S then τ else 1 := by
  have hm : e ∈ softGaps w S ↔ photonsOver w e ⊆ S := by simp [softGaps, he]
  unfold topScale
  by_cases ht : e ∈ softGaps w S
  · rw [ite_eq_left ht]
    obtain ⟨a, ha⟩ := hc
    refine le_antisymm ((Finset.fold_max_le _).mpr ⟨hτ.1.le, ?_⟩)
      ((Finset.le_fold_max _).mpr (Or.inr ⟨a, ha, ?_⟩))
    · intro a ha
      simp [softScales, hm.mp ht ha]
    · simp [softScales, hm.mp ht ha]
  · rw [ite_eq_right ht]
    have hf : ¬ photonsOver w e ⊆ S := fun hs => ht (hm.mpr hs)
    obtain ⟨a, ha, hn⟩ := Finset.not_subset.mp hf
    refine le_antisymm ((Finset.fold_max_le _).mpr ⟨zero_le_one,
        fun a _ => softScales_le_one hτ.2 a⟩)
      ((Finset.le_fold_max _).mpr (Or.inr ⟨a, ha, ?_⟩))
    simp [softScales, hn]

/-- The product of the scales is a power of `τ`, with one factor for every soft photon. -/
theorem prod_softScales (S J : Finset Photon) (τ : ℝ) :
    (∏ a ∈ J, softScales S τ a) = τ ^ (J ∩ S).card := by
  simp only [softScales, Finset.prod_ite, Finset.prod_const_one, mul_one]
  have he : J.filter (· ∈ S) = J ∩ S := by ext a; simp
  simp [he]

/-- The product of the largest scales over the lines is a power of `τ`, with one factor for every
soft line. -/
theorem prod_topScale {S : Finset Photon} {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    {w : List (Point 4)} (hc : ∀ e < lineCount w, (photonsOver w e).Nonempty) :
    (∏ e ∈ Finset.range (lineCount w), topScale (softScales S τ) w e) = τ ^ (softGaps w S).card :=
        by
  calc
    _ = ∏ e ∈ Finset.range (lineCount w), if e ∈ softGaps w S then τ else 1 := by
      apply Finset.prod_congr rfl
      intro e he
      exact top_scales hτ (Finset.mem_range.mp he) (hc e (Finset.mem_range.mp he))
    _ = _ := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have h : (Finset.range (lineCount w)).filter (· ∈ softGaps w S) = softGaps w S := by
        ext e
        exact Finset.mem_filter.trans ⟨And.right, fun he => ⟨(Finset.mem_filter.mp he).1, he⟩⟩
      rw [h]

/-- One constant and one power bound all dressed lines at the times `t`. -/
structure LineBounds (T : LineAlgebra D A) (t : Times) (C : ℝ) (N : ℕ) : Prop where
  /-- The bounds of the lines. -/
  bounded : ∀ U u, u ∈ unitScales → IsLineBounded (dressedLine T t u U) (stripHeight U) 0 C N
  /-- The Lipschitz bounds. -/
  lips : ∀ U u, u ∈ unitScales → IsLineLipschitz (dressedLine T t u U) (stripHeight U) C N
  /-- A factor from the scale of every photon of the dressing. -/
  soft : ∀ U u, u ∈ unitScales → ∀ K, IsInStrip (stripHeight U) K → ∀ a ∈ U,
    ‖dressedLine T t u U K‖ * height K ^ 2 ≤ C * aspect K ^ N * u a
  /-- A line next to `1 + T.external` has no pole. -/
  complement : ∀ U u, u ∈ unitScales → ∀ K, IsInStrip (stripHeight U) K →
    ‖(1 + T.external) * dressedLine T t u U K‖ ≤ C * aspect K ^ N ∧
      ‖dressedLine T t u U K * (1 + T.external)‖ ≤ C * aspect K ^ N

/-- There are finitely many supports, so their line bounds can share constants. -/
theorem lineBounds (T : LineAlgebra D A) (hg : ∀ B, HasDressedLineBounds T B) {t : Times}
    (ht₀ : t ∈ orth Photon) : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ LineBounds T t C N := by
  choose c n h using fun B => hg B t ht₀
  let C := 1 + ∑ B, c B
  let N := ∑ B, n B
  have hcs : ∀ B, 0 ≤ c B := fun B => (h B).1.le
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun B _ => hcs B]
  have hc (B : Finset Photon) : c B ≤ C := by
    dsimp [C]
    linarith [Finset.single_le_sum (fun B _ => hcs B) (Finset.mem_univ B)]
  have hn (B : Finset Photon) : n B ≤ N :=
    Finset.single_le_sum (fun B _ => Nat.zero_le (n B)) (Finset.mem_univ B)
  have hpow (B : Finset Photon) {q : ℝ} (hq : 1 ≤ q) : c B * q ^ n B ≤ C * q ^ N :=
    mul_le_mul (hc B) (pow_le_pow_right₀ hq (hn B)) (pow_nonneg (zero_le_one.trans hq) _)
        (zero_le_one.trans hC)
  have ha {K : Momentum D} {r : ℝ} (hK : IsInStrip r K) : 1 ≤ aspect K := by
    unfold aspect
    linarith [div_nonneg (norm_nonneg K) hK.1.le]
  refine ⟨C, N, hC, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro B u hu
    obtain ⟨hcont, hb⟩ := ((h B).2 u hu).1
    exact ⟨hcont, fun K hK hK' => (hb K hK hK').trans (hpow B (ha hK))⟩
  · intro B u hu K K' hK hK'
    exact (((h B).2 u hu).2.1 K K' hK hK').trans <|
      mul_le_mul_of_nonneg_right (hpow B (one_le_mul_of_one_le_of_one_le (ha hK) (ha hK')))
        (norm_nonneg _)
  · intro B u hu K hK a hba
    exact (((h B).2 u hu).2.2 K hK).1 a hba |>.trans <|
      mul_le_mul_of_nonneg_right (hpow B (ha hK)) (mem_orth.mp hu.2 a).le
  · intro B u hu K hK
    obtain ⟨hl, hr⟩ := (((h B).2 u hu).2.2 K hK).2
    exact ⟨hl.trans (hpow B (ha hK)), hr.trans (hpow B (ha hK))⟩

/-- The bound of a skeleton integral if the gains of its lines pay for the soft photons. -/
private theorem scaled_A1 [CompleteSpace A] (T : LineAlgebra D A) (t : Times) (ht₀ :
    t ∈ orth Photon)
    (M : ℝ) (hM : 1 ≤ M) (N : ℕ) : ∃ (C : ℝ) (N' : ℕ), 0 < C ∧
    ∀ (S Z U : Finset Photon) (τ : ℝ), τ ∈ Ioc (0 : ℝ) 1 → ∀ (x : MomentumSample D), Disjoint Z U →
    ∀ f ∈ halfWords Z U, ∀ (L : ℕ → Momentum D → A) (V : Photon → A) (k : ℕ → ℝ),
      (∀ e < lineCount (wordPoints (List.ofFn f)), 0 ≤ k e ∧
        IsLineBounded (L e) ((wordPhotons (wordPoints (List.ofFn f))).card / 16)
          (topScale (softScales S τ) (wordPoints (List.ofFn f)) e / 16) (M * k e) N) →
      (∏ e ∈ Finset.range (lineCount (wordPoints (List.ofFn f))), k e) *
        τ ^ ((Z ∩ S).card + 2 * (U ∩ S).card) ≤ τ * τ ^ (softGaps (wordPoints (List.ofFn f))
            S).card →
      ‖skeletonIntegral T t (softScales S τ) x U 0 (wordPoints (List.ofFn f)) L V‖ *
        (∏ a ∈ Z, softScales S τ a) ≤ τ * C * aspectWeight Z x N' * ∏ a ∈ Z, ‖V a‖ := by
  obtain ⟨C, N', hC, hbound⟩ := (norm_skeletonIntegral_le T) t ht₀ N
  refine ⟨C * M ^ 8, N', mul_pos hC (pow_pos (zero_lt_one.trans_le hM) _), ?_⟩
  intro S Z U τ hτ x hZU f hf L V k hk hpay
  let w := wordPoints (List.ofFn f)
  let u := softScales S τ
  obtain ⟨honce, hcover⟩ := halfWord_data hZU hf
  have hbounded (e : ℕ) (he : e < lineCount w) : 0 ≤ M * k e ∧
      IsLineBounded (L e) (0 + (wordPhotons w).card / 16) (topScale u w e / 16) (M * k e) N := by
    obtain ⟨hn, hb⟩ := hk e he
    exact ⟨mul_nonneg (zero_le_one.trans hM) hn, by simpa only [zero_add] using hb⟩
  have hraw := ((hbound u (scales_inside hτ) x w U (length_wordPoints_le hZU f) honce hcover
    0 L (fun e => M * k e) V le_rfl hbounded).2 0 (Or.inl rfl)).2.1
  change ‖skeletonIntegral T t u x U 0 w L V‖ ≤ C *
    (aspect (0 : Momentum D) * ∏ a ∈ outerPhotons w U, aspect (scaledMomentum 1 (x a))) ^ N' *
    ((∏ a ∈ U, u a ^ 2) * ∏ a ∈ outerPhotons w U, ‖V a‖) *
    ∏ e ∈ Finset.range (lineCount w), (M * k e) / topScale u w e at hraw
  rw [show aspect (0 : Momentum D) = 1 by simp [aspect], one_mul,
      outerPhotons_wordPoints hZU hf] at hraw
  have hZ : 0 ≤ ∏ a ∈ Z, u a := Finset.prod_nonneg fun a _ => (softScales_pos hτ.1 a).le
  have hgap : lineCount w ≤ 8 := by
    have hh : w.length ≤ 9 := length_wordPoints_le hZU f
    change w.length - 1 ≤ 8
    omega
  have hpow : M ^ lineCount w ≤ M ^ 8 := pow_le_pow_right₀ hM hgap
  have htop : (∏ e ∈ Finset.range (lineCount w), topScale u w e) = τ ^ (softGaps w S).card :=
      prod_topScale hτ hcover
  have hden : 0 < τ ^ (softGaps w S).card := pow_pos hτ.1 _
  have hprod (E : Finset Photon) : (∏ a ∈ E, u a) = τ ^ (E ∩ S).card := prod_softScales S E τ
  have hbudget : ((∏ a ∈ U, u a ^ 2) * ∏ a ∈ Z, u a) *
      (∏ e ∈ Finset.range (lineCount w), k e) / τ ^ (softGaps w S).card ≤ τ := by
    rw [Finset.prod_pow, hprod U, hprod Z, ← pow_mul, mul_comm _ (τ ^ (Z ∩ S).card), ← pow_add]
    apply (div_le_iff₀ hden).mpr
    rw [mul_comm]
    rw [show (U ∩ S).card * 2 = 2 * (U ∩ S).card by omega]
    exact hpay
  have hs : 0 ≤ C * aspectWeight Z x N' * ∏ a ∈ Z, ‖V a‖ := by
    refine mul_nonneg (mul_nonneg hC.le ?_) (Finset.prod_nonneg fun a _ => norm_nonneg _)
    exact pow_nonneg (zero_le_one.trans (one_le_aspectProd x Z)) _
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hraw hZ
    _ = (C * aspectWeight Z x N' * ∏ a ∈ Z, ‖V a‖) * M ^ lineCount w *
        (((∏ a ∈ U, u a ^ 2) * ∏ a ∈ Z, u a) *
          (∏ e ∈ Finset.range (lineCount w), k e) / τ ^ (softGaps w S).card) := by
      rw [Finset.prod_div_distrib, htop, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_range]
      unfold aspectWeight
      ring
    _ ≤ (C * aspectWeight Z x N' * ∏ a ∈ Z, ‖V a‖) * M ^ 8 * τ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hs) hbudget
      · exact div_nonneg (mul_nonneg (mul_nonneg
          (Finset.prod_nonneg fun a _ => sq_nonneg _) hZ)
          (Finset.prod_nonneg fun e he => (hk e (Finset.mem_range.mp he)).1)) hden.le
      · positivity
    _ = _ := by ring

private theorem pay_strict {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {a b : ℕ} (h : a < b) :
    τ ^ b ≤ τ * τ ^ a := by
  rw [← pow_succ']
  exact pow_le_pow_of_le_one hτ.1.le hτ.2 (Nat.succ_le_of_lt h)

private theorem pay_one {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {a b : ℕ} (h : a ≤ b) :
    τ * τ ^ b ≤ τ * τ ^ a :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ.1.le hτ.2 h) hτ.1.le

/-- A dressed line with a soft photon at a hard gap has one factor `τ`. -/
private theorem dressed_bounded (T : LineAlgebra D A) (t : Times) {C : ℝ} (hC : 1 ≤ C) {N : ℕ}
    (hb : LineBounds T t C N) {S X J : Finset Photon} (hJ : Disjoint J X) {τ : ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) 1) {l : ℝ} {g : Bool}
    (hg : g = true → l = 1 ∧ (X ∩ S).Nonempty) :
    IsLineBounded (dressedLine T t (softScales S τ) X) (J.card / 16) (l / 16)
      ((16 * C) * (if g then τ else 1)) N := by
  let u := softScales S τ
  have hu : u ∈ unitScales := scales_inside hτ
  obtain ⟨hcont, hbase⟩ := hb.bounded X u hu
  have hsub : {K : Momentum D | IsInStrip (J.card / 16) K} ⊆ {K | IsInStrip (stripHeight X) K} :=
    fun K hK => ⟨hK.1, hK.2.1.trans (card_div_le_stripHeight hJ), hK.2.2⟩
  refine ⟨hcont.mono hsub, ?_⟩
  intro K hK hl
  have hK' := hsub hK
  have ha : 0 ≤ aspect K ^ N := pow_nonneg
    (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hK.1.le)) _
  cases g with
  | false =>
    simp only [Bool.false_eq_true, ite_false, mul_one]
    exact (hbase K hK' hK.1.le).trans (mul_le_mul_of_nonneg_right (by linarith) ha)
  | true =>
    obtain ⟨rfl, a, ha⟩ := hg rfl
    have hsoft := hb.soft X u hu K hK' a (Finset.mem_inter.mp ha).1
    have he : u a = τ := by simp [u, softScales, (Finset.mem_inter.mp ha).2]
    rw [he] at hsoft
    have hn : 0 ≤ ‖dressedLine T t u X K‖ * height K := mul_nonneg (norm_nonneg _) hK.1.le
    change ‖dressedLine T t u X K‖ * height K ≤ (16 * C * τ) * aspect K ^ N
    calc
      _ = (‖dressedLine T t u X K‖ * height K) * (1 / 16) * 16 := by ring
      _ ≤ (‖dressedLine T t u X K‖ * height K) * height K * 16 := by gcongr
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right hsoft (show (0 : ℝ) ≤ 16 by norm_num)]

/-- The bound with a factor `τ` for the terms with fewer soft gaps, or with a soft photon in a hard
gap. -/
theorem easy_terms [CompleteSpace A] (T : LineAlgebra D A) (t : Times) (ht₀ : t ∈ orth Photon)
    {C : ℝ} (hC : 1 ≤ C) {N : ℕ} (hb : LineBounds T t C N) :
    ∃ (C' : ℝ) (N' : ℕ), 0 < C' ∧ ∀ (S Z B : Finset Photon) (τ : ℝ), τ ∈ Ioc (0 : ℝ) 1 →
      ∀ (x : MomentumSample D), Disjoint Z B → ∀ U ⊆ B, ∀ f ∈ halfWords Z U,
      ∀ X ∈ gapFillings (Z.card + 2 * U.card) (B \ U), ∀ V : Photon → A,
      let w := wordPoints (List.ofFn f)
      IsSkeleton w →
      ((softGaps w S).card < (Z ∩ S).card + 2 * (U ∩ S).card ∨
        ∃ e : Fin (Z.card + 2 * U.card), e.val ∉ softGaps w S ∧ (X e ∩ S).Nonempty) →
      ‖skeletonIntegral T t (softScales S τ) x U 0 w (gapLines T t (softScales S τ) _ X) V‖ *
        (∏ a ∈ Z, softScales S τ a) ≤ τ * C' * aspectWeight Z x N' * ∏ a ∈ Z, ‖V a‖ := by
  obtain ⟨C', N', hC', hA'⟩ := scaled_A1 T t ht₀ (16 * C) (by linarith) N
  refine ⟨C', N', hC', ?_⟩
  intro S Z B τ hτ x hZB U hUB f hf X hX V w hw hcase
  have hZU := hZB.mono_right hUB
  have hwg : lineCount w = Z.card + 2 * U.card := lineCount_wordPoints f
  have hcover := (halfWord_data hZU hf).2
  have hcount := (card_softGaps_le S).2 Z U hZU f hf hw
  have hroom (e : Fin (Z.card + 2 * U.card)) : Disjoint (wordPhotons w) (X e) :=
    disjoint_wordPhotons_gap hZB (gapFilling_subset hX e) hf
  let L := gapLines T t (softScales S τ) _ X
  have hL (e : ℕ) (he : e < lineCount w) (g : Bool)
      (hg : g = true → e ∉ softGaps w S ∧ (X ⟨e, hwg ▸ he⟩ ∩ S).Nonempty) :
      IsLineBounded (L e) ((wordPhotons w).card / 16) (topScale (softScales S τ) w e / 16)
        (16 * C * (if g then τ else 1)) N := by
    have he' : e < Z.card + 2 * U.card := hwg ▸ he
    simp only [L, gapLines, dite_eq_left he']
    apply dressed_bounded T t hC hb (hroom ⟨e, he'⟩) hτ
    intro hg'
    obtain ⟨hn, hs⟩ := hg hg'
    exact ⟨by simp [top_scales hτ he (hcover e he), hn], hs⟩
  rcases hcase with hstrict | ⟨e, hthin, hinter⟩
  · apply hA' S Z U τ hτ x hZU f hf L V (fun _ => 1)
    · intro a ha
      exact ⟨zero_le_one, by simpa using hL a ha false (by simp)⟩
    · simpa using pay_strict hτ hstrict
  · let k (a : ℕ) := if a = e.val then τ else 1
    apply hA' S Z U τ hτ x hZU f hf L V k
    · intro a ha
      by_cases h : a = e.val
      · subst a
        exact ⟨by simpa [k] using hτ.1.le, by simpa [k] using hL e ha true (fun _ => ⟨hthin,
            hinter⟩)⟩
      · exact ⟨by simp [k, h], by simpa [k, h] using hL a ha false (by simp)⟩
    · have he : e.val ∈ Finset.range (lineCount w) :=
        Finset.mem_range.mpr (by rw [hwg]; exact e.isLt)
      have hk : (∏ a ∈ Finset.range (lineCount w), k a) = τ := by
        rw [Finset.prod_eq_single e.val]; · simp [k]
        · intro a _ h; simp [k, h]
        · exact fun h => (h he).elim
      rw [hk]
      exact pay_one hτ hcount

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

end

end

end QED.FourLoop.GroupV.SoftLimit
