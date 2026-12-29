/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.WordValues

/-!
# The integral of a formal sum with other photons open

* `contractPhotons` integrates over the photons of a set. The other photons keep their momenta and
  indices.
* `evalWord` and `evalGap` are linear on formal sums of words, without and with the outer lines.
* `evalWord_proper`: the proper sum gives the proper self-energy at the shifted momentum.
* `evalGap_string`: a string gives the dressed line at the shifted momentum.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- A polarization index for every photon. -/
abbrev Polarizations (D : ℕ) := Photon → Fin D

/-- A function of the momenta and of the polarization indices of all photons. -/
abbrev SampleKernel (D : ℕ) (A : Type) := MomentumSample D → Polarizations D → A

/-- The values of `x`, with those at the photons of `U` replaced by `y`. -/
def mergeSample {E : Type} (U : Finset Photon) (x : Photon → E) (y : U → E) : Photon → E :=
  fun i => if h : i ∈ U then y ⟨i,h⟩ else x i

private theorem merge_empty {E : Type} (x : Photon → E) (y : (∅ : Finset Photon) → E) :
    mergeSample ∅ x y = x := by
  funext i
  simp [mergeSample]

private theorem merge_union {E : Type} {U V : Finset Photon} (h : Disjoint U V) (x : Photon → E)
    (y : U → E) (z : V → E) :
    mergeSample (U ∪ V) x (Equiv.piFinsetUnion (fun _ => E) h (y,z)) =
        mergeSample V (mergeSample U x y) z := by
  funext i
  by_cases hi : i ∈ U
  · have hv : i ∉ V := fun hv => Finset.disjoint_left.mp h hi hv
    simp [mergeSample, hi, hv, Equiv.piFinsetUnion_left]
  · by_cases hv : i ∈ V
    · simp [mergeSample, hi, hv, Equiv.piFinsetUnion_right]
    · simp [mergeSample, hi, hv]

omit [NeZero D] in
private theorem continuous_merge (U : Finset Photon) (x : MomentumSample D) :
    Continuous (mergeSample U x : (U → Fin D → ℝ) → MomentumSample D) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ U
  · simpa [mergeSample, hi] using
      (continuous_apply (⟨i,hi⟩ : U) :
        Continuous (fun y : U → Fin D → ℝ => y ⟨i,hi⟩))
  · simpa [mergeSample, hi] using
      (continuous_const : Continuous (fun _ : U → Fin D → ℝ => x i))

/-- The integral over the momenta of the photons of `U`, with their densities, of the sum over
their polarization indices. -/
def contractPhotons (t u : Times) (U : Finset Photon) (F : SampleKernel D A) : SampleKernel D A :=
  fun x r => ∫ y : U → Fin D → ℝ, photonWeight t u U y • ∑ s : U → Fin D,
      F (mergeSample U x y) (mergeSample U r s)

/-- The integral over no photons is the function itself. -/
theorem contractPhotons_empty [CompleteSpace A] (t u : Times) (F : SampleKernel D A) :
    contractPhotons t u ∅ F = F := by
  funext x r
  simp only [contractPhotons, photonWeight, Fintype.prod_empty, one_smul, merge_empty]
  rw [Measure.volume_pi_eq_dirac]
  simp

/-- A power of the aspect ratio of the momentum of one photon at scale one. -/
def momentWeight (N : ℕ) (x : Fin D → ℝ) : ℝ := aspect (scaledMomentum 1 x) ^ N

private theorem moment_ge (N : ℕ) (x : Fin D → ℝ) : 1 ≤ momentWeight N x := by
  have hh : height (scaledMomentum 1 x) = 1 / 16 := by
    simp [height, scaledMomentum, Complex.add_im]
  apply one_le_pow₀
  rw [aspect, hh]
  linarith [div_nonneg (norm_nonneg (scaledMomentum 1 x)) (by norm_num : (0 : ℝ) ≤ 1 / 16)]

/-- The function is continuous in the momenta and bounded by a constant times a product of powers
of aspect ratios. -/
def IsModerate (F : SampleKernel D A) : Prop :=
  (∀ r, Continuous (fun x => F x r)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x r, ‖F x r‖ ≤ C * ∏ i : Photon, momentWeight N (x i)

omit [NormedAlgebra ℂ A] in
/-- A function of the indices alone is moderate. -/
theorem isModerate_const (g : Polarizations D → A) : IsModerate (fun _ r => g r) := by
  refine ⟨fun _ => continuous_const, ∑ r, ‖g r‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _),
    0, fun x r => ?_⟩
  simpa [momentWeight] using
    (Finset.single_le_sum (f := fun r => ‖g r‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ r))

omit [NormedAlgebra ℂ A] in
/-- A product of moderate functions is moderate. -/
theorem isModerate_mul {F G : SampleKernel D A} (hF : IsModerate F) (hG : IsModerate G) :
    IsModerate (fun x r => F x r * G x r) := by
  obtain ⟨c, hc, m, hm⟩ := hF.2
  obtain ⟨d, hd, n, hn⟩ := hG.2
  refine ⟨fun r => (hF.1 r).mul (hG.1 r), c*d, mul_nonneg hc hd, m+n, fun x r => ?_⟩
  calc
    ‖F x r * G x r‖ ≤ ‖F x r‖ * ‖G x r‖ := norm_mul_le _ _
    _ ≤ (c * ∏ i : Photon, momentWeight m (x i)) * (d * ∏ i : Photon, momentWeight n (x i)) :=
      mul_le_mul (hm x r) (hn x r) (norm_nonneg _) ((norm_nonneg _).trans (hm x r))
    _ = _ := by simp only [momentWeight, pow_add, Finset.prod_mul_distrib]; ring

/-- A photon with a scale in `(0, 1]` and a positive time is admissible. -/
theorem isAdmissible_photon {t u : Times} (ht' : t ∈ orth Photon) (hu : u ∈ unitScales) (i :
    Photon) :
    (⟨u i, t i⟩ : ScaledPhoton).IsAdmissible :=
  ⟨hu.2 i (Set.mem_univ i), (hu.1 i).2, ht' i (Set.mem_univ i)⟩

/-- Separate the moment bound into the fixed coordinates and the integrated coordinates. -/
private theorem moment_merge (U : Finset Photon) (x : MomentumSample D) (y : U → Fin D → ℝ) (N :
    ℕ) :
    (∏ i : Photon, momentWeight N (mergeSample U x y i)) ≤
      (∏ i : Photon, momentWeight N (x i)) * ∏ i : U, momentWeight N (y i) := by
  let p : Photon → ℝ := fun i => if h : i ∈ U then momentWeight N (y ⟨i,h⟩) else 1
  have hprod : (∏ i : Photon, p i) = ∏ i : U, momentWeight N (y i) := by
    rw [← Finset.prod_subset (Finset.subset_univ U) (fun i _ hi => by simp [p, hi])]
    rw [← Finset.prod_attach]
    change (∏ i : U, p i) = _
    simp [p]
  rw [← hprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun i _ => zero_le_one.trans (moment_ge N _)
  · intro i _
    by_cases hi : i ∈ U
    · simp only [mergeSample, hi, dite_true, p]
      simpa using mul_le_mul_of_nonneg_right (moment_ge N (x i))
        (zero_le_one.trans (moment_ge N (y ⟨i,hi⟩)))
    · simp [mergeSample, p, hi]

/-- The integrand is integrable for every choice of the polarization indices. -/
private theorem integrable_weighted {t u : Times} (ht' : t ∈ orth Photon) (hu : u ∈ unitScales)
    {F : SampleKernel D A} (hF : IsModerate F) (U : Finset Photon) (x : MomentumSample D) (r :
        Polarizations D) (s : U → Fin D) :
    Integrable (fun y : U → Fin D → ℝ => photonWeight t u U y • F (mergeSample U x y) (mergeSample
        U r s)) := by
  obtain ⟨C, hC, N, hN⟩ := hF.2
  let p : U → (Fin D → ℝ) → ℝ := fun i z => ‖photonDensity ⟨u i, t i⟩ z‖ * momentWeight N z
  have hp (i : U) : Integrable (p i) := by
    have hb := integrable_photonDensity_mul_aspect_pow D ⟨u i, t i⟩ (isAdmissible_photon ht' hu i)
    simpa only [p, momentWeight, hb.2.1, mul_assoc] using (hb.2.2 N).const_mul (u i ^ 2)
  have hprod : Integrable (fun y : U → Fin D → ℝ => ∏ i, p i (y i)) :=
    Integrable.fintype_prod hp
  refine (hprod.const_mul (C * ∏ i : Photon, momentWeight N (x i))).mono' ?_ ?_
  · have hw : Continuous (photonWeight (D := D) t u U) := by
      unfold photonWeight
      exact continuous_finsetProd _ fun i _ =>
        (integrable_photonDensity_mul_aspect_pow D _ (isAdmissible_photon ht' hu i)).1.comp
            (continuous_apply i)
    have hf : Continuous (fun y : U → Fin D → ℝ => F (mergeSample U x y) (mergeSample U r s)) :=
      (hF.1 (mergeSample U r s)).comp (continuous_merge U x)
    exact (hw.smul hf).aestronglyMeasurable
  · filter_upwards [] with y
    have hw : 0 ≤ ‖photonWeight t u U y‖ := norm_nonneg _
    rw [norm_smul]
    calc
      _ ≤ ‖photonWeight t u U y‖ * (C * ∏ i : Photon, momentWeight N (mergeSample U x y i)) :=
        mul_le_mul_of_nonneg_left (hN _ _) hw
      _ ≤ ‖photonWeight t u U y‖ * (C * ((∏ i : Photon, momentWeight N (x i)) * ∏ i : U,
          momentWeight N (y i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (moment_merge U x y N) hC) hw
      _ = _ := by simp only [photonWeight, norm_prod, p, Finset.prod_mul_distrib]; ring

/-- The integrand of `contractPhotons` is integrable for a moderate function. -/
theorem integrable_contractPhotons {t u : Times} (ht' : t ∈ orth Photon) (hu : u ∈ unitScales)
    {F : SampleKernel D A} (hF : IsModerate F) (U : Finset Photon) (x : MomentumSample D) (r :
        Polarizations D) :
    Integrable (fun y : U → Fin D → ℝ =>
      photonWeight t u U y • ∑ s : U → Fin D, F (mergeSample U x y) (mergeSample U r s)) := by
  simp only [Finset.smul_sum]
  exact integrable_finsetSum _ fun s _ => integrable_weighted ht' hu hF U x r s

private theorem weight_union {U V : Finset Photon} (h : Disjoint U V) (t u : Times)
    (y : U → Fin D → ℝ) (z : V → Fin D → ℝ) :
    photonWeight t u (U ∪ V) (Equiv.piFinsetUnion (fun _ => Fin D → ℝ) h (y,z)) =
      photonWeight t u U y * photonWeight t u V z := by
  let e := Equiv.Finset.union U V h
  let f : (U ∪ V : Finset Photon) → ℂ := fun i =>
    photonDensity ⟨u i, t i⟩ (Equiv.piFinsetUnion (fun _ => Fin D → ℝ) h (y,z) i)
  change (∏ i, f i) = _
  calc
    (∏ i, f i) = ∏ j, f (e j) := (e.prod_comp f).symm
    _ = (∏ i : U, f (e (.inl i))) * ∏ i : V, f (e (.inr i)) :=
      Fintype.prod_sum_type (fun j => f (e j))
    _ = _ := by
      unfold photonWeight
      refine congrArg₂ (· * ·) ?_ ?_
      · apply Finset.prod_congr rfl
        intro i _
        change photonDensity ⟨u i, t i⟩ (Equiv.piFinsetUnion (fun _ => Fin D → ℝ) h (y,z)
          ⟨i, Finset.mem_union_left _ i.property⟩) = _
        rw [Equiv.piFinsetUnion_left _ h i.property]
      · apply Finset.prod_congr rfl
        intro i _
        change photonDensity ⟨u i, t i⟩ (Equiv.piFinsetUnion (fun _ => Fin D → ℝ) h (y,z)
          ⟨i, Finset.mem_union_right _ i.property⟩) = _
        rw [Equiv.piFinsetUnion_right _ h i.property]

/-- The integrand over two sets of photons, with the sum over their polarization indices. -/
private def jointKernel (t u : Times) (U V : Finset Photon) (F : SampleKernel D A) (x :
    MomentumSample D) (r : Polarizations D)
    (p : (U → Fin D → ℝ) × (V → Fin D → ℝ)) : A :=
  (photonWeight t u U p.1 * photonWeight t u V p.2) •
    ∑ s : U → Fin D, ∑ q : V → Fin D,
      F (mergeSample V (mergeSample U x p.1) p.2) (mergeSample V (mergeSample U r s) q)

private theorem joint_comp {U V : Finset Photon} (h : Disjoint U V) (t u : Times) (F :
    SampleKernel D A)
    (x : MomentumSample D) (r : Polarizations D) (p : (U → Fin D → ℝ) × (V → Fin D → ℝ)) :
    photonWeight t u (U ∪ V) (Equiv.piFinsetUnion (fun _ => Fin D → ℝ) h p) •
      (∑ q : (U ∪ V : Finset Photon) → Fin D,
        F (mergeSample (U ∪ V) x (Equiv.piFinsetUnion (fun _ => Fin D → ℝ) h p))
          (mergeSample (U ∪ V) r q)) = jointKernel t u U V F x r p := by
  rcases p with ⟨y,z⟩
  unfold jointKernel
  rw [weight_union h]
  simp only [merge_union h x y z]
  congr 1
  let f : (U → Fin D) × (V → Fin D) → A := fun p =>
    F (mergeSample V (mergeSample U x y) z) (mergeSample V (mergeSample U r p.1) p.2)
  rw [← Fintype.sum_prod_type f]
  let e := Equiv.piFinsetUnion (fun _ => Fin D) h
  exact Fintype.sum_equiv e.symm _ f fun q => by
    have he := merge_union h r (e.symm q).1 (e.symm q).2
    change mergeSample (U ∪ V) r (e (e.symm q)) = _ at he
    rw [e.apply_symm_apply] at he
    exact congrArg (F (mergeSample V (mergeSample U x y) z)) he

/-- Integrating over the second support leaves an integrable function of the first. -/
private theorem joint_slice {t u : Times} (ht' : t ∈ orth Photon) (hu : u ∈ unitScales)
    {F : SampleKernel D A} (hF : IsModerate F) (U V : Finset Photon) (x : MomentumSample D) (r :
        Polarizations D)
    (y : U → Fin D → ℝ) :
    (∫ z, jointKernel t u U V F x r (y,z)) =
      photonWeight t u U y • ∑ s : U → Fin D, contractPhotons t u V F (mergeSample U x y)
          (mergeSample U r s) := by
  simp only [jointKernel, contractPhotons, ← smul_smul, integral_smul]
  congr 1
  simp only [Finset.smul_sum]
  rw [integral_finsetSum]
  intro s _
  simpa only [Finset.smul_sum] using integrable_contractPhotons ht' hu hF V (mergeSample U x y)
      (mergeSample U r s)

/-- The integral over two disjoint sets of photons is an iterated integral, and the outer integrand
is integrable. -/
theorem contractPhotons_union {t u : Times} (ht' : t ∈ orth Photon) (hu : u ∈ unitScales)
    {F : SampleKernel D A} (hF : IsModerate F) {U V : Finset Photon} (h : Disjoint U V) (x :
        MomentumSample D) (r : Polarizations D) :
    contractPhotons t u (U ∪ V) F x r = contractPhotons t u U (contractPhotons t u V F) x r ∧
    Integrable (fun y : U → Fin D → ℝ =>
      photonWeight t u U y • ∑ s : U → Fin D, contractPhotons t u V F (mergeSample U x y)
          (mergeSample U r s)) := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ => Fin D → ℝ) h
  have he : MeasurePreserving e (volume.prod volume) volume := volume_preserving_piFinsetUnion _ h
  have hi := (he.integrable_comp_emb e.measurableEmbedding).2
    (integrable_contractPhotons ht' hu hF (U ∪ V) x r)
  have hj : Integrable (jointKernel t u U V F x r) (volume.prod volume) := by
    refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
    exact joint_comp h t u F x r p
  constructor
  · calc
      _ = ∫ p, jointKernel t u U V F x r p ∂(volume.prod volume) := by
        rw [contractPhotons, ← he.integral_comp']
        exact integral_congr_ae (Filter.Eventually.of_forall fun p => joint_comp h t u F x r p)
      _ = _ := by rw [integral_prod _ hj]; simp_rw [joint_slice ht' hu hF]; rfl
  · simpa only [joint_slice ht' hu hF] using hj.integral_prod_left

/-- The function depends only on the momenta and the indices of the photons of `U`. -/
def DependsOn (U : Finset Photon) (F : SampleKernel D A) : Prop :=
  ∀ x r x' r', (∀ i ∈ U, x i = x' i) → (∀ i ∈ U, r i = r' i) → F x r = F x' r'

omit [NeZero D] [NormedRing A] [NormedAlgebra ℂ A] in
/-- A larger set of photons. -/
private theorem dependsOn_mono {U V : Finset Photon} {F : SampleKernel D A} (h : U ⊆ V)
    (hF : DependsOn U F) : DependsOn V F :=
  fun x r x' r' hx hr => hF x r x' r' (fun i hi => hx i (h hi)) (fun i hi => hr i (h hi))

omit [NeZero D] [NormedAlgebra ℂ A] in
/-- A product depends only on the photons on which its factors depend. -/
theorem dependsOn_mul {U : Finset Photon} {F G : SampleKernel D A} (hF : DependsOn U F)
    (hG : DependsOn U G) : DependsOn U (fun x r => F x r * G x r) := by
  intro x r x' r' hx hr
  exact congrArg₂ (· * ·) (hF x r x' r' hx hr) (hG x r x' r' hx hr)

omit [NeZero D] [NormedRing A] [NormedAlgebra ℂ A] in
/-- The values at other photons do not matter. -/
theorem dependsOn_mergeSample {U V : Finset Photon} {F : SampleKernel D A} (hF : DependsOn U F)
    (h : Disjoint U V) (x : MomentumSample D) (r : Polarizations D) (y : V → Fin D → ℝ) (s : V →
        Fin D) :
    F (mergeSample V x y) (mergeSample V r s) = F x r := by
  apply hF <;> intro i hi <;> simp [mergeSample, fun hv => Finset.disjoint_left.mp h hi hv]

private theorem depends_contractU {U : Finset Photon} {F : SampleKernel D A} (t u : Times) (V :
    Finset Photon)
    (hF : DependsOn U F) : DependsOn U (contractPhotons t u V F) := by
  intro x r x' r' hx hr
  unfold contractPhotons
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply hF <;> intro i hi <;> by_cases hv : i ∈ V <;> simp [mergeSample, hv, hx i hi, hr i hi]

/-- A factor independent of the integrated coordinates passes through the contraction. -/
private theorem contractU_left {t u : Times} (ht' : t ∈ orth Photon) (hu : u ∈ unitScales)
    {F G : SampleKernel D A} (hG : IsModerate G) {U V : Finset Photon} (hF : DependsOn V F) (h :
        Disjoint V U)
    (x : MomentumSample D) (r : Polarizations D) :
    contractPhotons t u U (fun x r => F x r * G x r) x r = F x r * contractPhotons t u U G x r := by
  unfold contractPhotons
  simp_rw [dependsOn_mergeSample hF h, ← Finset.mul_sum, ← mul_smul_comm]
  exact integral_const_mul_of_integrable (integrable_contractPhotons ht' hu hG U x r)

/-- A right factor that does not depend on the integrated photons comes out of the integral. -/
theorem contractPhotons_mul_right {t u : Times} (ht' : t ∈ orth Photon) (hu : u ∈ unitScales)
    {F G : SampleKernel D A} (hF : IsModerate F) {U V : Finset Photon} (hG : DependsOn V G) (h :
        Disjoint V U)
    (x : MomentumSample D) (r : Polarizations D) :
    contractPhotons t u U (fun x r => F x r * G x r) x r = contractPhotons t u U F x r * G x r := by
  unfold contractPhotons
  simp_rw [dependsOn_mergeSample hG h, ← Finset.sum_mul, ← smul_mul_assoc]
  exact integral_mul_const_of_integrable (integrable_contractPhotons ht' hu hF U x r)

/-- The integral of a product over two disjoint sets of photons is the product of the integrals if
each factor depends on its own set only. -/
theorem contractPhotons_mul {t u : Times} (ht' : t ∈ orth Photon) (hu : u ∈ unitScales)
    {F G : SampleKernel D A} (hF : IsModerate F) (hG : IsModerate G) {U V P Q : Finset Photon} (h :
        Disjoint U V)
    (hFP : DependsOn P F) (hGQ : DependsOn Q G) (hPV : Disjoint P V) (hQU : Disjoint Q U)
    (x : MomentumSample D) (r : Polarizations D) :
    contractPhotons t u (U ∪ V) (fun x r => F x r * G x r) x r =
      contractPhotons t u U F x r * contractPhotons t u V G x r := by
  rw [(contractPhotons_union ht' hu (isModerate_mul hF hG) h x r).1]
  have heq : contractPhotons t u V (fun x r => F x r * G x r) =
      fun x r => F x r * contractPhotons t u V G x r := by
    funext x r
    exact contractU_left ht' hu hG hFP hPV x r
  rw [heq]
  exact contractPhotons_mul_right ht' hu hF (depends_contractU t u V hGQ) hQU x r

/-- The photons open after the word `v`, if those of `S` are open before it. -/
def openPhotons (S : Finset Photon) (v : List (Point 4)) : Finset Photon :=
  Finset.univ.filter fun i => ((if i ∈ S then 1 else 0) + v.count (.photon i)) % 2 = 1

/-- A photon is open after a word if its ends and its first state add up to an odd number. -/
private theorem mem_openPhotons {S : Finset Photon} {v : List (Point 4)} {i : Photon} :
    i ∈ openPhotons S v ↔ ((if i ∈ S then 1 else 0) + v.count (.photon i)) % 2 = 1 := by
  simp [openPhotons]

private theorem incoming_append (S : Finset Photon) (v w : List (Point 4)) :
    openPhotons S (v ++ w) = openPhotons (openPhotons S v) w := by
  ext i
  simp only [mem_openPhotons, List.count_append]
  split <;> rename_i hi <;> split <;> omega

/-- The open photons are open before the word or belong to it. -/
theorem openPhotons_subset (S : Finset Photon) (v : List (Point 4)) :
    openPhotons S v ⊆ S ∪ wordPhotons v := by
  intro i hi
  by_contra hn
  simp only [Finset.mem_union, not_or, mem_wordPhotons] at hn
  simp [mem_openPhotons, hn.1, List.count_eq_zero.2 hn.2] at hi

/-- A word with every photon an even number of times leaves the open photons as they are. -/
theorem openPhotons_eq_self (S : Finset Photon) {v : List (Point 4)} (h : ∀ i : Photon,
    v.count (.photon i) % 2 = 0) :
    openPhotons S v = S := by
  ext i
  simp only [mem_openPhotons]
  rw [Nat.add_mod, h i]
  by_cases hi : i ∈ S <;> simp [hi]

private theorem openPhotons_of_disjoint {S : Finset Photon} {v : List (Point 4)} (h :
    Disjoint S (wordPhotons v)) :
    openPhotons S v = S ∪ openPhotons ∅ v := by
  ext i
  simp only [Finset.mem_union, mem_openPhotons, Finset.notMem_empty, ite_false, zero_add]
  by_cases hi : i ∈ S
  · have hn := List.count_eq_zero.2 (fun hm => Finset.disjoint_left.mp h hi (mem_wordPhotons.2 hm))
    simp [hi, hn]
  · simp [hi]

/-- The photons open after the first points of a word are those over the next line, if each photon
ends at most twice. -/
theorem openPhotons_take {v : List (Point 4)} (h : ∀ i : Photon, v.count (.photon i) ≤ 2) (e : ℕ) :
    openPhotons ∅ (v.take (e+1)) = photonsOver v e := by
  ext i
  have hh := (List.take_sublist (e+1) v).count_le (Word.Point.photon i)
  simp only [mem_openPhotons, photonsOver, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, ite_false, zero_add]
  have := h i
  omega

/-- The photons over a line belong to the word. -/
theorem photonsOver_subset (v : List (Point 4)) (e : ℕ) : photonsOver v e ⊆ wordPhotons v := by
  intro i hi
  apply mem_wordPhotons.2
  have hc : (v.take (e+1)).count (Word.Point.photon i) = 1 := (Finset.mem_filter.1 hi).2
  exact (List.take_sublist (e+1) v).subset (List.count_pos_iff.1 (by omega))

/-- The matrix product of a word, with a line between any two neighbouring points; line `e` is `L
e`. -/
def wordChain (L : ℕ → Finset Photon → A) (G : Point 4 → A) (S : Finset Photon) : List (Point 4) → A
  | [] => 1
  | [p] => G p
  | p :: q :: ps =>
    let S' := openPhotons S [p]
    wordChain (fun e => L (e+1)) G S' (q :: ps) * L 0 S' * G p

omit [NormedAlgebra ℂ A] in
/-- The first point of a word and the line after it stand on the right. -/
theorem wordMatrix_cons (p q : Point 4) (ps : List (Point 4)) (L : ℕ → A) (G : Point 4 → A) :
    Word.wordMatrix (p :: q :: ps) L G = Word.wordMatrix (q :: ps) (fun e => L (e+1)) G * L 0 * G p
        := by
  let f : Fin (p::q::ps : List (Point 4)).length → A := fun k =>
    (if k.val < lineCount (p::q::ps) then L k.val else 1) * G ((p::q::ps : List (Point 4)).get k)
  let g : Fin (q::ps : List (Point 4)).length → A := fun k =>
    (if k.val < lineCount (q::ps) then L (k.val+1) else 1) * G ((q::ps : List (Point 4)).get k)
  have ha : lineCount (p::q::ps) = lineCount (q::ps) + 1 := by simp [lineCount]
  have htail : (fun k : Fin (q::ps : List (Point 4)).length => f k.succ) = g := by
    funext k
    have htest : k.val + 1 < lineCount (p::q::ps) ↔ k.val < lineCount (q::ps) := by omega
    simp only [f, g, Fin.val_succ, htest]
    rfl
  have hhead : f 0 = L 0 * G p := by
    have hp : 0 < lineCount (p::q::ps) := by omega
    simp only [f, Fin.val_zero, hp, ite_true, List.get_cons_zero]
  change (List.ofFn f).reverse.prod = (List.ofFn g).reverse.prod * L 0 * G p
  rw [List.ofFn_succ, htail, hhead, List.reverse_cons, List.prod_append]
  simp [mul_assoc]

omit [NormedAlgebra ℂ A] in
/-- The recursive matrix product is the matrix product of the word. -/
theorem wordChain_eq_wordMatrix (L : ℕ → Finset Photon → A) (G : Point 4 → A) (S :
    Finset Photon) (v : List (Point 4)) :
    wordChain L G S v = Word.wordMatrix v (fun e => L e (openPhotons S (v.take (e+1)))) G := by
  induction v generalizing S L with
  | nil => simp [wordChain, Word.wordMatrix]
  | cons p v ih =>
    cases v with
    | nil => simp [wordChain, Word.wordMatrix, List.ofFn_succ, lineCount]
    | cons q ps =>
      rw [wordChain, wordMatrix_cons, ih]
      have hl : (fun e => L (e+1) (openPhotons (openPhotons S [p]) ((q::ps).take (e+1)))) =
          (fun e => L (e+1) (openPhotons S ((p::q::ps).take (e+1+1)))) := by
        funext e
        rw [← incoming_append]
        rfl
      rw [hl]
      rfl

/-- The matrix product of a word with the same line at every place. -/
abbrev bareWord (L : Finset Photon → A) (G : Point 4 → A) (S : Finset Photon) (v :
    List (Point 4)) : A :=
  wordChain (fun _ => L) G S v

/-- The matrix product of a word with its two outer lines, and one line if the word is empty. -/
def wordWithLines (L : Finset Photon → A) (G : Point 4 → A) (S : Finset Photon) (v :
    List (Point 4)) : A :=
  if v = [] then L S else L (openPhotons S v) * bareWord L G S v * L S

omit [NormedAlgebra ℂ A] in
private theorem bare_append (L : Finset Photon → A) (G : Point 4 → A) (S : Finset Photon) {v w :
    List (Point 4)}
    (hv : v ≠ []) (hw : w ≠ []) :
    bareWord L G S (v ++ w) =
      bareWord L G (openPhotons S v) w * L (openPhotons S v) * bareWord L G S v := by
  induction v generalizing S with
  | nil => contradiction
  | cons p v ih =>
    cases v with
    | nil =>
      obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil hw
      rfl
    | cons q qs =>
      let S' := openPhotons S [p]
      have he : openPhotons S (p :: q :: qs) = openPhotons S' (q :: qs) :=
        incoming_append S [p] (q::qs)
      change bareWord L G S' ((q::qs) ++ w) * L S' * G p =
        bareWord L G (openPhotons S (p::q::qs)) w * L (openPhotons S (p::q::qs)) *
          (bareWord L G S' (q::qs) * L S' * G p)
      rw [ih _ (List.cons_ne_nil _ _), he]
      simp [mul_assoc]

omit [NormedAlgebra ℂ A] in
/-- Concatenating closed insertions preserves the momentum at their junction. -/
private theorem gap_append (L : Finset Photon → A) (G : Point 4 → A) {S : Finset Photon} {v w :
    List (Point 4)}
    (hv : openPhotons S v = S) (hw : openPhotons S w = S) (hn : w ≠ []) :
    wordWithLines L G S (v ++ w) = L S * bareWord L G S w * wordWithLines L G S v := by
  by_cases hz : v = []
  · subst v
    simp [wordWithLines, hn, hw]
  · have ha : v ++ w ≠ [] := fun he => hz (List.append_eq_nil_iff.1 he).1
    rw [wordWithLines, ite_eq_right ha, incoming_append, hv, hw, bare_append L G S hz hn, hv,
        wordWithLines, ite_eq_right hz, hv]
    simp [mul_assoc]

omit [NormedAlgebra ℂ A] in
/-- Traversing an endpoint and a closed insertion before a nonempty suffix. -/
theorem bare_cons_gap (L : Finset Photon → A) (G : Point 4 → A) {S : Finset Photon} (p :
    Point 4) {v w : List (Point 4)}
    (hv : openPhotons (openPhotons S [p]) v = openPhotons S [p]) (hw : w ≠ []) :
    bareWord L G S (p :: (v ++ w)) =
      bareWord L G (openPhotons S [p]) w * wordWithLines L G (openPhotons S [p]) v * G p := by
  obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil hw
  cases v with
  | nil => simp [wordWithLines, wordChain]
  | cons a as =>
    simp only [List.cons_append, wordChain]
    have ha : bareWord L G (openPhotons S [p]) ((a::as) ++ q::qs) =
        bareWord L G (openPhotons S [p]) (q::qs) * L (openPhotons S [p]) *
          bareWord L G (openPhotons S [p]) (a::as) := by
      rw [bare_append L G _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), hv]
    change bareWord L G (openPhotons S [p]) ((a::as) ++ q::qs) * L (openPhotons S [p]) * G p = _
    rw [ha, wordWithLines, ite_eq_right (List.cons_ne_nil _ _), hv]
    simp [mul_assoc]

/-- The momentum `K` plus the momenta of the photons of `S`. -/
def sampleMomentum (u : Times) (K : Momentum D) (S : Finset Photon) (x : MomentumSample D) :
    Momentum D :=
  K + ∑ i ∈ S, scaledMomentum (u i) (x i)

/-- The shift by two disjoint sets of photons. -/
private theorem sampleMomentum_union (u : Times) (K : Momentum D) {S U : Finset Photon} (h :
    Disjoint S U)
    (x : MomentumSample D) :
    sampleMomentum u K (S ∪ U) x = sampleMomentum u (sampleMomentum u K S x) U x := by
  simp [sampleMomentum, Finset.sum_union h, add_assoc]

private theorem mom_continuous (u : ℝ) : Continuous (scaledMomentum (D := D) u) := by
  unfold scaledMomentum
  apply continuous_pi
  intro i
  exact continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_apply i)).add
      continuous_const)

/-- The shifted momentum is continuous in the momenta of the photons. -/
theorem continuous_sampleMomentum (u : Times) (K : Momentum D) (S : Finset Photon) :
    Continuous (sampleMomentum u K S) :=
  continuous_const.add (continuous_finsetSum _ fun i _ => (mom_continuous (u i)).comp
      (continuous_apply i))

/-- Adding a finite set of active photons preserves the strip and multiplies aspect bounds. -/
private theorem shift_bounds {u : Times} (hu : u ∈ unitScales) {K : Momentum D}
    (hK : IsInStripOrZero (1/4) K) (S : Finset Photon) (x : MomentumSample D) :
    let b := ∑ i ∈ S, u i / 16
    IsInStripOrZero (1/4 + b) (sampleMomentum u K S x) ∧
    (S.Nonempty → IsInStrip (1/4 + b) (sampleMomentum u K S x)) ∧
    height (sampleMomentum u K S x) = height K + b ∧
    aspect (sampleMomentum u K S x) ≤ aspect K * ∏ i ∈ S, momentWeight 1 (x i) := by
  induction S using Finset.induction_on with
  | empty => simpa [sampleMomentum] using hK
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs : 0 ≤ ∑ j ∈ S, u j / 16 :=
      Finset.sum_nonneg fun j _ => div_nonneg (hu.2 j (Set.mem_univ j)).le (by norm_num)
    have hk := (height_add_scaledMomentum D (u i) (x i) (hu.2 i (Set.mem_univ i))).2.2.2
      (1/4 + ∑ j ∈ S, u j / 16) (sampleMomentum u K S x) (add_nonneg (by norm_num) hs) (ih.1)
    have he : sampleMomentum u K (insert i S) x = sampleMomentum u K S x +
        scaledMomentum (u i) (x i) := by
      simp [sampleMomentum, Finset.sum_insert hi, add_left_comm, add_comm]
    rw [he]
    have hstrip : IsInStrip (1/4 + (u i / 16 + ∑ j ∈ S, u j / 16))
        (sampleMomentum u K S x + scaledMomentum (u i) (x i)) := by
      convert hk.2.2.1 using 1
      ring
    refine ⟨Or.inr hstrip, fun _ => hstrip, ?_, ?_⟩
    · rw [hk.2.2.2.1, ih.2.2.1]
      ring
    · refine hk.2.2.2.2.trans ?_
      have hp := ih.2.2.2
      have ha : 0 ≤ aspect (scaledMomentum 1 (x i)) := by
        simpa [momentWeight] using zero_le_one.trans (moment_ge 1 (x i))
      simpa [momentWeight, mul_left_comm, mul_comm,
          mul_assoc] using mul_le_mul_of_nonneg_right hp ha

private theorem strip_shift {u : Times} (hu : u ∈ unitScales) {K : Momentum D}
    (hK : IsInStripOrZero (1/4) K) {S : Finset Photon} (hS : S.Nonempty) (x : MomentumSample D) :
    IsInStrip 1 (sampleMomentum u K S x) := by
  have h := (shift_bounds hu hK S x).2.1 hS
  have hb : ∑ i ∈ S, u i / 16 ≤ (S.card : ℝ) * (1/16) := by
    calc
      _ ≤ ∑ _i ∈ S, (1/16 : ℝ) :=
        Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ((hu.1 i).2) (by norm_num)
      _ = _ := by simp
  have hc : (S.card : ℝ) ≤ 4 := by
    exact_mod_cast S.card_le_univ
  exact ⟨h.1, by linarith [h.2.1], h.2.2⟩

/-- The line at the momentum shifted by the photons of `S`. -/
def shiftedLine (T : LineAlgebra D A) (u : Times) (K : Momentum D) (x : MomentumSample D) (S :
    Finset Photon) : A :=
  T.line (sampleMomentum u K S x)

/-- The matrix of a point: a gamma matrix at a photon end, `T.external` at the external vertex, and
one otherwise. -/
def vertexMatrix (T : LineAlgebra D A) (r : Polarizations D) : Point 4 → A
  | .photon i => T.gamma (r i)
  | .external => T.external
  | _ => 1

/-- A line of a regular line algebra is moderate. -/
theorem isModerate_shiftedLine {T : LineAlgebra D A} (hT : T.IsRegular)
    {u : Times} (hu : u ∈ unitScales) {K : Momentum D} (hK : IsInStripOrZero (1/4) K) (S :
        Finset Photon) :
    IsModerate (fun x _ => shiftedLine T u K x S) := by
  by_cases hs : S = ∅
  · subst S
    simpa [shiftedLine, sampleMomentum] using (isModerate_const (D := D) (fun _ => T.line K))
  obtain ⟨C, hC, hline⟩ := (line_bounds _ hT).2.2
  let b := height K + ∑ i ∈ S, u i / 16
  have hb (x : MomentumSample D) : height (sampleMomentum u K S x) = b :=
      (shift_bounds hu hK S x).2.2.1
  have hb' : 0 < b := by
    rw [← hb 0]
    exact (strip_shift hu hK (Finset.nonempty_iff_ne_empty.2 hs) 0).1
  have hk : 0 ≤ height K := by
    rcases hK with rfl | h
    · simp [height]
    · exact h.1.le
  have ha : 0 ≤ aspect K := by
    unfold aspect
    linarith [div_nonneg (norm_nonneg K) hk]
  refine ⟨fun _ => (line_bounds _ hT).1.comp_continuous (continuous_sampleMomentum u K S) (fun x =>
    strip_shift hu hK (Finset.nonempty_iff_ne_empty.2 hs) x), C * aspect K / b,
    div_nonneg (mul_nonneg hC.le ha) hb'.le, 1, fun x r => ?_⟩
  rw [div_mul_eq_mul_div]
  refine (le_div_iff₀ hb').2 ?_
  rw [← hb x]
  have hbound := (hline _ (strip_shift hu hK (Finset.nonempty_iff_ne_empty.2 hs) x) 0).1
  have hp : (∏ i ∈ S, momentWeight 1 (x i)) ≤ ∏ i : Photon, momentWeight 1 (x i) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ S)
      (fun i _ => zero_le_one.trans (moment_ge 1 (x i))) (fun i _ _ => moment_ge 1 (x i))
  calc
    ‖shiftedLine T u K x S‖ * height (sampleMomentum u K S x) ≤ C * aspect (sampleMomentum u K S x)
        := hbound
    _ ≤ C * (aspect K * ∏ i : Photon, momentWeight 1 (x i)) :=
      mul_le_mul_of_nonneg_left
        ((shift_bounds hu hK S x).2.2.2.trans (mul_le_mul_of_nonneg_left hp ha)) hC.le
    _ = _ := by ring

omit [NormedRing A] [NormedAlgebra ℂ A] in
/-- A shifted line depends only on the photons that shift it. -/
private theorem dependsOn_shiftedLine (T : LineAlgebra D A) (u : Times) (K : Momentum D) (S :
    Finset Photon) :
    DependsOn S (fun x _ => shiftedLine T u K x S) := by
  intro x r x' r' hx hr
  exact congrArg (fun z => T.line (K + z))
    (Finset.sum_congr rfl fun i hi => congrArg (scaledMomentum (u i)) (hx i hi))

omit [NeZero D] [NormedAlgebra ℂ A] in
/-- The matrix of a point depends only on the photon that ends there. -/
theorem dependsOn_vertexMatrix (T : LineAlgebra D A) (p : Point 4) :
    DependsOn (wordPhotons [p]) (fun _ r => vertexMatrix T r p) := by
  intro x r x' r' hx hr
  cases p with
  | photon i => simpa [vertexMatrix] using congrArg T.gamma (hr i (mem_wordPhotons.2 (by simp)))
  | _ => rfl

/-- The matrix product of a word as a function of the momenta and the indices. -/
def wordKernel (T : LineAlgebra D A) (u : Times) (K : Momentum D) (S : Finset Photon) (v :
    List (Point 4)) : SampleKernel D A :=
  fun x r => bareWord (shiftedLine T u K x) (vertexMatrix T r) S v

/-- The matrix product of a word with its outer lines, as a function of the momenta and the
indices. -/
def gapKernel (T : LineAlgebra D A) (u : Times) (K : Momentum D) (S : Finset Photon) (v :
    List (Point 4)) : SampleKernel D A :=
  fun x r => wordWithLines (shiftedLine T u K x) (vertexMatrix T r) S v

omit [NormedAlgebra ℂ A] in
/-- The matrix product of a word is moderate if its lines are. -/
theorem isModerate_wordKernel {T : LineAlgebra D A} {u : Times} {K : Momentum D}
    (h : ∀ S, IsModerate (fun x _ => shiftedLine T u K x S)) (S : Finset Photon) (v :
        List (Point 4)) :
    IsModerate (wordKernel T u K S v) := by
  induction v generalizing S with
  | nil => exact isModerate_const (fun _ => 1)
  | cons p v ih =>
    cases v with
    | nil => exact isModerate_const (fun r => vertexMatrix T r p)
    | cons q ps => exact isModerate_mul (isModerate_mul (ih _) (h _)) (isModerate_const (fun r =>
        vertexMatrix T r p))

omit [NormedAlgebra ℂ A] in
private theorem rawGap_nil (T : LineAlgebra D A) (u : Times) (K : Momentum D) (S : Finset Photon) :
    gapKernel T u K S [] = fun x _ => shiftedLine T u K x S := by
  funext x r
  simp [gapKernel, wordWithLines]

omit [NormedAlgebra ℂ A] in
private theorem rawGap_nonempty (T : LineAlgebra D A) (u : Times) (K : Momentum D) (S :
    Finset Photon) {v : List (Point 4)}
    (hv : v ≠ []) :
    gapKernel T u K S v = fun x r =>
      shiftedLine T u K x (openPhotons S v) * wordKernel T u K S v x r * shiftedLine T u K x S := by
  funext x r
  simp only [gapKernel, wordWithLines, ite_eq_right hv, wordKernel]

omit [NormedAlgebra ℂ A] in
/-- The matrix product of a word with its outer lines is moderate if the lines are. -/
theorem isModerate_gapKernel {T : LineAlgebra D A} {u : Times} {K : Momentum D}
    (h : ∀ S, IsModerate (fun x _ => shiftedLine T u K x S)) (S : Finset Photon) (v :
        List (Point 4)) :
    IsModerate (gapKernel T u K S v) := by
  by_cases hv : v = []
  · rw [hv, rawGap_nil]
    exact h S
  · rw [rawGap_nonempty _ _ _ _ hv]
    exact isModerate_mul (isModerate_mul (h (openPhotons S v)) (isModerate_wordKernel h S v)) (h S)

omit [NormedAlgebra ℂ A] in
/-- The matrix product of a word depends only on its photons and on those open before it. -/
theorem dependsOn_wordKernel (T : LineAlgebra D A) (u : Times) (K : Momentum D) (S :
    Finset Photon) (v : List (Point 4)) :
    DependsOn (S ∪ wordPhotons v) (wordKernel T u K S v) := by
  induction v generalizing S with
  | nil => intro x r x' r' hx hr; rfl
  | cons p v ih =>
    have hp : wordPhotons [p] ⊆ S ∪ wordPhotons (p::v) := by
      intro i hi
      exact Finset.mem_union_right _ (mem_wordPhotons.2
        (List.mem_cons.2 (Or.inl (List.mem_singleton.1 (mem_wordPhotons.1 hi)))))
    have hsub : openPhotons S [p] ⊆ S ∪ wordPhotons (p::v) := by
      have h := openPhotons_subset S [p]
      exact h.trans (Finset.union_subset (Finset.subset_union_left) hp)
    cases v with
    | nil =>
      exact dependsOn_mono hp (dependsOn_vertexMatrix T p)
    | cons q ps =>
      have hv : wordPhotons (q::ps) ⊆ S ∪ wordPhotons (p::q::ps) := fun i hi =>
        Finset.mem_union_right _ (mem_wordPhotons.2 (List.mem_cons_of_mem _ (mem_wordPhotons.1 hi)))
      exact dependsOn_mul
        (dependsOn_mul (dependsOn_mono (Finset.union_subset hsub hv) (ih _))
          (dependsOn_mono hsub (dependsOn_shiftedLine T u K _))) (dependsOn_mono hp
              (dependsOn_vertexMatrix T p))

omit [NormedAlgebra ℂ A] in
/-- The matrix product with the outer lines depends only on the photons of the word and on those
open before it. -/
theorem dependsOn_gapKernel (T : LineAlgebra D A) (u : Times) (K : Momentum D) (S :
    Finset Photon) (v : List (Point 4)) :
    DependsOn (S ∪ wordPhotons v) (gapKernel T u K S v) := by
  by_cases hv : v = []
  · rw [hv, rawGap_nil]
    exact dependsOn_mono Finset.subset_union_left (dependsOn_shiftedLine T u K S)
  · rw [rawGap_nonempty _ _ _ _ hv]
    exact dependsOn_mul (dependsOn_mul (dependsOn_mono (openPhotons_subset S v)
        (dependsOn_shiftedLine T u K _))
      (dependsOn_wordKernel T u K S v)) (dependsOn_mono Finset.subset_union_left
          (dependsOn_shiftedLine T u K S))

/-- The linear extension of a function of words to formal sums of words. -/
def liftWords {M : Type} [AddCommMonoid M] [Module ℂ M] (F : List (Point 4) → M) :
    FormalWords →ₗ[ℂ] M :=
  (Finsupp.linearCombination ℂ (fun v => F (FreeMonoid.toList v))).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The linear extension is the sum over the words with their coefficients. -/
theorem liftWords_apply {M : Type} [AddCommMonoid M] [Module ℂ M] (F : List (Point 4) → M) (P :
    FormalWords) :
    liftWords F P = ∑ v ∈ P.coeff.support, P.coeff v • F (FreeMonoid.toList v) := rfl

private theorem liftWords_single {M : Type} [AddCommMonoid M] [Module ℂ M] (F : List (Point 4) → M)
    (v : FreeMonoid (Point 4)) (c : ℂ) :
    liftWords F (MonoidAlgebra.single v c) = c • F (FreeMonoid.toList v) := by
  simp [liftWords, MonoidAlgebra.coeff_single]

/-- The linear extension at a single word. -/
theorem liftWords_word {M : Type} [AddCommMonoid M] [Module ℂ M] (F : List (Point 4) → M) (v :
    List (Point 4)) :
    liftWords F (FormalWords.single v) = F v := by
  rw [FormalWords.single, liftWords_single, FreeMonoid.toList_ofList, one_smul]

/-- The formal sums of words that satisfy `P`. -/
def wordSpan (P : List (Point 4) → Prop) : Submodule ℂ FormalWords :=
  MonoidAlgebra.supported ℂ ℂ {v | P (FreeMonoid.toList v)}

/-- A formal sum lies in the span if all its words satisfy `P`. -/
theorem mem_wordSpan {P : List (Point 4) → Prop} {F : FormalWords} :
    F ∈ wordSpan P ↔ ∀ v ∈ F.coeff.support, P (FreeMonoid.toList v) := Iff.rfl

private theorem held_single {P : List (Point 4) → Prop} {v : FreeMonoid (Point 4)}
    (c : ℂ) (h : P (FreeMonoid.toList v)) : MonoidAlgebra.single v c ∈ wordSpan P := by
  rw [mem_wordSpan]
  intro w hw
  have hwv : w = v := by
    by_contra hn
    simp [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hn] at hw
  rwa [hwv]

/-- A word that satisfies `P` lies in the span. -/
theorem single_mem_wordSpan {P : List (Point 4) → Prop} {v : List (Point 4)} (h : P v) :
    FormalWords.single v ∈ wordSpan P := by
  exact held_single 1 (by simpa only [FreeMonoid.toList_ofList] using h)

/-- A weaker condition on the words. -/
theorem wordSpan_mono {P Q : List (Point 4) → Prop} (h : ∀ v, P v → Q v) {X : FormalWords} (hX :
    X ∈ wordSpan P) :
    X ∈ wordSpan Q := mem_wordSpan.2 fun v hv => h _ (mem_wordSpan.1 hX v hv)

/-- The product of formal sums, for a condition that holds for the products of the words. -/
theorem mul_mem_wordSpan {P Q R : List (Point 4) → Prop} {X Y : FormalWords} (hX :
    X ∈ wordSpan P) (hY : Y ∈ wordSpan Q)
    (h : ∀ v w, P v → Q w → R (v ++ w)) : X * Y ∈ wordSpan R := by
  rw [MonoidAlgebra.mul_def, Finsupp.sum]
  refine (wordSpan R).sum_mem fun v hv => ?_
  rw [Finsupp.sum]
  refine (wordSpan R).sum_mem fun w hw => held_single _ ?_
  rw [FreeMonoid.toList_mul]
  exact h _ _ (mem_wordSpan.1 hX v hv) (mem_wordSpan.1 hY w hw)

private theorem liftWords_mul_sum {M : Type} [AddCommMonoid M] [Module ℂ M]
    (F : List (Point 4) → M) (X Y : FormalWords) :
    liftWords F (X * Y) =
      ∑ v ∈ X.coeff.support, ∑ w ∈ Y.coeff.support,
        (X.coeff v * Y.coeff w) • F (FreeMonoid.toList v ++ FreeMonoid.toList w) := by
  simp only [MonoidAlgebra.mul_def, Finsupp.sum, map_sum, liftWords_single, FreeMonoid.toList_mul]

/-- If a function of words is a product for any two words of two spans, so is its linear extension.
-/
theorem liftWords_mul {P Q : List (Point 4) → Prop} {X Y : FormalWords} (hX : X ∈ wordSpan P) (hY :
    Y ∈ wordSpan Q)
    (F G H : List (Point 4) → A) (h : ∀ v w, P v → Q w → F (v ++ w) = H w * G v) :
    liftWords F (X * Y) = liftWords H Y * liftWords G X := by
  rw [liftWords_mul_sum, liftWords_apply H, liftWords_apply G]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  rw [h _ _ (mem_wordSpan.1 hX v hv) (mem_wordSpan.1 hY w hw), smul_mul_assoc, mul_smul_comm,
      smul_smul,
    mul_comm (Y.coeff w)]

/-- A word as a left factor is put before every word. -/
theorem liftWords_single_mul {M : Type} [AddCommMonoid M] [Module ℂ M]
    (F : List (Point 4) → M) (p : List (Point 4)) (X : FormalWords) :
    liftWords F (FormalWords.single p * X) = liftWords (fun v => F (p ++ v)) X := by
  rw [liftWords_mul_sum, liftWords_apply]
  simp [FormalWords.single, MonoidAlgebra.coeff_single, one_ne_zero,
    FreeMonoid.toList_ofList]

/-- A constant left factor comes out of the linear extension. -/
private theorem liftWords_mul_left (F : List (Point 4) → A) (X : FormalWords) (a : A) :
    liftWords (fun v => a * F v) X = a * liftWords F X := by
  simp only [liftWords_apply, Finset.mul_sum, mul_smul_comm]

/-- A constant right factor comes out of the linear extension. -/
theorem liftWords_mul_right (F : List (Point 4) → A) (X : FormalWords) (a : A) :
    liftWords (fun v => F v * a) X = liftWords F X * a := by
  simp only [liftWords_apply, Finset.sum_mul, smul_mul_assoc]

/-- The integral of a formal sum over the photons of `J`, the other photons being fixed. -/
def evalWord (T : LineAlgebra D A) (t u : Times) (K : Momentum D) (J S : Finset Photon)
    (x : MomentumSample D) (r : Polarizations D) : FormalWords →ₗ[ℂ] A :=
  liftWords fun v => contractPhotons t u (J ∩ wordPhotons v) (wordKernel T u K S v) x r

/-- The integral of a formal sum with its outer lines over the photons of `J`, the other photons
being fixed. -/
def evalGap (T : LineAlgebra D A) (t u : Times) (K : Momentum D) (J S : Finset Photon)
    (x : MomentumSample D) (r : Polarizations D) : FormalWords →ₗ[ℂ] A :=
  liftWords fun v => contractPhotons t u (J ∩ wordPhotons v) (gapKernel T u K S v) x r

/-- The photon that ends at a point, if there is one. -/
private def photonName : Point 4 → Option Photon
  | .photon i => some i
  | _ => none

private theorem spread_filter (v : List (Option Photon)) (a : Fin v.length → Fin 5) :
    (insertUnits v a).filterMap photonName = v.filterMap id := by
  unfold insertUnits
  simp only [List.filterMap_flatten, List.map_ofFn, Function.comp_def]
  have hf : (fun i : Fin v.length =>
      List.filterMap photonName (Point.ofMark (v.get i) :: List.replicate (a i).val
          Word.Point.unit)) =
      fun i => (v.get i).toList := by
    funext i
    cases v.get i <;> simp [Point.ofMark, photonName, List.filterMap_replicate]
  rw [hf]
  change (List.ofFn (Option.toList ∘ v.get)).flatten = _
  rw [← List.map_ofFn, List.ofFn_get, ← List.flatMap_def, List.filterMap_eq_flatMap_toList]
  rfl

/-- Mass insertions do not change the photon ends. -/
private theorem count_insertUnits (w : List Photon) (a : Fin (markedWord w none).length →
    Fin 5) (i : Photon) :
    (insertUnits (markedWord w none) a).count (.photon i) = w.count i := by
  calc
    _ = ((insertUnits (markedWord w none) a).filterMap photonName).count i := by
      rw [List.count_filterMap, List.count_eq_countP]
      congr 1
      funext p
      cases p <;> simp [photonName]
    _ = _ := congrArg (List.count i)
        (by simpa [markedWord] using spread_filter (markedWord w none) a)

/-- Mass insertions in a word of photon ends do not bring in the external vertex. -/
theorem external_notMem_insertUnits (w : List Photon) (a : Fin (markedWord w none).length → Fin 5) :
    Word.Point.external ∉ insertUnits (markedWord w none) a := by
  simp only [insertUnits, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and]
  rintro ⟨i, hi⟩
  have hj : ∃ j, (markedWord w none)[i.val]'i.isLt = some j := by
    simp [markedWord]
  obtain ⟨j, hj⟩ := hj
  change Word.Point.external ∈ Point.ofMark ((markedWord w none)[i.val]'i.isLt) :: _ at hi
  rw [hj] at hi
  simp [Point.ofMark] at hi

/-- A listed irreducible word is irreducible. -/
theorem isIrreducibleWord_of_mem {U : Finset Photon} {f : Fin (2*U.card) → Photon} (hf :
    f ∈ irreducibleWords U) :
    IsIrreducibleWord U (List.ofFn f) := (Finset.mem_filter.1 hf).2

/-- The photons of a word that consists of photon ends. -/
theorem wordPhotons_map_photon (w : List Photon) : wordPhotons (w.map Word.Point.photon) =
    w.toFinset := by
  ext i
  simp [mem_wordPhotons]

/-- An irreducible word with mass insertions has the same photons, each twice, and is not empty. -/
theorem irreducible_insertUnits {U : Finset Photon} {w : List Photon} (h : IsIrreducibleWord U w)
    (a : Fin (markedWord w none).length → Fin 5) :
    wordPhotons (insertUnits (markedWord w none) a) = U ∧
    (∀ i : Photon, (insertUnits (markedWord w none) a).count (.photon i) = if i ∈ U then 2 else 0) ∧
    insertUnits (markedWord w none) a ≠ [] := by
  have hc (i : Photon) : (insertUnits (markedWord w none) a).count (.photon i) =
      if i ∈ U then 2 else 0 := by
    rw [count_insertUnits]
    by_cases hi : i ∈ U
    · simpa [hi] using h.2.2.1 i hi
    · rw [ite_eq_right hi, List.count_eq_zero]
      simpa [← h.2.1] using hi
  have hn : wordPhotons (insertUnits (markedWord w none) a) = U := by
    ext i
    rw [mem_wordPhotons, ← List.count_pos_iff, hc]
    split <;> simp_all
  refine ⟨hn, hc, fun hv => ?_⟩
  obtain ⟨i, hi⟩ := h.1
  simpa [hi, hv] using hc i

/-- A mass insertion has no photon. -/
theorem wordPhotons_unit : wordPhotons [Word.Point.unit] = ∅ := by ext i; simp [mem_wordPhotons]

omit [NormedAlgebra ℂ A] in
/-- The matrix product of a word depends only on the lines and the vertices that occur in it. -/
theorem mats_congr_used {v : List (Point 4)} {L L' : ℕ → A} {G G' : Point 4 → A}
    (hL : ∀ e < lineCount v, L e = L' e) (hG : ∀ p ∈ v, G p = G' p) :
    Word.wordMatrix v L G = Word.wordMatrix v L' G' := by
  unfold Word.wordMatrix
  have h : (fun k : Fin v.length => (if k.val < lineCount v then L k.val else 1) * G (v.get k)) =
      (fun k : Fin v.length => (if k.val < lineCount v then L' k.val else 1) * G' (v.get k)) := by
    funext k
    have hp := hG _ (List.get_mem v k)
    by_cases he : k.val < lineCount v
    · simp only [he, ite_true, hL _ he, hp]
    · simp only [he, ite_false, hp]
  rw [h]

/-- The integral of a closed word with other photons open is its integral at the shifted momentum.
-/
private theorem contract_raw_block (T : LineAlgebra D A) (t u : Times) (K : Momentum D) {S U :
    Finset Photon}
    (hSU : Disjoint S U) (v : List (Point 4)) (hU : wordPhotons v = U)
    (hc : ∀ i : Photon, v.count (.photon i) ≤ 2) (hp : Word.Point.external ∉ v)
    (x : MomentumSample D) (r : Polarizations D) :
    contractPhotons t u U (wordKernel T u K S v) x r =
      closedWordIntegral T t u U (sampleMomentum u K S x) v 0 := by
  unfold contractPhotons closedWordIntegral photonWeight
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [wordKernel]
  unfold bareWord
  rw [wordChain_eq_wordMatrix]
  apply mats_congr_used
  · intro e _
    have hs : Disjoint S (wordPhotons (v.take (e+1))) := by
      refine hSU.mono_right ?_
      rw [← hU]
      exact fun i hi => mem_wordPhotons.2 ((List.take_sublist _ _).subset (mem_wordPhotons.1 hi))
    have hcover : photonsOver v e ⊆ U := by simpa only [hU] using photonsOver_subset v e
    rw [openPhotons_of_disjoint hs, openPhotons_take hc, shiftedLine,
      sampleMomentum_union _ _ (hSU.mono_right hcover)]
    have hbase : sampleMomentum u K S (mergeSample U x y) = sampleMomentum u K S x := by
      unfold sampleMomentum
      congr 1
      exact Finset.sum_congr rfl fun i hi => by simp [mergeSample,
          fun hj => Finset.disjoint_left.mp hSU hi hj]
    rw [hbase]
    apply congrArg T.line
    apply congrArg (sampleMomentum u K S x + ·)
    exact Finset.sum_congr rfl fun i hi => by simp [mergeSample, hcover hi]
  · intro p hm
    cases p with
    | photon i =>
      have hi : i ∈ U := hU ▸ mem_wordPhotons.2 hm
      simp [vertexMatrix, mergeSample, hi]
    | external => exact (hp hm).elim
    | unit => rfl
    | transfer => rfl

/-- The integral of the proper sum is the proper self-energy at the shifted momentum. -/
theorem evalWord_proper (T : LineAlgebra D A) (t u : Times) (K : Momentum D) {S B : Finset Photon}
    (hSB : Disjoint S B) (x : MomentumSample D) (r : Polarizations D) :
    evalWord T t u K B S x r (FormalWords.proper (sideMass D t u) B) =
      properSelfEnergy T t u B (sampleMomentum u K S x) := by
  unfold FormalWords.proper properSelfEnergy
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have hp := isIrreducibleWord_of_mem hf
  obtain ⟨hn, hc, _⟩ := irreducible_insertUnits hp a
  have hsub := Finset.mem_powerset.1 hU
  rw [evalWord, liftWords_word, hn, Finset.inter_eq_right.2 hsub]
  exact contract_raw_block T t u K (hSB.mono_right hsub) _ hn (fun i => by rw [hc]; split <;> omega)
    (external_notMem_insertUnits _ _) x r

private theorem closed_nil (B : Finset Photon) : ClosedOn B [] := by simp [ClosedOn,
    wordPhotons_nil]

private theorem closed_unit (B : Finset Photon) : ClosedOn B [Word.Point.unit] :=
    by simp [ClosedOn, wordPhotons_unit]

private theorem closed_append {B : Finset Photon} {v w : List (Point 4)} (hv : ClosedOn B v) (hw :
    ClosedOn B w) :
    ClosedOn B (v ++ w) := by
  refine ⟨by rw [wordPhotons_append]; exact Finset.union_subset hv.1 hw.1, fun i => ?_⟩
  rw [List.count_append, Nat.add_mod, hv.2, hw.2]

private theorem held_proper (m : Series) (B : Finset Photon) :
    FormalWords.proper m B ∈ wordSpan (fun v => ClosedOn B v ∧ v ≠ []) := by
  unfold FormalWords.proper
  refine (wordSpan _).sum_mem fun U hU => (wordSpan _).sum_mem fun f hf =>
    (wordSpan _).sum_mem fun j _ => (wordSpan _).smul_mem _ ((wordSpan _).sum_mem fun a _ => ?_)
  obtain ⟨hn, hc, hne⟩ := irreducible_insertUnits (isIrreducibleWord_of_mem hf) a
  refine single_mem_wordSpan ⟨⟨?_, fun i => ?_⟩, hne⟩
  · rw [hn]; exact Finset.mem_powerset.1 hU
  · rw [hc]; split <;> decide

private theorem held_subtracted (m : Series) (B : Finset Photon) :
    FormalWords.proper m B + m B • FormalWords.single [.unit] ∈ wordSpan (fun v => ClosedOn B v ∧
        v ≠ []) :=
  (wordSpan _).add_mem (held_proper m B)
    ((wordSpan _).smul_mem _ (single_mem_wordSpan ⟨closed_unit B, List.cons_ne_nil _ _⟩))

/-- The words of a string are closed. -/
theorem string_mem_wordSpan (m : Series) (n : ℕ) (B : Finset Photon) :
    FormalWords.string m n B ∈ wordSpan (ClosedOn B) := by
  induction n generalizing B with
  | zero =>
    rw [FormalWords.string]
    split
    · exact single_nil ▸ single_mem_wordSpan (closed_nil B)
    · exact (wordSpan _).zero_mem
  | succ n ih =>
    rw [FormalWords.string]
    split
    · exact single_nil ▸ single_mem_wordSpan (closed_nil B)
    · refine (wordSpan _).sum_mem fun U hU => mul_mem_wordSpan (ih (B \ U)) (held_subtracted m U) ?_
      intro v w hv hw
      exact closed_append ⟨hv.1.trans Finset.sdiff_subset, hv.2⟩
        ⟨hw.1.1.trans (Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1), hw.1.2⟩

private theorem eval_subtracted [CompleteSpace A] (T : LineAlgebra D A) (t u : Times) (K :
    Momentum D)
    {S B : Finset Photon} (hSB : Disjoint S B) (x : MomentumSample D) (r : Polarizations D) :
    evalWord T t u K B S x r (FormalWords.proper (sideMass D t u) B +
        sideMass D t u B • FormalWords.single [.unit]) =
      subtractedSelfEnergy T t u B (sampleMomentum u K S x) := by
  rw [map_add, map_smul, evalWord_proper T t u K hSB, subtractedSelfEnergy, evalWord,
      liftWords_word,
    wordPhotons_unit, Finset.inter_empty, contractPhotons_empty]
  rfl

private theorem eval_gap_one [CompleteSpace A] (T : LineAlgebra D A) (t u : Times) (K : Momentum D)
    (B S : Finset Photon) (x : MomentumSample D) (r : Polarizations D) :
    evalGap T t u K B S x r 1 = shiftedLine T u K x S := by
  rw [← single_nil, evalGap, liftWords_word, wordPhotons_nil, Finset.inter_empty,
      contractPhotons_empty]
  simp [gapKernel, wordWithLines]

/-- The integral of a string times a closed block is the integral of the string, a line and the
integral of the block. -/
private theorem eval_gap_mul {T : LineAlgebra D A} {t u : Times} (ht' : t ∈ orth Photon) (hu :
    u ∈ unitScales)
    {K : Momentum D} (hL : ∀ S, IsModerate (fun x _ => shiftedLine T u K x S))
    {S B U V : Finset Photon} (hU : U ⊆ B) (hV : V ⊆ B) (hUV : Disjoint U V) (hSB : Disjoint S B)
    {X Y : FormalWords} (hX : X ∈ wordSpan (ClosedOn V))
    (hY : Y ∈ wordSpan (fun v => ClosedOn U v ∧ v ≠ [])) (x : MomentumSample D) (r :
        Polarizations D) :
    evalGap T t u K B S x r (X * Y) =
      (shiftedLine T u K x S * evalWord T t u K U S x r Y) * evalGap T t u K V S x r X := by
  unfold evalGap evalWord
  rw [← liftWords_mul_left
    (fun v => contractPhotons t u (U ∩ wordPhotons v) (wordKernel T u K S v) x r) Y (shiftedLine T
        u K x S)]
  apply liftWords_mul hX hY
  intro v w hv hw
  have hvB := hv.1.trans hV
  have hwB := hw.1.1.trans hU
  rw [wordPhotons_append, Finset.inter_eq_right.2 (Finset.union_subset hvB hwB),
    Finset.inter_eq_right.2 hv.1, Finset.inter_eq_right.2 hw.1.1, Finset.union_comm]
  have he : gapKernel T u K S (v ++ w) =
      fun z s => (shiftedLine T u K z S * wordKernel T u K S w z s) * gapKernel T u K S v z s := by
    funext z s
    exact gap_append _ _ (openPhotons_eq_self S hv.2) (openPhotons_eq_self S hw.1.2) hw.2
  rw [he, contractPhotons_mul ht' hu (isModerate_mul (hL S) (isModerate_wordKernel hL S w))
      (isModerate_gapKernel hL S v)
    (hUV.mono hw.1.1 hv.1)
    (dependsOn_mul (dependsOn_mono Finset.subset_union_left (dependsOn_shiftedLine T u K S))
      (dependsOn_wordKernel T u K S w)) (dependsOn_gapKernel T u K S v)
    (Finset.disjoint_union_left.2 ⟨hSB.mono_right hvB, hUV.mono hw.1.1 hv.1⟩)
    (Finset.disjoint_union_left.2 ⟨hSB.mono_right hwB, hUV.symm.mono hv.1 hw.1.1⟩)]
  rw [contractU_left ht' hu (isModerate_wordKernel hL S w) (dependsOn_shiftedLine T u K S)
      (hSB.mono_right hwB)]

/-- The integral of a string with its outer lines is the dressed line at the shifted momentum. -/
theorem evalGap_string [CompleteSpace A]
    {T : LineAlgebra D A} {t u : Times} (ht' : t ∈ orth Photon) (hu : u ∈ unitScales)
    {K : Momentum D} (hL : ∀ S, IsModerate (fun x _ => shiftedLine T u K x S))
    (n : ℕ) (B S : Finset Photon) (hSB : Disjoint S B) (x : MomentumSample D) (r :
        Polarizations D) :
    evalGap T t u K B S x r (FormalWords.string (sideMass D t u) n B) =
      dressedLineAux T t u (sampleMomentum u K S x) n B := by
  induction n generalizing B with
  | zero =>
    rw [FormalWords.string, dressedLineAux]
    split
    · exact eval_gap_one T t u K B S x r
    · exact map_zero _
  | succ n ih =>
    rw [FormalWords.string, dressedLineAux]
    split
    · exact eval_gap_one T t u K B S x r
    · rw [map_sum]
      apply Finset.sum_congr rfl
      intro U hU
      have hUB := Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1
      have hv : B \ U ⊆ B := Finset.sdiff_subset
      rw [eval_gap_mul ht' hu hL hUB hv Finset.disjoint_sdiff hSB
        (string_mem_wordSpan _ n (B \ U)) (held_subtracted _ U),
        eval_subtracted T t u K (hSB.mono_right hUB), ih _ (hSB.mono_right hv)]
      rfl

end

end QED.FourLoop.GroupV.SoftLimit
