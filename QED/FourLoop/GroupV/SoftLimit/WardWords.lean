/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Strip
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Longitudinal insertions into words

The tools for the Ward identity of the halves (`WardHalf`). A photon whose vertex is contracted with
its own momentum is inserted at every position of a word. By the resolvent equation of the lines,
each insertion is a difference of two words, and the sum over the positions telescopes
(`telescope_word`). What remains are the positions where no photon is open.

* **Words with masses.** An item of a word is a photon or a mass insertion with its set of photons
  (`WordItem`). `massedWords Z U M` are the words with the photons of `Z` once, those of `U` twice
  and mass insertions on `M`. `evalWord` is the ordered product of the lines and vertices.
* **Integration.** The lines and vertices are functions of all momenta with a bound by the aspects
  (`Kernel`). `photonAverage` integrates over the photons of `U` and sums over their indices. It is
  linear, and it is multiplicative for two factors without a common photon (`photonAverage_mul`).
* **Cuts.** The positions where no photon is open split a word into a closed word and a word on the
  other photons (`sum_closedCuts`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace WardWords

/-- The photons of one mass insertion. -/
abbrev MassSupport := {s : Finset Photon // s.Nonempty}
/-- An item of a word: one end of a photon, or a mass insertion. -/
abbrev WordItem := Photon ⊕ MassSupport

/-- The photon of an item. -/
def itemEnds : WordItem → Multiset Photon
  | .inl i => {i}
  | .inr _ => 0

/-- The photons of the mass insertion of an item. -/
def itemMasses : WordItem → Multiset Photon
  | .inl _ => 0
  | .inr s => s.val.val

/-- The photons of a word, with their multiplicity. -/
def photonEnds (w : List WordItem) : Multiset Photon := (w.map itemEnds).sum
/-- The photons of all mass insertions of a word. -/
def massPhotons (w : List WordItem) : Multiset Photon := (w.map itemMasses).sum

/-- The empty word has no photon. -/
@[simp] theorem photonEnds_nil :
    photonEnds [] = 0 := rfl
/-- The empty word has no mass insertion. -/
@[simp] theorem massPhotons_nil : massPhotons [] = 0 := rfl
/-- The photons of a word, by its first item. -/
@[simp] theorem photonEnds_cons (a : WordItem) (w : List WordItem) :
    photonEnds (a :: w) = itemEnds a + photonEnds w := rfl
/-- The photons of the mass insertions, by the first item. -/
@[simp] theorem massPhotons_cons (a : WordItem) (w : List WordItem) :
    massPhotons (a :: w) = itemMasses a + massPhotons w := rfl
/-- The photons of two words, one behind the other. -/
@[simp] theorem photonEnds_append (p w : List WordItem) :
    photonEnds (p ++ w) = photonEnds p + photonEnds w := by
  simp [photonEnds]
/-- The photons of the mass insertions of two words, one behind the other. -/
@[simp] theorem massPhotons_append (p w : List WordItem) :
    massPhotons (p ++ w) = massPhotons p + massPhotons w := by
  simp [massPhotons]

/-- Each item has at least one photon. -/
private theorem length_le_card_add_card (w : List WordItem) :
    w.length ≤ (photonEnds w).card + (massPhotons w).card := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases a with
    | inl i =>
      simp only [List.length_cons, photonEnds_cons, massPhotons_cons, itemEnds, itemMasses,
        Multiset.card_add, Multiset.card_singleton, zero_add]
      omega
    | inr s =>
      have hs := Finset.card_pos.mpr s.property
      change 0 < s.val.val.card at hs
      simp only [List.length_cons, photonEnds_cons, massPhotons_cons, itemEnds, itemMasses,
        Multiset.card_add, zero_add]
      omega

/-- The lists of at most `n` elements. -/
def listsUpTo {E : Type} [Fintype E] (n : ℕ) : Finset (List E) :=
  (Finset.range (n + 1)).biUnion fun k => Finset.univ.image (List.ofFn : (Fin k → E) → List E)

/-- A list belongs to them if it has at most `n` elements. -/
theorem mem_listsUpTo {E : Type} [Fintype E] {n : ℕ} {w : List E} :
    w ∈ listsUpTo n ↔ w.length ≤ n := by
  constructor
  · intro h
    obtain ⟨k, hk, hkw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hkw
    simpa using hk
  · intro h
    exact Finset.mem_biUnion.mpr ⟨w.length, by simpa using h,
      Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩⟩

/-- The photons of `Z` once and those of `U` twice. -/
def endInventory (Z U : Finset Photon) : Multiset Photon := Z.val + (U.val + U.val)

/-- The words with the photons of `Z` once, those of `U` twice, and mass insertions that together
use each photon of `M` once. -/
def massedWords (Z U M : Finset Photon) : Finset (List WordItem) :=
  (listsUpTo ((endInventory Z U).card + M.card)).filter
    fun w => photonEnds w = endInventory Z U ∧ massPhotons w = M.val

/-- A word is of this kind if it has the right photons and mass insertions. -/
theorem mem_massedWords {Z U M : Finset Photon} {w : List WordItem} :
    w ∈ massedWords Z U M ↔ photonEnds w = endInventory Z U ∧ massPhotons w = M.val := by
  rw [massedWords, Finset.mem_filter, mem_listsUpTo]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  change w.length ≤ (endInventory Z U).card + M.val.card
  simpa only [h.1, h.2] using length_le_card_add_card w

/-- The photons that occur once: those that are open. -/
def openPhotons (s : Multiset Photon) : Finset Photon :=
  Finset.univ.filter fun i => s.count i = 1

/-- A photon is open if it occurs once. -/
@[simp] theorem mem_openPhotons (s : Multiset Photon) (i : Photon) :
    i ∈ openPhotons s ↔ s.count i = 1 := by simp [openPhotons]

/-- In the empty word no photon is open. -/
@[simp] theorem openPhotons_zero : openPhotons 0 = ∅ := by
  ext i
  simp

/-- The product of the lines and vertices of a word, the first item at the right. The photons `s`
came before the word. The last line is omitted for `tail = false`. -/
def evalWord {A : Type} [Monoid A] (tail : Bool) (L : Finset Photon → A) (G : WordItem → A) :
    Multiset Photon → List WordItem → A
  | _, [] => 1
  | s, a :: w =>
    let q := s + itemEnds a
    evalWord tail L G q w * ((if tail || !w.isEmpty then L (openPhotons q) else 1) * G a)

/-- The product of the empty word. -/
@[simp] theorem evalWord_nil {A : Type} [Monoid A] (tail : Bool)
    (L : Finset Photon → A) (G : WordItem → A) (s : Multiset Photon) :
    evalWord tail L G s [] = 1 := rfl

/-- The product of a word with its last line, by the first item. -/
@[simp] theorem evalWord_cons {A : Type} [Monoid A]
    (L : Finset Photon → A) (G : WordItem → A) (s : Multiset Photon) (a : WordItem)
      (w : List WordItem) :
    evalWord true L G s (a :: w) =
      evalWord true L G (s + itemEnds a) w * (L (openPhotons (s + itemEnds a)) * G a) := rfl

/-- One item without a line. -/
@[simp] theorem evalWord_singleton {A : Type} [Monoid A]
    (L : Finset Photon → A) (G : WordItem → A) (s : Multiset Photon) (a : WordItem) :
    evalWord false L G s [a] = G a := by simp [evalWord]

private theorem evalWord_cons_cons {A : Type} [Monoid A]
    (L : Finset Photon → A) (G : WordItem → A) (s : Multiset Photon) (a b : WordItem)
      (w : List WordItem) :
    evalWord false L G s (a :: b :: w) =
      evalWord false L G (s + itemEnds a) (b :: w) * (L (openPhotons (s + itemEnds a)) * G a) := rfl

/-- The product of two words. All lines of the first word are present. -/
theorem evalWord_append {A : Type} [Monoid A] (tail : Bool)
    (L : Finset Photon → A) (G : WordItem → A) (s : Multiset Photon) (p w : List WordItem)
    (h : tail = true ∨ w ≠ []) :
    evalWord tail L G s (p ++ w) =
      evalWord tail L G (s + photonEnds p) w * evalWord true L G s p := by
  induction p generalizing s with
  | nil => simp
  | cons a p ih =>
    have ha : (tail || !(p ++ w).isEmpty) = true := by
      rcases h with rfl | h
      · rfl
      · cases p <;> cases w <;> simp_all
    simp only [List.cons_append, evalWord, ha, Bool.true_or, ↓reduceIte, photonEnds_cons]
    rw [ih, add_assoc, mul_assoc]

/-- The product with the last line is this line times the product without it. -/
theorem evalWord_eq_line_mul {A : Type} [Monoid A] (L : Finset Photon → A) (G : WordItem → A)
    (s : Multiset Photon) {p : List WordItem} (hp : p ≠ []) :
    evalWord true L G s p = L (openPhotons (s + photonEnds p)) * evalWord false L G s p := by
  induction p generalizing s with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      rw [evalWord_cons, evalWord_cons_cons, ih _ (List.cons_ne_nil _ _), mul_assoc, add_assoc,
        ← photonEnds_cons]

/-- The product is zero if no photon is open at some position, for lines that vanish there. -/
theorem evalWord_eq_zero {A : Type} [MonoidWithZero A]
    {L : Finset Photon → A} (hL : L ∅ = 0) (G : WordItem → A) (s : Multiset Photon)
    (p w : List WordItem) (hp : p ≠ []) (hc : openPhotons (s + photonEnds p) = ∅)
    (tail : Bool) (h : tail = true ∨ w ≠ []) :
    evalWord tail L G s (p ++ w) = 0 := by
  rw [evalWord_append _ _ _ _ _ _ h, evalWord_eq_line_mul _ _ _ hp, hc, hL, zero_mul, mul_zero]

/-- **The resolvent equation**: a slashed momentum between two lines is a difference of lines. -/
theorem line_mul_slash_mul_line {D : ℕ} [NeZero D] {𝔅 : Type}
    [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅] (T : LineAlgebra D 𝔅) (hT : T.IsRegular) {K k : Momentum D}
    (hK : IsInStrip 1 K) (hkK : IsInStrip 1 (k + K)) :
    T.line (k + K) * T.slash k * T.line K = T.line K - T.line (k + K) := by
  have hr := (T.line_bounds hT).2.1 (k + K) K hkK hK
  have hsl : T.slash (-k) = -T.slash k := by
    simp [LineAlgebra.slash, neg_smul, Finset.sum_neg_distrib]
  rw [show K - (k + K) = -k by abel, hsl, mul_neg, neg_mul] at hr
  rw [← neg_sub, hr, neg_neg]

/-- Next to the projector a line and its slashed momentum cancel. -/
theorem line_mul_slash_mul_shellProj {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅]
    [NormedAlgebra ℂ 𝔅] (T : LineAlgebra D 𝔅) (hT : T.IsRegular) {k : Momentum D}
    (hk : IsInStrip 1 k) : T.line k * T.slash k * T.shellProj = T.shellProj := by
  have hq : (1 + T.external) * T.shellProj = 0 := by
    simp only [LineAlgebra.shellProj, add_mul, mul_sub, one_mul, mul_one, hT.1]
    abel
  have h := congrArg (fun z : 𝔅 => z * T.shellProj) (hT.2.2.1 k hk).1
  change (T.line k * (1 + T.external - T.slash k)) * T.shellProj = (-1 : 𝔅) * T.shellProj at h
  simp only [mul_sub, sub_mul, mul_assoc, hq, mul_zero, zero_sub, neg_mul, one_mul] at h
  simpa only [mul_assoc] using neg_injective h

section Analysis

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]

/-- One index for every photon. -/
abbrev IndexSample (D : ℕ) := Photon → Fin D

/-- The aspect of a photon. -/
def photonAspect (y : Fin D → ℝ) : ℝ := aspect (scaledMomentum 1 y)
/-- The product of the aspects of all photons. -/
def sampleAspect (y : MomentumSample D) : ℝ := ∏ i, photonAspect (y i)

/-- A continuous function of all momenta with a bound by a power of the aspects. -/
def IsControlled (f : IndexSample D → MomentumSample D → 𝔅) : Prop :=
  (∀ r, Continuous (f r)) ∧
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ r y, ‖f r y‖ ≤ C * sampleAspect y ^ n

/-- The aspect of a photon is at least one. -/
theorem one_le_photonAspect (y : Fin D → ℝ) :
    1 ≤ photonAspect y := by
  have hy := (height_add_scaledMomentum D 1 y one_pos).2.1.1
  exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hy.le)

private theorem one_le_sampleAspect (y : MomentumSample D) : 1 ≤ sampleAspect y :=
  Finset.one_le_prod₀ fun _ _ => one_le_photonAspect _

omit [NormedAlgebra ℂ 𝔅] in
/-- A constant has such a bound. -/
theorem isControlled_const (a : 𝔅) :
    IsControlled (fun (_ : IndexSample D) (_ : MomentumSample D) => a) :=
  ⟨fun _ => continuous_const, ‖a‖, 0, norm_nonneg _, fun _ _ => by simp⟩

omit [NormedAlgebra ℂ 𝔅] in
/-- The sum of two such functions. -/
theorem isControlled_add {f g : IndexSample D → MomentumSample D → 𝔅}
    (hf : IsControlled f) (hg : IsControlled g) : IsControlled (f + g) := by
  obtain ⟨hf, C, n, hC, hcf⟩ := hf
  obtain ⟨hg, E, m, hE, hcg⟩ := hg
  refine ⟨fun r => (hf r).add (hg r), C + E, max n m, add_nonneg hC hE, fun r y => ?_⟩
  change ‖f r y + g r y‖ ≤ _
  rw [add_mul]
  refine (norm_add_le ..).trans (add_le_add ((hcf r y).trans ?_) ((hcg r y).trans ?_))
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_sampleAspect y) (le_max_left _ _)) hC
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_sampleAspect y) (le_max_right _ _)) hE

omit [NormedAlgebra ℂ 𝔅] in
/-- The product of two such functions. -/
theorem isControlled_mul {f g : IndexSample D → MomentumSample D → 𝔅}
    (hf : IsControlled f) (hg : IsControlled g) : IsControlled (f * g) := by
  obtain ⟨hf, C, n, hC, hcf⟩ := hf
  obtain ⟨hg, E, m, hE, hcg⟩ := hg
  refine ⟨fun r => (hf r).mul (hg r), C * E, n + m, mul_nonneg hC hE, fun r y => ?_⟩
  change ‖f r y * g r y‖ ≤ _
  rw [pow_add, mul_mul_mul_comm]
  exact (norm_mul_le ..).trans (mul_le_mul (hcf r y) (hcg r y) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg ((one_le_sampleAspect y).trans' zero_le_one) _)))

/-- The functions with such a bound are an algebra. -/
def kernelAlgebra : Subalgebra ℂ (IndexSample D → MomentumSample D → 𝔅) where
  carrier := {f | IsControlled f}
  zero_mem' := isControlled_const 0
  one_mem' := isControlled_const 1
  add_mem' := isControlled_add
  mul_mem' := isControlled_mul
  algebraMap_mem' c := isControlled_const (algebraMap ℂ 𝔅 c)

/-- A function of the indices and the momenta of all photons, with a bound by the aspects. -/
abbrev Kernel (D : ℕ) [NeZero D] (𝔅 : Type) [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅] :=
  ↥(kernelAlgebra (D := D) (𝔅 := 𝔅))

/-- The constant function. -/
def constKernel (a : 𝔅) : Kernel D 𝔅 :=
  ⟨fun _ _ => a, isControlled_const a⟩

/-- Two functions with the same values are equal. -/
theorem kernel_ext {F G : Kernel D 𝔅}
    (h : ∀ r y, F.val r y = G.val r y) : F = G :=
  Subtype.ext (funext fun r => funext (h r))

/-- The values `z` for the photons of `U` and `x` for the others. -/
def insertValues {E : Type} (U : Finset Photon) (z : U → E) (x : Photon → E) (i : Photon) : E :=
  if h : i ∈ U then z ⟨i, h⟩ else x i

/-- The value for a photon of `U`. -/
@[simp] theorem insertValues_of_mem {E : Type} {U : Finset Photon} {z : U → E} {x : Photon → E}
    {i : Photon}
    (hi : i ∈ U) : insertValues U z x i = z ⟨i, hi⟩ := dite_eq_left hi

/-- The value for another photon. -/
@[simp] theorem insertValues_of_notMem {E : Type} {U : Finset Photon} {z : U → E} {x : Photon → E}
    {i : Photon}
    (hi : i ∉ U) : insertValues U z x i = x i := dite_eq_right hi

omit [NeZero D] in
private theorem continuous_insertValues (U : Finset Photon) (x : MomentumSample D) :
    Continuous (fun y => insertValues U y x) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ U
  · simpa only [insertValues_of_mem hi] using continuous_apply (⟨i, hi⟩ : U)
  · simpa only [insertValues_of_notMem hi] using continuous_const (y := x i)

/-- The weights of the integrated photons. -/
def densityProduct (t u : Times) (U : Finset Photon) (y : U → Fin D → ℝ) : ℂ :=
  ∏ i : U, photonDensity ⟨u i, t i⟩ (y i)

private theorem isAdmissible_of_mem {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (i : Photon) :
    (⟨u i, t i⟩ : ScaledPhoton).IsAdmissible := ⟨hu.2 i (mem_univ _), (hu.1 i).2, ht i (mem_univ _)⟩

private theorem sampleAspect_insertValues (U : Finset Photon) (y : U → Fin D → ℝ)
    (x : MomentumSample D) :
    sampleAspect (insertValues U y x) =
      (∏ i : U, photonAspect (y i)) * ∏ i : {i // i ∉ U}, photonAspect (x i) := by
  rw [sampleAspect, ← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ U)]
  congr 1
  · simp only [Finset.univ_eq_attach]
    exact Finset.prod_congr (by ext; simp)
      (fun i _ => congrArg photonAspect (insertValues_of_mem i.property))
  · exact Finset.prod_congr rfl (fun i _ => congrArg photonAspect
      (insertValues_of_notMem i.property))

/-- The Gaussian weights have all moments, so each such function is integrable. -/
theorem integrable_kernel {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (x : MomentumSample D) (U : Finset Photon) (r : IndexSample D) (F : Kernel D 𝔅) :
    Integrable (fun y => densityProduct t u U y • F.val r (insertValues U y x)) := by
  obtain ⟨hF, C, n, _, hb⟩ := F.property
  have hcont : Continuous (densityProduct (D := D) t u U) :=
    continuous_finsetProd _ fun i _ =>
      ((integrable_photonDensity_mul_aspect_pow D ⟨u i, t i⟩ (isAdmissible_of_mem ht hu i)).1).comp
        (continuous_apply i)
  let f := fun (i : U) (y : Fin D → ℝ) => ‖photonDensity ⟨u i, t i⟩ y‖ * photonAspect y ^ n
  have hf (i : U) : Integrable (f i) := by
    have h := integrable_photonDensity_mul_aspect_pow D ⟨u i, t i⟩ (isAdmissible_of_mem ht hu i)
    simpa only [f, photonAspect, h.2.1, mul_assoc] using (h.2.2 n).const_mul (u i ^ 2)
  let a := ∏ i : {i // i ∉ U}, photonAspect (x i)
  have hmajor : Integrable (fun y : U → Fin D → ℝ => (C * a ^ n) * ∏ i, f i (y i)) :=
    (Integrable.fintype_prod hf).const_mul _
  refine hmajor.mono' (hcont.smul ((hF r).comp (continuous_insertValues U x))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (hb r _) (norm_nonneg _)).trans_eq ?_
  rw [sampleAspect_insertValues, mul_pow, ← Finset.prod_pow, densityProduct, norm_prod]
  simp only [f, Finset.prod_mul_distrib]
  ring

variable (𝔅) in
/-- The integral over the momenta of the photons of `U` and the sum over their indices, as a linear
map. -/
def photonAverage {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D)
    (U : Finset Photon) :
    Kernel D 𝔅 →ₗ[ℂ] 𝔅 where
  toFun F := ∑ r : U → Fin D, ∫ y, densityProduct t u U y •
    F.val (insertValues U r 0) (insertValues U y x)
  map_add' F G := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (by
      simp only [Subalgebra.coe_add, Pi.add_apply, smul_add]
      exact integral_add (integrable_kernel ht hu x U (insertValues U r 0) F)
        (integrable_kernel ht hu x U (insertValues U r 0) G))
  map_smul' c F := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (∫ y, densityProduct t u U y • (c • F.val (insertValues U r 0) (insertValues U y x))) =
      c • ∫ y, densityProduct t u U y • F.val (insertValues U r 0) (insertValues U y x)
    simp only [smul_comm (densityProduct t u U _) c, integral_smul]

/-- The sum of the momenta of the photons in `s`. -/
def openMomentum (u : Times) (s : Finset Photon) (y : MomentumSample D) : Momentum D :=
  ∑ i ∈ s, scaledMomentum (u i) (y i)

/-- This sum is continuous in the momenta. -/
theorem continuous_openMomentum (u : Times) (s : Finset Photon) :
    Continuous (openMomentum (D := D) u s) := by
  refine continuous_finsetSum _ fun i _ => continuous_pi fun j => ?_
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_apply j).comp (continuous_apply i)) |>.add continuous_const)

/-- The height of the sum of the momenta in `s`. -/
def openHeight (u : Times) (s : Finset Photon) : ℝ := ∑ i ∈ s, u i / 16

/-- The heights of all photons together are at most one. -/
theorem openHeight_le_one {u : Times} (hu : u ∈ unitScales) (s : Finset Photon) :
    openHeight u s ≤ 1 := by
  calc
    openHeight u s ≤ ∑ _i ∈ s, (1 : ℝ) / 16 :=
      Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ((hu.1 i).2) (by norm_num)
    _ = (s.card : ℝ) / 16 := by simp [div_eq_mul_inv]
    _ ≤ 1 := by
      have hs : s.card ≤ 4 := Finset.card_le_univ _
      exact (div_le_iff₀ (by norm_num : 0 < (16 : ℝ))).2
        (by exact_mod_cast (show s.card ≤ 16 by omega))

/-- A sum of photon momenta is in the strip, its height is the sum of the heights, and its aspect is
at most the product of the aspects. -/
theorem openMomentum_bounds {u : Times} (hu : u ∈ unitScales)
    (s : Finset Photon) (y : MomentumSample D) :
    (s.Nonempty → IsInStrip (openHeight u s) (openMomentum u s y)) ∧
    height (openMomentum u s y) = openHeight u s ∧
    aspect (openMomentum u s y) ≤ ∏ i ∈ s, photonAspect (y i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [openMomentum, openHeight, aspect, height]
  | @insert i s hi ih =>
    have hpos : 0 < u i := hu.2 i (mem_univ _)
    have hs : IsInStripOrZero (openHeight u s) (openMomentum u s y) := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact Or.inl (by simp [openMomentum])
      · exact Or.inr (ih.1 hs)
    have hn : 0 ≤ openHeight u s :=
      Finset.sum_nonneg fun j _ => div_nonneg (hu.2 j (mem_univ _)).le (by norm_num)
    obtain ⟨_, _, hstrip, hht, hasp⟩ := (height_add_scaledMomentum D (u i) (y i) hpos).2.2.2 _ _ hn
        hs
    rw [openMomentum, Finset.sum_insert hi, add_comm, ← openMomentum, openHeight,
      Finset.sum_insert hi, add_comm, Finset.prod_insert hi, mul_comm]
    exact ⟨fun _ => hstrip, hht.trans (congrArg (· + u i / 16) ih.2.1),
      hasp.trans (mul_le_mul_of_nonneg_right ih.2.2 ((one_le_photonAspect _).trans' zero_le_one))⟩

/-- A line with at least one open photon has a bound by the aspects. -/
theorem isControlled_line (T : LineAlgebra D 𝔅) (hT : T.IsRegular) {u : Times} (hu : u ∈ unitScales)
    (s : Finset Photon) :
    IsControlled (fun (_ : IndexSample D) y => if s.Nonempty then T.line
      (openMomentum u s y) else 0) := by
  by_cases hs : s.Nonempty
  · have hK (y : MomentumSample D) := (openMomentum_bounds hu s y).1 hs
    have hK₁ (y : MomentumSample D) : IsInStrip 1 (openMomentum u s y) :=
      ⟨(hK y).1, (hK y).2.1.trans (openHeight_le_one hu s), (hK y).2.2⟩
    obtain ⟨C, hC, hB⟩ := (T.line_bounds hT).2.2
    have hH : 0 < openHeight u s := (hK (0 : MomentumSample D)).1.trans_le (hK 0).2.1
    simp only [ite_eq_left hs]
    refine ⟨fun _ =>
      (T.line_bounds hT).1.comp_continuous (continuous_openMomentum u s) hK₁, C / openHeight u s, 1,
      div_nonneg hC.le hH.le, fun _ y => ?_⟩
    rw [pow_one, div_mul_eq_mul_div, le_div_iff₀ hH]
    have hb := (hB (openMomentum u s y) (hK₁ y) 0).1
    rw [(openMomentum_bounds hu s y).2.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left ((openMomentum_bounds hu s y).2.2.trans
      (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ s)
        (fun i _ => zero_le_one.trans (one_le_photonAspect (y i)))
        (fun i _ _ => one_le_photonAspect (y i)))) hC.le)
  · simpa only [ite_eq_right hs] using (isControlled_const (D := D) (0 : 𝔅))

/-- The line with the open photons `s`, and zero if no photon is open. -/
def lineKernel (T : LineAlgebra D 𝔅) (hT : T.IsRegular) {u : Times}
    (hu : u ∈ unitScales) (s : Finset Photon) : Kernel D 𝔅 :=
  ⟨fun _ y => if s.Nonempty then T.line (openMomentum u s y) else 0, isControlled_line T hT hu s⟩

/-- The value of a line. -/
theorem lineKernel_apply (T : LineAlgebra D 𝔅) (hT : T.IsRegular) {u : Times} (hu : u ∈ unitScales)
    (s : Finset Photon) (r : IndexSample D) (y : MomentumSample D) :
    (lineKernel T hT hu s).val r y = if s.Nonempty then T.line (openMomentum u s y) else 0 := by
  rfl

/-- A line without an open photon is zero. -/
theorem lineKernel_empty (T : LineAlgebra D 𝔅) (hT : T.IsRegular) {u : Times}
    (hu : u ∈ unitScales) : lineKernel T hT hu ∅ = 0 := by
  refine kernel_ext fun r y => ?_
  simp [lineKernel_apply]

end Analysis

section Telescope
variable {A : Type} [Ring A]

/-- A word with the lines `L` before the position `p` and the lines `L'` behind it. -/
private def cutProduct (L L' : Finset Photon → A) (G : WordItem → A) (s : Multiset Photon)
    (w : List WordItem) (p : ℕ) : A :=
  evalWord true L' G (s + photonEnds (w.take p)) (w.drop p) * evalWord true L G s (w.take p)

/-- The same word with the matrix `d` at the position `p`. -/
def cutInsert (L L' : Finset Photon → A) (G : WordItem → A) (d : A) (s : Multiset Photon)
    (w : List WordItem) (p : ℕ) : A :=
  evalWord true L' G (s + photonEnds (w.take p)) (w.drop p) *
    (L' (openPhotons (s + photonEnds (w.take p))) * d) * evalWord true L G s (w.take p)

/-- The same word with `R` in the place of the line at the position `p`. -/
def cutResidue (L L' R : Finset Photon → A) (G : WordItem → A) (s : Multiset Photon)
    (w : List WordItem) (p : ℕ) : A :=
  evalWord true L' G (s + photonEnds (w.take p)) (w.drop p) *
    R (openPhotons (s + photonEnds (w.take p))) * evalWord false L G s (w.take p)

/-- By the resolvent equation the insertion at one position is a difference of two products and a
remainder. -/
private theorem telescope_step (L L' R : Finset Photon → A) (G : WordItem → A) (d : A)
    (s : Multiset Photon) (w : List WordItem) (p : ℕ) (hp : p < w.length)
    (H : let q := openPhotons (s + photonEnds (w.take (p + 1)))
      L' q * d * L q = L q - L' q + R q) :
    cutInsert L L' G d s w (p + 1) =
      cutProduct L L' G s w (p + 1) - cutProduct L L' G s w p +
        cutResidue L L' R G s w (p + 1) := by
  let a := w[p]
  let q := s + photonEnds (w.take p) + itemEnds a
  let X := evalWord true L' G q (w.drop (p + 1))
  let Y := G a * evalWord true L G s (w.take p)
  have hcut : s + photonEnds (w.take (p + 1)) = q := by
    rw [List.take_succ_eq_append_getElem hp, photonEnds_append, photonEnds_cons, photonEnds_nil,
      add_zero, ← add_assoc]
  have hb : evalWord true L G s (w.take (p + 1)) = L (openPhotons q) * Y := by
    rw [List.take_succ_eq_append_getElem hp, evalWord_append _ _ _ _ _ _ (Or.inl rfl)]
    simp [Y, q, a, mul_assoc]
  have hc : evalWord false L G s (w.take (p + 1)) = Y := by
    rw [List.take_succ_eq_append_getElem hp, evalWord_append _ _ _ _ _ _ (Or.inr (by simp)),
      evalWord_singleton]
  have hd : evalWord true L' G (s + photonEnds (w.take p)) (w.drop p) = X *
      (L' (openPhotons q) * G a) := by
    rw [List.drop_eq_getElem_cons hp, evalWord_cons]
  simp only [cutInsert, cutProduct, cutResidue, hcut, hb, hc, hd]
  change X * (L' (openPhotons q) * d) * (L (openPhotons q) * Y) =
    X * (L (openPhotons q) * Y) - X * (L' (openPhotons q) * G a) * evalWord true L G s (w.take p) +
      X * R (openPhotons q) * Y
  calc
    _ = X * (L' (openPhotons q) * d * L (openPhotons q)) * Y := by simp only [mul_assoc]
    _ = _ := by
      dsimp only at H
      rw [hcut] at H
      rw [H]
      simp only [Y, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]

/-- **The telescoping sum**: the sum over all positions leaves the word with the lines `L` and the
remainders. -/
theorem telescope_word (L L' R : Finset Photon → A) (G : WordItem → A) (d h : A)
    (H0 : L' ∅ * d * h = h) (w : List WordItem)
    (H : ∀ p < w.length, let q := openPhotons (photonEnds (w.take (p + 1)))
      L' q * d * L q = L q - L' q + R q) :
    (∑ p ∈ Finset.range (w.length + 1), cutInsert L L' G d 0 w p) * h =
      evalWord true L G 0 w * h +
        (∑ p ∈ Finset.range w.length, cutResidue L L' R G 0 w (p + 1)) * h := by
  rw [Finset.sum_range_succ']
  have hs : (∑ p ∈ Finset.range w.length, cutInsert L L' G d 0 w (p + 1)) =
      ∑ p ∈ Finset.range w.length, ((cutProduct L L' G 0 w (p + 1) - cutProduct L L' G 0 w p) +
        cutResidue L L' R G 0 w (p + 1)) :=
    Finset.sum_congr rfl fun p hp => telescope_step L L' R G d 0 w p (Finset.mem_range.mp hp)
      (by simpa only [zero_add] using H p (Finset.mem_range.mp hp))
  rw [hs, Finset.sum_add_distrib, Finset.sum_range_sub]
  simp only [cutProduct, cutInsert, List.take_length, List.drop_length, List.take_zero,
    List.drop_zero, photonEnds_nil, add_zero, evalWord_nil, one_mul, mul_one, openPhotons_zero,
      add_mul, sub_mul, mul_assoc, show L' ∅ * (d * h) = h by simpa only [mul_assoc] using H0]
  abel

end Telescope

section Reindex

/-- A word with the set of its integrated photons. -/
abbrev WordConfig := Σ _ : Finset Photon, List WordItem

/-- The words with the crossing photons `Z`. Each photon of `B` is integrated or belongs to a mass
insertion. -/
def wordConfigs (Z B : Finset Photon) : Finset WordConfig :=
  B.powerset.sigma fun U => massedWords Z U (B \ U)

/-- The conditions on such a word. -/
theorem mem_wordConfigs {Z B : Finset Photon} {c : WordConfig} :
    c ∈ wordConfigs Z B ↔ c.1 ⊆ B ∧ photonEnds c.2 = endInventory Z c.1 ∧
      massPhotons c.2 = (B \ c.1).val := by
  simp [wordConfigs, mem_massedWords]

private theorem count_finset_val (S : Finset Photon) (i : Photon) :
    S.val.count i = if i ∈ S then 1 else 0 := by
  by_cases hi : i ∈ S
  · exact (Multiset.nodup_iff_count_eq_one.mp S.nodup i hi).trans (ite_eq_left hi).symm
  · exact (Multiset.count_eq_zero.mpr hi).trans (ite_eq_right hi).symm

/-- The multiplicity of a photon. -/
theorem count_endInventory (Z U : Finset Photon) (i : Photon) :
    (endInventory Z U).count i = (if i ∈ Z then 1 else 0) + (if i ∈ U then 2 else 0) := by
  simp only [endInventory, Multiset.count_add, count_finset_val]
  by_cases hi : i ∈ U <;> simp [hi]

/-- At the end of a word the crossing photons are open. -/
theorem openPhotons_endInventory (Z U : Finset Photon) (h : Disjoint Z U) :
    openPhotons (endInventory Z U) = Z := by
  ext i
  rw [mem_openPhotons, count_endInventory]
  by_cases hi : i ∈ Z
  · simp [hi, fun hu => Finset.disjoint_left.mp h hi hu]
  · by_cases hu : i ∈ U <;> simp [hi, hu]

/-- The photons of a word without their multiplicity. -/
theorem toFinset_endInventory (Z U : Finset Photon) : (endInventory Z U).toFinset = Z ∪ U := by
  ext i
  simp [endInventory]

/-- The photons of a word are those of its items. -/
theorem count_photonEnds_pos {w : List WordItem} {i : Photon} :
    0 < (photonEnds w).count i ↔ Sum.inl i ∈ w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [Multiset.count_pos] at ih ⊢
    cases a <;> simp [itemEnds, ih]

private theorem endInventory_insert {i : Photon} {Z U : Finset Photon} (hi : i ∉ Z) :
    endInventory (insert i Z) U = {i} + endInventory Z U := by
  simp [endInventory, Finset.insert_val, hi, ← Multiset.singleton_add, add_assoc]

/-- The word with one end of the photon `i` inserted at the position `p`. -/
def insertEnd (i : Photon) (w : List WordItem) (p : ℕ) : List WordItem :=
  w.take p ++ Sum.inl i :: w.drop p

private theorem photonEnds_insertEnd (i : Photon) (w : List WordItem) (p : ℕ) :
    photonEnds (insertEnd i w p) = {i} + photonEnds w := by
  have h := congrArg photonEnds (List.take_append_drop p w)
  simp only [photonEnds_append] at h
  simp only [insertEnd, photonEnds_append, photonEnds_cons, itemEnds, ← h]
  ac_rfl

private theorem massPhotons_insertEnd (i : Photon) (w : List WordItem) (p : ℕ) :
    massPhotons (insertEnd i w p) = massPhotons w := by
  have h := congrArg massPhotons (List.take_append_drop p w)
  simpa only [insertEnd, massPhotons_append, massPhotons_cons, itemMasses, zero_add] using h

/-- The words with one more crossing photon are the words without it, with a position for its
end. -/
theorem sum_wordConfigs_insert {A : Type} [AddCommMonoid A] {Z B : Finset Photon} {i : Photon}
    (hi : i ∉ Z) (hib : i ∉ B) (F : WordConfig → A) :
    (∑ c ∈ wordConfigs (insert i Z) B, F c) =
      ∑ c ∈ wordConfigs Z B, ∑ p ∈ Finset.range (c.2.length + 1), F ⟨c.1, insertEnd i c.2 p⟩ := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij (fun c : Σ _ : WordConfig, ℕ => ⟨c.1.1, insertEnd i c.1.2 c.2⟩)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨c, p⟩ hc
    obtain ⟨hc, hp⟩ := Finset.mem_sigma.mp hc
    rw [mem_wordConfigs] at hc ⊢
    simp [photonEnds_insertEnd, massPhotons_insertEnd, endInventory_insert hi, hc]
  · have hidx (c : WordConfig) (hc : c ∈ wordConfigs Z B) (p : ℕ) (hp : p ≤ c.2.length) :
        (insertEnd i c.2 p).idxOf (Sum.inl i) = p := by
      have hnot : Sum.inl i ∉ c.2 := by
        rw [← count_photonEnds_pos, (mem_wordConfigs.mp hc).2.1, count_endInventory,
          ite_eq_right hi, ite_eq_right (fun h => hib ((mem_wordConfigs.mp hc).1 h))]
        decide
      rw [insertEnd, List.idxOf_append_of_notMem (fun h => hnot (List.mem_of_mem_take h))]
      simp [List.length_take, min_eq_left hp]
    have herase (w : List WordItem) (p : ℕ) (hp : p ≤ w.length) :
        (insertEnd i w p).eraseIdx p = w := by
      have hcut : (w.take p).length = p := by simp [List.length_take, min_eq_left hp]
      rw [insertEnd, List.eraseIdx_append_of_length_le (by omega : (w.take p).length ≤ p), hcut]
      simp
    rintro ⟨c, p⟩ hc ⟨c', p'⟩ hc' h
    obtain ⟨hc, hp⟩ := Finset.mem_sigma.mp hc
    obtain ⟨hc', hp'⟩ := Finset.mem_sigma.mp hc'
    have hp := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    have hp' := Nat.le_of_lt_succ (Finset.mem_range.mp hp')
    change (⟨c.1, insertEnd i c.2 p⟩ : WordConfig) = ⟨c'.1, insertEnd i c'.2 p'⟩ at h
    have hU := congrArg (fun a : WordConfig => a.1) h
    have hw := congrArg (fun a : WordConfig => a.2) h
    change insertEnd i c.2 p = insertEnd i c'.2 p' at hw
    have he : p = p' := by rw [← hidx c hc p hp, ← hidx c' hc' p' hp', hw]
    have hw' : c.2 = c'.2 := by rw [← herase c.2 p hp, ← herase c'.2 p' hp', hw, he]
    cases c
    cases c'
    simp_all
  · rintro ⟨U, w⟩ hw
    obtain ⟨hU, he, hm⟩ := mem_wordConfigs.mp hw
    have hmem : Sum.inl i ∈ w := count_photonEnds_pos.mp (by
      rw [he, endInventory_insert hi, Multiset.count_add]
      simp)
    obtain ⟨p, s, rfl⟩ := List.append_of_mem hmem
    have hcut : (p ++ s).take p.length = p := List.take_left
    have hd : (p ++ s).drop p.length = s := List.drop_left
    refine ⟨⟨⟨U, p ++ s⟩, p.length⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · refine mem_wordConfigs.mpr ⟨hU, ?_, ?_⟩
      · rw [endInventory_insert hi] at he
        have he' : {i} + photonEnds (p ++ s) = {i} + endInventory Z U := by
          rw [← photonEnds_insertEnd i (p ++ s) p.length]
          simpa only [insertEnd, hcut, hd] using he
        exact add_left_cancel he'
      · simpa only [← massPhotons_insertEnd i (p ++ s) p.length, insertEnd, hcut, hd] using hm
    · simp only [Finset.mem_range, List.length_append]
      omega
    · simp [insertEnd, hcut, hd]

/-- If no photon is open after the first part of a word, the two parts have no common photon. -/
private theorem photonEnds_split {Z U : Finset Photon} {P Q : Multiset Photon}
    (hZU : Disjoint Z U) (h : P + Q = endInventory Z U) (hP : openPhotons P = ∅) :
    P.toFinset ⊆ U ∧ P = endInventory ∅ P.toFinset ∧ Q = endInventory Z (U \ P.toFinset) := by
  have hh (i : Photon) := congrArg (Multiset.count i) h
  simp only [Multiset.count_add, count_endInventory] at hh
  have hn (i : Photon) : P.count i ≠ 1 := by
    intro hi
    have hm := (mem_openPhotons P i).mpr hi
    rw [hP] at hm
    exact Finset.notMem_empty i hm
  have hc (i : Photon) : i ∈ P.toFinset ↔ 0 < P.count i := by
    rw [Multiset.mem_toFinset, Multiset.count_pos]
  have hmem : P.toFinset ⊆ U := by
    intro i hi
    have hh := hh i
    have hn := hn i
    have hi := (hc i).mp hi
    by_contra hu
    by_cases hz : i ∈ Z
    · rw [ite_eq_left hz, ite_eq_right hu, add_zero] at hh
      omega
    · rw [ite_eq_right hz, ite_eq_right hu, add_zero] at hh
      omega
  refine ⟨hmem, Multiset.ext.mpr fun i => ?_, Multiset.ext.mpr fun i => ?_⟩ <;>
    rw [count_endInventory]
  · have hh := hh i
    have hn := hn i
    by_cases hp : i ∈ P.toFinset
    · have hu := hmem hp
      have hz : i ∉ Z := fun hz => Finset.disjoint_left.mp hZU hz hu
      have hp' := (hc i).mp hp
      simp only [ite_eq_left hp, ite_eq_right hz, ite_eq_left hu, Finset.notMem_empty, ↓reduceIte,
        zero_add] at hh ⊢
      omega
    · have hp' : ¬ 0 < P.count i := fun h => hp ((hc i).mpr h)
      simp only [ite_eq_right hp, Finset.notMem_empty, ↓reduceIte, zero_add]
      omega
  · have hh := hh i
    have hn := hn i
    by_cases hp : i ∈ P.toFinset
    · have hu := hmem hp
      have hz : i ∉ Z := fun hz => Finset.disjoint_left.mp hZU hz hu
      have hp' := (hc i).mp hp
      have hdiff : i ∉ U \ P.toFinset := fun hh => (Finset.mem_sdiff.mp hh).2 hp
      simp only [ite_eq_right hdiff, ite_eq_right hz, ite_eq_left hu, zero_add] at hh ⊢
      omega
    · have hp' : ¬ 0 < P.count i := fun h => hp ((hc i).mpr h)
      have hd : i ∈ U \ P.toFinset ↔ i ∈ U := by simp [hp]
      simp only [hd]
      omega

/-- The mass insertions of the two parts of a word have no common photon. -/
private theorem massPhotons_split {M : Finset Photon} {P Q : Multiset Photon} (h : P + Q = M.val) :
    P = P.toFinset.val ∧ Q = Q.toFinset.val ∧
    Disjoint P.toFinset Q.toFinset ∧ P.toFinset ∪ Q.toFinset = M := by
  have hh (i : Photon) := congrArg (Multiset.count i) h
  simp only [Multiset.count_add, count_finset_val] at hh
  have hp (i : Photon) : i ∈ P.toFinset ↔ 0 < P.count i := by simp [Multiset.count_pos]
  have hq (i : Photon) : i ∈ Q.toFinset ↔ 0 < Q.count i := by simp [Multiset.count_pos]
  have hb (i : Photon) : P.count i + Q.count i ≤ 1 := (hh i).trans_le (by split <;> omega)
  refine ⟨Multiset.ext.mpr fun i => ?_, Multiset.ext.mpr fun i => ?_, Finset.disjoint_left.mpr ?_,
    ?_⟩
  · rw [count_finset_val]
    have h := hb i
    by_cases hi : i ∈ P.toFinset
    · rw [ite_eq_left hi]; have := (hp i).mp hi; omega
    · rw [ite_eq_right hi]; have : ¬ 0 < P.count i := fun h => hi ((hp i).mpr h); omega
  · rw [count_finset_val]
    have h := hb i
    by_cases hi : i ∈ Q.toFinset
    · rw [ite_eq_left hi]; have := (hq i).mp hi; omega
    · rw [ite_eq_right hi]; have : ¬ 0 < Q.count i := fun h => hi ((hq i).mpr h); omega
  · intro i hpi hqi
    have := hb i
    rw [hp] at hpi
    rw [hq] at hqi
    omega
  · ext i
    simp only [Finset.mem_union, hp, hq]
    have he := hh i
    by_cases hi : i ∈ M <;> simp [hi] at he ⊢ <;> omega

/-- A first part without an open photon is a closed word, and the rest is a word on the other
photons. -/
private theorem wordConfigs_split {Z B : Finset Photon} (hZB : Disjoint Z B) {U : Finset Photon}
    {p w : List WordItem} (hc : (⟨U, p ++ w⟩ : WordConfig) ∈ wordConfigs Z B)
    (ho : openPhotons (photonEnds p) = ∅) :
    let U₁ := (photonEnds p).toFinset
    let B₁ := U₁ ∪ (massPhotons p).toFinset
    B₁ ⊆ B ∧ (⟨U₁, p⟩ : WordConfig) ∈ wordConfigs ∅ B₁ ∧
      (⟨U \ U₁, w⟩ : WordConfig) ∈ wordConfigs Z (B \ B₁) ∧ U₁ ⊆ U := by
  obtain ⟨hU, hends, hm⟩ := mem_wordConfigs.mp hc
  rw [photonEnds_append] at hends
  rw [massPhotons_append] at hm
  obtain ⟨hUp, he₁, he₂⟩ := photonEnds_split (hZB.mono_right hU) hends ho
  obtain ⟨hm₁, hm₂, hmD, hmU⟩ := massPhotons_split hm
  let U₁ := (photonEnds p).toFinset
  let M₁ := (massPhotons p).toFinset
  let M₂ := (massPhotons w).toFinset
  have h₁ : M₁ ⊆ B \ U := hmU ▸ Finset.subset_union_left
  change U₁ ∪ M₁ ⊆ B ∧ _ ∧ _ ∧ _
  refine ⟨Finset.union_subset (hUp.trans hU) (h₁.trans Finset.sdiff_subset), ?_, ?_, hUp⟩
  · refine mem_wordConfigs.mpr ⟨Finset.subset_union_left, he₁, ?_⟩
    have h : (U₁ ∪ M₁) \ U₁ = M₁ := by
      ext i
      have hk (hi : i ∈ M₁) : i ∉ U₁ := fun hu =>
        (Finset.mem_sdiff.mp (h₁ hi)).2 (hUp hu)
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [h, ← hm₁]
  · refine mem_wordConfigs.mpr ⟨?_, he₂, ?_⟩
    · intro i hi
      obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.mp hi
      refine Finset.mem_sdiff.mpr ⟨hU hi, ?_⟩
      intro hh
      exact (Finset.mem_union.mp hh).elim hi' (fun hm => (Finset.mem_sdiff.mp (h₁ hm)).2 hi)
    · have h : (B \ (U₁ ∪ M₁)) \ (U \ U₁) = M₂ := by
        ext i
        have he : i ∈ M₁ ∨ i ∈ M₂ ↔ i ∈ B ∧ i ∉ U := by
          rw [← Finset.mem_union, hmU, Finset.mem_sdiff]
        have hd : i ∈ M₁ → i ∉ M₂ := fun h => Finset.disjoint_left.mp hmD h
        have hh := fun hi : i ∈ U₁ => hUp hi
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        tauto
      rw [h, ← hm₂]

/-- A closed word and a word on the other photons together are a word. -/
private theorem wordConfigs_append {Z B B₁ : Finset Photon} (h₁ : B₁ ⊆ B)
    {c₁ c₂ : WordConfig} (hc₁ : c₁ ∈ wordConfigs ∅ B₁) (hc₂ : c₂ ∈ wordConfigs Z (B \ B₁)) :
    (⟨c₁.1 ∪ c₂.1, c₁.2 ++ c₂.2⟩ : WordConfig) ∈ wordConfigs Z B := by
  obtain ⟨hU₁, he₁, hm₁⟩ := mem_wordConfigs.mp hc₁
  obtain ⟨hU₂, he₂, hm₂⟩ := mem_wordConfigs.mp hc₂
  refine mem_wordConfigs.mpr ⟨Finset.union_subset (hU₁.trans h₁) (hU₂.trans Finset.sdiff_subset),
    ?_, ?_⟩
  · rw [photonEnds_append, he₁, he₂]
    apply Multiset.ext.mpr
    intro i
    simp only [Multiset.count_add, count_endInventory, Finset.notMem_empty, ↓reduceIte, zero_add]
    by_cases h₁' : i ∈ c₁.1
    · have h₂' : i ∉ c₂.1 := fun h => (Finset.mem_sdiff.mp (hU₂ h)).2 (hU₁ h₁')
      simp [h₁', h₂', Nat.add_comm]
    · simp [h₁']
  · rw [massPhotons_append, hm₁, hm₂]
    apply Multiset.ext.mpr
    intro i
    simp only [Multiset.count_add, count_finset_val, Finset.mem_sdiff, Finset.mem_union]
    have ha := fun h : i ∈ c₁.1 => hU₁ h
    have hb := fun h : i ∈ c₂.1 => Finset.mem_sdiff.mp (hU₂ h)
    have hh := fun h : i ∈ B₁ => h₁ h
    split <;> split <;> split <;> tauto

end Reindex

section ProductIntegrals

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]
variable {t u : Times}

private theorem insertValues_union {E : Type} {U V : Finset Photon} (h : Disjoint U V)
    (z : (U → E) × (V → E)) (x : Photon → E) :
    insertValues (U ∪ V) (Equiv.piFinsetUnion (fun _ => E) h z) x =
      insertValues U z.1 (insertValues V z.2 x) := by
  funext i
  by_cases hi : i ∈ U
  · rw [insertValues_of_mem hi, insertValues_of_mem (Finset.mem_union_left V hi),
      Equiv.piFinsetUnion_left]
  · by_cases hj : i ∈ V
    · rw [insertValues_of_notMem hi, insertValues_of_mem hj,
        insertValues_of_mem (Finset.mem_union_right U hj), Equiv.piFinsetUnion_right]
    · have hh : i ∉ U ∪ V := by simp [hi, hj]
      simp [insertValues_of_notMem hi, insertValues_of_notMem hj, insertValues_of_notMem hh]

private theorem densityProduct_union {U V : Finset Photon} (h : Disjoint U V)
    (y : (U → Fin D → ℝ) × (V → Fin D → ℝ)) :
    densityProduct t u (U ∪ V) (Equiv.piFinsetUnion (fun _ => Fin D → ℝ) h y) =
      densityProduct t u U y.1 * densityProduct t u V y.2 := by
  let Y := insertValues U y.1 (insertValues V y.2 (0 : MomentumSample D))
  have hY := insertValues_union h y (0 : MomentumSample D)
  let f := fun i : Photon => photonDensity ⟨u i, t i⟩ (Y i)
  have hm : densityProduct t u (U ∪ V) (Equiv.piFinsetUnion (fun _ => Fin D → ℝ) h y) =
      ∏ i : ↥(U ∪ V), f i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hh := congrFun hY i.val
    rw [insertValues_of_mem i.property] at hh
    rw [hh]
  have hh : (∏ i : ↥(U ∪ V), f i) = (∏ i : U, f i) * ∏ i : V, f i := by
    simp only [Finset.prod_coe_sort, Finset.prod_union h]
  rw [hm, hh]
  unfold densityProduct
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [f, Y]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [f, Y, insertValues_of_notMem (Finset.disjoint_right.mp h i.property)]

/-- The function depends only on the photons of `S`. -/
def DependsOnPhotons (S : Finset Photon) (F : Kernel D 𝔅) : Prop :=
  ∀ (r r' : IndexSample D) (y y' : MomentumSample D), (∀ i ∈ S, r i = r' i) →
    (∀ i ∈ S, y i = y' i) → F.val r y = F.val r' y'

/-- The product of two such functions. -/
theorem DependsOnPhotons.mul {S : Finset Photon} {F G : Kernel D 𝔅} (hf : DependsOnPhotons S F)
    (hg : DependsOnPhotons S G) : DependsOnPhotons S (F * G) := by
  intro r r' y y' hr hy
  change F.val r y * G.val r y = F.val r' y' * G.val r' y'
  rw [hf r r' y y' hr hy, hg r r' y y' hr hy]

/-- The set of photons can be enlarged. -/
theorem DependsOnPhotons.mono {S W : Finset Photon} {F : Kernel D 𝔅} (hf : DependsOnPhotons S F)
    (h : S ⊆ W) : DependsOnPhotons W F :=
  fun r r' y y' hr hy => hf r r' y y' (fun i hi => hr i (h hi)) (fun i hi => hy i (h hi))

/-- A constant depends on no photon. -/
theorem dependsOnPhotons_const (S : Finset Photon) (a : 𝔅) :
    DependsOnPhotons S (constKernel (D := D) a) :=
  fun _ _ _ _ _ _ => rfl

private theorem insertValues_eq_left {E : Type} {S U V : Finset Photon} (h : Disjoint S V)
    (l : U → E) (r : V → E) (x : Photon → E) :
    ∀ i ∈ S, insertValues U l (insertValues V r x) i = insertValues U l x i := by
  intro i hi
  by_cases hm : i ∈ U
  · simp [insertValues_of_mem hm]
  · have hn := fun hn => Finset.disjoint_left.mp h hi hn
    simp [insertValues_of_notMem hm, insertValues_of_notMem hn]

private theorem insertValues_eq_right {E : Type} {S U V : Finset Photon} (h : Disjoint S U)
    (l : U → E) (r : V → E) (x : Photon → E) :
    ∀ i ∈ S, insertValues U l (insertValues V r x) i = insertValues V r x i :=
  fun _ hi => insertValues_of_notMem (Finset.disjoint_left.mp h hi)

/-- The integrand of a product of functions without a common photon is a product. -/
private theorem smul_mul_insertValues {U V S W : Finset Photon} (h : Disjoint U V)
    {F G : Kernel D 𝔅} (hf : DependsOnPhotons S F) (hg : DependsOnPhotons W G) (hs : Disjoint S V)
    (hw : Disjoint W U) (x : MomentumSample D) (r : (U → Fin D) × (V → Fin D))
    (y : (U → Fin D → ℝ) × (V → Fin D → ℝ)) :
    let er := Equiv.piFinsetUnion (fun _ : Photon => Fin D) h
    let e := Equiv.piFinsetUnion (fun _ : Photon => Fin D → ℝ) h
    densityProduct t u (U ∪ V) (e y) •
      (F * G).val (insertValues (U ∪ V) (er r) 0) (insertValues (U ∪ V) (e y) x) =
    (densityProduct t u U y.1 • F.val (insertValues U r.1 0) (insertValues U y.1 x)) *
      (densityProduct t u V y.2 • G.val (insertValues V r.2 0) (insertValues V y.2 x)) := by
  dsimp only
  rw [densityProduct_union h, insertValues_union h, insertValues_union h]
  simp only [Subalgebra.coe_mul, Pi.mul_apply]
  rw [hf _ _ _ _ (insertValues_eq_left hs r.1 r.2 0) (insertValues_eq_left hs y.1 y.2 x),
    hg _ _ _ _ (insertValues_eq_right hw r.1 r.2 0) (insertValues_eq_right hw y.1 y.2 x)]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The theorem of Fubini for given indices. -/
private theorem integral_mul_kernel [CompleteSpace 𝔅]
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (x : MomentumSample D) {U V S W : Finset Photon} (h : Disjoint U V) {F G : Kernel D 𝔅}
    (hf : DependsOnPhotons S F) (hg : DependsOnPhotons W G) (hs : Disjoint S V) (hw : Disjoint W U)
    (r : (U → Fin D) × (V → Fin D)) :
    (∫ y, densityProduct t u (U ∪ V) y •
      (F * G).val (insertValues (U ∪ V) (Equiv.piFinsetUnion (fun _ => Fin D) h r) 0)
        (insertValues (U ∪ V) y x)) =
    (∫ y, densityProduct t u U y • F.val (insertValues U r.1 0) (insertValues U y x)) *
      ∫ y, densityProduct t u V y • G.val (insertValues V r.2 0) (insertValues V y x) := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ : Photon => Fin D → ℝ) h
  let H := fun y => densityProduct t u (U ∪ V) y •
      (F * G).val (insertValues (U ∪ V) (Equiv.piFinsetUnion (fun _ => Fin D) h r) 0)
        (insertValues (U ∪ V) y x)
  let f := fun y => densityProduct t u U y • F.val (insertValues U r.1 0) (insertValues U y x)
  let g := fun y => densityProduct t u V y • G.val (insertValues V r.2 0) (insertValues V y x)
  have he : MeasurePreserving e (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact volume_preserving_piFinsetUnion _ h
  change (∫ y, H y) = (∫ y, f y) * ∫ y, g y
  calc
    _ = ∫ y, H (e y) ∂volume.prod volume := (he.integral_comp' H).symm
    _ = ∫ y : (U → Fin D → ℝ) × (V → Fin D → ℝ), f y.1 * g y.2 ∂volume.prod volume :=
      integral_congr_ae (Filter.Eventually.of_forall (smul_mul_insertValues h hf hg hs hw x r))
    _ = _ := integral_prod_bilin (ContinuousLinearMap.mul ℂ 𝔅)
      (integrable_kernel ht hu x U (insertValues U r.1 0) F)
      (integrable_kernel ht hu x V (insertValues V r.2 0) G)

/-- **The average of a product** is the product of the averages, if the two factors have no common
photon. -/
theorem photonAverage_mul [CompleteSpace 𝔅] (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (x : MomentumSample D) {U V S W : Finset Photon} (h : Disjoint U V) {F G : Kernel D 𝔅}
    (hf : DependsOnPhotons S F) (hg : DependsOnPhotons W G) (hs : Disjoint S V)
    (hw : Disjoint W U) :
    photonAverage 𝔅 ht hu x (U ∪ V) (F * G) =
      photonAverage 𝔅 ht hu x U F * photonAverage 𝔅 ht hu x V G := by
  let er := Equiv.piFinsetUnion (fun _ : Photon => Fin D) h
  simp only [photonAverage, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← er.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => integral_mul_kernel ht hu x h hf hg hs hw (r, s)

/-- A constant factor at the right can be taken out of the average. -/
theorem photonAverage_mul_const [CompleteSpace 𝔅] (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (x : MomentumSample D) (U : Finset Photon) (F : Kernel D 𝔅) (a : 𝔅) :
    photonAverage 𝔅 ht hu x U (F * constKernel a) = photonAverage 𝔅 ht hu x U F * a := by
  simp only [photonAverage, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := (ContinuousLinearMap.mul ℂ 𝔅).flip a |>.integral_comp_comm
    (integrable_kernel ht hu x U (insertValues U r 0) F)
  simpa [Function.comp_def, smul_mul_assoc, constKernel] using h

/-- The average over no photon is the value of the function. -/
theorem photonAverage_empty [CompleteSpace 𝔅] (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (x : MomentumSample D) (F : Kernel D 𝔅) : photonAverage 𝔅 ht hu x ∅ F = F.val 0 x := by
  have h {E : Type} (z : (∅ : Finset Photon) → E) (c : Photon → E) : insertValues ∅ z c = c := by
    funext i
    exact insertValues_of_notMem (Finset.notMem_empty i)
  simp [photonAverage, h, densityProduct, Measure.volume_pi_eq_dirac (fun _ => (0 : Fin D → ℝ))]

end ProductIntegrals

section ClosedCuts

/-- The words without crossing photons, except the empty word. -/
def closedWordConfigs (B : Finset Photon) : Finset WordConfig :=
  (wordConfigs ∅ B).filter fun c => c.2 ≠ []

/-- The words with a position behind which no photon is open. -/
private def closedCuts (Z B : Finset Photon) : Finset (Σ _ : WordConfig, ℕ) :=
  (wordConfigs Z B).sigma fun c => (Finset.range c.2.length).filter fun p =>
    openPhotons (photonEnds (c.2.take (p + 1))) = ∅

/-- The pairs of a closed word on a part of `B` and a word on the rest of `B`. -/
private def separatedConfigs (Z B : Finset Photon) :
    Finset (Σ _ : Finset Photon, WordConfig × WordConfig) :=
  B.powerset.sigma fun C => closedWordConfigs C ×ˢ wordConfigs Z (B \ C)

/-- The two words of such a pair, one behind the other, with the position between them. -/
private def joinCut (a : Σ _ : Finset Photon, WordConfig × WordConfig) : Σ _ : WordConfig, ℕ :=
  ⟨⟨a.2.1.1 ∪ a.2.2.1, a.2.1.2 ++ a.2.2.2⟩, a.2.1.2.length - 1⟩

private theorem mem_separatedConfigs {Z B : Finset Photon}
    {a : Σ _ : Finset Photon, WordConfig × WordConfig} :
    a ∈ separatedConfigs Z B ↔
      a.1 ⊆ B ∧ (a.2.1 ∈ wordConfigs ∅ a.1 ∧ a.2.1.2 ≠ []) ∧
        a.2.2 ∈ wordConfigs Z (B \ a.1) := by
  simp [separatedConfigs, closedWordConfigs]

private theorem mem_closedCuts {Z B : Finset Photon} {a : Σ _ : WordConfig, ℕ} :
    a ∈ closedCuts Z B ↔
      a.1 ∈ wordConfigs Z B ∧ a.2 < a.1.2.length ∧
        openPhotons (photonEnds (a.1.2.take (a.2 + 1))) = ∅ := by
  simp [closedCuts]

private theorem joinCut_mem {Z B : Finset Photon} {a : Σ _ : Finset Photon, WordConfig × WordConfig}
    (ha : a ∈ separatedConfigs Z B) : joinCut a ∈ closedCuts Z B := by
  obtain ⟨hU, ⟨hl, hn⟩, hr⟩ := mem_separatedConfigs.mp ha
  have hp := List.length_pos_iff.mpr hn
  have hh : a.2.1.2.length - 1 + 1 = a.2.1.2.length := by omega
  refine mem_closedCuts.mpr ⟨wordConfigs_append hU hl hr, ?_, ?_⟩
  · change a.2.1.2.length - 1 < (a.2.1.2 ++ a.2.2.2).length
    rw [List.length_append]
    omega
  · change openPhotons (photonEnds ((a.2.1.2 ++ a.2.2.2).take (a.2.1.2.length - 1 + 1))) = ∅
    rw [hh, List.take_left, (mem_wordConfigs.mp hl).2.1, openPhotons_endInventory ∅ _ (by simp)]

private theorem joinCut_take {Z B : Finset Photon}
    {a : Σ _ : Finset Photon, WordConfig × WordConfig} (ha : a ∈ separatedConfigs Z B) :
    (joinCut a).1.2.take ((joinCut a).2 + 1) = a.2.1.2 := by
  have hp := List.length_pos_iff.mpr (mem_separatedConfigs.mp ha).2.1.2
  simp only [joinCut, show a.2.1.2.length - 1 + 1 = a.2.1.2.length by omega, List.take_left]

private theorem joinCut_drop {Z B : Finset Photon}
    {a : Σ _ : Finset Photon, WordConfig × WordConfig} (ha : a ∈ separatedConfigs Z B) :
    (joinCut a).1.2.drop ((joinCut a).2 + 1) = a.2.2.2 := by
  have hp := List.length_pos_iff.mpr (mem_separatedConfigs.mp ha).2.1.2
  simp only [joinCut, show a.2.1.2.length - 1 + 1 = a.2.1.2.length by omega, List.drop_left]

/-- A closed word determines its integrated photons and all its photons. -/
private theorem support_of_mem_wordConfigs {B : Finset Photon} {c : WordConfig}
    (hc : c ∈ wordConfigs ∅ B) :
    (photonEnds c.2).toFinset = c.1 ∧ (photonEnds c.2).toFinset ∪ (massPhotons c.2).toFinset =
      B := by
  obtain ⟨h, he, hm⟩ := mem_wordConfigs.mp hc
  simp only [he, hm, toFinset_endInventory, Finset.empty_union, Finset.val_toFinset]
  exact ⟨trivial, Finset.union_sdiff_of_subset h⟩

private theorem injOn_joinCut {Z B : Finset Photon} :
    Set.InjOn joinCut (separatedConfigs Z B : Set (Σ _ : Finset Photon,
      WordConfig × WordConfig)) := by
  intro a ha b hb h
  have ha' := mem_separatedConfigs.mp ha
  have hb' := mem_separatedConfigs.mp hb
  have hL : a.2.1.2 = b.2.1.2 := by rw [← joinCut_take ha, h, joinCut_take hb]
  have hR : a.2.2.2 = b.2.2.2 := by rw [← joinCut_drop ha, h, joinCut_drop hb]
  have hB : a.1 = b.1 := by
    rw [← (support_of_mem_wordConfigs ha'.2.1.1).2, hL, (support_of_mem_wordConfigs hb'.2.1.1).2]
  have hU : a.2.1.1 = b.2.1.1 := by
    rw [← (support_of_mem_wordConfigs ha'.2.1.1).1, hL, (support_of_mem_wordConfigs hb'.2.1.1).1]
  have recover {C : Finset Photon} {c d : WordConfig} (hc : c ∈ wordConfigs ∅ C)
      (hd : d ∈ wordConfigs Z (B \ C)) : (c.1 ∪ d.1) \ c.1 = d.1 := by
    have h : Disjoint c.1 d.1 := Finset.disjoint_left.mpr fun i hi hj =>
      (Finset.mem_sdiff.mp ((mem_wordConfigs.mp hd).1 hj)).2 ((mem_wordConfigs.mp hc).1 hi)
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hi := fun h₁ : i ∈ c.1 => Finset.disjoint_left.mp h h₁
    tauto
  have hv : a.2.2.1 = b.2.2.1 := by
    rw [← recover ha'.2.1.1 ha'.2.2, ← recover hb'.2.1.1 hb'.2.2]
    have he := congrArg (fun (v : Σ _ : WordConfig, ℕ) => v.1.1) h
    change a.2.1.1 ∪ a.2.2.1 = b.2.1.1 ∪ b.2.2.1 at he
    rw [he, hU]
  rcases a with ⟨C, ⟨⟨U, p⟩, ⟨V, q⟩⟩⟩
  rcases b with ⟨C', ⟨⟨U', p'⟩, ⟨V', q'⟩⟩⟩
  simp_all

private theorem surjOn_joinCut {Z B : Finset Photon} (hZB : Disjoint Z B) :
    Set.SurjOn joinCut (separatedConfigs Z B : Set (Σ _ : Finset Photon, WordConfig × WordConfig))
      (closedCuts Z B : Set (Σ _ : WordConfig, ℕ)) := by
  rintro ⟨⟨U, w⟩, n⟩ hc
  obtain ⟨hc, hn, ho⟩ := mem_closedCuts.mp hc
  let p := w.take (n + 1)
  let q := w.drop (n + 1)
  have hw : p ++ q = w := List.take_append_drop _ _
  have hp : p.length = n + 1 := by
    simp [p, List.length_take, min_eq_left (Nat.succ_le_of_lt hn)]
  have hne : p ≠ [] := by intro h; simp [h] at hp
  obtain ⟨hC, hl, hr, hsub⟩ := wordConfigs_split hZB
      (show (⟨U, p ++ q⟩ : WordConfig) ∈ wordConfigs Z B by
    rwa [hw]) ho
  refine ⟨⟨(photonEnds p).toFinset ∪ (massPhotons p).toFinset,
    (⟨(photonEnds p).toFinset, p⟩, ⟨U \ (photonEnds p).toFinset, q⟩)⟩,
    mem_separatedConfigs.mpr ⟨hC, ⟨hl, hne⟩, hr⟩, ?_⟩
  simp [joinCut, hw, hp, Finset.union_sdiff_of_subset hsub]

/-- **The sum over the positions without an open photon** is a sum over a closed word and a word on
the other photons. -/
theorem sum_closedCuts {A : Type} [AddCommMonoid A] {Z B : Finset Photon} (hZB : Disjoint Z B)
    (F : Finset Photon → List WordItem → List WordItem → A) :
    (∑ c ∈ wordConfigs Z B, ∑ j ∈ Finset.range c.2.length,
      if openPhotons (photonEnds (c.2.take (j + 1))) = ∅ then
        F c.1 (c.2.take (j + 1)) (c.2.drop (j + 1)) else 0) =
    ∑ C ∈ B.powerset, ∑ a ∈ closedWordConfigs C, ∑ b ∈ wordConfigs Z (B \ C),
      F (a.1 ∪ b.1) a.2 b.2 := by
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_sigma']
  calc
    _ = ∑ a ∈ separatedConfigs Z B, F (a.2.1.1 ∪ a.2.2.1) a.2.1.2 a.2.2.2 :=
      (Finset.sum_nbij joinCut (fun _ ha => joinCut_mem ha) injOn_joinCut (surjOn_joinCut hZB)
        (fun a ha => by rw [joinCut_take ha, joinCut_drop ha]; rfl)).symm
    _ = _ := by simp only [separatedConfigs, Finset.sum_sigma, Finset.sum_product]

end ClosedCuts

end WardWords

end

end QED.FourLoop.GroupV.SoftLimit
