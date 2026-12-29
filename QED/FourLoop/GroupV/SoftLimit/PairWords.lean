/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.GammaRepWord
public import QED.FourLoop.GroupV.SoftLimit.Strip
public import QED.DimReg.FormalTraceInner
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# A pair of half words: the projections as traces

A word with an external vertex is made of two halves, `joinHalves h g`: the half `h` before the
external vertex, and the half `g` behind it, which is read from its outer end. This file writes the
parametric readings of such a word as integrals over the momenta of all its photons, for real
momenta and with the scales of the photons in the densities. The integrand is still a trace over the
whole word.

* `HasScaledIntegral`: a function of the momenta is integrable, and its integral is a given number
  with the times and the scales of the photons as factors.
* `hasScaledIntegral_charge`, `hasScaledIntegral_pauliRest`, `hasScaledIntegral_pauliTransfer`: the
  charge, and the two parts of the magnetic moment, as such integrals. They follow from
  `integral_wordMatrix_eq_wordIntegral`.
* `snd_wordMatrix_dual`: in dual numbers the derivative of a word in the transfer is the sum over
  the lines with one transfer vertex in the line.
* `orderedProduct_joinHalves`: the product along a word is the product of its two halves with the
  external vertex between them.

`PairIntegral` divides the traces into the two halves and integrates over the photons with both ends
in one half.
-/

@[expose] public section

open QED QED.FourLoop QED.WickModel QED.DimReg QED.DimReg.DilVal MeasureTheory Set
open QED.FourLoop.GroupV.Word
open QED.DimReg.FormalTrace (Letter Factor countF countF_append)
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace WordPair

/-- The word with the half `h` before the external vertex and the half `g` behind it; both halves
are read from the outer end. -/
def joinHalves (h g : List (Point 4)) : List (Point 4) := h ++ .external :: g.reverse

/-- The photons with exactly one end in `w`. -/
def openPhotons (w : List (Point 4)) : Finset Photon :=
  Finset.univ.filter fun i => w.count (.photon i) = 1

/-- The photons over a line are the photons that are open after the points before the line. -/
theorem photonsOver_eq_openPhotons (w : List (Point 4)) (e : ℕ) :
    photonsOver w e = openPhotons (w.take (e + 1)) := rfl

/-- The photons of a word are those that occur in it. -/
theorem mem_wordPhotons {i : Photon} {w : List (Point 4)} :
    i ∈ wordPhotons w ↔ Point.photon i ∈ w := by
  simp [wordPhotons]

/-- The photons over a line are photons of the word. -/
theorem photonsOver_subset_wordPhotons (w : List (Point 4)) (e : ℕ) :
    photonsOver w e ⊆ wordPhotons w := by
  intro i hi
  rw [photonsOver, Finset.mem_filter] at hi
  apply mem_wordPhotons.mpr
  apply List.mem_of_mem_take
  exact List.count_pos_iff.mp (by rw [hi.2]; decide)

/-- The crossing photons occur in each half. -/
private theorem crossing_subset_wordPhotons {Z : Finset Photon} {w : List (Point 4)}
    (hw : IsHalfWordOn Z w) :
    Z ⊆ wordPhotons w := by
  intro i hi
  exact mem_wordPhotons.mpr (List.count_pos_iff.mp (by rw [hw.1 i hi]; decide))

/-- The photons of the word are the crossing photons and those with both ends in one half. -/
theorem wordPhotons_joinHalves {Z : Finset Photon} {h g : List (Point 4)} (hh : IsHalfWordOn Z h) :
    wordPhotons (joinHalves h g) = Z ∪ (sidePhotons Z h ∪ sidePhotons Z g) := by
  ext i
  simp only [mem_wordPhotons, joinHalves, List.mem_append, List.mem_cons, List.mem_reverse,
    reduceCtorEq, false_or, Finset.mem_union, sidePhotons, Finset.mem_sdiff]
  by_cases hi : i ∈ Z
  · simp [hi, mem_wordPhotons.mp (crossing_subset_wordPhotons hh hi)]
  · simp [hi]

/-- A photon that does not cross has both ends or no end in a half. -/
private theorem count_photon_of_notMem {Z : Finset Photon} {w : List (Point 4)}
    (hw : IsHalfWordOn Z w) {i : Photon} (hi : i ∉ Z) :
    w.count (.photon i) = if i ∈ sidePhotons Z w then 2 else 0 := by
  rcases hw.2.1 i hi with h | h
  · simp [h, sidePhotons, mem_wordPhotons, List.count_eq_zero.mp h]
  · have hm := List.count_pos_iff.mp (show 0 < w.count (.photon i) by rw [h]; decide)
    simp [h, sidePhotons, mem_wordPhotons, hm, hi]

/-- Each photon of the word has two ends in it. -/
theorem hasEnds_joinHalves {Z : Finset Photon} {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hg : IsHalfWordOn Z g) (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) :
    HasEnds (wordPhotons (joinHalves h g)) (joinHalves h g) := by
  intro i
  rw [wordPhotons_joinHalves hh]
  simp only [joinHalves, List.count_append, List.count_cons, List.count_reverse, Finset.mem_union]
  by_cases hi : i ∈ Z
  · simp [hi, hh.1 i hi, hg.1 i hi]
  · rw [count_photon_of_notMem hh hi, count_photon_of_notMem hg hi]
    by_cases hl : i ∈ sidePhotons Z h
    · have hr := Finset.disjoint_left.mp hd hl
      simp [hi, hl, hr]
    · simp [hi, hl]

/-- The word has one external vertex and no transfer vertex. -/
theorem count_vertices_joinHalves {Z : Finset Photon} {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hg : IsHalfWordOn Z g) :
    (joinHalves h g).count .external = 1 ∧ (joinHalves h g).count .transfer = 0 := by
  rcases hh with ⟨_, _, hp, hk, _⟩
  rcases hg with ⟨_, _, hp', hk', _⟩
  simp [joinHalves, List.count_eq_zero.mpr hp, List.count_eq_zero.mpr hk,
    List.count_eq_zero.mpr hp', List.count_eq_zero.mpr hk']

/-- The word has one line for each point of the two halves. -/
theorem lineCount_joinHalves (h g : List (Point 4)) :
    lineCount (joinHalves h g) = h.length + g.length := by
  simp [joinHalves, lineCount]

/-- A line before the external vertex has the photons that it has in the first half. -/
theorem photonsOver_joinHalves_left (h g : List (Point 4)) {e : ℕ} (he : e < h.length) :
    photonsOver (joinHalves h g) e = photonsOver h e := by
  simp [photonsOver, joinHalves, List.take_append_of_le_length (by omega : e + 1 ≤ h.length)]

/-- A line behind the external vertex has the photons that it has in the second half, counted from
the outer end. -/
theorem photonsOver_joinHalves_right {h g : List (Point 4)}
    (he : HasEnds (wordPhotons (joinHalves h g)) (joinHalves h g)) {p : ℕ} (hp : p < g.length) :
    photonsOver (joinHalves h g) (h.length + (g.length - 1 - p)) = photonsOver g p := by
  let n := h.length + (g.length - 1 - p) + 1
  have hn : n - h.length = g.length - p := by dsimp [n]; omega
  have hnt : 0 < n - h.length := by omega
  have ht : (joinHalves h g).take n ++ (g.take (p + 1)).reverse = joinHalves h g := by
    have hd : (joinHalves h g).drop n = (g.take (p + 1)).reverse := by
      rw [joinHalves, show n = h.length + (n - h.length) by dsimp [n]; omega,
        List.drop_length_add_append]
      have hsub : n - h.length = (g.length - (p + 1)) + 1 := by omega
      rw [hsub, List.drop_succ_cons, List.drop_reverse]
      congr 2
      omega
    rw [← hd, List.take_append_drop]
  ext i
  simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and]
  change (((joinHalves h g).take n).count (.photon i) = 1) ↔ _
  have hc := congrArg (List.count (.photon i)) ht
  rw [List.count_append, List.count_reverse, he] at hc
  split at hc <;> omega

/-- Over each line of the word there is a photon. -/
theorem isCovered_joinHalves {Z : Finset Photon} {h g : List (Point 4)} (hh : IsHalfWordOn Z h)
    (hg : IsHalfWordOn Z g) (hd : Disjoint (sidePhotons Z h) (sidePhotons Z g)) :
    IsCovered (joinHalves h g) := by
  intro e he
  by_cases hl : e < h.length
  · exact photonsOver_joinHalves_left h g hl ▸ hh.2.2.2.2 e hl
  · have he' : e < h.length + g.length := by simpa [lineCount_joinHalves] using he
    let p := h.length + g.length - 1 - e
    have hp : p < g.length := by dsimp [p]; omega
    have eq : h.length + (g.length - 1 - p) = e := by dsimp [p]; omega
    rw [← eq, photonsOver_joinHalves_right (hasEnds_joinHalves hh hg hd) hp]
    exact hg.2.2.2.2 p hp

/-- The lines behind the external vertex are those from the number `h.length` on. -/
theorem external_mem_take_joinHalves {Z : Finset Photon} {h g : List (Point 4)}
    (hh : IsHalfWordOn Z h) (e : ℕ) :
    Point.external ∈ (joinHalves h g).take (e + 1) ↔ h.length ≤ e := by
  by_cases hl : e < h.length
  · rw [joinHalves, List.take_append_of_le_length (by omega : e + 1 ≤ h.length)]
    exact iff_of_false (fun hm => hh.2.2.1 (List.mem_of_mem_take hm)) (by omega)
  · rw [joinHalves, List.take_append]
    have hn : e + 1 - h.length = (e - h.length) + 1 := by omega
    rw [hn, List.take_succ_cons]
    simp [show h.length ≤ e by omega]

/-- A transfer vertex does not change the photons in the beginning of a word. -/
private theorem count_take_insertIdx (w : List (Point 4)) (n m : ℕ) (i : Photon) :
    ((w.insertIdx n .transfer).take m).count (.photon i) =
      (w.take (if m ≤ n then m else m - 1)).count (.photon i) := by
  induction w generalizing n m with
  | nil =>
    cases n <;> cases m <;> simp
  | cons p w ih =>
    cases m with
    | zero => simp
    | succ m =>
      cases n with
      | zero => simp
      | succ n =>
        rw [List.insertIdx_succ_cons, List.take_succ_cons, List.count_cons, ih]
        by_cases hm : m ≤ n
        · simp [hm, show m + 1 ≤ n + 1 by omega, List.count_cons]
        · have hm' : ¬ m + 1 ≤ n + 1 := by omega
          cases m with
          | zero => omega
          | succ m => simp [hm, hm', List.count_cons]

/-- A transfer vertex in a line divides it into two lines with the same photons. -/
private theorem photonsOver_insertIdx (w : List (Point 4)) {n : ℕ} (hn : 0 < n) (e : ℕ) :
    photonsOver (w.insertIdx n .transfer) e = photonsOver w (if e < n then e else e - 1) := by
  ext i
  simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, count_take_insertIdx]
  by_cases he : e < n
  · simp [he, show e + 1 ≤ n by omega]
  · have he' : ¬ e + 1 ≤ n := by omega
    have he'' : e - 1 + 1 = e := by omega
    simp [he, he', he'']

/-- The number of points of each kind after a transfer vertex is inserted. -/
theorem count_insertIdx (w : List (Point 4)) (n : ℕ) (hn : n ≤ w.length) (q : Point 4) :
    (w.insertIdx n .transfer).count q = w.count q + if q = .transfer then 1 else 0 := by
  induction w generalizing n with
  | nil =>
    have : n = 0 := by simpa using hn
    subst n
    cases q <;> simp
  | cons a w ih =>
    cases n with
    | zero =>
      by_cases h : q = .transfer
      · subst q
        simp [Nat.add_comm]
      · simp [List.count_cons, h, Ne.symm h]
    | succ n =>
      rw [List.insertIdx_succ_cons]
      simp only [List.count_cons, ih n (by simpa using hn)]
      omega

/-- A word with a transfer vertex in one of its lines still has two ends of each photon, and a
photon over each line. -/
theorem isCovered_hasEnds_insertIdx {v : List (Point 4)} {T : Finset Photon} (hc : IsCovered v)
    (he : HasEnds T v) {e : ℕ} (hg : e < lineCount v) :
    IsCovered (v.insertIdx (e + 1) .transfer) ∧ HasEnds T (v.insertIdx (e + 1) .transfer) := by
  have hn : e + 1 ≤ v.length := by unfold lineCount at hg; omega
  constructor
  · intro n h
    have hv : lineCount (v.insertIdx (e + 1) .transfer) = lineCount v + 1 := by
      unfold lineCount
      rw [List.length_insertIdx_of_le_length hn]
      omega
    rw [photonsOver_insertIdx v (Nat.succ_pos e)]
    apply hc
    split <;> omega
  · intro i
    simpa [count_insertIdx v _ hn] using he i

section Scaling

/-- A real vector with `D` components. -/
abbrev RealMomentum (D : ℕ) := Fin D → ℝ

/-- An integral over several real vectors after a dilation of each of them. -/
private theorem integral_dilation {ι : Type} [Fintype ι] {D : ℕ} (u : ι → ℝ)
    (hu : ∀ i, 0 < u i) {f : (ι → RealMomentum D) → ℂ} (hf : Integrable f) :
    let c : ℝ := ∏ i, u i ^ D
    let g := fun (x : ι → RealMomentum D) => (c : ℂ) * f (fun i => u i • x i)
    Integrable g ∧ ∫ x, g x = ∫ x, f x := by
  let ν : Measure (RealMomentum D) := volume
  let e₁ (i : ι) : RealMomentum D ≃ᵐ RealMomentum D :=
    (Homeomorph.smul (Units.mk0 (u i) (hu i).ne')).toMeasurableEquiv
  let e : (ι → RealMomentum D) ≃ᵐ (ι → RealMomentum D) := MeasurableEquiv.piCongrRight e₁
  let c : ℝ := ∏ i, u i ^ D
  have hc : 0 < c := Finset.prod_pos fun i _ => pow_pos (hu i) _
  have (i : ι) : SigmaFinite (ν.map (e₁ i)) := (e₁ i).sigmaFinite_map
  have hm (i : ι) : ν.map (e₁ i) = ENNReal.ofReal ((u i ^ D)⁻¹) • ν := by
    change Measure.map (u i • ·) ν = _
    rw [Measure.map_addHaar_smul ν (hu i).ne']
    simp [RealMomentum, abs_of_nonneg, pow_nonneg, (hu i).le]
  have hmap : Measure.map e volume = ENNReal.ofReal c⁻¹ • volume := by
    change (Measure.pi fun _ : ι => ν).map (fun x i => e₁ i (x i)) = _
    rw [Measure.pi_map_pi (fun i => (e₁ i).measurable.aemeasurable)]
    change _ = ENNReal.ofReal c⁻¹ • (Measure.pi fun _ : ι => ν)
    apply Measure.pi_eq
    intro s _
    simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, hm]
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg]
    · simp [c, Finset.prod_inv_distrib]
    · exact fun i _ => inv_nonneg.mpr (pow_nonneg (hu i).le _)
  have hscaled : Integrable (fun x => f (e x)) := by
    apply (integrable_map_equiv e f).mp
    rw [hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hint := integral_map_equiv (μ := volume) e f
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)] at hint
  change Integrable (fun x => (c : ℂ) * f (e x)) ∧
    (∫ x, (c : ℂ) * f (e x)) = ∫ x, f x
  refine ⟨hscaled.const_mul _, ?_⟩
  rw [integral_const_mul, ← hint, ← Complex.real_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

variable {D : ℕ} [NeZero D]

/-- The scaled momentum of a photon of `T`, and zero for the others. -/
def scaledMomenta (P : Photon → ScaledPhoton) {T : Finset Photon} (x : T → RealMomentum D)
    (i : Photon) : Momentum D :=
  if hi : i ∈ T then scaledMomentum (P i).scale (x ⟨i, hi⟩) else 0

/-- The product of the densities of the photons of `T`. -/
def photonDensities (P : Photon → ScaledPhoton) {T : Finset Photon} (x : T → RealMomentum D) : ℂ :=
  ∏ i : T, photonDensity (P i) (x i)

/-- The shifted momenta at the dilated vectors are the scaled momenta. -/
private theorem shiftedMomentum_dilation (P : Photon → ScaledPhoton) (T : Finset Photon)
    (x : T → RealMomentum D) :
    shiftedMomentum T (fun i => (P i).scale / 16) (fun i => (P i).scale • x i) =
        scaledMomenta P x := by
  ext i μ
  by_cases hi : i ∈ T
  · simp only [shiftedMomentum, scaledMomenta, hi, ↓reduceDIte, scaledMomentum, Pi.smul_apply,
        smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    split <;> ring
  · simp [shiftedMomentum, scaledMomenta, hi]

/-- The square of a scaled momentum has the square of the scale as a factor. -/
private theorem sqNorm_scaledMomentum (u : ℝ) (x : RealMomentum D) :
    GammaRep.sqNorm (scaledMomentum u x) = (u : ℂ) ^ 2 * GammaRep.sqNorm (scaledMomentum 1 x) := by
  simp only [GammaRep.sqNorm, scaledMomentum, Complex.ofReal_one, one_mul, mul_pow, Finset.mul_sum]

/-- The density of a photon is the Gaussian weight at its scaled time, with the power of the scale
from the dimension and from the dilation. -/
private theorem photonDensity_eq_rescaled (a : ScaledPhoton) (ha : a.IsAdmissible)
    (x : RealMomentum D) :
    ((a.scale ^ (4 - (D : ℝ)) * a.scale ^ D : ℝ) : ℂ) *
      (((a.time / a.scale ^ 2) / Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-((a.time / a.scale ^ 2 : ℝ) : ℂ) * GammaRep.sqNorm (scaledMomentum a.scale x)) =
          photonDensity a x := by
  have hpow : a.scale ^ (4 - (D : ℝ)) * a.scale ^ D = a.scale ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast a.scale D, ← Real.rpow_add ha.1,
      sub_add_cancel, Real.rpow_ofNat]
  rw [hpow, sqNorm_scaledMomentum, photonDensity]
  push_cast
  have hu : (a.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.1.ne'
  congr 1
  · field_simp [hu]
  · congr 1
    field_simp [hu]

/-- The same for the product over all photons. -/
private theorem photonDensities_eq_rescaled (P : Photon → ScaledPhoton)
    (hP : ∀ i, (P i).IsAdmissible) (T : Finset Photon) (x : T → RealMomentum D) :
    scaleFactor P D T * ((∏ i : T, (P i).scale ^ D : ℝ) : ℂ) *
      photonGaussian (scaledTimes P) (scaledMomenta P x) T = photonDensities P x := by
  unfold scaleFactor photonGaussian photonDensities
  simp only [← Finset.prod_coe_sort (s := T)]
  push_cast
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [scaledMomenta, i.property, ↓reduceDIte, scaledTimes]
  rw [← mul_assoc]
  push_cast
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      sqNorm_eq_dotProduct] using
    photonDensity_eq_rescaled (P i) (hP i) (x i)

variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The trace of the outer factors and a word, summed over the indices in `K`. -/
private def indexedTrace (R : GammaRep D 𝔄) (v : List (Point 4)) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (K : Finset ℕ) (ξ : Photon → Momentum D) : ℂ :=
  ∑ i : K → Fin D,
    let i' := extendIndices i
    R.trace ((F.map (R.factor i')).prod *
      wordMatrix v (fun e => R.propagator (gapMomentum v ξ e)) (R.vertex i' pr ki))

/-- The function `f` of the photon momenta is integrable, and its integral is `a` times the scaled
times and the factors `u ^ (4 - D)` of the photons of `T`. -/
def HasScaledIntegral (P : Photon → ScaledPhoton) (D : ℕ) (T : Finset Photon)
    (f : (T → RealMomentum D) → ℂ) (a : ℝ) : Prop :=
  Integrable f ∧
    (∫ x, f x) = scaleFactor P D T * (((∏ i ∈ T, scaledTimes P i) * a : ℝ) : ℂ)

/-- **The momentum integral of a word with scales**: the parametric integral of a word is the
integral of its trace with the densities of the photons. -/
private theorem hasScaledIntegral_word (hD : Even D) (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton)
    (hP : ∀ i, (P i).IsAdmissible) {T : Finset Photon} {v : List (Point 4)} (hc : IsCovered v)
    (he : HasEnds T v) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (K : Finset ℕ)
    (hK : K ⊆ Finset.range 6)
    (hcount : ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) = if q ∈ K then 2 else 0) :
    HasScaledIntegral P D T (fun x => photonDensities P x *
        indexedTrace R v F pr ki K (scaledMomenta P x))
      (wordIntegral v (D : ℝ) (scaledTimes P) 1 F pr ki) := by
  let b : Photon → ℝ := fun i => (P i).scale / 16
  have hb : ∀ i ∈ T, 0 < b i ∧ b i ≤ 1/16 :=
    fun i _ => ⟨div_pos (hP i).1 (by norm_num), div_le_div_of_nonneg_right (hP i).2.1 (by norm_num)⟩
  have htime : scaledTimes P ∈ orth Photon :=
    mem_orth.mpr fun i => div_pos (hP i).2.2 (pow_pos (hP i).1 _)
  let f (x : T → RealMomentum D) :=
    photonGaussian (scaledTimes P) (shiftedMomentum T b x) T *
        indexedTrace R v F pr ki K (shiftedMomentum T b x)
  have hd : Integrable f ∧ ∫ x, f x =
      (((∏ i ∈ T, scaledTimes P i) * wordIntegral v (D : ℝ) (scaledTimes P) 1 F pr ki : ℝ) : ℂ) :=
    integral_wordMatrix_eq_wordIntegral R hD F pr ki hc he hK hcount htime hb
  have hj := integral_dilation (fun i : T => (P i).scale) (fun i => (hP i).1)
    (f := f) hd.1
  dsimp only at hj
  have hpoint (x : T → RealMomentum D) :
      scaleFactor P D T * (((∏ i : T, (P i).scale ^ D : ℝ) : ℂ) *
        f (fun i => (P i).scale • x i)) =
        photonDensities P x * indexedTrace R v F pr ki K (scaledMomenta P x) := by
    dsimp only [f, b]
    rw [shiftedMomentum_dilation, ← mul_assoc, ← mul_assoc, photonDensities_eq_rescaled P hP]
  simp only [HasScaledIntegral, ← hpoint]
  exact ⟨hj.1.const_mul _, by rw [integral_const_mul, hj.2, hd.2]⟩

end Scaling

section Projection

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The numbers of the vector indices of the photons of `T`: the photon `i` has the index `2 + i`.
-/
private def photonIndices (T : Finset Photon) : Finset ℕ := T.image (fun i => 2 + i.val)

/-- The numbers of all indices in a trace: those of the photons, `0` for the external vertex and `1`
for the transfer, if they are summed. -/
private def traceIndices (T : Finset Photon) (ext tr : Bool) : Finset ℕ :=
  photonIndices T ∪ (if ext then {0} else ∅) ∪ (if tr then {1} else ∅)

/-- The index of a photon is in the set if the photon is in `T`. -/
private theorem mem_photonIndices (T : Finset Photon) (i : Photon) :
    2 + i.val ∈ photonIndices T ↔ i ∈ T := by
  simp only [photonIndices, Finset.mem_image]
  exact ⟨fun ⟨j, hj, he⟩ => (Fin.ext (by omega) : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

/-- All indices have numbers below six. -/
private theorem traceIndices_subset_range (T : Finset Photon) (ext tr : Bool) :
    traceIndices T ext tr ⊆ Finset.range 6 := by
  intro q hq
  simp only [traceIndices, Finset.mem_union, photonIndices, Finset.mem_image] at hq
  rw [Finset.mem_range]
  rcases hq with (⟨i, _, rfl⟩ | h) | h
  · exact Nat.add_lt_add_left i.isLt 2
  · cases ext <;> simp_all
  · cases tr <;> simp_all

/-- How often an index occurs at the points of a word. -/
private theorem countF_pointFactors (v : List (Point 4)) (pr ki : Letter ℝ) (q : ℕ) :
    countF q (v.flatMap (pointFactors pr ki)) =
      v.count .external * countF q [.site pr] + v.count .transfer * countF q [.site ki] +
      (if h : 2 ≤ q ∧ q < 6 then v.count (.photon ⟨q - 2, by omega⟩) else 0) := by
  induction v with
  | nil => simp [countF]
  | cons a v ih =>
    rw [List.flatMap_cons, countF_append, ih]
    by_cases h : 2 ≤ q ∧ q < 6
    · simp only [dite_eq_left h]
      cases a with
      | external => simp [pointFactors, Nat.add_mul]; omega
      | transfer => simp [pointFactors, Nat.add_mul]; omega
      | unit => simp [pointFactors]
      | photon i =>
        have he : (i = (⟨q - 2, by omega⟩ : Photon)) ↔ 2 + i.val = q := by
          rw [Fin.ext_iff]
          change (i.val = q - 2) ↔ _
          omega
        simp only [pointFactors, List.count_cons, beq_iff_eq, Point.photon.injEq, reduceCtorEq,
          ite_false, Nat.zero_add, Nat.add_zero, FormalTrace.countF_idx,
          FormalTrace.countF_nil, he]
        omega
    · have hq : q < 2 ∨ 6 ≤ q := by omega
      simp only [dite_eq_right h]
      cases a with
      | external => simp [pointFactors, Nat.add_mul]; omega
      | transfer => simp [pointFactors, Nat.add_mul]; omega
      | unit => simp [pointFactors]
      | photon i =>
        have he : 2 + i.val ≠ q := by have := i.isLt; omega
        simp [pointFactors, he]

/-- Each index of the trace occurs twice, if this holds for the two indices that do not belong to
photons. -/
private theorem countF_eq_of_traceIndices {T : Finset Photon} {v : List (Point 4)}
    (he : HasEnds T v) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (b₀ b₁ : Bool)
    (h : ∀ q, countF q F + v.count .external * countF q [.site pr] +
      v.count .transfer * countF q [.site ki] =
      ((if b₀ ∧ q = 0 then 2 else 0) + (if b₁ ∧ q = 1 then 2 else 0) : ℕ)) :
    ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) =
      if q ∈ traceIndices T b₀ b₁ then 2 else 0 := by
  intro q
  rw [countF_append, countF_pointFactors, ← Nat.add_assoc, ← Nat.add_assoc, h]
  have small : ∀ {i : Photon}, 2 + i.val < 6 := fun {i} => by have := i.isLt; omega
  by_cases hq : 2 ≤ q ∧ q < 6
  · let i : Photon := ⟨q - 2, by omega⟩
    have hi : 2 + i.val = q := by dsimp [i]; omega
    have h0 : q ≠ 0 := by omega
    have h1 : q ≠ 1 := by omega
    have hm : q ∈ photonIndices T ↔ i ∈ T := hi ▸ mem_photonIndices T i
    simp only [h0, h1, and_false, ite_false, Nat.zero_add, dite_eq_left hq, traceIndices,
        Finset.mem_union]
    have e0 : q ∉ (if b₀ then ({0} : Finset ℕ) else ∅) := by cases b₀ <;> simp [h0]
    have e1 : q ∉ (if b₁ then ({1} : Finset ℕ) else ∅) := by cases b₁ <;> simp [h1]
    simpa [e0, e1, hm, i] using he i
  · have hm : q ∉ photonIndices T := by
      simp only [photonIndices, Finset.mem_image]
      rintro ⟨i, _, rfl⟩
      exact hq ⟨by omega, small⟩
    simp only [dite_eq_right hq, Nat.add_zero, traceIndices, Finset.mem_union, hm, false_or]
    by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;>
      cases b₀ <;> cases b₁ <;> simp_all

/-- The product along a word, the last point first, with the line `S k` behind the point `k`. -/
def orderedProduct {𝔄 : Type} [Monoid 𝔄] (v : List (Point 4)) (S : ℕ → 𝔄) (G : Point 4 → 𝔄) :
    𝔄 :=
  (List.ofFn fun k : Fin v.length => S k.val * G (v.get k)).reverse.prod

/-- The first point of the word gives the last two factors. -/
private theorem orderedProduct_cons {𝔄 : Type} [Monoid 𝔄] (p : Point 4) (v : List (Point 4))
    (S : ℕ → 𝔄) (G : Point 4 → 𝔄) :
    orderedProduct (p :: v) S G = orderedProduct v (fun e => S (e + 1)) G * (S 0 * G p) := by
  simp [orderedProduct, List.ofFn_succ]

/-- The product depends only on the matrices of the points that occur. -/
theorem orderedProduct_congr_points {𝔄 : Type} [Monoid 𝔄] (v : List (Point 4)) (S : ℕ → 𝔄)
    {G G' : Point 4 → 𝔄} (h : ∀ p ∈ v, G p = G' p) :
    orderedProduct v S G = orderedProduct v S G' := by
  unfold orderedProduct
  apply congrArg (fun l : List 𝔄 => l.reverse.prod)
  apply congrArg List.ofFn
  funext j
  rw [h _ (List.get_mem v j)]

omit [NormedAlgebra ℂ 𝔄] in
/-- The matrix of a word depends only on the matrices of the points that occur. -/
theorem wordMatrix_congr_points (v : List (Point 4)) (S : ℕ → 𝔄)
    {G G' : Point 4 → 𝔄} (h : ∀ p ∈ v, G p = G' p) :
    wordMatrix v S G = wordMatrix v S G' :=
  orderedProduct_congr_points v (fun e => if e < lineCount v then S e else 1) h

/-- The index of a photon of `T`, and zero for the others. -/
def photonIndex {T : Finset Photon} (r : T → Fin D) (i : Photon) : Fin D :=
  if h : i ∈ T then r ⟨i, h⟩ else 0

/-- The matrices of the points, with `M` at the external vertex and `A` at the transfer vertex. -/
def vertexMatrix (R : GammaRep D 𝔄) (r : Photon → Fin D) (M A : 𝔄) : Point 4 → 𝔄
  | .photon i => R.gamma (r i)
  | .external => M
  | .unit => 1
  | .transfer => A

/-- The matrix of a word for given momenta and indices of its photons. -/
def indexedWordMatrix (R : GammaRep D 𝔄) (v : List (Point 4)) (ξ : Photon → Momentum D)
    (r : Photon → Fin D) (M A : 𝔄) : 𝔄 :=
  wordMatrix v (fun e => R.propagator (gapMomentum v ξ e)) (vertexMatrix R r M A)

/-- The matrix of a word, summed over the indices of the photons of `T`. -/
def contractedWordMatrix (R : GammaRep D 𝔄) (T : Finset Photon) (v : List (Point 4))
    (ξ : Photon → Momentum D) (M A : 𝔄) : 𝔄 :=
  ∑ r : T → Fin D, indexedWordMatrix R v ξ (photonIndex r) M A

/-- The values of an outer index: all directions if it is summed, and one value if not. -/
private abbrev OuterIndex (D : ℕ) (b : Bool) := Fin (if b then D else 1)

/-- The direction of an outer index; it is zero if the index is not summed. -/
private def outerIndexValue {b : Bool} (a : OuterIndex D b) : Fin D :=
  ⟨a.val, by
    cases b
    · exact lt_of_lt_of_le a.isLt (NeZero.pos D)
    · exact a.isLt⟩

/-- A summed index is a direction. -/
@[simp] private theorem outerIndexValue_true (a : OuterIndex D true) : outerIndexValue a = a := rfl

/-- An index that is not summed has the direction zero. -/
@[simp] private theorem outerIndexValue_false (a : OuterIndex D false) : outerIndexValue a = 0 := by
  have h : a.val < 1 := a.isLt
  exact Fin.ext (show a.val = 0 by omega)

/-- The sum over an index that is not summed has one term. -/
@[simp] private theorem sum_outerIndex_false (D : ℕ) {R : Type} [AddCommMonoid R]
    (f : OuterIndex D false → R) :
    ∑ a, f a = f ⟨0, by simp⟩ := Fin.sum_univ_one f

/-- The directions of the two outer indices, with the numbers `0` and `1`. -/
private def outerAssignment (μ α : Fin D) (q : ℕ) : Fin D :=
  if q = 0 then μ else if q = 1 then α else 0

/-- The directions of all indices of a trace. -/
private def fullAssignment {T : Finset Photon} (r : ↥T → Fin D) (μ α : Fin D) (q : ℕ) : Fin D :=
  if h : 2 ≤ q ∧ q < 6 then photonIndex r ⟨q - 2, by omega⟩ else outerAssignment μ α q

/-- The index of the external vertex. -/
@[simp] private theorem fullAssignment_zero {T : Finset Photon} (r : ↥T → Fin D) (μ α : Fin D) :
    fullAssignment r μ α 0 = μ := rfl

/-- The index of the transfer. -/
@[simp] private theorem fullAssignment_one {T : Finset Photon} (r : ↥T → Fin D) (μ α : Fin D) :
    fullAssignment r μ α 1 = α := rfl

/-- The index of a photon. -/
@[simp] private theorem fullAssignment_photon {T : Finset Photon} (r : ↥T → Fin D)
    (μ α : Fin D) (i : Photon) : fullAssignment r μ α (2 + i.val) = photonIndex r i := by
  have hi := i.isLt
  rw [fullAssignment, dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by simp)

/-- The index of a photon of `T` is an index of the trace. -/
private theorem photon_mem_traceIndices {T : Finset Photon} (b₀ b₁ : Bool) (i : ↥T) :
    2 + i.val.val ∈ traceIndices T b₀ b₁ :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    ((mem_photonIndices T i.val).mpr i.property))))

/-- The index of the external vertex is an index of the trace if it is summed. -/
private theorem zero_mem_traceIndices (T : Finset Photon) (b : Bool) :
    0 ∈ traceIndices T true b := by simp [traceIndices]

/-- The index of the transfer is an index of the trace if it is summed. -/
private theorem one_mem_traceIndices (T : Finset Photon) (b : Bool) :
    1 ∈ traceIndices T b true := by simp [traceIndices]

/-- An outer index as a part of an assignment to all indices. -/
private def readOuterIndex {b : Bool} {K : Finset ℕ} (j : ℕ)
    (hj : b = true → j ∈ K) (r : ↥K → Fin D) : OuterIndex D b :=
  if h : b = true then ⟨(r ⟨j, hj h⟩).val, by simpa only [h, ite_true] using (r ⟨j, hj h⟩).isLt⟩
  else ⟨0, by cases b <;> simp [NeZero.pos D]⟩

/-- The value of a summed index in an assignment. -/
private theorem readOuterIndex_true {K : Finset ℕ} (j : ℕ) (hj : true = true → j ∈ K)
    (r : ↥K → Fin D) : readOuterIndex j hj r = r ⟨j, hj rfl⟩ := rfl

/-- An assignment to all indices of a trace is one for the external vertex, one for the transfer and
one for the photons. -/
private def assignmentEquiv (D : ℕ) [NeZero D] (T : Finset Photon) (b₀ b₁ : Bool) :
    OuterIndex D b₀ × OuterIndex D b₁ × (↥T → Fin D) ≃ (↥(traceIndices T b₀ b₁) → Fin D) where
  toFun a q := fullAssignment a.2.2 (outerIndexValue a.1) (outerIndexValue a.2.1) q.val
  invFun r := (readOuterIndex 0 (fun h => h ▸ zero_mem_traceIndices T b₁) r,
    readOuterIndex 1 (fun h => h ▸ one_mem_traceIndices T b₀) r,
    fun i => r ⟨2 + i.val.val, photon_mem_traceIndices b₀ b₁ i⟩)
  left_inv := by
    rintro ⟨μ, α, r⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases b₀
      · exact @Subsingleton.elim (Fin 1) _ _ _
      · simp [readOuterIndex_true]
    · cases b₁
      · exact @Subsingleton.elim (Fin 1) _ _ _
      · simp [readOuterIndex_true]
    · funext i
      simp [photonIndex, i.property]
  right_inv := by
    intro r
    funext q
    rcases q with ⟨q, hq⟩
    have h := hq
    simp only [traceIndices, Finset.mem_union] at h
    rcases h with (h | h) | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      simp [photonIndex, hi]
    · cases b₀
      · simp at h
      · have h0 : q = 0 := by simpa using h
        subst q
        simp [readOuterIndex_true]
    · cases b₁
      · simp at h
      · have h1 : q = 1 := by simpa using h
        subst q
        simp [readOuterIndex_true]

/-- The directions of all indices of a trace, also of those that do not occur. -/
private theorem extendIndices_assignmentEquiv {T : Finset Photon} {b₀ b₁ : Bool}
    (a : OuterIndex D b₀ × OuterIndex D b₁ × (↥T → Fin D)) (q : ℕ) :
    extendIndices (assignmentEquiv D T b₀ b₁ a) q =
      fullAssignment a.2.2 (outerIndexValue a.1) (outerIndexValue a.2.1) q := by
  unfold extendIndices
  by_cases h : q ∈ traceIndices T b₀ b₁
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    by_cases hq : 2 ≤ q ∧ q < 6
    · let i : Photon := ⟨q - 2, by omega⟩
      have hi : 2 + i.val = q := by dsimp [i]; omega
      have hn : i ∉ T :=
        fun hi' => h (hi ▸ photon_mem_traceIndices b₀ b₁ ⟨i, hi'⟩)
      rw [fullAssignment, dite_eq_left hq]
      change (0 : Fin D) = photonIndex a.2.2 i
      simp [photonIndex, hn]
    · rw [fullAssignment, dite_eq_right hq]
      by_cases h0 : q = 0
      · subst q
        cases b₀
        · simp [outerAssignment]
        · exact (h (zero_mem_traceIndices T b₁)).elim
      · by_cases h1 : q = 1
        · subst q
          cases b₁
          · simp [outerAssignment]
          · exact (h (one_mem_traceIndices T b₀)).elim
        · simp [outerAssignment, h0, h1]

/-- The factor has no index of a photon. -/
private def HasNoPhotonIndex : Factor ℝ → Prop
  | .site (.idx q) => q < 2
  | _ => True

/-- The matrix of such a factor does not depend on the indices of the photons. -/
private theorem factor_fullAssignment (R : GammaRep D 𝔄) {T : Finset Photon} (r : ↥T → Fin D)
    (μ α : Fin D) (f : Factor ℝ) (hf : HasNoPhotonIndex f) :
    R.factor (fullAssignment r μ α) f = R.factor (outerAssignment μ α) f := by
  cases f with
  | prop => rfl
  | site a =>
    cases a with
    | vec => rfl
    | idx q =>
      have hq : q < 2 := hf
      simp [GammaRep.factor, fullAssignment, show ¬ (2 ≤ q ∧ q < 6) by omega]

/-- The trace of the outer factors and a word, summed over the outer indices and over the indices of
the photons, with the densities of the photons. -/
private def projectedTrace (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton) (T : Finset Photon)
    (v : List (Point 4)) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (b₀ b₁ : Bool)
    (x : T → RealMomentum D) : ℂ :=
  photonDensities P x * ∑ μ : OuterIndex D b₀, ∑ α : OuterIndex D b₁,
    let i := outerAssignment (outerIndexValue μ) (outerIndexValue α)
    R.trace ((F.map (R.factor i)).prod *
      contractedWordMatrix R T v (scaledMomenta P x) (R.factor i (.site pr))
          (R.factor i (.site ki)))

/-- The sum over all indices of a trace as a sum over the outer indices, with the word summed over
the photons. -/
private theorem sum_trace_eq_sum_contracted (R : GammaRep D 𝔄) {T : Finset Photon}
    {v : List (Point 4)} (ξ : Photon → Momentum D) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (b₀ b₁ : Bool) (hF : ∀ f ∈ F, HasNoPhotonIndex f) (hpr : HasNoPhotonIndex (.site pr))
    (hki : HasNoPhotonIndex (.site ki)) :
    (∑ i : ↥(traceIndices T b₀ b₁) → Fin D,
      let i' := extendIndices i
      R.trace ((F.map (R.factor i')).prod *
          wordMatrix v (fun e => R.propagator (gapMomentum v ξ e)) (R.vertex i' pr ki))) =
    ∑ μ : OuterIndex D b₀, ∑ α : OuterIndex D b₁,
      let i := outerAssignment (outerIndexValue μ) (outerIndexValue α)
      R.trace ((F.map (R.factor i)).prod *
          contractedWordMatrix R T v ξ (R.factor i (.site pr)) (R.factor i (.site ki))) := by
  let L (i : ↥(traceIndices T b₀ b₁) → Fin D) : ℂ :=
    let i' := extendIndices i
    R.trace ((F.map (R.factor i')).prod *
        wordMatrix v (fun e => R.propagator (gapMomentum v ξ e)) (R.vertex i' pr ki))
  change (∑ i, L i) = _
  rw [← (assignmentEquiv D T b₀ b₁).sum_comp L]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
  simp only [contractedWordMatrix, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let i := outerAssignment (outerIndexValue μ) (outerIndexValue α)
  let j := fullAssignment r (outerIndexValue μ) (outerIndexValue α)
  have hf : extendIndices (assignmentEquiv D T b₀ b₁ (μ, α, r)) = j :=
    funext (extendIndices_assignmentEquiv (μ, α, r))
  dsimp only [L]
  rw [hf]
  have hmap : F.map (R.factor j) = F.map (R.factor i) :=
    List.map_congr_left fun f h =>
        factor_fullAssignment R r (outerIndexValue μ) (outerIndexValue α) f (hF f h)
  rw [hmap]
  have hpt (p : Point 4) (_hp : p ∈ v) : R.vertex j pr ki p =
      vertexMatrix R (photonIndex r) (R.factor i (.site pr)) (R.factor i (.site ki)) p := by
    cases p with
    | external => exact factor_fullAssignment R r _ _ _ hpr
    | transfer => exact factor_fullAssignment R r _ _ _ hki
    | unit => rfl
    | photon k =>
      simp [GammaRep.vertex, j, vertexMatrix]
  rw [wordMatrix_congr_points v _ hpt]
  rfl

omit [NeZero D] in
/-- The integral of an equal function. -/
theorem HasScaledIntegral.congr {P : Photon → ScaledPhoton} {T : Finset Photon}
    {f g : (T → RealMomentum D) → ℂ} {a : ℝ} (h : HasScaledIntegral P D T f a)
    (e : ∀ x, f x = g x) : HasScaledIntegral P D T g a := funext e ▸ h

omit [NeZero D] in
/-- The integral of a sum. -/
theorem HasScaledIntegral.add {P : Photon → ScaledPhoton} {T : Finset Photon}
    {f g : (T → RealMomentum D) → ℂ} {a b : ℝ} (h : HasScaledIntegral P D T f a)
    (h' : HasScaledIntegral P D T g b) :
    HasScaledIntegral P D T (fun x => f x + g x) (a + b) := by
  refine ⟨h.1.add h'.1, ?_⟩
  rw [integral_add h.1 h'.1, h.2, h'.2, mul_add, Complex.ofReal_add, mul_add]

omit [NeZero D] in
/-- The integral of a difference. -/
private theorem HasScaledIntegral.sub {P : Photon → ScaledPhoton} {T : Finset Photon}
    {f g : (T → RealMomentum D) → ℂ} {a b : ℝ} (h : HasScaledIntegral P D T f a)
    (h' : HasScaledIntegral P D T g b) :
    HasScaledIntegral P D T (fun x => f x - g x) (a - b) := by
  refine ⟨h.1.sub h'.1, ?_⟩
  rw [integral_sub h.1 h'.1, h.2, h'.2, mul_sub, Complex.ofReal_sub, mul_sub]

omit [NeZero D] in
/-- The integral of a multiple. -/
theorem HasScaledIntegral.scale {P : Photon → ScaledPhoton} {T : Finset Photon}
    {f : (T → RealMomentum D) → ℂ} {a : ℝ} (h : HasScaledIntegral P D T f a) (c : ℝ) :
    HasScaledIntegral P D T (fun x => (c : ℂ) * f x) (c * a) := by
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, h.2]
  push_cast
  ring

omit [NeZero D] in
/-- The integral of a quotient by a number. -/
theorem HasScaledIntegral.div {P : Photon → ScaledPhoton} {T : Finset Photon}
    {f : (T → RealMomentum D) → ℂ} {a : ℝ} (h : HasScaledIntegral P D T f a) (c : ℝ) :
    HasScaledIntegral P D T (fun x => f x / (c : ℂ)) (a / c) := by
  simpa only [div_eq_inv_mul, Complex.ofReal_inv] using h.scale c⁻¹

omit [NeZero D] in
/-- The integral of a finite sum. -/
theorem HasScaledIntegral.sum {P : Photon → ScaledPhoton} {T : Finset Photon} {ι : Type}
    (s : Finset ι) {f : ι → (T → RealMomentum D) → ℂ} {a : ι → ℝ}
    (h : ∀ i ∈ s, HasScaledIntegral P D T (f i) (a i)) :
    HasScaledIntegral P D T (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  have hi : ∀ i ∈ s, Integrable (f i) := fun i hi => (h i hi).1
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

/-- The parametric integral of a word with outer factors is the integral of its projected trace. -/
private theorem hasScaledIntegral_projectedTrace (hD : Even D) (R : GammaRep D 𝔄)
    (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible) {T : Finset Photon}
    {v : List (Point 4)} (hc : IsCovered v) (he : HasEnds T v) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (b₀ b₁ : Bool) (hF : ∀ f ∈ F, HasNoPhotonIndex f)
    (hpr : HasNoPhotonIndex (.site pr)) (hki : HasNoPhotonIndex (.site ki))
    (hq : ∀ q, countF q F + v.count .external * countF q [.site pr] +
      v.count .transfer * countF q [.site ki] =
      ((if b₀ ∧ q = 0 then 2 else 0) + (if b₁ ∧ q = 1 then 2 else 0) : ℕ)) :
    HasScaledIntegral P D T (projectedTrace R P T v F pr ki b₀ b₁)
        (wordIntegral v (D : ℝ) (scaledTimes P) 1 F pr ki) := by
  have hword := hasScaledIntegral_word hD R P hP hc he F pr ki (traceIndices T b₀ b₁)
    (traceIndices_subset_range T b₀ b₁) (countF_eq_of_traceIndices he F pr ki b₀ b₁ hq)
  refine HasScaledIntegral.congr hword fun x => ?_
  simp only [projectedTrace, indexedTrace,
      sum_trace_eq_sum_contracted R (scaledMomenta P x) F pr ki b₀ b₁ hF hpr hki]

/-- The product along a word is linear in the matrix of a point that occurs once. -/
private theorem exists_linearMap_orderedProduct (v : List (Point 4)) (S : ℕ → 𝔄)
    (G : Point 4 → 𝔄) (p : Point 4) (hp : v.count p = 1) :
    ∃ M : 𝔄 →ₗ[ℂ] 𝔄, ∀ X,
      M X = orderedProduct v S (fun q => if q = p then X else G q) := by
  induction v generalizing S with
  | nil => simp at hp
  | cons a v ih =>
    let S' : ℕ → 𝔄 := fun e => S (e + 1)
    by_cases h : a = p
    · subst a
      have hn : p ∉ v := by
        apply List.count_eq_zero.mp
        simp only [List.count_cons_self] at hp
        omega
      let L := orderedProduct v S' G * S 0
      refine ⟨LinearMap.mulLeft ℂ L, fun X => ?_⟩
      have he : orderedProduct v S' (fun q => if q = p then X else G q) =
          orderedProduct v S' G := by
        apply orderedProduct_congr_points
        intro q hq
        have hne : q ≠ p := fun eq => hn (eq ▸ hq)
        exact ite_eq_right hne
      rw [orderedProduct_cons, ite_eq_left rfl]
      change L * X = orderedProduct v S' _ * (S 0 * X)
      rw [he, ← mul_assoc]
    · have hp' : v.count p = 1 := by simpa [List.count_cons, h] using hp
      obtain ⟨M, hM⟩ := ih S' hp'
      refine ⟨(LinearMap.mulRight ℂ (S 0 * G a)).comp M, fun X => ?_⟩
      rw [orderedProduct_cons, ite_eq_right h]
      exact congrArg (· * (S 0 * G a)) (hM X)

/-- Without a transfer vertex the matrix of the transfer does not matter. -/
private theorem contractedWordMatrix_of_no_transfer (R : GammaRep D 𝔄) (T : Finset Photon)
    (v : List (Point 4)) (ξ : Photon → Momentum D) (h : v.count .transfer = 0) (M A : 𝔄) :
    contractedWordMatrix R T v ξ M A = contractedWordMatrix R T v ξ M 1 := by
  apply Finset.sum_congr rfl
  intro r _
  apply wordMatrix_congr_points
  intro p hp
  cases p with
  | transfer => exact ((List.count_eq_zero.mp h) hp).elim
  | photon | external | unit => rfl

/-- With one transfer vertex the matrix of the word is linear in the matrix of the transfer. -/
private theorem contractedWordMatrix_smul_transfer (R : GammaRep D 𝔄) (T : Finset Photon)
    (v : List (Point 4)) (ξ : Photon → Momentum D) (h : v.count .transfer = 1) (M A : 𝔄) (c : ℂ) :
    contractedWordMatrix R T v ξ M (c • A) = c • contractedWordMatrix R T v ξ M A := by
  rw [contractedWordMatrix, contractedWordMatrix, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  let S (e : ℕ) := if e < lineCount v then R.propagator (gapMomentum v ξ e) else 1
  obtain ⟨L, hL⟩ := exists_linearMap_orderedProduct v S (vertexMatrix R (photonIndex r) M 1)
      .transfer h
  have hm (B : 𝔄) :
      L B = indexedWordMatrix R v ξ (photonIndex r) M B := by
    rw [hL]
    change orderedProduct v S _ = orderedProduct v S (vertexMatrix R (photonIndex r) M B)
    apply congrArg (orderedProduct v S)
    funext p
    cases p <;> rfl
  rw [← hm, ← hm, map_smul]

/-- The transfer in the sum over the spatial directions: a summed index, or the external momentum.
-/
private def transferLetter (b : Bool) : Letter ℝ := if b then .idx 1 else .vec 1

/-- The matrix of the transfer for each direction, and `i γ₀` for the external momentum. -/
private def transferMatrix (R : GammaRep D 𝔄) {b : Bool} (a : OuterIndex D b) : 𝔄 :=
  if b then R.gamma (outerIndexValue a) else Complex.I • R.gamma 0

/-- The matrix of the transfer as an outer factor. -/
@[simp] private theorem factor_transferLetter (R : GammaRep D 𝔄) (μ : Fin D) {b : Bool}
    (a : OuterIndex D b) :
    R.factor (outerAssignment μ (outerIndexValue a)) (.site (transferLetter b)) =
        transferMatrix R a := by
  cases b <;> simp [transferLetter, transferMatrix, GammaRep.factor, outerAssignment]

/-- The four traces of the magnetic projection without transfer. -/
private def restTrace (R : GammaRep D 𝔄) (V : 𝔄 → 𝔄) (M A : 𝔄) : ℂ :=
  let H := R.lines.shellProj
  R.trace ((H * M * A * A - H * A * M * A - A * M * A * H + A * A * M * H) * V M)

/-- The trace between two projectors. -/
private def massTrace (R : GammaRep D 𝔄) (V : 𝔄 → 𝔄) (M : 𝔄) : ℂ :=
  let H := R.lines.shellProj
  R.trace (H * M * H * V M)

/-- The two traces of the first order in the transfer. -/
private def transferTrace (R : GammaRep D 𝔄) (U : 𝔄 → 𝔄 → 𝔄) (M A : 𝔄) : ℂ :=
  let H := R.lines.shellProj
  R.trace ((H * A * M * H - H * M * A * H) * U M A)

/-- The outer factor at rest is the projector. -/
@[simp] private theorem factor_restFactor (R : GammaRep D 𝔄) (i : ℕ → Fin D) :
    R.factor i Word.restFactor = R.lines.shellProj := by
  simp [Word.restFactor, GammaRep.factor, GammaRep.lines, LineAlgebra.shellProj]

/-- All directions and the external momentum together give the sum over the spatial directions, if
the energy enters with a minus sign for the external momentum. -/
private theorem sum_transferMatrix (R : GammaRep D 𝔄) (f : Fin D → 𝔄 → ℂ)
    (h : ∀ μ, f μ (Complex.I • R.gamma 0) = -f μ (R.gamma 0)) :
    (∑ μ, ∑ a : OuterIndex D true, f μ (transferMatrix R a)) +
      (∑ μ, ∑ a : OuterIndex D false, f μ (transferMatrix R a)) =
        ∑ μ, ∑ a with a ≠ 0, f μ (R.gamma a) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [transferMatrix, ite_true, ite_false, Bool.false_eq_true,
    outerIndexValue_true, sum_outerIndex_false, h, Finset.filter_ne', ← sub_eq_add_neg]
  have he := Finset.sum_erase_add Finset.univ (fun a => f μ (R.gamma a))
      (Finset.mem_univ (0 : Fin D))
  exact sub_eq_iff_eq_add.mpr he.symm

/-- The traces without transfer are quadratic in the matrix of the transfer. -/
private theorem restTrace_smul_I (R : GammaRep D 𝔄) (V : 𝔄 → 𝔄) (M A : 𝔄) :
    restTrace R V M (Complex.I • A) = -restTrace R V M A := by
  simp only [restTrace, mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_mul, add_mul, sub_mul, map_add, map_sub, map_neg]
  abel

/-- The traces with a transfer vertex are quadratic in the matrix of the transfer. -/
private theorem transferTrace_smul_I (R : GammaRep D 𝔄) (T : Finset Photon) (v : List (Point 4))
    (ξ : Photon → Momentum D) (hk : v.count .transfer = 1) (M A : 𝔄) :
    transferTrace R (contractedWordMatrix R T v ξ) M (Complex.I • A) =
      -transferTrace R (contractedWordMatrix R T v ξ) M A := by
  simp only [transferTrace, contractedWordMatrix_smul_transfer R T v ξ hk, mul_smul_comm,
      smul_mul_assoc,
    ← smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

/-- The matrix of the external momentum is `i γ₀`. -/
private theorem factor_energy (R : GammaRep D 𝔄) (i : ℕ → Fin D) :
    R.factor i (.site (.vec 1)) = Complex.I • R.gamma 0 := by
  simp [GammaRep.factor]

/-- **The charge of a word** as an integral over the photon momenta. -/
theorem hasScaledIntegral_charge (hD : Even D) (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton)
    (hP : ∀ i, (P i).IsAdmissible) {T : Finset Photon} {v : List (Point 4)} (hc : IsCovered v)
    (he : HasEnds T v) (hext : v.count .external = 1) (htr : v.count .transfer = 0) :
    HasScaledIntegral P D T (fun x => photonDensities P x * ∑ r : T → Fin D,
      (-1 / 4 : ℂ) * R.trace (R.lines.shellProj *
        indexedWordMatrix R v (scaledMomenta P x) (photonIndex r) (Complex.I • R.gamma 0) 1))
      (chargeReading v (D : ℝ) (scaledTimes P)) := by
  have h := hasScaledIntegral_projectedTrace hD R P hP hc he [Word.restFactor] (.vec 1) (.idx 1)
      false false
    (by norm_num [Word.restFactor, HasNoPhotonIndex]) (by norm_num [HasNoPhotonIndex])
      (by norm_num [HasNoPhotonIndex])
    (by intro q; simp [Word.restFactor, hext, htr])
  have hs := (h.scale (-1)).div 4
  simp only [neg_one_mul, chargeReading] at hs ⊢
  refine hs.congr fun x => ?_
  simp only [projectedTrace, sum_outerIndex_false, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, factor_restFactor, factor_energy,
    contractedWordMatrix_of_no_transfer R T v (scaledMomenta P x) htr]
  simp only [contractedWordMatrix, Finset.mul_sum, map_sum]
  simp_rw [← mul_assoc (photonDensities P x)]
  simp only [← Finset.mul_sum]
  push_cast
  ring

/-- The traces without transfer, for all directions or for the external momentum. -/
private theorem hasScaledIntegral_restTrace (hD : Even D) (R : GammaRep D 𝔄)
    (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible) {T : Finset Photon}
    {v : List (Point 4)} (hc : IsCovered v) (he : HasEnds T v) (hext : v.count .external = 1)
    (htr : v.count .transfer = 0) (b : Bool) :
    let a := transferLetter b
    HasScaledIntegral P D T (fun x => photonDensities P x * ((∑ μ : Fin D, ∑ α : OuterIndex D b,
      restTrace R (fun M => contractedWordMatrix R T v (scaledMomenta P x) M 1) (R.gamma μ)
      (transferMatrix R α)) / 2))
      ((wordIntegral v (D : ℝ) (scaledTimes P) 1 [Word.restFactor, externalFactor, .site a,
        .site a] (.idx 0) a -
        wordIntegral v (D : ℝ) (scaledTimes P) 1 [Word.restFactor, .site a, externalFactor,
            .site a] (.idx 0) a -
        wordIntegral v (D : ℝ) (scaledTimes P) 1 [.site a, externalFactor, .site a,
            Word.restFactor] (.idx 0) a +
        wordIntegral v (D : ℝ) (scaledTimes P) 1 [.site a, .site a, externalFactor,
            Word.restFactor] (.idx 0) a) / 2) := by
  let a := transferLetter b
  let F₁ : List (Factor ℝ) := [Word.restFactor, externalFactor, .site a, .site a]
  let F₂ : List (Factor ℝ) := [Word.restFactor, .site a, externalFactor, .site a]
  let F₃ : List (Factor ℝ) := [.site a, externalFactor, .site a, Word.restFactor]
  let F₄ : List (Factor ℝ) := [.site a, .site a, externalFactor, Word.restFactor]
  have word (F : List (Factor ℝ)) (hF : F = F₁ ∨ F = F₂ ∨ F = F₃ ∨ F = F₄) :
      HasScaledIntegral P D T (projectedTrace R P T v F (.idx 0) a true b)
          (wordIntegral v (D : ℝ) (scaledTimes P) 1 F (.idx 0) a) := by
    apply hasScaledIntegral_projectedTrace hD R P hP hc he
    · rcases hF with rfl | rfl | rfl | rfl <;> cases b <;>
        simp [F₁, F₂, F₃, F₄, a, transferLetter, Word.restFactor, externalFactor, HasNoPhotonIndex]
    · norm_num [HasNoPhotonIndex]
    · cases b <;> norm_num [a, transferLetter, HasNoPhotonIndex]
    · intro q
      rcases hF with rfl | rfl | rfl | rfl <;> cases b <;> rcases q with _ | _ | q <;>
        simp [F₁, F₂, F₃, F₄, a, transferLetter, Word.restFactor, externalFactor, hext, htr]
  have r₁ := word F₁ (Or.inl rfl)
  have r₂ := word F₂ (Or.inr (Or.inl rfl))
  have r₃ := word F₃ (Or.inr (Or.inr (Or.inl rfl)))
  have r₄ := word F₄ (Or.inr (Or.inr (Or.inr rfl)))
  refine ((((r₁.sub r₂).sub r₃).add r₄).div 2).congr fun x => ?_
  simp only [projectedTrace, F₁, F₂, F₃, F₄, a, outerIndexValue_true, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, factor_restFactor, factor_transferLetter,
    contractedWordMatrix_of_no_transfer R T v (scaledMomenta P x) htr, Complex.ofReal_ofNat,
    restTrace, mul_assoc,
    add_mul, sub_mul, map_add, map_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_div_assoc,
    ← mul_add (photonDensities P x), ← mul_sub (photonDensities P x)]
  rfl

/-- The trace between two projectors as an integral over the photon momenta. -/
private theorem hasScaledIntegral_massTrace (hD : Even D) (R : GammaRep D 𝔄)
    (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible) {T : Finset Photon}
    {v : List (Point 4)} (hc : IsCovered v) (he : HasEnds T v) (hext : v.count .external = 1)
    (htr : v.count .transfer = 0) :
    HasScaledIntegral P D T (fun x => photonDensities P x * ∑ μ : Fin D,
      massTrace R (fun M => contractedWordMatrix R T v (scaledMomenta P x) M 1) (R.gamma μ))
      (wordIntegral v (D : ℝ) (scaledTimes P) 1 [Word.restFactor, externalFactor,
      Word.restFactor] (.idx 0) (.idx 1)) := by
  have h := hasScaledIntegral_projectedTrace hD R P hP hc he [Word.restFactor, externalFactor,
      Word.restFactor] (.idx 0) (.idx 1) true false
    (by norm_num [Word.restFactor, externalFactor, HasNoPhotonIndex])
      (by norm_num [HasNoPhotonIndex]) (by norm_num [HasNoPhotonIndex])
    (by intro q; by_cases h₀ : q =
      0 <;> simp [Word.restFactor, externalFactor, hext, htr, h₀, eq_comm])
  refine h.congr fun x => ?_
  simp only [projectedTrace, outerIndexValue_true, sum_outerIndex_false, List.map_cons,
      List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, factor_restFactor,
        contractedWordMatrix_of_no_transfer R T v (scaledMomenta P x) htr,
    massTrace, mul_assoc]
  rfl

/-- The traces with a transfer vertex, for all directions or for the external momentum. -/
private theorem hasScaledIntegral_transferTrace (hD : Even D) (R : GammaRep D 𝔄)
    (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible) {T : Finset Photon}
    {v : List (Point 4)} (hc : IsCovered v) (he : HasEnds T v) (hext : v.count .external = 1)
    (htr : v.count .transfer = 1) (b : Bool) :
    let a := transferLetter b
    HasScaledIntegral P D T (fun x => photonDensities P x * (∑ μ : Fin D, ∑ α : OuterIndex D b,
      transferTrace R (fun M A => contractedWordMatrix R T v (scaledMomenta P x) M A) (R.gamma μ)
      (transferMatrix R α)))
      (wordIntegral v (D : ℝ) (scaledTimes P) 1 [Word.restFactor, .site a, externalFactor,
        Word.restFactor] (.idx 0) a -
        wordIntegral v (D : ℝ) (scaledTimes P) 1 [Word.restFactor, externalFactor, .site a,
        Word.restFactor] (.idx 0) a) := by
  let a := transferLetter b
  let F₁ : List (Factor ℝ) := [Word.restFactor, .site a, externalFactor, Word.restFactor]
  let F₂ : List (Factor ℝ) := [Word.restFactor, externalFactor, .site a, Word.restFactor]
  have word (F : List (Factor ℝ)) (hF : F = F₁ ∨ F = F₂) :
      HasScaledIntegral P D T (projectedTrace R P T v F (.idx 0) a true b)
          (wordIntegral v (D : ℝ) (scaledTimes P) 1 F (.idx 0) a) := by
    apply hasScaledIntegral_projectedTrace hD R P hP hc he
    · rcases hF with rfl | rfl <;> cases b <;> simp [F₁, F₂, a, transferLetter, Word.restFactor,
          externalFactor, HasNoPhotonIndex]
    · norm_num [HasNoPhotonIndex]
    · cases b <;> norm_num [a, transferLetter, HasNoPhotonIndex]
    · intro q
      rcases hF with rfl | rfl <;> cases b <;> rcases q with _ | _ | q <;>
        simp [F₁, F₂, a, transferLetter, Word.restFactor, externalFactor, hext, htr]
  refine ((word F₁ (Or.inl rfl)).sub (word F₂ (Or.inr rfl))).congr fun x => ?_
  simp only [projectedTrace, F₁, F₂, a, outerIndexValue_true, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, factor_restFactor, factor_transferLetter,
    transferTrace, mul_assoc, sub_mul, map_sub, Finset.sum_sub_distrib, mul_sub]
  rfl

/-- **The magnetic moment of a word without transfer** as an integral over the photon momenta. -/
theorem hasScaledIntegral_pauliRest (hD : Even D) (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton)
    (hP : ∀ i, (P i).IsAdmissible) {T : Finset Photon} {v : List (Point 4)} (hc : IsCovered v)
    (he : HasEnds T v) (hext : v.count .external = 1) (htr : v.count .transfer = 0) :
    HasScaledIntegral P D T (fun x => photonDensities P x * ∑ μ,
      R.trace (R.restFactor μ * contractedWordMatrix R T v (scaledMomenta P x) (R.gamma μ) 1))
      (pauliRest v (D : ℝ) (scaledTimes P)) := by
  have r₁ := hasScaledIntegral_restTrace hD R P hP hc he hext htr true
  have r₂ := hasScaledIntegral_restTrace hD R P hP hc he hext htr false
  have r₃ := (hasScaledIntegral_massTrace hD R P hP hc he hext htr).scale (((D : ℝ) - 1) ^ 2)
  unfold pauliRest spatialSum
  refine ((r₁.add r₂).add r₃).congr fun x => ?_
  have hsp := sum_transferMatrix R (fun μ => restTrace R
    (fun M => contractedWordMatrix R T v (scaledMomenta P x) M 1) (R.gamma μ))
    (fun μ => restTrace_smul_I R _ (R.gamma μ) (R.gamma 0))
  rw [← mul_add (photonDensities P x), ← add_div, hsp,
    mul_left_comm (((((D : ℝ) - 1) ^ 2 : ℝ) : ℂ)) (photonDensities P x),
    ← mul_add (photonDensities P x)]
  congr 1
  have he (μ : Fin D) :
      R.trace (R.restFactor μ * contractedWordMatrix R T v (scaledMomenta P x) (R.gamma μ) 1) =
        (((D : ℂ) - 1) ^ 2) * massTrace R
          (fun M => contractedWordMatrix R T v (scaledMomenta P x) M 1) (R.gamma μ) +
        (1 / 2 : ℂ) * ∑ a with a ≠ 0,
          restTrace R (fun M => contractedWordMatrix R T v (scaledMomenta P x) M 1) (R.gamma μ)
          (R.gamma a) := by
    unfold GammaRep.restFactor
    rw [add_mul, map_add, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, Finset.sum_mul,
        map_sum]
    rfl
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

/-- **The magnetic moment of a word with a transfer vertex** as an integral over the photon momenta.
-/
theorem hasScaledIntegral_pauliTransfer (hD : Even D) (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton)
    (hP : ∀ i, (P i).IsAdmissible) {T : Finset Photon} {v : List (Point 4)} (hc : IsCovered v)
    (he : HasEnds T v) (hext : v.count .external = 1) (htr : v.count .transfer = 1) :
    HasScaledIntegral P D T (fun x => photonDensities P x * ∑ μ, ∑ a with a ≠ 0,
      R.trace (R.transferFactor a μ *
      contractedWordMatrix R T v (scaledMomenta P x) (R.gamma μ) (R.gamma a)))
      (pauliTransfer v (D : ℝ) (scaledTimes P)) := by
  have r₁ := hasScaledIntegral_transferTrace hD R P hP hc he hext htr true
  have r₂ := hasScaledIntegral_transferTrace hD R P hP hc he hext htr false
  refine (r₁.add r₂).congr fun x => ?_
  simp only [← mul_add (photonDensities P x)]
  congr 1
  exact sum_transferMatrix R (fun μ =>
      transferTrace R (contractedWordMatrix R T v (scaledMomenta P x)) (R.gamma μ))
    (fun μ => transferTrace_smul_I R T v (scaledMomenta P x) htr (R.gamma μ) (R.gamma 0))

end Projection

section Transfer

/-- The point without the transfer vertices. -/
private def seenPoint (p : Point 4) : List (Point 4) :=
  if p = .transfer then [] else [p]

/-- The points of `u` and the first `n` points of `v`, without transfer vertices. -/
private def seenPrefix (u : List (Point 4)) (v : List (Point 4)) (n : ℕ) : List (Point 4) :=
  u ++ (v.take n).flatMap seenPoint

/-- The first point of the word can be moved to the points before it. -/
private theorem seenPrefix_cons (u : List (Point 4)) (p : Point 4) (v : List (Point 4)) (n : ℕ) :
    seenPrefix u (p :: v) (n + 1) =
      seenPrefix (u ++ seenPoint p) v n := by
  simp [seenPrefix, List.append_assoc]

/-- The product along a word in which each line is a function of the points before it, without
transfer vertices. -/
private def prefixProduct {R : Type*} [Monoid R] (S : List (Point 4) → R) (G : Point 4 → R)
    (u : List (Point 4)) : List (Point 4) → R
  | [] => 1
  | p :: v =>
    let u' := u ++ seenPoint p
    prefixProduct S G u' v * ((if v.isEmpty then 1 else S u') * G p)

/-- A word with one point has no line. -/
private theorem prefixProduct_singleton {R : Type*} [Monoid R] (S : List (Point 4) → R)
    (G : Point 4 → R) (u : List (Point 4)) (p : Point 4) :
    prefixProduct S G u [p] = G p := by
  simp [prefixProduct]

/-- This recursion is the matrix of the word. -/
private theorem prefixProduct_eq_prod {R : Type*} [Monoid R] (S : List (Point 4) → R)
    (G : Point 4 → R) (u : List (Point 4)) (v : List (Point 4)) :
    prefixProduct S G u v =
      (List.ofFn fun i : Fin v.length =>
        (if i.val < lineCount v then S (seenPrefix u v (i.val + 1)) else 1) *
          G (v.get i)).reverse.prod := by
  induction v generalizing u with
  | nil => simp [prefixProduct]
  | cons p v ih =>
    rw [prefixProduct, ih]
    simp only [List.length_cons, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_singleton, List.get_cons_zero, Fin.val_zero, Fin.val_succ]
    congr 1
    · apply congrArg (fun f : Fin v.length → R => (List.ofFn f).reverse.prod)
      funext i
      have hi : i.val + 1 < lineCount (p :: v) ↔ i.val < lineCount v := by
        simp only [lineCount, List.length_cons]
        omega
      simp only [hi, seenPrefix_cons, List.get_cons_succ']
    · cases v <;> simp [lineCount, seenPrefix]

/-- A line in dual numbers; its derivative has one transfer vertex `B` with the coefficient `c`. -/
def lineWithTransfer {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] (S : List (Point 4) → 𝔄)
    (c : List (Point 4) → ℂ) (B : 𝔄) (u : List (Point 4)) : (TrivSqZeroExt 𝔄 𝔄) :=
  ⟨S u, c u • (S u * B * S u)⟩

/-- The first component is the product of the first components. -/
private theorem fst_prefixProduct {𝔄 : Type} [NormedRing 𝔄]
    (S : List (Point 4) → (TrivSqZeroExt 𝔄 𝔄)) (G : Point 4 → 𝔄) (u : List (Point 4))
    (v : List (Point 4)) :
    (prefixProduct S (fun p => TrivSqZeroExt.inl (G p)) u v).fst =
      prefixProduct (fun t => (S t).fst) G u v := by
  induction v generalizing u with
  | nil => simp [prefixProduct]
  | cons p v ih =>
    rw [prefixProduct, prefixProduct, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, ih,
      TrivSqZeroExt.fst_inl]
    cases v <;> simp

/-- The derivative of the product is the sum over the lines with one transfer vertex. -/
private theorem snd_prefixProduct {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]
    (S : List (Point 4) → 𝔄) (c : List (Point 4) → ℂ) (B : 𝔄) (G : Point 4 → 𝔄)
    (hG : G .transfer = B) (u : List (Point 4)) (v : List (Point 4)) :
    (prefixProduct (lineWithTransfer S c B) (fun p => TrivSqZeroExt.inl (G p)) u v).snd =
      ∑ g ∈ Finset.range (lineCount v), c (seenPrefix u v (g + 1)) •
        prefixProduct S G u (v.insertIdx (g + 1) .transfer) := by
  induction v generalizing u with
  | nil => simp [prefixProduct, lineCount]
  | cons p v ih =>
    by_cases hv : v = []
    · subst v
      simp [prefixProduct_singleton, lineCount]
    · have hne : v.isEmpty = false := List.isEmpty_eq_false_iff.mpr hv
      let u' := u ++ seenPoint p
      have hgap : lineCount (p :: v) = lineCount v + 1 := by
        have hlen : v.length ≠ 0 := by simpa using hv
        simp only [lineCount, List.length_cons]
        omega
      have htail (n : ℕ) :
          (v.insertIdx n .transfer).isEmpty = false := by
        cases v with
        | nil => exact (hv rfl).elim
        | cons q qs => cases n <;> rfl
      have hinsert (g : ℕ) :
          prefixProduct S G u (p :: v.insertIdx (g + 1) .transfer) =
            prefixProduct S G u' (v.insertIdx (g + 1) .transfer) * (S u' * G p) := by
        rw [prefixProduct, htail]
        rfl
      have hfirst :
          prefixProduct S G u ((p :: v).insertIdx (0 + 1) .transfer) =
            prefixProduct S G u' v * (S u' * B) * (S u' * G p) := by
        rw [List.insertIdx_succ_cons, List.insertIdx_zero]
        have hs : seenPoint .transfer = [] := by simp [seenPoint]
        simp only [prefixProduct, hG, hne, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          hs, List.append_nil, u']
      have hfst : (lineWithTransfer S c B u' *
          (TrivSqZeroExt.inl (G p) : (TrivSqZeroExt 𝔄 𝔄))).fst =
          S u' * G p := rfl
      have hsnd : (lineWithTransfer S c B u' *
          (TrivSqZeroExt.inl (G p) : (TrivSqZeroExt 𝔄 𝔄))).snd =
          (c u' • (S u' * B * S u')) * G p := by
        change S u' * 0 + (c u' • (S u' * B * S u')) * G p = _
        rw [mul_zero, zero_add]
      rw [hgap, Finset.sum_range_succ', prefixProduct, hne]
      change ((prefixProduct (lineWithTransfer S c B) (fun t => TrivSqZeroExt.inl (G t)) u' v) *
        (lineWithTransfer S c B u' * TrivSqZeroExt.inl (G p))).snd = _
      rw [DualNumber.snd_mul, hfst, hsnd, fst_prefixProduct, ih u', Finset.sum_mul, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun g _ => ?_
        rw [seenPrefix_cons, List.insertIdx_succ_cons, hinsert, smul_mul_assoc]
      · rw [seenPrefix_cons, hfirst]
        simp only [lineWithTransfer, TrivSqZeroExt.fst_mk, seenPrefix, List.take_zero,
          List.flatMap_nil, List.append_nil, smul_mul_assoc, mul_smul_comm, mul_assoc, u']

/-- Without the transfer vertices each photon occurs as often as before. -/
private theorem count_seenPoint (w : List (Point 4)) (i : Photon) :
    (w.flatMap seenPoint).count (.photon i) = w.count (.photon i) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    by_cases hp : p = .transfer
    · subst p
      simp [seenPoint, ih]
    · simp [seenPoint, hp, ih, List.count_cons]

/-- The photons over a line are those that are open after the points before it. -/
private theorem openPhotons_seenPrefix (w : List (Point 4)) (e : ℕ) :
    openPhotons (seenPrefix [] w (e + 1)) = photonsOver w e := by
  simp [seenPrefix, openPhotons, photonsOver, count_seenPoint]

/-- The external vertex is not removed with the transfer vertices. -/
private theorem external_mem_seenPoint (w : List (Point 4)) :
    Point.external ∈ w.flatMap seenPoint ↔ Point.external ∈ w := by
  simp [List.mem_flatMap, seenPoint]

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The momentum of a line is the external momentum minus the momenta of the photons over it. -/
theorem gapMomentum_eq_sub (w : List (Point 4)) (ξ : Photon → Momentum D) (e : ℕ) :
    gapMomentum w ξ e = GammaRep.external - ∑ i ∈ photonsOver w e, ξ i := by
  funext μ
  simp only [gapMomentum, GammaRep.external, Pi.sub_apply, Finset.sum_apply]

/-- The matrix of a word as a product in which each line is a function of the points before it. -/
private theorem indexedWordMatrix_eq_prefixProduct (R : GammaRep D 𝔄) (v : List (Point 4))
    (ξ : Photon → Momentum D) (r : Photon → Fin D) (M A : 𝔄) :
    indexedWordMatrix R v ξ r M A =
      prefixProduct (fun u => R.lines.line (∑ i ∈ openPhotons u,
          ξ i)) (vertexMatrix R r M A) [] v := by
  rw [prefixProduct_eq_prod]
  simp only [indexedWordMatrix, wordMatrix, openPhotons_seenPrefix, GammaRep.lines,
      gapMomentum_eq_sub]

/-- The part of the transfer in a line: `-1 / 2` before the external vertex and `1 / 2` behind it.
-/
def transferCoeff (v : List (Point 4)) (e : ℕ) : ℝ :=
  if Point.external ∈ v.take (e + 1) then 1 / 2 else -1 / 2

/-- The same number as a complex number. -/
private theorem ofReal_transferCoeff (v : List (Point 4)) (e : ℕ) :
    (transferCoeff v e : ℂ) = if Point.external ∈ v.take (e + 1) then 1 / 2 else -1 / 2 := by
  unfold transferCoeff
  split <;> push_cast <;> rfl

/-- **The derivative of a word in the transfer** is the sum over its lines with a transfer vertex in
the line. -/
theorem snd_wordMatrix_dual (R : GammaRep D 𝔄) (v : List (Point 4)) (ξ : Photon → Momentum D)
    (r : Photon → Fin D) (M A : 𝔄) :
    let J := fun e => lineWithTransfer (fun u => R.lines.line (∑ i ∈ openPhotons u, ξ i))
      (fun u => if Point.external ∈ u then 1 / 2 else -1 / 2) A (v.take (e + 1))
    (wordMatrix v J (fun p => TrivSqZeroExt.inl (vertexMatrix R r M A p))).snd =
      ∑ e ∈ Finset.range (lineCount v), (transferCoeff v e : ℂ) •
        indexedWordMatrix R (v.insertIdx (e + 1) .transfer) ξ r M A := by
  let S := fun u => R.lines.line (∑ i ∈ openPhotons u, ξ i)
  let c := fun u : List (Point 4) => if Point.external ∈ u then (1 / 2 : ℂ) else -1 / 2
  let G := vertexMatrix R r M A
  have hJ (e : ℕ) : lineWithTransfer S c A (v.take (e + 1)) =
      lineWithTransfer S c A (seenPrefix [] v (e + 1)) := by
    simp only [lineWithTransfer, S, c, seenPrefix, List.nil_append, openPhotons, count_seenPoint,
        external_mem_seenPoint]
    rfl
  change (wordMatrix v (fun e => lineWithTransfer S c A (v.take (e + 1)))
    (fun p => TrivSqZeroExt.inl (G p))).snd = _
  simp only [wordMatrix, hJ]
  rw [← prefixProduct_eq_prod (lineWithTransfer S c A) (fun p => TrivSqZeroExt.inl (G p)) [] v,
    snd_prefixProduct S c A G rfl]
  simp only [indexedWordMatrix_eq_prefixProduct, c, seenPrefix, List.nil_append,
      external_mem_seenPoint, ofReal_transferCoeff]
  rfl

end Transfer

section WordSplit

/-- The product along two words, the second one first. -/
theorem orderedProduct_append {A : Type} [Monoid A] (h g : List (Point 4)) (S : ℕ → A)
    (G : Point 4 → A) :
    orderedProduct (h ++ g) S G =
      orderedProduct g (fun e => S (h.length + e)) G * orderedProduct h S G := by
  induction h generalizing S with
  | nil => simp [orderedProduct]
  | cons p h ih =>
    rw [List.cons_append, orderedProduct_cons, ih, orderedProduct_cons, mul_assoc]
    simp [Nat.add_comm 1, Nat.add_assoc]

/-- The product along a reversed word: each line is on the other side of its point. -/
private theorem orderedProduct_reverse_cons {A : Type} [Monoid A] (g : List (Point 4)) (p : Point 4)
    (S : ℕ → A) (G : Point 4 → A) :
    orderedProduct (p :: g.reverse) S G =
      S g.length * (List.ofFn fun e : Fin g.length =>
        G (g.get e) * S (g.length - 1 - e.val)).prod * G p := by
  induction g with
  | nil => simp [orderedProduct]
  | cons a g ih =>
    have hone (L : ℕ → A) : orderedProduct [a] L G = L 0 * G a := by simp [orderedProduct]
    rw [List.reverse_cons, ← List.cons_append, orderedProduct_append, hone, ih]
    simp only [List.length_cons, List.length_reverse, Nat.add_zero, List.ofFn_succ,
      List.get_cons_zero, List.get_cons_succ', List.prod_cons, Fin.val_zero, Fin.val_succ,
      Nat.add_sub_cancel, Nat.sub_zero, mul_assoc]
    have hf (e : Fin g.length) : g.length - (e.val + 1) = g.length - 1 - e.val := by omega
    simp only [hf]

/-- The product in the opposite algebra is the product in the reversed order. -/
private theorem unop_orderedProduct {A : Type} [Monoid A] (g : List (Point 4)) (S : ℕ → A)
    (G : Point 4 → A) :
    (orderedProduct g (fun e => MulOpposite.op (S e)) (fun p => MulOpposite.op (G p))).unop =
      (List.ofFn fun e : Fin g.length => G (g.get e) * S e.val).prod := by
  simp only [orderedProduct, MulOpposite.unop_list_prod, List.map_reverse, List.reverse_reverse,
    List.map_ofFn]
  rfl

/-- **The product along a word** is the product of the second half, the external vertex and the
first half. The second half is a product in the opposite algebra. -/
theorem orderedProduct_joinHalves {A : Type} [Monoid A] (h g : List (Point 4)) (S : ℕ → A)
    (G : Point 4 → A) (hS : S (h.length + g.length) = 1) :
    orderedProduct (joinHalves h g) S G =
      (orderedProduct g (fun p => MulOpposite.op (S (h.length + (g.length - 1 - p))))
        (fun p => MulOpposite.op (G p))).unop * G .external * orderedProduct h S G := by
  rw [joinHalves, orderedProduct_append, orderedProduct_reverse_cons, unop_orderedProduct, hS,
      one_mul]

/-- The product depends only on the lines of the word. -/
theorem orderedProduct_congr_lines {A : Type} [Monoid A] (w : List (Point 4)) (S S' : ℕ → A)
    (G : Point 4 → A) (hS : ∀ e < w.length, S e = S' e) :
    orderedProduct w S G = orderedProduct w S' G := by
  unfold orderedProduct
  apply congrArg (fun l : List A => l.reverse.prod)
  apply congrArg List.ofFn
  funext e
  rw [hS e.val e.isLt]

/-- A homomorphism of monoids maps the product along a word to the product of the images. -/
theorem map_orderedProduct {A B : Type} [Monoid A] [Monoid B] (F : A →* B)
    (w : List (Point 4)) (S : ℕ → A) (G : Point 4 → A) :
    F (orderedProduct w S G) = orderedProduct w (fun e => F (S e)) (fun p => F (G p)) := by
  simp only [orderedProduct, map_list_prod, List.map_reverse, List.map_ofFn]
  congr 3
  funext e
  exact map_mul F _ _

end WordSplit

end WordPair

end

end QED.FourLoop.GroupV.SoftLimit

end
