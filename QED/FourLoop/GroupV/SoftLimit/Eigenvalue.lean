/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.ClosedWord
public import QED.FourLoop.GroupV.SoftLimit.Dual
public import QED.FourLoop.GroupV.SoftLimit.GammaRepWord
public import QED.FourLoop.GroupV.SeriesAlgebra
import QED.DimReg.FormalTraceInner

/-!
# The mass is the value on the mass shell

`GammaRep.shellValue_properSelfEnergy`: at zero external momentum the value of the sum of the proper
self-energies on the mass shell is minus the mass, at all scales of the photons.

* The mass of a word is a formal trace, and so an integral over the photon momenta
  (`integral_wordMatrix_eq_wordIntegral`). The change of variables from the times `t / u ^ 2` to the
  scales `u` gives the integral of `LineAlgebra.closedWordIntegral` (`massReading_eq_integral`,
  `shellValue_closedWordIntegral`).
* The sum over the supports and the places of the mass insertions is then the equation that defines
  the mass (`Series.eq_massSolution_iff`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical
open QED.DimReg.FormalTrace (Letter Factor countF)

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep ClosedWord

section Series

/-- The factors of the scales for a subset and its complement. -/
private theorem scaleFactor_mul_sdiff (P : Photon → ScaledPhoton) (D : ℕ)
    {B U : Finset Photon} (hU : U ⊆ B) :
    scaleFactor P D U * scaleFactor P D (B \ U) = scaleFactor P D B := by
  simp only [scaleFactor, ← Complex.ofReal_mul]
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU]

/-- The factors of the scales in a power of a series. -/
private theorem pow_scaleFactor_mul (P : Photon → ScaledPhoton) (D : ℕ)
    (m : Series) (n : ℕ) (B : Finset Photon) :
    Series.pow (fun U => scaleFactor P D U * m U) n B = scaleFactor P D B * Series.pow m n B := by
  induction n generalizing B with
  | zero =>
    by_cases hB : B = ∅ <;> simp [Series.pow, Series.one, hB, scaleFactor]
  | succ n ih =>
    simp only [Series.pow, Series.mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U hU
    rw [ih, ← scaleFactor_mul_sdiff P D (Finset.mem_powerset.mp hU)]
    ring

end Series

section Words

/-- The photon at a point of a word, if there is one. -/
def photonName : Point 4 → Option Photon
  | .photon i => some i
  | _ => none

/-- The number of ends of a photon in a word, from the list of its photons. -/
theorem count_eq_count_photonName (v : List (Point 4)) (i : Photon) :
    v.count (.photon i) = (v.filterMap photonName).count i := by
  rw [List.count_filterMap, List.count_eq_countP]
  apply List.countP_congr
  intro x _
  cases x <;> simp [photonName]

/-- The mass insertions do not change the list of the photons. -/
theorem filterMap_insertUnits (v : List (Option Photon)) (a : Fin v.length → Fin 5) :
    (insertUnits v a).filterMap photonName = v.filterMap id := by
  have block (letter : Option Photon) (n : ℕ) :
      (Point.ofMark letter :: List.replicate n Point.unit).filterMap photonName =
        letter.toList := by
    have hu : (List.replicate n Point.unit).filterMap photonName = [] :=
      List.filterMap_replicate_of_none rfl
    cases letter <;> simp [List.filterMap_cons, Point.ofMark, photonName, hu]
  rw [insertUnits, List.filterMap_flatten, List.map_ofFn]
  change (List.ofFn fun i : Fin v.length =>
    (Point.ofMark (v.get i) :: List.replicate (a i).val Point.unit).filterMap
      photonName).flatten = _
  simp only [block]
  rw [List.ofFn_comp', List.ofFn_get, ← List.flatMap_def]
  exact (List.filterMap_eq_flatMap_toList id v).symm

/-- The first point of a word with mass insertions. -/
theorem head_insertUnits (v : List (Option Photon)) (a : Fin v.length → Fin 5) :
    (insertUnits v a).head? = v.head?.map Point.ofMark := by
  cases v <;> simp [insertUnits]

/-- The last point of a word with mass insertions, if there is none behind the last photon. -/
theorem getLast_insertUnits (v : List (Option Photon)) (a : Fin v.length → Fin 5)
    (ha : ∀ i, i.val + 1 = v.length → a i = 0) :
    (insertUnits v a).getLast? = v.getLast?.map Point.ofMark := by
  cases v with
  | nil => simp [insertUnits]
  | cons x xs =>
    have hzero : a (Fin.last xs.length) = 0 := ha _ rfl
    have hlast : (x :: xs).getLast? = some ((x :: xs).get (Fin.last xs.length)) := by
      rw [List.getLast?_eq_getElem?]
      simp [Fin.last]
    rw [insertUnits, List.ofFn_succ_last, List.flatten_append]
    simp [hzero, hlast]

/-- If the photons of a word form an irreducible word, and the word begins and ends with a photon,
then each line has an open photon. -/
private theorem isCovered_of_photons {U : Finset Photon} {w : List Photon} {v : List (Point 4)}
    {first last : Photon} (hw : IsIrreducibleWord U w) (hword : v.filterMap photonName = w)
    (hfirst : v.head? = some (.photon first)) (hlast : v.getLast? = some (.photon last)) :
    IsCovered v := by
  intro e he
  have he' : e + 1 < v.length := by unfold lineCount at he; omega
  let beforeCut := (v.take (e + 1)).filterMap photonName
  let afterCut := (v.drop (e + 1)).filterMap photonName
  have hsplit : beforeCut ++ afterCut = w := by
    dsimp [beforeCut, afterCut]
    rw [← List.filterMap_append, List.take_append_drop, hword]
  have hprefix : 0 < beforeCut.length := by
    apply List.length_pos_of_mem (a := first)
    exact List.mem_filterMap.mpr ⟨.photon first, List.mem_of_head? (by simp [List.head?_take,
      hfirst]), rfl⟩
  have hsuffix : 0 < afterCut.length := by
    apply List.length_pos_of_mem (a := last)
    exact List.mem_filterMap.mpr ⟨.photon last,
      List.mem_of_getLast? (by simp [List.getLast?_drop, Nat.not_le.mpr he', hlast]), rfl⟩
  have hlen : beforeCut.length < w.length := by
    simpa only [← hsplit, List.length_append, Nat.lt_add_right_iff_pos] using hsuffix
  have htake : w.take beforeCut.length = beforeCut := by rw [← hsplit, List.take_left]
  obtain ⟨i, _, hi⟩ := hw.2.2.2 _ hprefix hlen
  rw [htake] at hi
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (count_eq_count_photonName _ i).trans hi⟩⟩

/-- An irreducible word with mass insertions: each line has an open photon, and each photon has two
ends. -/
private theorem isCovered_and_hasEnds_insertUnits {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w)
    {j : ℕ} {a : Fin (markedWord w none).length → Fin 5}
    (ha : a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0) :
    IsCovered (insertUnits (markedWord w none) a) ∧
      HasEnds U (insertUnits (markedWord w none) a) := by
  have hw' : w ≠ [] := by
    obtain ⟨i, hi⟩ := hw.1
    rw [← hw.2.1] at hi
    exact List.ne_nil_of_mem (List.mem_toFinset.mp hi)
  have hzero : ∀ i, i.val + 1 = (markedWord w none).length → a i = 0 :=
    (Finset.mem_filter.mp ha).2.1
  have hword : (insertUnits (markedWord w none) a).filterMap photonName = w := by
    rw [filterMap_insertUnits]
    simp [markedWord, List.filterMap_map]
  refine ⟨isCovered_of_photons (first := w.head hw') (last := w.getLast hw') hw hword ?_ ?_, ?_⟩
  · rw [head_insertUnits]
    simp [markedWord, List.head?_eq_some_head hw', Point.ofMark]
  · rw [getLast_insertUnits _ _ hzero]
    simp [markedWord, List.getLast?_eq_some_getLast hw', Point.ofMark]
  · intro i
    rw [count_eq_count_photonName, hword]
    by_cases hi : i ∈ U
    · simpa [hi] using hw.2.2.1 i hi
    · rw [ite_eq_right hi, List.count_eq_zero]
      intro himem
      exact hi (hw.2.1 ▸ List.mem_toFinset.mpr himem)

/-- A self-energy word has neither an external vertex nor a transfer. -/
theorem not_mem_insertUnits {w : List Photon} (a : Fin (markedWord w none).length → Fin 5) :
    Point.external ∉ insertUnits (markedWord w none) a ∧
      Point.transfer ∉ insertUnits (markedWord w none) a := by
  have h (p : Point 4) (hp : p ∈ insertUnits (markedWord w none) a) :
      p = Point.unit ∨ ∃ i, p = Point.photon i := by
    rw [insertUnits, List.mem_flatten] at hp
    obtain ⟨l, hl, hp⟩ := hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
    rw [List.mem_cons] at hp
    rcases hp with hp | hp
    · have hk : (markedWord w none).get k ∈ w.map some := List.get_mem _ k
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hk
      exact Or.inr ⟨i, hp.trans (congrArg Point.ofMark hi.symm)⟩
    · exact Or.inl (List.eq_of_mem_replicate hp)
  exact ⟨fun hp => by simpa using h Point.external hp, fun hp =>
    by simpa using h Point.transfer hp⟩

/-- An irreducible word with mass insertions, of which none is behind the last photon, is a closed
word. -/
theorem isClosedWord_insertUnits {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w) {j : ℕ} {a : Fin (markedWord w none).length → Fin 5}
    (ha : a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0) :
    IsClosedWord U (insertUnits (markedWord w none) a) := by
  obtain ⟨hcov, hend⟩ := isCovered_and_hasEnds_insertUnits hw ha
  obtain ⟨hnp, hnk⟩ := not_mem_insertUnits a
  refine ⟨hend, (List.count_eq_zero_of_not_mem hnp).le.trans zero_le_one, hnk, ?_, hcov⟩
  obtain ⟨i, hi⟩ := hw.1
  intro hv
  have := hend i
  simp [hv, hi] at this

end Words

section Scaling

/-- A change of variables with a scale for each vector. -/
private theorem integral_scale_coordinates {ι : Type} [Fintype ι] {D : ℕ}
    (u : ι → ℝ) (hu : ∀ i, 0 < u i) (f : (ι → Fin D → ℝ) → ℂ) :
    (∫ x, f x) = (((∏ i, u i ^ D : ℝ) : ℂ)) * ∫ x : ι → Fin D → ℝ, f (fun i => u i • x i) := by
  let E := Fin D → ℝ
  let e (i : ι) : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 (u i) (hu i).ne')).toMeasurableEquiv
  let s := MeasurableEquiv.piCongrRight e
  let c (i : ι) := ENNReal.ofReal ((u i ^ D)⁻¹)
  have he (i : ι) : Measure.map (e i) volume = c i • (volume : Measure E) := by
    change Measure.map (fun x : E => u i • x) volume = _
    rw [Measure.map_addHaar_smul volume (hu i).ne']
    simp [E, c, abs_of_pos (hu i)]
  let (i : ι) : SigmaFinite (Measure.map (e i) volume) :=
    (e i).measurableEmbedding.sigmaFinite_map
  have hpi : Measure.map s volume = (∏ i, c i) • (volume : Measure (ι → E)) := by
    change (Measure.pi (fun _ => volume)).map (fun x i => e i (x i)) = _
    rw [Measure.pi_map_pi (fun i => (e i).measurable.aemeasurable)]
    simp_rw [he]
    let (i : ι) : SigmaFinite (c i • (volume : Measure E)) :=
      he i ▸ (e i).measurableEmbedding.sigmaFinite_map
    refine Measure.pi_eq fun t _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, volume_pi_pi, ← Finset.prod_mul_distrib]
    simp only [Measure.smul_apply, smul_eq_mul]
  have hreal : (∏ i, c i).toReal = (∏ i, u i ^ D : ℝ)⁻¹ := by
    simp only [c, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (hu _).le _)), Finset.prod_inv_distrib]
  have hpos : 0 < (∏ i, u i ^ D : ℝ) := Finset.prod_pos fun i _ => pow_pos (hu i) _
  have hJ : (∫ x, f (s x)) = ((∏ i, u i ^ D : ℝ)⁻¹ : ℝ) • ∫ x, f x := by
    rw [← integral_map_equiv s, hpi, integral_smul_measure, hreal]
  change _ = _ * ∫ x, f (s x)
  rw [hJ, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast hpos.ne'

/-- The momentum of a photon of `T`; the other photons have the momentum zero. -/
private def photonMomentum {D : ℕ} [NeZero D] (P : Photon → ScaledPhoton) (T : Finset Photon)
    (x : T → Fin D → ℝ) (i : Photon) : Momentum D :=
  if h : i ∈ T then scaledMomentum (P i).scale (x ⟨i, h⟩) else 0

/-- The index of the matrix of a photon in the formal trace. -/
private def photonIndex (i : Photon) : ℕ := 2 + i.val

/-- Different photons have different indices. -/
private theorem photonIndex_injective : Function.Injective photonIndex := by
  intro i j h
  apply Fin.ext
  simpa [photonIndex] using h

/-- The photons of `T` and their indices. -/
private def photonIndexEquiv (T : Finset Photon) : (↥T) ≃ ↥(T.image photonIndex) :=
  Equiv.ofBijective (fun i => ⟨photonIndex i, Finset.mem_image_of_mem photonIndex i.2⟩) <| by
    refine ⟨fun a b h => Subtype.ext (photonIndex_injective (congrArg Subtype.val h)), ?_⟩
    intro q
    obtain ⟨i, hi, hq⟩ := Finset.mem_image.mp q.2
    exact ⟨⟨i, hi⟩, Subtype.ext hq⟩

/-- In a word without external vertex and transfer, the index of a photon occurs as often as the
photon. -/
private theorem countF_photonIndex (v : List (Point 4)) (hnp : Point.external ∉ v)
    (hnk : Point.transfer ∉ v) (i : Photon) :
    countF (photonIndex i) ([Word.restFactor] ++ v.flatMap (pointFactors (.idx 0) (.idx 1))) =
      v.count (.photon i) := by
  simp only [FormalTrace.countF_append, Word.restFactor, FormalTrace.countF_prop,
    FormalTrace.countF_nil, zero_add]
  induction v with
  | nil => simp [FormalTrace.countF_nil]
  | cons a l ih =>
    have hn := ih (fun h => hnp (List.mem_cons_of_mem _ h))
      (fun h => hnk (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons, FormalTrace.countF_append, hn]
    cases a with
    | external => exact (hnp (by simp)).elim
    | transfer => exact (hnk (by simp)).elim
    | unit => simp [pointFactors, FormalTrace.countF_nil]
    | photon j =>
      simp only [pointFactors, FormalTrace.countF_idx, FormalTrace.countF_nil, zero_add,
        List.count_cons, beq_iff_eq, Point.photon.injEq]
      simp only [show 2 + j.val = photonIndex i ↔ j = i from photonIndex_injective.eq_iff]
      exact Nat.add_comm _ _

/-- An index that belongs to no photon does not occur. -/
private theorem countF_of_ne_photonIndex (v : List (Point 4)) (hnp : Point.external ∉ v)
    (hnk : Point.transfer ∉ v)
    (q : ℕ) (hq : ∀ i : Photon, q ≠ photonIndex i) :
    countF q ([Word.restFactor] ++ v.flatMap (pointFactors (.idx 0) (.idx 1))) = 0 := by
  simp only [FormalTrace.countF_append, Word.restFactor, FormalTrace.countF_prop,
    FormalTrace.countF_nil, zero_add]
  induction v with
  | nil => simp [FormalTrace.countF_nil]
  | cons a l ih =>
    have hn := ih (fun h => hnp (List.mem_cons_of_mem _ h))
      (fun h => hnk (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons, FormalTrace.countF_append, hn]
    cases a with
    | external => exact (hnp (by simp)).elim
    | transfer => exact (hnk (by simp)).elim
    | unit => simp [pointFactors, FormalTrace.countF_nil]
    | photon j => simp [pointFactors, FormalTrace.countF_idx, FormalTrace.countF_nil,
      photonIndex] at hq ⊢; exact Ne.symm (hq j)

/-- The momentum of a photon after the change of variables to the scale of the photon. -/
private theorem shiftedMomentum_smul {D : ℕ} [NeZero D] (P : Photon → ScaledPhoton)
    (T : Finset Photon) (x : T → Fin D → ℝ) :
    shiftedMomentum T (fun i => (P i).scale / 16) (fun i => (P i).scale • x i) =
      photonMomentum P T x := by
  funext i μ
  by_cases hi : i ∈ T
  · simp only [shiftedMomentum, photonMomentum, hi, dite_true, scaledMomentum, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    split <;> ring
  · simp [shiftedMomentum, photonMomentum, hi]

/-- The weight of a photon after the change of variables: the volume factor `u ^ D`, the factor `u
^ (4 - D)` and the prefactor at the time `t / u ^ 2` give `photonDensity`. -/
private theorem photonDensity_eq {D : ℕ} [NeZero D] (a : ScaledPhoton)
    (ha : a.IsAdmissible) (x : Fin D → ℝ) :
    (((a.scale ^ (4 - (D : ℝ)) * a.scale ^ D : ℝ)) : ℂ) *
      (((a.time / a.scale ^ 2 / Real.pi ^ ((D : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (-((a.time / a.scale ^ 2 : ℝ) : ℂ) * GammaRep.sqNorm (scaledMomentum a.scale x)) =
        photonDensity a x := by
  have hu : a.scale ≠ 0 := ha.1.ne'
  have hs : a.scale ^ (4 - (D : ℝ)) * a.scale ^ D = a.scale ^ 4 := by
    rw [Real.rpow_sub ha.1, Real.rpow_natCast]
    norm_num
    field_simp
  have hsq : GammaRep.sqNorm (scaledMomentum a.scale x) =
    (a.scale : ℂ) ^ 2 * GammaRep.sqNorm (scaledMomentum 1 x) := by
    simp only [GammaRep.sqNorm, scaledMomentum, Complex.ofReal_one, one_mul, mul_pow,
      Finset.mul_sum]
  have he : -((a.time / a.scale ^ 2 : ℝ) : ℂ) * GammaRep.sqNorm (scaledMomentum a.scale x) =
      -(a.time : ℂ) * GammaRep.sqNorm (scaledMomentum 1 x) := by
    rw [hsq]
    push_cast
    have hc : (a.scale : ℂ) ≠ 0 := by exact_mod_cast hu
    field_simp
  have hcoeff : a.scale ^ 4 * (a.time / a.scale ^ 2 / Real.pi ^ ((D : ℝ) / 2)) =
      a.scale ^ 2 * (a.time / Real.pi ^ ((D : ℝ) / 2)) := by
    field_simp [hu, (Real.rpow_pos_of_pos Real.pi_pos ((D : ℝ) / 2)).ne']
  rw [hs, he, ← Complex.ofReal_mul, hcoeff, photonDensity]

/-- The weights of all photons after the change of variables. -/
private theorem prod_photonDensity_eq {D : ℕ} [NeZero D] (P : Photon → ScaledPhoton)
    (hP : ∀ i, (P i).IsAdmissible)
    (T : Finset Photon) (x : T → Fin D → ℝ) :
    (scaleFactor P D T * ((∏ i : T, (P i).scale ^ D : ℝ) : ℂ)) *
      photonGaussian (scaledTimes P) (photonMomentum P T x) T =
        ∏ i : T, photonDensity (P i) (x i) := by
  simp only [scaleFactor, photonGaussian, ← sqNorm_eq_dotProduct, Complex.ofReal_prod]
  rw [← Finset.prod_coe_sort T (fun i => ((P i).scale ^ (4 - (D : ℝ)) : ℝ) : Photon → ℂ),
    ← Finset.prod_coe_sort T (fun i => ((scaledTimes P i / Real.pi ^ ((D : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-(scaledTimes P i : ℂ) * GammaRep.sqNorm (photonMomentum P T x i))),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul]
  simpa [scaledTimes, photonMomentum, i.2] using photonDensity_eq (P i) (hP i) (x i)

/-- The product of the weights of the photons. -/
private def productDensity {D : ℕ} [NeZero D] (P : Photon → ScaledPhoton)
    (U : Finset Photon) (x : U → Fin D → ℝ) : ℂ :=
  ∏ i : U, photonDensity (P i) (x i)

/-- The matrix of a closed word for given momenta and indices of the photons. -/
private def closedWordMatrix {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]
    (T : LineAlgebra D 𝔄) (P : Photon → ScaledPhoton) (U : Finset Photon) (v : List (Point 4))
    (x : U → Fin D → ℝ) (r : U → Fin D) : 𝔄 :=
  wordMatrix v (fun e => T.line (∑ i ∈ photonsOver v e, photonMomentum P U x i))
    (fun p => match p with
    | .photon i => if h : i ∈ U then T.gamma (r ⟨i, h⟩) else 0
    | .external => 0
    | _ => 1)

/-- The matrix of a word depends only on the matrices at its points. -/
private theorem wordMatrix_congr {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]
    (v : List (Point 4)) (S : ℕ → 𝔄) (G G' : Point 4 → 𝔄) (h : ∀ p ∈ v, G p = G' p) :
    wordMatrix v S G = wordMatrix v S G' := by
  unfold wordMatrix
  congr 3
  funext k
  rw [h _ (List.get_mem v k)]

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The propagator of a line as a line of the line algebra. -/
private theorem propagator_gapMomentum (R : GammaRep D 𝔄) (v : List (Point 4))
    (ξ : Photon → Momentum D) (e : ℕ) :
    R.propagator (gapMomentum v ξ e) = R.lines.line (∑ i ∈ photonsOver v e, ξ i) := by
  change R.propagator _ = R.propagator _
  congr 1
  ext μ
  simp [gapMomentum, GammaRep.external, Finset.sum_apply]

/-- The sum over the indices of the formal trace is the sum over the indices of the photons. -/
private theorem sum_trace_photonIndex (R : GammaRep D 𝔄) (P : Photon → ScaledPhoton)
    (U : Finset Photon) (v : List (Point 4))
    (hend : HasEnds U v) (hnp : Point.external ∉ v) (hnk : Point.transfer ∉ v)
    (x : U → Fin D → ℝ) :
    (∑ r : U.image photonIndex → Fin D,
      let r' := fun q => if h : q ∈ U.image photonIndex then r ⟨q, h⟩ else 0
      R.trace (([Word.restFactor].map (R.factor r')).prod *
        wordMatrix v (fun e => R.propagator (gapMomentum v (photonMomentum P U x) e))
        (R.vertex r' (.idx 0) (.idx 1)))) =
    ∑ r : U → Fin D, R.trace (R.lines.shellProj * closedWordMatrix R.lines P U v x r) := by
  let L := photonIndexEquiv U
  let J : (U → Fin D) ≃ (U.image photonIndex → Fin D) := Equiv.arrowCongr L (Equiv.refl _)
  rw [← J.sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  have hf (r' : ℕ → Fin D) : ([Word.restFactor].map (R.factor r')).prod = R.lines.shellProj := by
    simp [Word.restFactor, GammaRep.factor, LineAlgebra.shellProj, GammaRep.lines]
  dsimp only
  rw [hf]
  apply congrArg (fun M => R.trace (R.lines.shellProj * M))
  simp_rw [propagator_gapMomentum]
  unfold closedWordMatrix
  apply wordMatrix_congr
  intro p hm
  cases p with
  | unit => rfl
  | external => exact (hnp hm).elim
  | transfer => exact (hnk hm).elim
  | photon i =>
    have hi : i ∈ U := by
      by_contra h
      exact (List.count_eq_zero.mp (by simpa [h] using hend i)) hm
    have hk : photonIndex i ∈ U.image photonIndex := Finset.mem_image_of_mem _ hi
    simp only [GammaRep.vertex, GammaRep.lines, hi, dite_true,
      show 2 + i.val ∈ U.image photonIndex from hk]
    have hj : L ⟨i, hi⟩ = ⟨photonIndex i, hk⟩ := rfl
    change R.gamma (r (L.symm ⟨photonIndex i, hk⟩)) = R.gamma (r ⟨i, hi⟩)
    rw [← hj, L.symm_apply_apply]

/-- The mass of one word, at the scales of the photons, as a momentum integral of the matrix of the
word next to the projector. -/
private theorem massReading_eq_integral (R : GammaRep D 𝔄)
    (hD : Even D) (P : Photon → ScaledPhoton)
    (hP : ∀ i, (P i).IsAdmissible) (U : Finset Photon) (v : List (Point 4))
    (hcov : IsCovered v) (hend : HasEnds U v) (hnp : Point.external ∉ v)
    (hnk : Point.transfer ∉ v) :
    scaleFactor P D U * (((∏ i ∈ U, scaledTimes P i) * massReading v D (scaledTimes P) 1 : ℝ) : ℂ) =
      (∫ x : U → Fin D → ℝ, productDensity P U x *
        ∑ r : U → Fin D, R.trace (R.lines.shellProj * closedWordMatrix R.lines P U v x r)) / 4 := by
  let K := U.image photonIndex
  have hsmall : K ⊆ Finset.range 6 := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr (by unfold photonIndex; omega)
  have hcount (q : ℕ) :
      countF q ([Word.restFactor] ++ v.flatMap (pointFactors (.idx 0) (.idx 1))) =
        if q ∈ K then 2 else 0 := by
    by_cases h : ∃ i : Photon, q = photonIndex i
    · obtain ⟨i, rfl⟩ := h
      rw [countF_photonIndex v hnp hnk i, hend]
      simp [K, Finset.mem_image, photonIndex_injective.eq_iff]
    · push Not at h
      rw [countF_of_ne_photonIndex v hnp hnk q h, ite_eq_right]
      intro hq
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hq
      exact h i he.symm
  have ht : scaledTimes P ∈ orth Photon :=
    mem_orth.mpr fun i => div_pos (hP i).2.2 (sq_pos_of_pos (hP i).1)
  let b : Photon → ℝ := fun i => (P i).scale / 16
  have hb (i : Photon) (_ : i ∈ U) : 0 < b i ∧ b i ≤ 1 / 16 :=
    ⟨div_pos (hP i).1 (by norm_num), div_le_div_of_nonneg_right (hP i).2.1 (by norm_num)⟩
  let g := fun x : U → Fin D → ℝ =>
    photonGaussian (scaledTimes P) (shiftedMomentum U b x) U * ∑ r : K → Fin D,
    let r' := fun q => if h : q ∈ K then r ⟨q, h⟩ else 0
    R.trace (([Word.restFactor].map (R.factor r')).prod * wordMatrix v
      (fun e => R.propagator (gapMomentum v (shiftedMomentum U b x) e))
        (R.vertex r' (.idx 0) (.idx 1)))
  have he : (∫ x, g x) =
      (((∏ i ∈ U, scaledTimes P i) *
        wordIntegral v D (scaledTimes P) 1 [Word.restFactor] (.idx 0) (.idx 1) : ℝ) : ℂ) :=
    (integral_wordMatrix_eq_wordIntegral R hD [Word.restFactor] (.idx 0) (.idx 1)
      hcov hend hsmall hcount
      ht hb).2
  have hscale : scaleFactor P D U * (∫ x, g x) =
      ∫ x : U → Fin D → ℝ, productDensity P U x *
        ∑ r : U → Fin D, R.trace (R.lines.shellProj * closedWordMatrix R.lines P U v x r) := by
    rw [integral_scale_coordinates (D := D) (fun i : U => (P i).scale) (fun i => (hP i).1) g,
      ← mul_assoc, ← integral_const_mul]
    congr 1
    funext x
    dsimp only [g]
    rw [show shiftedMomentum U b (fun i : U => (P i).scale • x i) = photonMomentum P U x from
      shiftedMomentum_smul P U x, ← mul_assoc, prod_photonDensity_eq P hP U,
      sum_trace_photonIndex R P U v hend hnp hnk]
    rfl
  rw [← hscale, he, massReading]
  push_cast
  ring

end Scaling

section Integral

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The matrix of a closed word without external vertex, summed over the indices, as a
`contractedWord`. -/
private theorem sum_closedWordMatrix (T : LineAlgebra D 𝔄) (P : Photon → ScaledPhoton)
    (U : Finset Photon) (v : List (Point 4)) (x : U → Fin D → ℝ) :
    (∑ r : U → Fin D, closedWordMatrix T P U v x r) =
      contractedWord U v (fun e => T.line (gapSum (fun i => (P i).scale) v e x)) 0
        (fun _ => T.gamma) := by
  rw [contractedWord_eq_sum_wordMatrix]
  simp only [gapSum, ← sum_scaledMomentum_eq]
  rfl

variable [FiniteDimensional ℂ 𝔄]

/-- The trace of a matrix times the projector. -/
private def traceMulShellProj (R : GammaRep D 𝔄) : 𝔄 →L[ℂ] ℂ :=
  R.trace.toContinuousLinearMap.comp ((ContinuousLinearMap.mul ℂ 𝔄).flip R.lines.shellProj)

/-- The value of a closed word on the mass shell as a momentum integral of traces. -/
private theorem shellValue_closedWordIntegral (R : GammaRep D 𝔄) (hT : R.lines.IsRegular)
    (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible) {U : Finset Photon}
    {v : List (Point 4)} (hv : IsClosedWord U v) :
    R.shellValue (closedWordIntegral R.lines (fun i => (P i).time) (fun i => (P i).scale) U 0 v 0) =
      (∫ x : U → Fin D → ℝ, productDensity P U x *
        ∑ r : U → Fin D, R.trace (R.lines.shellProj * closedWordMatrix R.lines P U v x r)) / 4 := by
  have : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  let f := fun x : U → Fin D → ℝ => productDensity P U x • ∑ r : U → Fin D,
    closedWordMatrix R.lines P U v x r
  have hF : Integrable f := by
    simp only [f, sum_closedWordMatrix]
    exact integrable_closedWord R.lines hT (fun i => (P i).time) (fun i => (P i).scale) hP hv 0
  have hblock : closedWordIntegral R.lines (fun i => (P i).time) (fun i => (P i).scale) U 0 v 0 =
      ∫ x, f x := by
    simp only [closedWordIntegral_eq_integral, f, sum_closedWordMatrix]
    rfl
  rw [hblock]
  change traceMulShellProj R (∫ x, f x) / 4 = _
  rw [← (traceMulShellProj R).integral_comp_comm hF]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change R.trace ((productDensity P U x • ∑ r : U → Fin D,
    closedWordMatrix R.lines P U v x r) * R.lines.shellProj) = _
  simp only [smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact R.trace_mul_comm _ _

end Integral

section Assembly

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [FiniteDimensional ℂ 𝔄]

/-- The value on the mass shell as a linear map. -/
private def shellValueLinear (R : GammaRep D 𝔄) : 𝔄 →ₗ[ℂ] ℂ :=
  (4⁻¹ : ℂ) • (traceMulShellProj R).toLinearMap

/-- `shellValueLinear` is `GammaRep.shellValue`. -/
private theorem shellValueLinear_apply (R : GammaRep D 𝔄) (M : 𝔄) :
    shellValueLinear R M = R.shellValue M := by
  change (4⁻¹ : ℂ) * R.trace (M * R.lines.shellProj) = _
  rw [GammaRep.shellValue, div_eq_mul_inv, mul_comm]

/-- The value of an irreducible word on the mass shell, summed over the places of `j` mass
insertions, is its coefficient of the mass series. -/
private theorem sum_shellValue_eq_selfEnergy (R : GammaRep D 𝔄)
    (hD : Even D)
    (hT : R.lines.IsRegular) (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible)
    {U : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord U w) (j : ℕ) :
    (∑ a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0,
      R.shellValue (closedWordIntegral R.lines (fun i => (P i).time) (fun i => (P i).scale) U 0
        (insertUnits (markedWord w none) a) 0)) =
    scaleFactor P D U * wickWords.selfEnergy D (scaledTimes P) w j := by
  change _ = scaleFactor P D U * (((∏ i ∈ w.toFinset, scaledTimes P i) *
    ∑ a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0,
      massReading (insertUnits (markedWord w none) a) D (scaledTimes P) 1 : ℝ) : ℂ)
  rw [hw.2.1, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hcov, hend⟩ := isCovered_and_hasEnds_insertUnits hw ha
  obtain ⟨hnp, hnk⟩ := not_mem_insertUnits a
  rw [shellValue_closedWordIntegral R hT P hP (isClosedWord_insertUnits hw ha)]
  exact (massReading_eq_integral R hD P hP U _ hcov hend hnp hnk).symm

/-- The value of the proper self-energies on the mass shell in terms of the coefficients of the
mass series. -/
private theorem shellValue_properSelfEnergy_eq_sum (R : GammaRep D 𝔄) (hD : Even D)
    (hT : R.lines.IsRegular) (P : Photon → ScaledPhoton) (hP : ∀ i, (P i).IsAdmissible)
    (B : Finset Photon) :
    R.shellValue (properSelfEnergy R.lines (fun i => (P i).time) (fun i => (P i).scale) B 0) =
      ∑ U ∈ B.powerset, ∑ j ∈ Finset.range 5,
        scaleFactor P D U * bareSelfEnergy wickWords D (scaledTimes P) (fun _ => Side.before)
          Side.before j U *
        Series.pow (sideMass D (fun i => (P i).time) (fun i => (P i).scale)) j (B \ U) := by
  rw [← shellValueLinear_apply]
  simp only [properSelfEnergy, map_sum, map_smul, smul_eq_mul, shellValueLinear_apply]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [bareSelfEnergy, ite_eq_left (by simp), Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f hf
  have hw : IsIrreducibleWord U (List.ofFn f) := (Finset.mem_filter.mp hf).2
  rw [sum_shellValue_eq_selfEnergy R hD hT P hP hw j, mul_comm]

/-- The equation of the mass series, at the scales of the photons. -/
private theorem sum_bareSelfEnergy_eq_neg_sideMass (P : Photon → ScaledPhoton)
    (D : ℕ) (B : Finset Photon) :
    let M := sideMass D (fun i => (P i).time) (fun i => (P i).scale)
    (∑ U ∈ B.powerset, ∑ j ∈ Finset.range 5,
      scaleFactor P D U * bareSelfEnergy wickWords D (scaledTimes P) (fun _ => Side.before)
        Side.before j U *
      Series.pow M j (B \ U)) = -M B := by
  let p := bareSelfEnergy wickWords D (scaledTimes P) (fun _ => Side.before) Side.before
  let m := massShift wickWords D (scaledTimes P) (fun _ => Side.before) Side.before
  change (∑ U ∈ B.powerset, ∑ j ∈ Finset.range 5,
    scaleFactor P D U * p j U * Series.pow (fun V => scaleFactor P D V * m V) j (B \ U)) =
      -(scaleFactor P D B * m B)
  have hp (j : ℕ) : p j ∅ = 0 := by simp [p, bareSelfEnergy, irreducibleWords, IsIrreducibleWord]
  have hf : -Series.subst p m = m := ((Series.eq_massSolution_iff hp _).2 rfl).symm
  have hm : Series.subst p m B = -m B := by
    simpa only [Pi.neg_apply, neg_neg] using congrArg Neg.neg (congrFun hf B)
  calc
    _ = scaleFactor P D B * Series.subst p m B := by
      simp only [Series.subst, Finset.sum_apply, Series.mul, Finset.mul_sum, pow_scaleFactor_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro U hU
      rw [← scaleFactor_mul_sdiff P D (Finset.mem_powerset.mp hU)]
      ring
    _ = _ := by rw [hm, mul_neg]

/-- **The eigenvalue**: at zero external momentum the sum of the proper self-energies has the value
minus the mass on the mass shell. -/
theorem GammaRep.shellValue_properSelfEnergy (hD : Even D) (R : GammaRep D 𝔄)
    (t : Times) (ht : t ∈ orth Photon) (u : Times) (hu : u ∈ unitScales) (B : Finset Photon) :
    R.shellValue (properSelfEnergy R.lines t u B 0) = -sideMass D t u B := by
  let P (i : Photon) : ScaledPhoton := ⟨u i, t i⟩
  have hP (i : Photon) : (P i).IsAdmissible := ⟨mem_orth.mp hu.2 i, (hu.1 i).2, mem_orth.mp ht i⟩
  have hT : R.lines.IsRegular := (isRegular_lines hD R).1
  exact (shellValue_properSelfEnergy_eq_sum R hD hT P hP B).trans
    (sum_bareSelfEnergy_eq_neg_sideMass P D B)

end Assembly

end

end QED.FourLoop.GroupV.SoftLimit
