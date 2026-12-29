/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.FaceQuotient
public import QED.FourLoop.GroupV.SoftLimit.ReadingLimit
public import QED.FourLoop.GroupV.SoftLimit.Series

/-!
# The soft limit of the masses

* `norm_scaledMass_le`: the masses gain the scale of each photon.
* `scaledMassDefect_isBigO`: the soft limit of the masses.
* `scaledReadingDefect_isBigO_of_no_soft_crossing`: the soft limit of a reading without a soft
  crossing photon.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

/-- The mass of one side is the mass for one kind of photon, on the photons of this kind. -/
private theorem massShift_eq_ite (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (a : Side)
    (T : Finset Photon) : massShift W d t c a T =
      if ∀ i ∈ T, c i = a then massShift W d t (fun _ => Side.before) Side.before T else 0 := by
  let S : Finset Photon := Finset.univ.filter fun i => c i ≠ a
  have hS (U : Finset Photon) : Disjoint U S ↔ ∀ i ∈ U, c i = a := by
    simp [Finset.disjoint_left, S]
  have hbare (j : ℕ) : bareSelfEnergy W d t c a j =
      Series.awayFrom S (bareSelfEnergy W d t (fun _ => Side.before) Side.before j) := by
    funext U
    simp [bareSelfEnergy, Series.awayFrom, hS]
  have hmass : massShift W d t c a = Series.awayFrom S (massShift W d t (fun _ =>
      Side.before) Side.before) := by
    simp only [massShift, Series.awayFrom_massSolution, ← hbare]
  simpa only [Series.awayFrom, hS] using congrFun hmass T

section

/-- The masses gain the scale of each photon. -/
theorem norm_scaledMass_le (n : ℕ) (t : Times) (ht : t ∈ orth Photon) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ unitScales, ∀ c T a, IsOneSided a → ∀ i ∈ T,
      ‖scaledSeries (evenDim n) t u (fun v => massShift wickWords (evenDim n) v c a) T‖ ≤
        C * u i := by
  let D : ℕ := 4 + 2 * n
  have hD : 4 ≤ D := by dsimp [D]; omega
  let : NeZero D := ⟨by omega⟩
  have hEven : Even D := ⟨2 + n, by dsimp [D]; omega⟩
  have hcast : (D : ℝ) = evenDim n := by simp [D, evenDim, Nat.cast_add, Nat.cast_mul]
  obtain ⟨A, hring, halg, hfin, ⟨R⟩⟩ := exists_gammaRep D
  let := hring
  let := halg
  let := hfin
  have hside (T : Finset Photon) : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ unitScales, ∀ i ∈ T,
      ‖sideMass D t u T‖ ≤ C * u i := by
    obtain ⟨C, _, hC, h⟩ := (GammaRep.halves_bounds hEven hD R).1 T t ht
    exact ⟨C, hC, fun u hu => (h u hu).1⟩
  choose C hC hside using hside
  let B := 1 + ∑ T : Finset Photon, C T
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun T _ => (hC T).le)
  refine ⟨B, hB, ?_⟩
  intro u hu c T a _ i hi
  have hu0 : 0 ≤ u i := (mem_orth.mp hu.2 i).le
  have hCT : C T ≤ B :=
    (Finset.single_le_sum (fun U _ => (hC U).le) (Finset.mem_univ T)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [← hcast]
  by_cases hp : ∀ j ∈ T, c j = a
  · change ‖scaledSeries (D : ℝ) t u (fun v => massShift wickWords (D : ℝ) v c a) T‖ ≤ B * u i
    simpa only [sideMass, scaledSeries, massShift_eq_ite wickWords (D : ℝ) _ c a T,
        ite_eq_left hp] using
      (hside T u hu i hi).trans (mul_le_mul_of_nonneg_right hCT hu0)
  · simp only [scaledSeries, massShift_eq_ite wickWords (D : ℝ) _ c a T, ite_eq_right hp, mul_zero,
      norm_zero]
    exact mul_nonneg hB.le hu0

end

/-- The photons of a word with units are those of the word. -/
private theorem mem_of_photon_mem_insertUnits {w : List Photon} {p : Option ℕ}
    (a : Fin (markedWord w p).length → Fin 5) {i : Photon}
    (hi : Word.Point.photon i ∈ insertUnits (markedWord w p) a) : i ∈ w := by
  have hletter : some i ∈ markedWord w p := by
    simp only [insertUnits, List.mem_flatten, List.mem_ofFn] at hi
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hi
    rcases List.mem_cons.mp hj with h | h
    · have hget : (markedWord w p).get j = some i := by
        cases hk : (markedWord w p).get j with
        | none =>
            rw [hk] at h
            cases h
        | some k =>
            rw [hk] at h
            simpa [Point.ofMark] using h.symm
      rw [← hget]
      exact List.get_mem (markedWord w p) j
    · cases List.eq_of_mem_replicate h
  cases p with
  | none => simpa [markedWord] using hletter
  | some k =>
      have h : i ∈ w.take k ∨ i ∈ w.drop k := by
        simpa [markedWord, -List.map_take, -List.map_drop] using hletter
      exact h.elim List.mem_of_mem_take List.mem_of_mem_drop

/-- A word depends only on the times of its photons. -/
private theorem wordIntegral_congr_times {v : List (Point 4)} {t t' : Times}
    (h : ∀ i, Word.Point.photon i ∈ v → t i = t' i) (d z : ℝ)
    (F : List (QED.DimReg.FormalTrace.Factor ℝ)) (pr ki : QED.DimReg.FormalTrace.Letter ℝ) :
    wordIntegral v d t z F pr ki = wordIntegral v d t' z F pr ki := by
  have htime : photonTime v t = photonTime v t' := by
    funext i
    by_cases hi : Word.Point.photon i ∈ v <;> simp [photonTime, hi, h i]
  simp only [wordIntegral, gaussianWeight, traceMoment, wordFactors, lineNumerator, lineMean,
      exponent, gramInv, gram, htime]

/-- The magnetic part of a word depends only on the times of its photons. -/
private theorem pauliReading_congr_times {v : List (Point 4)} {t t' : Times}
    (h : ∀ i, Word.Point.photon i ∈ v → t i = t' i) (d : ℝ) : pauliReading v d t =
        pauliReading v d t' := by
  have hkick (g : ℕ) : pauliTransfer (v.insertIdx g Word.Point.transfer) d t =
      pauliTransfer (v.insertIdx g Word.Point.transfer) d t' := by
    have htime (i : Photon) (hi : Word.Point.photon i ∈ v.insertIdx g Word.Point.transfer) : t i =
        t' i := by
      rcases List.eq_or_mem_of_mem_insertIdx hi with hi | hi
      · cases hi
      · exact h i hi
    simp only [pauliTransfer, spatialSum, wordIntegral_congr_times htime]
  simp only [pauliReading, pauliRest, spatialSum, wordIntegral_congr_times h, hkick]

/-- A self-energy depends only on the times of its photons. -/
private theorem selfEnergy_congr_times {w : List Photon} {t t' : Times}
    (h : ∀ i ∈ w, t i = t' i) (d : ℝ) (j : ℕ) :
    wickWords.selfEnergy d t w j = wickWords.selfEnergy d t' w j := by
  have hprod : (∏ i ∈ w.toFinset, t i) = ∏ i ∈ w.toFinset, t' i :=
    Finset.prod_congr rfl fun i hi => h i (List.mem_toFinset.mp hi)
  have heigen (a : Fin (markedWord w none).length → Fin 5) :
      massReading (insertUnits (markedWord w none) a) d t 1 =
          massReading (insertUnits (markedWord w none) a) d t' 1 := by
    have hv (i : Photon) (hi : Word.Point.photon i ∈ insertUnits (markedWord w none) a) : t i =
        t' i :=
      h i (mem_of_photon_mem_insertUnits a hi)
    simp only [massReading, wordIntegral_congr_times hv]
  simp only [WordValues.selfEnergy, wickWords, hprod, heigen]

/-- A vertex depends only on the times of its photons. -/
private theorem vertex_congr_times {w : List Photon} {t t' : Times}
    (h : ∀ i ∈ w, t i = t' i) (mag : Bool) (d : ℝ) (p j k : ℕ) :
    wickWords.vertex mag d t w p j k = wickWords.vertex mag d t' w p j k := by
  have hprod : (∏ i ∈ w.toFinset, t i) = ∏ i ∈ w.toFinset, t' i :=
    Finset.prod_congr rfl fun i hi => h i (List.mem_toFinset.mp hi)
  have hterm (a : Fin (markedWord w (some p)).length → Fin 5) :
      (if mag then pauliReading (insertUnits (markedWord w (some p)) a) d t else chargeReading
          (insertUnits (markedWord w (some p)) a) d t) =
      (if mag then pauliReading (insertUnits (markedWord w (some p)) a) d t' else chargeReading
          (insertUnits (markedWord w (some p)) a) d t') := by
    have hv (i : Photon) (hi : Word.Point.photon i ∈ insertUnits (markedWord w (some p)) a) : t i =
        t' i :=
      h i (mem_of_photon_mem_insertUnits a hi)
    simp only [pauliReading_congr_times hv, chargeReading, wordIntegral_congr_times hv]
  simp only [wickWords, hprod, hterm]

/-- Times that agree on `T` agree on the photons of the words on `T`. -/
private theorem times_eq_of_mem_irreducibleWords {T : Finset Photon} {f : Fin (2 * T.card) →
    Photon} {t t' : Times}
    (hf : f ∈ irreducibleWords T) (h : ∀ i ∈ T, t i = t' i) : ∀ i ∈ List.ofFn f, t i = t' i := by
  have hT : (List.ofFn f).toFinset = T := (Finset.mem_filter.mp hf).2.2.1
  intro i hi
  exact h i (hT ▸ List.mem_toFinset.mpr hi)

/-- The self-energies without the photons of `S` do not depend on the times of `S`. -/
private theorem awayFrom_bareSelfEnergy_congr {S : Finset Photon} {t t' : Times}
    (h : ∀ i, i ∉ S → t i = t' i) (d : ℝ) (c : Sides) (a : Side) (j : ℕ) :
    Series.awayFrom S (bareSelfEnergy wickWords d t c a j) =
        Series.awayFrom S (bareSelfEnergy wickWords d t' c a j) := by
  refine Series.awayFrom_congr fun T hd => ?_
  by_cases hc : ∀ i ∈ T, c i = a
  · simp only [bareSelfEnergy, ite_eq_left hc]
    refine Finset.sum_congr rfl fun f hf => ?_
    exact selfEnergy_congr_times (times_eq_of_mem_irreducibleWords hf (fun i hi => h i
        (Finset.disjoint_left.mp hd hi))) d j
  · simp only [bareSelfEnergy, ite_eq_right hc]

/-- The vertices without the photons of `S` do not depend on the times of `S`. -/
private theorem awayFrom_bareVertex_congr {S : Finset Photon} {t t' : Times}
    (h : ∀ i, i ∉ S → t i = t' i) (mag : Bool) (d : ℝ) (c : Sides) (j k : ℕ) :
    Series.awayFrom S (bareVertex wickWords mag d t c j k) =
        Series.awayFrom S (bareVertex wickWords mag d t' c j k) := by
  refine Series.awayFrom_congr fun T hd => ?_
  unfold bareVertex
  refine Finset.sum_congr rfl fun f hf => ?_
  have ht := times_eq_of_mem_irreducibleWords hf (fun i hi => h i (Finset.disjoint_left.mp hd hi))
  simp only [vertex_congr_times ht]

/-- The masses without the photons of `S` do not depend on the times of `S`. -/
private theorem awayFrom_massShift_congr {S : Finset Photon} {t t' : Times}
    (h : ∀ i, i ∉ S → t i = t' i) (d : ℝ) (c : Sides) (a : Side) :
    Series.awayFrom S (massShift wickWords d t c a) =
        Series.awayFrom S (massShift wickWords d t' c a) := by
  simp only [massShift, Series.awayFrom_massSolution, awayFrom_bareSelfEnergy_congr h]

/-- The vertex series without the photons of `S` does not depend on the times of `S`. -/
private theorem awayFrom_vertexSeries_congr {S : Finset Photon} {t t' : Times}
    (h : ∀ i, i ∉ S → t i = t' i) (mag : Bool) (d : ℝ) (c : Sides) :
    Series.awayFrom S (vertexSeries wickWords mag d t c) =
        Series.awayFrom S (vertexSeries wickWords mag d t' c) := by
  simp only [vertexSeries, Series.awayFrom_add, Series.awayFrom_sum, Series.awayFrom_mul,
    Series.awayFrom_pow, awayFrom_bareVertex_congr h, awayFrom_massShift_congr h]

/-- On a set without photons of `S` the scale `τ` changes nothing. -/
private theorem rescaledSeries_eq_of_disjoint (d τ : ℝ) (t : Times) (S T : Finset Photon) (f :
    Times → Series)
    (hd : Disjoint T S)
    (h : ∀ v, (∀ i, i ∉ S → v i = t i) → Series.awayFrom S (f v) =
        Series.awayFrom S (f t)) :
    rescaledSeries false d t S f τ T = f t T := by
  have htime (i : Photon) (hi : i ∉ S) : rescaledTimes false S τ t i = t i := by
    simp [rescaledTimes, hi]
  have hf := congrFun (h _ htime) T
  simp only [Series.awayFrom, ite_eq_left hd] at hf
  have hST : S ∩ T = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd.symm
  simp [rescaledSeries, scaleWeight, hST, hf]

/-- Without a soft crossing photon only the constant term of `softFactor` contributes. -/
private theorem mul_softFactor_eq_awayFrom (d : ℝ) (t : Times) (S T : Finset Photon) (c :
    Sides) (g : Series)
    (h : ∀ i ∈ T ∩ S, c i ≠ Side.crossing) :
    Series.mul (softFactor d t S c) (Series.awayFrom S g) T =
        Series.awayFrom S g T := by
  calc
    _ = softFactor d t S c ∅ * Series.awayFrom S g (T \ ∅) := by
      unfold Series.mul
      refine Finset.sum_eq_single_of_mem ∅ (by simp) fun U hU hne => ?_
      have hz : ¬ (U ⊆ S ∧ ∀ i ∈ U, c i = Side.crossing) := by
        intro ⟨hS, hc⟩
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact h i (Finset.mem_inter.mpr ⟨(Finset.mem_powerset.mp hU) hi, hS hi⟩) (hc i hi)
      simp [softFactor, hz]
    _ = _ := by simp [softFactor]

section

/-- The defect of the reading without a soft crossing photon. -/
theorem scaledReadingDefect_isBigO_of_no_soft_crossing (n m : ℕ) (t : Times)
    (ht : t ∈ orth Photon) (S : Finset Photon) (c : Sides) (T : Finset Photon)
    (hn : (photonsOfKind c T Side.crossing).card = n)
    (hcross : ∀ i ∈ T ∩ S, c i ≠ Side.crossing) (mag : Bool) :
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun τ => scaledReadingDefect wickWords mag c t S (evenDim m) τ T) (fun τ : ℝ => τ) := by
  have hlimit := mul_softFactor_eq_awayFrom (evenDim m) t S T c (vertexSeries wickWords mag
      (evenDim m) t c) hcross
  by_cases hd : Disjoint T S
  · refine isBigO_of_norm_le 0 fun τ _ => ?_
    have hz := rescaledSeries_eq_of_disjoint (evenDim m) τ t S T
      (fun v => vertexSeries wickWords mag (evenDim m) v c) hd
      (fun _ hv => awayFrom_vertexSeries_congr hv mag (evenDim m) c)
    simp only [scaledReadingDefect, Pi.sub_apply, hlimit, Series.awayFrom, ite_eq_left hd,
        scaledReading, hz, sub_self,
      norm_zero, zero_mul, le_refl]
  · obtain ⟨i, hiT, hiS⟩ := Finset.not_disjoint_iff.mp hd
    have hres (τ : ℝ) : scaledReadingDefect wickWords mag c t S (evenDim m) τ T =
        rescaledSeries false (evenDim m) t S (fun v => vertexSeries wickWords mag (evenDim m) v c)
            τ T := by
      rw [scaledReadingDefect, Pi.sub_apply, hlimit, Series.awayFrom, ite_eq_right hd,
          sub_zero, scaledReading]
    by_cases hn0 : n = 0
    · have hZ : photonsOfKind c T Side.crossing = ∅ := Finset.card_eq_zero.mp (hn.trans hn0)
      have hT : T ≠ ∅ := Finset.ne_empty_of_mem hiT
      have hzero (v : Times) : vertexSeries wickWords mag (evenDim m) v c T = 0 := by
        rw [reading_of_no_crossing wickWords (evenDim m) v c T mag hZ]
        simp [hT]
      refine isBigO_of_norm_le 0 fun τ _ => ?_
      simp [hres, rescaledSeries, hzero]
    · obtain ⟨C, _, hC⟩ := norm_scaledReading_le n (Nat.one_le_iff_ne_zero.mpr hn0) mag m t ht
      refine isBigO_of_norm_le C fun τ hτ => ?_
      have hlarge (j : Photon) (hj : j ∈ T) (hjz : c j = Side.crossing) : 1 ≤ softScales S τ j := by
        have hjS : j ∉ S := fun hs => hcross j (Finset.mem_inter.mpr ⟨hj, hs⟩) hjz
        simp [softScales, hjS]
      have hb := (hC (softScales S τ) (softScales_mem S hτ) c T hn).2 i hiT 1 zero_lt_one hlarge
      have hiu : softScales S τ i = τ := by simp [softScales, hiS]
      rw [hres, rescaledSeries_eq_scaledSeries (evenDim m) t S _ T hτ.1]
      simpa only [mul_one, hiu] using hb

end

section

/-- **The soft limit of the masses.** -/
theorem scaledMassDefect_isBigO (n : ℕ) (t : Times) (ht : t ∈ orth Photon) (S : Finset Photon)
    (c : Sides) (a : Side) (ha : IsOneSided a) :
    TendsToFirstOrder (scaledMassDefect wickWords c a t S (evenDim n)) 0 := by
  intro T
  change Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
    (fun τ => scaledMassDefect wickWords c a t S (evenDim n) τ T - 0) (fun τ : ℝ => τ)
  simp only [sub_zero]
  by_cases hd : Disjoint T S
  · refine isBigO_of_norm_le 0 fun τ _ => ?_
    have hz := rescaledSeries_eq_of_disjoint (evenDim n) τ t S T (fun v => massShift wickWords
        (evenDim n) v c a) hd
      (fun _ hv => awayFrom_massShift_congr hv (evenDim n) c a)
    simp only [scaledMassDefect, Pi.sub_apply, Series.awayFrom, ite_eq_left hd, hz,
        sub_self, norm_zero, zero_mul, le_refl]
  · obtain ⟨i, hiT, hiS⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨C, _, hC⟩ := norm_scaledMass_le n t ht
    refine isBigO_of_norm_le C fun τ hτ => ?_
    have hb := hC (softScales S τ) (softScales_mem S hτ) c T a ha i hiT
    have hiu : softScales S τ i = τ := by simp [softScales, hiS]
    rw [scaledMassDefect, Pi.sub_apply, Series.awayFrom, ite_eq_right hd, sub_zero,
        rescaledSeries_eq_scaledSeries (evenDim n) t S _ T hτ.1]
    simpa only [hiu] using hb

end

end

end QED.FourLoop.GroupV.SoftLimit
