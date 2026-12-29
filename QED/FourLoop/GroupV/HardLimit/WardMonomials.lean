/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions
import QED.FourLoop.GroupV.HardLimit.Majorant
import QED.FourLoop.GroupV.HardLimit.GaussianLimit
import QED.FourLoop.GroupV.WordGaussianSum
import QED.FourLoop.GroupV.WordPlacement
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# One term of a massless word is integrable

`integrableOn_monomial_massless`: a term of Wick's rule for a word without masses is an integrable
function of the lengths if its scaling power is zero, that is, if the number of the lines is the
number of the photons plus the number of the pairs.

All photons of the word are taken as hard. At the scale `τ` the term has an integrable majorant
(`exists_integrable_majorant_monomial`), and for `τ → 0` it tends to the massless term, because the
powers of `τ` cancel (`balanced_power`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical
open QED.DimReg.FormalTrace (countF_append)

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- In a word of photon and unit points the index of a photon occurs as often as the photon. -/
private theorem countF_pointFactors_photon_unit (v : PhotonWord)
    (hv : ∀ x ∈ v, x = .unit ∨ ∃ i, x = .photon i) (q : ℕ) :
    countF q (v.flatMap (pointFactors (.idx 0) (.idx 1))) =
      if hq : 2 ≤ q ∧ q < 6 then v.count (.photon ⟨q - 2, by omega⟩) else 0 := by
  induction v with
  | nil => split <;> simp
  | cons x v ih =>
    have ht := ih (fun y hy => hv y (List.mem_cons_of_mem x hy))
    rcases hv x (List.mem_cons_self) with rfl | ⟨i, rfl⟩
    · rw [List.flatMap_cons, countF_append, ht]
      split <;> simp [pointFactors]
    · have hi : i.val < 4 := i.isLt
      rw [List.flatMap_cons, countF_append, ht]
      split_ifs with hq
      · have hidx : 2 + i.val = q ↔ i = (⟨q - 2, by omega⟩ : Photon) := by
          rw [Fin.ext_iff]
          change 2 + i.val = q ↔ i.val = q - 2
          omega
        simp [pointFactors, List.count_cons, hidx]
        omega
      · have hidx : 2 + i.val ≠ q := by omega
        simp [pointFactors, hidx]

/-- In a closed word of photon and unit points every index occurs at most twice, and the indices of
the lines do not occur. -/
private theorem hasFreeIndices_of_photon_unit {v : PhotonWord} (hv : IsClosedCovered v)
    (hpoints : ∀ x ∈ v, x = .unit ∨ ∃ i, x = .photon i) :
    HasFreeIndices v [] (.idx 0) (.idx 1) := by
  intro q
  rw [List.nil_append, countF_pointFactors_photon_unit v hpoints]
  split_ifs with hq
  · obtain h | h := hv.2.1 (⟨q - 2, by omega⟩ : Photon)
    · simp [h]
    · exact ⟨h.le, fun hq' => by omega⟩
  · simp

/-- If all photons are hard, every line of a covered word is hard. -/
private theorem isHardLine_univ {v : PhotonWord} (hv : IsClosedCovered v) (e : Fin (lineCount v)) :
    IsHardLine Finset.univ v e := by
  simpa [IsHardLine] using hv.2.2 e.val e.isLt

/-- The first lines of the pairs. -/
private def pairedLines {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun e => e < σ e

/-- The absolute value of one term for the word without masses: the power of the determinant times
the pairings. -/
private def masslessMonomial (v : PhotonWord) (d : ℝ) (t : Times)
    (σ : Equiv.Perm (Fin (lineCount v))) (s : Fin (lineCount v) → ℝ) : ℝ :=
  (gram v t s).det ^ (-d / 2) * ∏ e ∈ pairedLines σ,
    |gramInv v t s (lineVector v e) (lineVector v (σ e))|

/-- The determinant at the scale `τ` times the powers of `τ` of the photons. -/
private def normalizedDet (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ) (τ : ℝ) : ℝ :=
  (gram v (rescaledTimes true Finset.univ τ t) (scaledLengths Finset.univ v τ s)).det /
    τ ^ (2 * (photonsOf v).card)

/-- A pairing at the scale `τ` times `τ ^ 2`. -/
private def normalizedPair (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ) (τ : ℝ)
    (e f : Fin (lineCount v)) : ℝ :=
  τ ^ 2 * gramInv v (rescaledTimes true Finset.univ τ t) (scaledLengths Finset.univ v τ s)
      (lineVector v e) (lineVector v f)

/-- The powers of `τ` cancel if the number of the lines is the number of the photons plus the number
of the pairs. -/
private theorem balanced_power {τ : ℝ} (hτ : 0 < τ) (n p k : ℕ) (h : n = p + k) (d : ℝ) :
    τ ^ ((p : ℝ) * (d - 4)) * τ ^ (2 * p) * τ ^ (2 * n) *
      (τ ^ (2 * p)) ^ (-d / 2) * ((τ ^ (2 : ℕ))⁻¹) ^ k = 1 := by
  rw [inv_pow, ← pow_mul]
  simp only [← Real.rpow_natCast τ, ← Real.rpow_neg hτ.le, ← Real.rpow_mul hτ.le,
    ← Real.rpow_add hτ]
  rw [h]
  convert Real.rpow_zero τ using 1
  push_cast
  ring_nf

/-- The term at the scale `τ` by the normalized determinant and the normalized pairings. -/
private theorem abs_monomialIntegrand_univ {v : PhotonWord} (hv : IsClosedCovered v) (d : ℝ)
    {t : Times} (ht : t ∈ orth Photon) (σ : Equiv.Perm (Fin (lineCount v)))
    (hcount : lineCount v = (photonsOf v).card + (pairedLines σ).card)
    (s : Fin (lineCount v) → ℝ) {τ : ℝ} (hτ : 0 < τ) (hD : 0 ≤ normalizedDet v t s τ) :
    |monomialIntegrand Finset.univ v d t σ ∅ τ s| =
      (∏ i ∈ photonsOf v, t i) * ((normalizedDet v t s τ) ^ (-d / 2) *
        (Real.exp (-exponent v (rescaledTimes true Finset.univ τ t)
          (scaledLengths Finset.univ v τ s)) *
          ∏ e ∈ pairedLines σ, |normalizedPair v t s τ e (σ e)|)) := by
  let p := (photonsOf v).card
  let k := (pairedLines σ).card
  let T := ∏ i ∈ photonsOf v, t i
  let D := normalizedDet v t s τ
  let E := Real.exp (-exponent v (rescaledTimes true Finset.univ τ t)
    (scaledLengths Finset.univ v τ s))
  let P := ∏ e ∈ pairedLines σ, |normalizedPair v t s τ e (σ e)|
  have hdet : (gram v (rescaledTimes true Finset.univ τ t) (scaledLengths Finset.univ v τ s)).det =
      D * τ ^ (2 * p) := (div_mul_cancel₀ _ (pow_ne_zero _ hτ.ne')).symm
  have htimes : (∏ i ∈ photonsOf v, rescaledTimes true Finset.univ τ t i) = T * τ ^ (2 * p) := by
    simp [rescaledTimes, T, p, Finset.prod_mul_distrib, pow_mul]
  have hjac : (∏ g, lineFactor Finset.univ v τ g) = τ ^ (2 * lineCount v) := by
    simp [lineFactor, isHardLine_univ hv, pow_mul]
  have hstrip : scaleWeight true d τ Finset.univ (photonsOf v) = τ ^ ((p : ℝ) * (d - 4)) := by
    simp [scaleWeight, p]
  have hmon : |pairingMonomial v σ ∅ (rescaledTimes true Finset.univ τ t)
      (scaledLengths Finset.univ v τ s)| =
      ((τ ^ (2 : ℕ))⁻¹) ^ k * P := by
    have hpair (e : Fin (lineCount v)) :
        |gramInv v (rescaledTimes true Finset.univ τ t) (scaledLengths Finset.univ v τ s)
          (lineVector v e) (lineVector v (σ e))| =
            (τ ^ (2 : ℕ))⁻¹ * |normalizedPair v t s τ e (σ e)| := by
      rw [normalizedPair, abs_mul, abs_of_pos (pow_pos hτ _),
        inv_mul_cancel_left₀ (pow_ne_zero _ hτ.ne')]
    rw [pairingMonomial, Finset.prod_empty, mul_one, ← Finset.prod_filter, Finset.abs_prod]
    simp only [hpair, Finset.prod_mul_distrib, Finset.prod_const, k, P, pairedLines]
  have hT : 0 ≤ T := Finset.prod_nonneg fun i _ => (mem_orth.mp ht i).le
  rw [monomialIntegrand, hstrip, htimes, hjac, gaussianWeight_one, hdet,
    Real.mul_rpow hD (pow_nonneg hτ.le _)]
  simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hτ.le _), abs_of_nonneg hT,
    abs_of_nonneg (pow_nonneg hτ.le _), abs_of_nonneg (Real.rpow_nonneg hD _),
    abs_of_nonneg (Real.rpow_nonneg (pow_nonneg hτ.le _) _), abs_of_pos (Real.exp_pos _)]
  rw [hmon]
  change _ = T * (D ^ (-d / 2) * (E * P))
  calc
    _ = (τ ^ ((p : ℝ) * (d - 4)) * τ ^ (2 * p) * τ ^ (2 * lineCount v) *
        (τ ^ (2 * p)) ^ (-d / 2) * ((τ ^ (2 : ℕ))⁻¹) ^ k) *
        (T * (D ^ (-d / 2) * (E * P))) := by ring
    _ = _ := by rw [balanced_power hτ _ _ _ hcount, one_mul]

/-- If all photons are hard, the hard part of a line is the line. -/
private theorem hardPart_univ (v : PhotonWord) (e : ℕ) :
    hardPart Finset.univ v e = lineVector v e := by
  funext i
  simp [hardPart]

/-- If all photons are hard, the leading matrix is the matrix of the word. -/
private theorem leadingGram_univ (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ) :
    leadingGram Finset.univ v t s = gram v t s := by
  simp only [leadingGram, gram, hardPart_univ, ite_self]

/-- The limit of a normalized pairing. -/
private theorem tendsto_normalizedPair (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ)
    (e f : Fin (lineCount v))
    (hp : Tendsto (fun τ : ℝ => gramInv v (rescaledTimes true Finset.univ τ t)
      (scaledLengths Finset.univ v τ s) (lineVector v e) (lineVector v f) -
      innerPairing Finset.univ v t s e f /
      τ ^ 2) (𝓝[>] 0) (𝓝 (outerPairing Finset.univ v t s e f))) :
    Tendsto (fun τ => |normalizedPair v t s τ e f|) (𝓝[>] 0)
      (𝓝 |gramInv v t s (lineVector v e) (lineVector v f)|) := by
  have hτ2 : Tendsto (fun τ : ℝ => τ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).mono_left nhdsWithin_le_nhds
  have hl := (hτ2.mul hp).add (tendsto_const_nhds (x := innerPairing Finset.univ v t s e f))
  have hc : Tendsto (fun τ => normalizedPair v t s τ e f) (𝓝[>] 0)
      (𝓝 (innerPairing Finset.univ v t s e f)) := by
    simp only [zero_mul, zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with τ hτ
    have hτ0 : τ ^ (2 : ℕ) ≠ 0 := pow_ne_zero _ (ne_of_gt hτ)
    have hcancel : τ ^ 2 * (innerPairing Finset.univ v t s e f / τ ^ 2) =
        innerPairing Finset.univ v t s e f := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hτ0]
    simp only [normalizedPair, mul_sub, hcancel, sub_add_cancel]
  simpa only [innerPairing, leadingPairing, hardPart_univ, leadingGram_univ, gramInv] using hc.abs

/-- The limit of the term for `τ → 0`: the massless term, because the exponential tends to one. -/
private theorem tendsto_monomialIntegrand_univ {v : PhotonWord} (hv : IsClosedCovered v) (d : ℝ)
    {t : Times} (ht : t ∈ orth Photon) (σ : Equiv.Perm (Fin (lineCount v)))
    (hcount : lineCount v = (photonsOf v).card + (pairedLines σ).card)
    {s : Fin (lineCount v) → ℝ} (hs : s ∈ orth (Fin (lineCount v))) :
    Tendsto (fun τ => |monomialIntegrand Finset.univ v d t σ ∅ τ s|) (𝓝[>] 0)
      (𝓝 ((∏ i ∈ photonsOf v, t i) * masslessMonomial v d t σ s)) := by
  obtain ⟨hpos, hdet, hpair, _, hQ⟩ :=
    tendsto_scaled_gaussian Finset.univ v t ht s (fun e => (mem_orth.mp hs e).le)
  rw [leadingGram_univ] at hpos
  have hD : Tendsto (normalizedDet v t s) (𝓝[>] 0) (𝓝 (gram v t s).det) := by
    unfold normalizedDet
    simpa only [leadingGram_univ, hardPhotonCount, Finset.univ_inter] using hdet
  have hzero : leadingExponent Finset.univ v t s = 0 := by
    simp [leadingExponent, leadingSource, isHardLine_univ hv, leadingPairing]
  rw [hzero] at hQ
  have hE := hQ.neg.rexp
  rw [neg_zero, Real.exp_zero] at hE
  have hP := tendsto_finsetProd (pairedLines σ) fun e _ =>
    tendsto_normalizedPair v t s e (σ e) (hpair e (σ e))
  have hW := (hD.rpow_const (p := -d / 2) (Or.inl hpos.ne')).mul (hE.mul hP)
  have hlim := (tendsto_const_nhds (x := ∏ i ∈ photonsOf v, t i)).mul hW
  simp only [one_mul] at hlim
  rw [masslessMonomial]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    hD.eventually_const_lt hpos] with τ hτ hτD
  exact (abs_monomialIntegrand_univ hv d ht σ hcount s hτ hτD.le).symm

/-- The massless term is measurable. -/
private theorem measurable_masslessMonomial (v : PhotonWord) (d : ℝ) (t : Times)
    (σ : Equiv.Perm (Fin (lineCount v))) : Measurable (masslessMonomial v d t σ) := by
  let X := Fin (lineCount v) → ℝ
  have hA : Continuous (fun s : X => gram v t s) :=
    continuous_const.add (continuous_finsetSum _ fun e _ =>
      (continuous_apply e).smul continuous_const)
  have hInv : Measurable (fun s : X => (gram v t s)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact hA.matrix_det.measurable.inv.smul hA.matrix_adjugate.measurable
  have hpair (e f : Fin (lineCount v)) :
      Measurable (fun s : X => gramInv v t s (lineVector v e) (lineVector v f)) := by
    simp only [gramInv, dotProduct, Matrix.mulVec]
    fun_prop
  exact (hA.matrix_det.measurable.pow_const _).mul
    (Finset.measurable_fun_prod _ fun e _ => (hpair e (σ e)).abs)

/-- **One term of a word without masses is integrable** if the number of the lines is the number of
the photons plus the number of the pairs. The majorant of the term at the scale `τ` is also a bound
for its limit. -/
theorem integrableOn_monomial_massless (v : PhotonWord) (hv : IsClosedCovered v)
    (hpoints : ∀ x ∈ v, x = .unit ∨ ∃ i, x = .photon i) (hsmall : HasFewLines v)
    (σ : Equiv.Perm (Fin (lineCount v))) (hσ : σ ∈ pairings (lineCount v))
    (hcount : lineCount v = (photonsOf v).card + (Finset.univ.filter fun e => e < σ e).card) (d : ℝ)
    (hd : d ∈ dimBand) (t : Times) (ht : t ∈ orth Photon) :
    IntegrableOn (fun s : Fin (lineCount v) → ℝ => (gram v t s).det ^ (-d / 2) *
      ∏ e, if e < σ e then |gramInv v t s (lineVector v e) (lineVector v (σ e))| else 1)
          (orth (Fin (lineCount v))) := by
  let x : Piece := ⟨v, [], .idx 0, .idx 1⟩
  have hx : x.IsAdmissible := ⟨hv.1, hv.2.1, hv.2.2, hasFreeIndices_of_photon_unit hv hpoints⟩
  have hσ' : ∀ e, σ (σ e) = e := (Finset.mem_filter.mp hσ).2
  obtain ⟨G, hG, hbound⟩ := exists_integrable_majorant_monomial x hx hsmall σ ∅ hσ' (by simp)
    Finset.univ d hd t ht
  let T := ∏ i ∈ photonsOf v, t i
  have hT : 0 < T := Finset.prod_pos fun i _ => mem_orth.mp ht i
  have hdom := hG.const_mul T⁻¹
  have hmassless : IntegrableOn (masslessMonomial v d t σ) (orth (Fin (lineCount v))) := by
    refine hdom.mono' (measurable_masslessMonomial v d t σ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_orth] with s hs
    have hlim := tendsto_monomialIntegrand_univ hv d ht σ hcount hs
    have hle : T * masslessMonomial v d t σ s ≤ G s :=
      le_of_tendsto hlim (hbound.mono fun τ hτ => hτ s hs)
    have hval : 0 ≤ masslessMonomial v d t σ s :=
      mul_nonneg (Real.rpow_nonneg (gram_posDef v ht fun j => (mem_orth.mp hs j).le).det_pos.le _)
        (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    rw [Real.norm_of_nonneg hval]
    calc
      _ = T⁻¹ * (T * masslessMonomial v d t σ s) := (inv_mul_cancel_left₀ hT.ne' _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT.le)
  unfold masslessMonomial pairedLines at hmassless
  simpa only [Finset.prod_filter] using hmassless

end

end QED.FourLoop.GroupV.Word

end
