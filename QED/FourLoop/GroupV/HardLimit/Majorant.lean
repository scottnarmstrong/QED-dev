/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.WordLemmas
public import QED.FourLoop.GroupV.WordGaussianSum
import QED.FourLoop.ProperTime.ChartCover
import QED.FourLoop.ProperTime.Jets
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# A majorant of the integrand, uniform in the scale

`exists_integrable_majorant_scaled`: for small `τ` the integrand of a word at the scale `τ` is
bounded by one integrable function of the lengths.

The bound comes from the bound of the kernels of a layout in the charts (`exists_uniform_jets`),
which is uniform in the photon parameters:

* The word is one piece of a layout. The photons that are missing in the word get a piece of their
  own with one line (`pad`), and the length of this line is the parameter of its photon. The factor
  of such a piece has a positive lower bound, so a bound of the product is a bound of the word.
* In the logarithmic variables of the layout the bound is `gapTail`. For small `τ` the natural size
  of a line is `lineFactor`, the power of `τ` of the change of variables, times a number that does
  not depend on `τ` (`gapScale_rescaledTimes`). So `τ` drops out of the bound.
* In the lengths themselves `gapTail` is a product of the functions `lineDensity`, which are
  integrable.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical
open QED.DimReg.FormalTrace (countF_append)
open QED.FourLoop.ProperTime (Chart Layout exists_chart gapTail positiveCube)
open scoped BigOperators

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The product of the powers `(d - 4) / 2` of the parameters of the photons of `T`. -/
private def timePower (T : Finset Photon) (d : ℝ) (t : Times) : ℝ :=
  ∏ i ∈ T, t i ^ ((d - 4) / 2)

/-- The ratio `i` of a chart, or its inverse if it is not hard. -/
private def ratioBase (C : Chart) (r : Times) (i : Photon) : ℝ :=
  if i ∈ C.hard then r i else (r i)⁻¹

/-- The factor of the ratio `i` in the parameter of the photon `j`: a ratio scales only the photons
of its group. -/
private def ratioFactor (C : Chart) (r : Times) (i j : Photon) : ℝ :=
  if j ∈ C.group i then ratioBase C r i else 1

/-- These factors are positive in the open cube. -/
private theorem ratioFactor_pos (C : Chart) {r : Times} (hr : r ∈ positiveCube) (i j : Photon) :
    0 < ratioFactor C r i j := by
  have hp := mem_orth.mp hr.2 i
  unfold ratioFactor ratioBase
  split_ifs <;> positivity

/-- The powers of the photon parameters in a chart, sorted by the ratios. Each ratio occurs once for
each photon of its group. -/
private theorem timePower_times (C : Chart) (d : ℝ) {r : Times} (hr : r ∈ positiveCube) :
    timePower Finset.univ d (C.times r) =
      ∏ i, ratioBase C r i ^ ((C.group i).card * (d - 4)) := by
  calc
    _ = ∏ j, ∏ i, ratioFactor C r i j ^ (d - 4) := by
      apply Finset.prod_congr rfl
      intro j _
      change ((∏ i, ratioFactor C r i j) ^ (2 : ℕ)) ^ ((d - 4) / 2) = _
      have h : 0 ≤ ∏ i, ratioFactor C r i j :=
        Finset.prod_nonneg fun i _ => (ratioFactor_pos C hr i j).le
      rw [← Real.rpow_natCast, ← Real.rpow_mul h,
        show (↑(2 : ℕ) : ℝ) * ((d - 4) / 2) = d - 4 by push_cast; ring,
        Real.finsetProd_rpow _ _ (fun i _ => (ratioFactor_pos C hr i j).le)]
    _ = ∏ i, ∏ j, ratioFactor C r i j ^ (d - 4) := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [ratioFactor, apply_ite (fun x : ℝ => x ^ (d - 4)), Real.one_rpow]
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul]
      · rw [mul_comm]
      · have hp := mem_orth.mp hr.2 i
        unfold ratioBase
        split_ifs <;> positivity

/-- The weight of a chart is the product of the powers of the photon parameters times the fourth
powers of the ratios that are not hard. -/
private theorem weight_eq_timePower (C : Chart) (d : ℝ) {r : Times} (hr : r ∈ positiveCube) :
    C.weight d r = (∏ i, if i ∈ C.hard then 1 else r i ^ (4 : ℕ)) *
      timePower Finset.univ d (C.times r) := by
  rw [timePower_times C d hr, ← Finset.prod_mul_distrib, Chart.weight]
  apply Finset.prod_congr rfl
  intro i _
  have hp := mem_orth.mp hr.2 i
  by_cases hi : i ∈ C.hard
  · simp [ratioBase, hi]
  · simp only [ratioBase, hi, ite_false]
    rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, ← Real.rpow_natCast, ← Real.rpow_add hp]
    norm_num [sub_eq_add_neg]

/-- If all photon parameters are at most `b`, a ratio that is not hard is at least `1 / b`. -/
private theorem inv_ratio_le (C : Chart) {r : Times} (hr : r ∈ positiveCube) {b : ℝ}
    (hb : ∀ j, C.times r j ≤ b) {i : Photon} (hi : i ∉ C.hard) : (r i)⁻¹ ≤ b := by
  obtain ⟨j, hj⟩ := C.nonempty i
  have hfactor (k : Photon) : 1 ≤ ratioFactor C r k j := by
    by_cases hk : j ∈ C.group k
    · have hk' : k ∉ C.hard := fun hh =>
        Finset.disjoint_left.mp (C.disjoint k hh i hi) hk hj
      have hrk : r k ≤ 1 := hr.1.2 k
      simpa [ratioFactor, ratioBase, hk, hk'] using
        (one_le_inv₀ (mem_orth.mp hr.2 k)).2 hrk
    · simp [ratioFactor, hk]
  have hinv : (r i)⁻¹ ≤ ∏ k, ratioFactor C r k j := by
    have h := Finset.prod_le_prod_of_subset_of_one_le₀
      (Finset.subset_univ ({i} : Finset Photon))
      (f := fun k => ratioFactor C r k j)
      (fun k _ => (ratioFactor_pos C hr k j).le) (fun k _ _ => hfactor k)
    simpa [ratioFactor, ratioBase, hj, hi] using h
  have hone : 1 ≤ (r i)⁻¹ := by simpa [ratioFactor, ratioBase, hj, hi] using hfactor i
  calc
    (r i)⁻¹ ≤ ((r i)⁻¹) ^ 2 := by nlinarith
    _ ≤ C.times r j := by
      change ((r i)⁻¹) ^ 2 ≤ (∏ k, ratioFactor C r k j) ^ 2
      exact pow_le_pow_left₀ (zero_le_one.trans hone) hinv _
    _ ≤ b := hb j

/-- **A bound of the kernel times the powers of the photon parameters**, for all photon parameters
that are at most `b`. -/
private theorem exists_bound_kernel (L : Layout) (w : L.WickTerm) (d : ℝ)
    (hd : d ∈ dimBand) {b : ℝ} (hb : 1 ≤ b) :
    ∃ M > 0, ∀ t ∈ orth Photon, (∀ i, t i ≤ b) → ∀ z,
      timePower Finset.univ d t * ‖L.kernel w d t z‖ ≤ M * gapTail z := by
  obtain ⟨M, hM, hD⟩ := L.exists_uniform_jets w (4 + 1 / 16)
  let B : ℝ := ∏ _i : Photon, (b⁻¹) ^ (4 : ℕ)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hB : 0 < B := Finset.prod_pos fun _ _ => by positivity
  refine ⟨M / B, div_pos hM hB, ?_⟩
  intro t ht htb z
  obtain ⟨C, r, hr, rfl, _⟩ := exists_chart ht
  obtain ⟨U, _, hU⟩ := hD C d hd
  have hh := ((hU z).1 [] (fun i => by simp)).2 r hr.1 |>.1
  have hw₀ : 0 ≤ C.weight d r := Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (mem_orth.mp hr.2 i).le _
  rw [(hU z).2 r hr, Chart.cleared, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hw₀, weight_eq_timePower C d hr] at hh
  have hsoft : B ≤ ∏ i, if i ∈ C.hard then 1 else r i ^ (4 : ℕ) := by
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    by_cases hi : i ∈ C.hard
    · simpa [hi] using pow_le_pow_left₀ (inv_nonneg.2 hb₀.le) ((inv_le_one₀ hb₀).2 hb) 4
    · have hp := mem_orth.mp hr.2 i
      have h : b⁻¹ ≤ r i := (inv_le_comm₀ hp hb₀).mp (inv_ratio_le C hr htb hi)
      simpa [hi] using pow_le_pow_left₀ (inv_nonneg.2 hb₀.le) h 4
  have hnonneg : 0 ≤ timePower Finset.univ d (C.times r) * ‖L.kernel w d (C.times r) z‖ :=
    mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg
      (sq_nonneg (∏ k, ratioFactor C r k i)) _) (norm_nonneg _)
  calc
    _ = B * (timePower Finset.univ d (C.times r) * ‖L.kernel w d (C.times r) z‖) / B := by
      rw [mul_comm B, mul_div_cancel_right₀ _ hB.ne']
    _ ≤ (M * gapTail z) / B := by
      apply (div_le_div_iff_of_pos_right hB).2
      exact (mul_le_mul_of_nonneg_right hsoft hnonneg).trans (by simpa [mul_assoc] using hh)
    _ = _ := by ring

/-- The bound in one length `x`, for a line with the natural size `c`. -/
private def lineDensity (c x : ℝ) : ℝ := Real.exp (-|Real.log (x / c)| / 18) / (2 * x)

/-- The exponential of minus the absolute value is integrable on both half-lines. -/
private theorem integrable_exp_neg_abs : Integrable (fun z : ℝ => Real.exp (-|z| / 18)) := by
  have hleft : IntegrableOn (fun z : ℝ => Real.exp (-|z| / 18)) (Iic 0) := by
    apply (integrableOn_congr_fun _ measurableSet_Iic).mp
      (integrableOn_exp_mul_Iic (a := 1 / 18) (by norm_num) 0)
    intro z hz
    change Real.exp (1 / 18 * z) = Real.exp (-|z| / 18)
    rw [abs_of_nonpos hz]
    congr 1
    ring
  have hright : IntegrableOn (fun z : ℝ => Real.exp (-|z| / 18)) (Ioi 0) := by
    apply (integrableOn_congr_fun _ measurableSet_Ioi).mp
      (integrableOn_exp_mul_Ioi (a := -(1 / 18)) (by norm_num) 0)
    intro z hz
    change Real.exp (-(1 / 18) * z) = Real.exp (-|z| / 18)
    rw [abs_of_nonneg (le_of_lt hz)]
    congr 1
    ring
  simpa only [Iic_union_Ioi, integrableOn_univ] using hleft.union hright

/-- This function is integrable, by the substitution `x = c * exp z`. -/
private theorem integrable_lineDensity {c : ℝ} (hc : 0 < c) :
    IntegrableOn (lineDensity c) (Ioi 0) := by
  let f (x : ℝ) := c * Real.exp x
  have hi : Function.Injective f := fun _ _ h =>
    Real.exp_injective (mul_left_cancel₀ hc.ne' h)
  have him : f '' univ = Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨z, -, rfl⟩
      exact mul_pos hc (Real.exp_pos _)
    · intro hx
      refine ⟨Real.log (x / c), mem_univ _, ?_⟩
      dsimp [f]
      rw [Real.exp_log (div_pos hx hc)]
      field_simp
  have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := f) (f' := f) MeasurableSet.univ
    (fun x _ => ((Real.hasDerivAt_exp x).const_mul c).hasDerivWithinAt)
    hi.injOn (lineDensity c)
  rw [him, integrableOn_univ] at hchange
  apply hchange.mpr
  have hf (x : ℝ) : |f x| • lineDensity c (f x) =
      (1 / 2 : ℝ) * Real.exp (-|x| / 18) := by
    rw [smul_eq_mul, abs_of_pos (mul_pos hc (Real.exp_pos x)), lineDensity]
    have he : f x / c = Real.exp x := by dsimp [f]; field_simp
    rw [he, Real.log_exp]
    field_simp [show f x ≠ 0 from (mul_pos hc (Real.exp_pos x)).ne']
    rfl
  simpa only [hf] using (show Integrable (fun x => (1 / 2 : ℝ) * Real.exp (-|x| / 18)) from
    integrable_exp_neg_abs.const_mul _)

/-- The product over the lines is integrable. -/
private theorem integrable_prod_lineDensity {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (M : ℝ) :
    IntegrableOn (fun s => M * ∏ i, lineDensity (c i) (s i)) (orth (Fin n)) := by
  unfold IntegrableOn orth
  rw [volume_pi, Measure.restrict_pi_pi]
  exact (Integrable.fintype_prod fun i => integrable_lineDensity (hc i)).const_mul M

/-- Closed indices are free: none has the name of a pair of lines, and each occurs at most twice. -/
private theorem hasFreeIndices_of_hasClosedIndices {v : PhotonWord} {F : List (Factor ℝ)}
    {pr ki : Letter ℝ} (h : HasClosedIndices F pr ki v) : HasFreeIndices v F pr ki := by
  intro q
  refine ⟨(h.2 q).elim (fun e => by omega) (fun e => by omega), fun hq => ?_⟩
  obtain ⟨hF, hp, hk⟩ := h.1 q (by omega)
  rw [countF_append, hF, countF_pointFactors_of_six_le v hq hp hk]

/-- The piece of a photon that is missing in the word: the two ends of the photon with one line
between them. -/
private def pad (i : Photon) : Piece := ⟨[.photon i, .photon i], [], .idx 0, .idx 0⟩

/-- This piece has one line. -/
@[simp] private theorem lineCount_pad (i : Photon) : lineCount (pad i).v = 1 := rfl

/-- It has one photon. -/
@[simp] private theorem photons_pad (i : Photon) : (pad i).photons = {i} := by
  ext j
  simp [Piece.photons, pad, eq_comm]

/-- This photon is over the line. -/
@[simp] private theorem photonsOver_pad (i : Photon) : photonsOver (pad i).v 0 = {i} := by
  ext j
  by_cases h : j = i
  · subst j
    simp [photonsOver, pad]
  · simp [photonsOver, pad, Ne.symm h, h]

/-- It is admissible. -/
private theorem isAdmissible_pad (i : Photon) : (pad i).IsAdmissible := by
  refine ⟨by simp [pad], ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simp [pad]
    · simp [pad, Ne.symm h]
  · intro g hg
    rw [lineCount_pad] at hg
    obtain rfl : g = 0 := by omega
    simp
  · intro q
    by_cases h : 2 + i.val = q
    · refine ⟨by simp [pad, pointFactors, countF, h], fun hq => ?_⟩
      have hi := i.isLt
      omega
    · simp [pad, pointFactors, countF, h]

/-- The pieces of all photons that are not in `T`. -/
private def padding (T : Finset Photon) : List Piece := (Finset.univ \ T).toList.map pad

/-- The members of this list. -/
private theorem mem_padding {T : Finset Photon} {x : Piece} :
    x ∈ padding T ↔ ∃ i ∉ T, pad i = x := by
  simp [padding, List.mem_map]

/-- The word and the pieces of the missing photons form a product with all four photons. It has at
most nine lines. -/
private theorem isWordProduct_padded (x : Piece) (hx : x.IsAdmissible) (hs : HasFewLines x.v) :
    IsWordProduct Finset.univ 1 (x :: padding x.photons) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · obtain ⟨i, _, rfl⟩ := mem_padding.mp hy
      exact isAdmissible_pad i
  · rw [List.pairwise_cons]
    constructor
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_padding.mp hy
      simpa using hi
    · rw [padding, List.pairwise_map]
      exact (Finset.nodup_toList _).imp fun h => by simpa using h
  · intro i
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩
    by_cases hi : i ∈ x.photons
    · exact ⟨x, List.mem_cons_self, hi⟩
    · exact ⟨pad i, List.mem_cons_of_mem _ (mem_padding.mpr ⟨i, hi, rfl⟩), by simp⟩
  · have hn := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ x.photons)
    have hcard : (Finset.univ : Finset Photon).card = 4 := by simp [Photon]
    have hs' : lineCount x.v + 4 ≤ x.photons.card + 9 := hs
    simp [padding, List.map_map, Function.comp_def, hcard]
    omega

/-- The factor of one piece in the kernel of the layout, with the powers of its photon parameters.
-/
private def pieceFactor (x : Piece) (d : ℝ) (t : Times) (σ : Equiv.Perm (Fin (lineCount x.v)))
    (U : Finset (Fin (lineCount x.v))) (s : Fin (lineCount x.v) → ℝ) : ℝ :=
  (∏ i ∈ x.photons, (t i ^ ((d - 4) / 2) * t i)) * (∏ g, 2 * s g) *
    (gaussianWeight x.v d t 1 s * pairingMonomial x.v σ U t s)

/-- The matrix of such a piece is diagonal if the length of its line is the parameter of its photon.
-/
private theorem gram_pad (i : Photon) (t : Times) :
    gram (pad i).v t (fun _ => t i) = Matrix.diagonal (fun j => if j = i then 2 * t i else 1) := by
  change Matrix.diagonal (photonTime (pad i).v t) +
    (∑ e : Fin 1, t i • Matrix.vecMulVec (lineVector (pad i).v e) (lineVector (pad i).v e)) = _
  rw [Fin.sum_univ_one]
  have htime (j : Photon) : photonTime (pad i).v t j = if j = i then t i else 1 := by
    by_cases h : j = i
    · subst j
      simp [photonTime, pad]
    · simp [photonTime, pad, h]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    lineVector, Fin.val_zero, photonsOver_pad, Finset.mem_singleton]
  rcases eq_or_ne a b with rfl | hab
  · by_cases h : a = i <;> simp [htime, h, two_mul]
  · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab, zero_add]
    by_cases ha : a = i
    · have hb : b ≠ i := fun h => hab (ha.trans h.symm)
      simp [hb]
    · simp [ha]

/-- Its linear term has only the coordinate of this photon. -/
private theorem source_pad (i : Photon) (t : Times) :
    source (pad i).v (fun _ => t i) = fun j => if j = i then t i else 0 := by
  change (∑ g : Fin 1, t i • lineVector (pad i).v g) = _
  rw [Fin.sum_univ_one]
  funext j
  by_cases hj : j = i <;> simp [lineVector, hj]

/-- Its exponent is half the parameter of the photon. -/
private theorem exponent_pad (i : Photon) {t : Times} (ht : 0 < t i) :
    exponent (pad i).v t (fun _ => t i) = t i / 2 := by
  let a (j : Photon) := if j = i then 2 * t i else 1
  have ha (j : Photon) : a j ≠ 0 := by
    by_cases hj : j = i <;> simp [a, hj, ht.ne']
  have hi : (Matrix.diagonal a)⁻¹ = Matrix.diagonal (fun j => (a j)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    exact funext fun j => inv_mul_cancel₀ (ha j)
  rw [exponent, gramInv, gram_pad, source_pad, show (fun j => if j = i then 2 * t i else 1) =
      a from rfl, hi]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  have hterm (j : Photon) :
      (if j = i then t i else 0) * ((a j)⁻¹ * (if j = i then t i else 0)) =
      if j = i then t i / 2 else 0 := by
    by_cases hj : j = i
    · subst j
      simp only [a, ite_true]
      field_simp [ht.ne']
    · simp [hj]
  simp_rw [hterm]
  simp

/-- In its factor the powers of the photon parameter cancel. -/
private theorem pieceFactor_pad (i : Photon) (d : ℝ) {t : Times} (ht : 0 < t i) :
    pieceFactor (pad i) d t 1 ∅ (fun _ => t i) =
      2 * 2 ^ (-d / 2) * Real.exp (-(t i / 2)) := by
  have hdet : (gram (pad i).v t (fun _ => t i)).det = 2 * t i := by
    rw [gram_pad, Matrix.det_diagonal]
    simp
  have hm : pairingMonomial (pad i).v 1 ∅ t (fun _ => t i) = 1 := by
    simp only [pairingMonomial, Equiv.Perm.one_apply, lt_irrefl, ite_false, Finset.prod_const_one,
      Finset.prod_empty, mul_one]
  have hprod : (∏ _ : Fin (lineCount (pad i).v), 2 * t i) = 2 * t i := by
    change (∏ _ : Fin 1, 2 * t i) = _
    rw [Fin.prod_univ_one]
  unfold pieceFactor
  rw [gaussianWeight_one, hdet, exponent_pad i ht, hm, mul_one, Real.mul_rpow (by norm_num) ht.le,
      hprod]
  simp only [photons_pad, Finset.prod_singleton]
  have ht₂ : t i * t i = t i ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]
  calc
    _ = 2 * 2 ^ (-d / 2) *
        ((t i ^ ((d - 4) / 2) * t i ^ (-d / 2)) * (t i * t i)) *
        Real.exp (-(t i / 2)) := by ring
    _ = _ := by
      rw [ht₂, ← Real.rpow_add ht, ← Real.rpow_add ht]
      rw [show (d - 4) / 2 + -d / 2 + 2 = 0 by ring, Real.rpow_zero, mul_one]

/-- The lengths of the lines of these pieces: the parameter of the photon. -/
private def paddingLengths (x : Piece) (t : Times) : Fin (lineCount x.v) → ℝ :=
  fun _ => ∑ i ∈ x.photons, t i

/-- They are positive. -/
private theorem paddingLengths_pos {T : Finset Photon} {x : Piece} (hx : x ∈ padding T)
    {t : Times} (ht : t ∈ orth Photon) : paddingLengths x t ∈ orth (Fin (lineCount x.v)) := by
  obtain ⟨i, _, rfl⟩ := mem_padding.mp hx
  exact mem_orth.mpr fun _ => by simpa [paddingLengths] using mem_orth.mp ht i

/-- If the photon parameters are at most `b`, the factors of these pieces have a positive lower
bound. -/
private theorem le_abs_pieceFactor_padding {T : Finset Photon} {x : Piece} (hx : x ∈ padding T)
    (d b : ℝ) {t : Times} (ht : t ∈ orth Photon) (hb : ∀ i, t i ≤ b) :
    2 * 2 ^ (-d / 2) * Real.exp (-(b / 2)) ≤
      |pieceFactor x d t 1 ∅ (paddingLengths x t)| := by
  obtain ⟨i, _, rfl⟩ := mem_padding.mp hx
  have he : paddingLengths (pad i) t = fun _ => t i := by ext; simp [paddingLengths]
  rw [he, pieceFactor_pad i d (mem_orth.mp ht i), abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hb i])) (by positivity)

/-- The kernel of the layout is the product of the factors of the pieces. -/
private theorem norm_kernel_eq {B : List Piece} {L : Layout}
    {e : (Σ b : Fin B.length, Fin (lineCount (B.get b).v)) ≃ Fin L.gapCount}
    (hB : IsWordProduct Finset.univ 1 B) (he : IsPlacement B L e)
    (σ : ∀ b : Fin B.length, Equiv.Perm (Fin (lineCount (B.get b).v)))
    (U : ∀ b : Fin B.length, Finset (Fin (lineCount (B.get b).v))) (w : L.WickTerm)
    (hw : ∀ t ∈ orth Photon, ∀ u ∈ orth (Fin L.gapCount),
      L.moment w t u = ∏ b, pairingMonomial (B.get b).v (σ b) (U b) t (fun g => u (e ⟨b, g⟩)))
    (d : ℝ) {t : Times} (ht : t ∈ orth Photon) (z : L.GapVars) {u : L.GapVars}
    (hu : u ∈ orth (Fin L.gapCount)) (hz : L.gapTimes t z = u) :
    timePower Finset.univ d t * ‖L.kernel w d t z‖ =
      ∏ b, |pieceFactor (B.get b) d t (σ b) (U b) (fun g => u (e ⟨b, g⟩))| := by
  let s (b : Fin B.length) (g : Fin (lineCount (B.get b).v)) := u (e ⟨b, g⟩)
  obtain ⟨hdet, hQ, _⟩ := he.gaussian_data hB ht hu
  change (L.gram t u).det = ∏ b, (gram (B.get b).v t (s b)).det at hdet
  change L.exponent t u = ∑ b, exponent (B.get b).v t (s b) at hQ
  have hJ : (∏ j, 2 * u j) = ∏ b, ∏ g, 2 * s b g := by
    rw [← e.prod_comp (fun j => 2 * u j), Fintype.prod_sigma]
  have htime : 0 ≤ timePower Finset.univ d t := Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (mem_orth.mp ht i).le _
  have hpow := Real.finsetProd_rpow Finset.univ (fun b => (gram (B.get b).v t (s b)).det)
    (fun b _ => ((gram_posDef _ ht fun g => (mem_orth.mp hu (e ⟨b, g⟩)).le).det_pos).le) (-d / 2)
  rw [Layout.kernel, hz, Complex.norm_real, Real.norm_eq_abs, ← abs_of_nonneg htime, ← abs_mul,
    ← Finset.abs_prod]
  congr 1
  rw [hJ, hdet, ← hpow, hQ, ← Finset.sum_neg_distrib, Real.exp_sum, hw t ht u hu]
  simp only [pieceFactor, gaussianWeight_one, Finset.prod_mul_distrib, prod_photons_eq hB]
  unfold timePower
  ring

/-- The photons over a gap of the layout are those over the line of the piece. -/
private theorem active_eq_photonsOver {B : List Piece} {L : Layout}
    {e : (Σ b : Fin B.length, Fin (lineCount (B.get b).v)) ≃ Fin L.gapCount}
    (he : IsPlacement B L e) (b : Fin B.length) (g : Fin (lineCount (B.get b).v)) :
    L.active (e ⟨b, g⟩) = photonsOver (B.get b).v g := by
  ext i
  have h := congrFun (he ⟨b, g⟩) i
  by_cases hL : i ∈ L.active (e ⟨b, g⟩) <;> by_cases hB : i ∈ photonsOver (B.get b).v g <;>
    simp_all [Layout.gapVec, lineVector]

/-- The square root of the smallest parameter of a photon in `T`. -/
private def leastSqrt (T : Finset Photon) (t : Times) : ℝ :=
  sInf ((fun i => Real.sqrt (t i)) '' (T : Set Photon))

/-- A photon with the smallest parameter gives this value. -/
private theorem leastSqrt_eq {T : Finset Photon} {t : Times} {i : Photon} (hi : i ∈ T)
    (h : ∀ j ∈ T, Real.sqrt (t i) ≤ Real.sqrt (t j)) : leastSqrt T t = Real.sqrt (t i) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨i, hi, rfl⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact h j hj

/-- There is such a photon if `T` is not empty. -/
private theorem leastSqrt_spec {T : Finset Photon} (hT : T.Nonempty) (t : Times) :
    ∃ i ∈ T, leastSqrt T t = Real.sqrt (t i) ∧ ∀ j ∈ T, Real.sqrt (t i) ≤ Real.sqrt (t j) := by
  obtain ⟨i, hi, hm⟩ := T.exists_min_image (fun i => Real.sqrt (t i)) hT
  exact ⟨i, hi, leastSqrt_eq hi hm, hm⟩

/-- The value is positive. -/
private theorem leastSqrt_pos {T : Finset Photon} (hT : T.Nonempty) {t : Times}
    (ht : t ∈ orth Photon) :
    0 < leastSqrt T t := by
  obtain ⟨i, _, h, _⟩ := leastSqrt_spec hT t
  rw [h]
  exact Real.sqrt_pos.2 (mem_orth.mp ht i)

/-- The natural size of a gap is positive. -/
private theorem gapScale_pos (L : Layout) {t : Times} (ht : t ∈ orth Photon) (j : Fin L.gapCount) :
    0 < L.gapScale t j := by
  obtain ⟨i, hi⟩ := (L.mem_range_gapPos (L.gapPos j)).mp ⟨j, rfl⟩
  have hn : (L.active j).Nonempty := ⟨i, by simpa [Layout.active] using hi⟩
  have hl : 0 < L.gapLength t j := leastSqrt_pos hn ht
  unfold Layout.gapScale
  positivity

/-- All positive lengths come from logarithmic variables. -/
private theorem exists_gapTimes_eq (L : Layout) {t : Times} (ht : t ∈ orth Photon)
    {u : L.GapVars} (hu : u ∈ orth (Fin L.gapCount)) : ∃ z, L.gapTimes t z = u := by
  refine ⟨fun j => Real.log (u j / L.gapScale t j) / 2, funext fun j => ?_⟩
  have h := gapScale_pos L ht j
  change L.gapScale t j * Real.exp (2 * (Real.log (u j / L.gapScale t j) / 2)) = u j
  rw [show 2 * (Real.log (u j / L.gapScale t j) / 2) = Real.log (u j / L.gapScale t j) by ring,
    Real.exp_log (div_pos (mem_orth.mp hu j) h)]
  field_simp

/-- **The bound of one term of a word**, for all photon parameters that are at most `b`, in the
logarithmic variables of a layout that contains the lines of the word. -/
private theorem exists_bound_pieceFactor (x : Piece) (hx : x.IsAdmissible) (hs : HasFewLines x.v)
    (σ : Equiv.Perm (Fin (lineCount x.v))) (U : Finset (Fin (lineCount x.v)))
    (hσ : ∀ g, σ (σ g) = g) (hU : ∀ g ∈ U, σ g = g) (d : ℝ) (hd : d ∈ dimBand)
    (b : ℝ) (hb : 1 ≤ b) :
    ∃ (L : Layout) (f : Fin (lineCount x.v) ↪ Fin L.gapCount) (M : ℝ), 0 < M ∧
      (∀ g, L.active (f g) = photonsOver x.v g) ∧
      ∀ t ∈ orth Photon, (∀ i, t i ≤ b) → ∀ s ∈ orth (Fin (lineCount x.v)), ∃ z : L.GapVars,
        (∀ g, L.gapTimes t z (f g) = s g) ∧ |pieceFactor x d t σ U s| ≤ M * gapTail z := by
  let P := padding x.photons
  let B := x :: P
  have hB : IsWordProduct Finset.univ 1 B := isWordProduct_padded x hx hs
  obtain ⟨L, e, he⟩ := exists_isPlacement hB
  let f : Fin (lineCount x.v) ↪ Fin L.gapCount := ⟨fun g => e ⟨0, g⟩, fun g g' h => by
    have hh : (⟨0, g⟩ : Σ a : Fin B.length, Fin (lineCount (B.get a).v)) = ⟨0, g'⟩ := e.injective h
    cases hh
    rfl⟩
  let σs : (a : Fin B.length) → Equiv.Perm (Fin (lineCount (B.get a).v)) :=
    Fin.cases (motive := fun a : Fin B.length =>
        Equiv.Perm (Fin (lineCount (B.get a).v))) σ (fun _ => 1)
  let Us : (a : Fin B.length) → Finset (Fin (lineCount (B.get a).v)) :=
    Fin.cases (motive := fun a : Fin B.length => Finset (Fin (lineCount (B.get a).v))) U (fun _ =>
        ∅)
  have hvalid (a : Fin B.length) : (∀ g, σs a (σs a g) = g) ∧ ∀ g ∈ Us a, σs a g = g := by
    refine Fin.cases (motive := fun a => (∀ g, σs a (σs a g) = g) ∧ ∀ g ∈ Us a, σs a g = g)
      ?_ ?_ a
    · exact ⟨hσ, hU⟩
    · intro a
      have hσa : σs a.succ = 1 := rfl
      have hUa : Us a.succ = ∅ := rfl
      simp [hσa, hUa]
  obtain ⟨w, hw⟩ := exists_wickTerm hB he σs Us hvalid
  obtain ⟨M, hM, hbound⟩ := exists_bound_kernel L w d hd hb
  let k : ℝ := 2 * 2 ^ (-d / 2) * Real.exp (-(b / 2))
  let C := k ^ P.length
  have hk : 0 < k := by dsimp [k]; positivity
  have hC : 0 < C := pow_pos hk _
  refine ⟨L, f, M / C, div_pos hM hC, fun g => active_eq_photonsOver he 0 g, ?_⟩
  intro t ht htb s hs
  let lens : (a : Fin B.length) → Fin (lineCount (B.get a).v) → ℝ :=
    Fin.cases (motive := fun a : Fin B.length => Fin (lineCount (B.get a).v) → ℝ)
      s (fun a => paddingLengths (P.get a) t)
  have hlens (a : Fin B.length) : lens a ∈ orth (Fin (lineCount (B.get a).v)) := by
    refine Fin.cases (motive := fun a => lens a ∈ orth (Fin (lineCount (B.get a).v))) ?_ ?_ a
    · exact hs
    · intro a
      exact paddingLengths_pos (List.get_mem P a) ht
  let u : L.GapVars := fun j => lens (e.symm j).1 (e.symm j).2
  have hu : u ∈ orth (Fin L.gapCount) := mem_orth.mpr fun j => mem_orth.mp (hlens (e.symm j).1) _
  have hcomp (a : Fin B.length) (g : Fin (lineCount (B.get a).v)) : u (e ⟨a, g⟩) = lens a g := by
    exact congrArg (fun p => lens p.1 p.2) (e.symm_apply_apply ⟨a, g⟩)
  obtain ⟨z, hz⟩ := exists_gapTimes_eq L ht hu
  refine ⟨z, ?_, ?_⟩
  · intro g
    change L.gapTimes t z (e ⟨0, g⟩) = s g
    rw [hz]
    exact hcomp (0 : Fin B.length) g
  · have heq := norm_kernel_eq hB he σs Us w hw d ht z hu hz
    simp only [hcomp] at heq
    change _ = ∏ a : Fin (P.length + 1), _ at heq
    rw [Fin.prod_univ_succ] at heq
    have heq' : timePower Finset.univ d t * ‖L.kernel w d t z‖ =
        |pieceFactor x d t σ U s| *
          ∏ a : Fin P.length, |pieceFactor (P.get a) d t 1 ∅ (paddingLengths (P.get a) t)| := by
      exact heq
    have hp : C ≤ ∏ a : Fin P.length, |pieceFactor (P.get a) d t 1 ∅
        (paddingLengths (P.get a) t)| := by
      calc
        C = ∏ _ : Fin P.length, k := by simp [C]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hk.le)
          (fun a _ => le_abs_pieceFactor_padding (List.get_mem P a) d b ht htb)
    calc
      |pieceFactor x d t σ U s| ≤ (M * gapTail z) / C := by
        apply (le_div_iff₀ hC).2
        exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans
          (heq'.symm.le.trans (hbound t ht htb z))
      _ = _ := by ring

/-- The photon parameters at the scale `τ` are positive. -/
private theorem rescaledTimes_mem_orth (S : Finset Photon) {t : Times} (ht : t ∈ orth Photon)
    {τ : ℝ} (hτ : 0 < τ) :
    rescaledTimes true S τ t ∈ orth Photon := by
  apply mem_orth.mpr
  intro i
  have hi := mem_orth.mp ht i
  by_cases h : i ∈ S <;> simp [rescaledTimes, h] <;> positivity

/-- For `τ ≤ 1` they are at most the parameters themselves. -/
private theorem rescaledTimes_le (S : Finset Photon) {t : Times} (ht : t ∈ orth Photon) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (i : Photon) : rescaledTimes true S τ t i ≤ t i := by
  by_cases hi : i ∈ S
  · simpa [rescaledTimes, hi] using mul_le_of_le_one_right (mem_orth.mp ht i).le
      (by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ')])
  · simp [rescaledTimes, hi]

/-- At the scale `τ` the powers of the photon parameters give the factor `scaleWeight`. -/
private theorem timePower_rescaledTimes (S T : Finset Photon) (d : ℝ) {t : Times}
    (ht : t ∈ orth Photon) {τ : ℝ} (hτ : 0 < τ) :
    timePower T d (rescaledTimes true S τ t) = timePower T d t * scaleWeight true d τ S T := by
  have hf (i : Photon) : (rescaledTimes true S τ t i) ^ ((d - 4) / 2) =
      t i ^ ((d - 4) / 2) * (if i ∈ S then τ ^ (d - 4) else 1) := by
    by_cases hi : i ∈ S
    · simp only [rescaledTimes, hi, ite_true]
      rw [Real.mul_rpow (mem_orth.mp ht i).le (sq_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul hτ.le, show (↑(2 : ℕ) : ℝ) * ((d - 4) / 2) = d - 4 by push_cast; ring]
    · simp [rescaledTimes, hi]
  unfold timePower
  simp_rw [hf]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
      Finset.inter_comm T S,
    Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
  simp [scaleWeight, mul_comm]

/-- For small `τ` the square roots of the hard parameters are at most `1`, and at most every other
square root. -/
private theorem eventually_mul_sqrt_le {t : Times} (ht : t ∈ orth Photon) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ ≤ 1 ∧
      (∀ i, τ * Real.sqrt (t i) ≤ 1) ∧ (∀ i j, τ * Real.sqrt (t i) ≤ Real.sqrt (t j)) := by
  have h (i : Photon) {a : ℝ} (ha : 0 < a) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ * Real.sqrt (t i) ≤ a := by
    have hi := Real.sqrt_pos.2 (mem_orth.mp ht i)
    filter_upwards [Ioo_mem_nhdsGT (div_pos ha hi)] with τ hτ
    exact ((lt_div_iff₀ hi).mp hτ.2).le
  have hτ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ
    exact ⟨hτ.1, hτ.2.le⟩
  simpa only [and_assoc] using hτ.and ((Filter.eventually_all.mpr fun i => h i zero_lt_one).and
    (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      h i (Real.sqrt_pos.2 (mem_orth.mp ht j))))

/-- The square roots of the hard parameters get the factor `τ`. -/
private theorem sqrt_rescaledTimes (S : Finset Photon) {t : Times} (ht : t ∈ orth Photon) {τ : ℝ}
    (hτ : 0 < τ) (i : Photon) :
    Real.sqrt (rescaledTimes true S τ t i) = if i ∈ S then τ *
        Real.sqrt (t i) else Real.sqrt (t i) := by
  by_cases hi : i ∈ S
  · simp [rescaledTimes, hi, Real.sqrt_mul (mem_orth.mp ht i).le, Real.sqrt_sq hτ.le, mul_comm]
  · simp [rescaledTimes, hi]

/-- If a hard photon is in `T`, the smallest parameter is that of a hard photon for small `τ`. -/
private theorem leastSqrt_rescaledTimes_hard (T S : Finset Photon) (hT : (T ∩ S).Nonempty)
    {t : Times} (ht : t ∈ orth Photon) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : ∀ i j, τ * Real.sqrt (t i) ≤ Real.sqrt (t j)) :
    leastSqrt T (rescaledTimes true S τ t) = τ * leastSqrt (T ∩ S) t := by
  obtain ⟨i, hi, hm, hmin⟩ := leastSqrt_spec hT t
  have hiS := (Finset.mem_inter.mp hi).2
  calc
    _ = Real.sqrt (rescaledTimes true S τ t i) := by
      refine leastSqrt_eq (Finset.mem_inter.mp hi).1 (fun j hj => ?_)
      rw [sqrt_rescaledTimes S ht hτ i, sqrt_rescaledTimes S ht hτ j, ite_eq_left hiS]
      by_cases hjS : j ∈ S
      · rw [ite_eq_left hjS]
        exact mul_le_mul_of_nonneg_left (hmin j (Finset.mem_inter.mpr ⟨hj, hjS⟩)) hτ.le
      · simpa only [ite_eq_right hjS] using hsmall i j
    _ = _ := by rw [sqrt_rescaledTimes S ht hτ i, ite_eq_left hiS, hm]

/-- If no hard photon is in `T`, the smallest parameter does not change. -/
private theorem leastSqrt_rescaledTimes_slow (T S : Finset Photon) (hT : T.Nonempty)
    (hS : ¬ (T ∩ S).Nonempty) {t : Times} (ht : t ∈ orth Photon) {τ : ℝ} (hτ : 0 < τ) :
    leastSqrt T (rescaledTimes true S τ t) = leastSqrt T t := by
  obtain ⟨i, hi, hm, hmin⟩ := leastSqrt_spec hT t
  have hs (j : Photon) (hj : j ∈ T) : Real.sqrt (rescaledTimes true S τ t j) = Real.sqrt (t j) := by
    rw [sqrt_rescaledTimes S ht hτ, ite_eq_right (fun h => hS ⟨j, Finset.mem_inter.mpr ⟨hj, h⟩⟩)]
  rw [hm, leastSqrt_eq hi (fun j hj => by rw [hs i hi, hs j hj]; exact hmin j hj), hs i hi]

/-- The factor of a length in the change of variables: `τ ^ 2` for a hard line. -/
def lineFactor (S : Finset Photon) (v : PhotonWord) (τ : ℝ) (g : Fin (lineCount v)) : ℝ :=
  if IsHardLine S v g then τ ^ 2 else 1

/-- The natural size of a line without the power of `τ`. -/
private def wordScale (S : Finset Photon) (v : PhotonWord) (t : Times) (g : Fin (lineCount v)) :
    ℝ :=
  if IsHardLine S v g then (leastSqrt (photonsOver v g ∩ S) t) ^ 2 else
    (min 1 (leastSqrt (photonsOver v g) t)) ^ 2 * max 1 (leastSqrt (photonsOver v g) t)

/-- It is positive. -/
private theorem wordScale_pos (S : Finset Photon) {v : PhotonWord} (hv : IsClosedCovered v)
    {t : Times} (ht : t ∈ orth Photon) (g : Fin (lineCount v)) : 0 < wordScale S v t g := by
  unfold wordScale
  split_ifs with h
  · exact pow_pos (leastSqrt_pos h ht) _
  · have hpos := leastSqrt_pos (hv.2.2 g g.isLt) ht
    positivity

/-- **The natural size of a line at the scale `τ`** is `lineFactor` times a number that does not
depend on `τ`, for small `τ`. -/
private theorem gapScale_rescaledTimes {L : Layout} {v : PhotonWord} (hv : IsClosedCovered v)
    (g : Fin (lineCount v)) {j : Fin L.gapCount} (hj : L.active j = photonsOver v g)
    (S : Finset Photon) {t : Times} (ht : t ∈ orth Photon) {τ : ℝ} (hτ : 0 < τ)
    (h1 : ∀ i, τ * Real.sqrt (t i) ≤ 1) (hsmall : ∀ i k, τ * Real.sqrt (t i) ≤ Real.sqrt (t k)) :
    L.gapScale (rescaledTimes true S τ t) j = lineFactor S v τ g * wordScale S v t g := by
  have hl : L.gapLength (rescaledTimes true S τ t) j =
      leastSqrt (photonsOver v g) (rescaledTimes true S τ t) := by
    rw [Layout.gapLength, hj]
    rfl
  rw [Layout.gapScale, hl]
  by_cases h : IsHardLine S v g
  · have hh : τ * leastSqrt (photonsOver v g ∩ S) t ≤ 1 := by
      obtain ⟨i, _, hi, _⟩ := leastSqrt_spec h t
      rw [hi]
      exact h1 i
    rw [leastSqrt_rescaledTimes_hard _ S h ht hτ hsmall, min_eq_right hh, max_eq_left hh]
    simp only [lineFactor, wordScale, h, ite_true, mul_one]
    ring
  · rw [leastSqrt_rescaledTimes_slow _ S (hv.2.2 g g.isLt) h ht hτ]
    simp [lineFactor, wordScale, h]

/-- The bound `gapTail` is at most the product of the factors of some of the gaps. -/
private theorem gapTail_le_prod {n m : ℕ} (f : Fin n ↪ Fin m) (z : Fin m → ℝ) :
    gapTail z ≤ ∏ g, Real.exp (-|z (f g)| / 9) := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ((Finset.univ : Finset (Fin n)).map f))
    (f := fun j => |z j|) (fun j _ _ => abs_nonneg (z j))
  rw [Finset.sum_map] at h
  rw [gapTail, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The factor `lineFactor` drops out of the logarithmic variable. -/
private theorem eq_log_div_two {a c x z : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : (a * c) * Real.exp (2 * z) = a * x) : z = Real.log (x / c) / 2 := by
  have h' : Real.exp (2 * z) = x / c := by
    apply (eq_div_iff hc.ne').2
    exact mul_left_cancel₀ ha.ne' (by simpa only [mul_assoc, mul_comm (Real.exp (2 * z)) c] using h)
  have hlog := congrArg Real.log h'
  rw [Real.log_exp] at hlog
  linarith

/-- The lengths in the hard scale are the lengths times `lineFactor`. -/
private theorem scaledLengths_eq (S : Finset Photon) (v : PhotonWord) (τ : ℝ)
    (s : Fin (lineCount v) → ℝ) (g : Fin (lineCount v)) :
    scaledLengths S v τ s g = lineFactor S v τ g * s g := by
  by_cases h : IsHardLine S v g <;> simp [scaledLengths, lineFactor, h]

/-- The integrand of a word at the scale `τ` with one term of the mean of the trace in place of the
mean, without the sign. -/
def monomialIntegrand (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times)
    (σ : Equiv.Perm (Fin (lineCount v))) (U : Finset (Fin (lineCount v))) (τ : ℝ)
    (s : Fin (lineCount v) → ℝ) : ℝ :=
  scaleWeight true d τ S (photonsOf v) * (∏ i ∈ photonsOf v, rescaledTimes true S τ t i) *
      (∏ g, lineFactor S v τ g) *
    (gaussianWeight v d (rescaledTimes true S τ t) 1 (scaledLengths S v τ s) *
      pairingMonomial v σ U (rescaledTimes true S τ t) (scaledLengths S v τ s))

/-- The product of the powers is positive. -/
private theorem timePower_pos (T : Finset Photon) (d : ℝ) {t : Times} (ht : t ∈ orth Photon) :
    0 < timePower T d t :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (mem_orth.mp ht i) _

/-- The factor of the word in the kernel is this integrand times a number and the product of the
lengths. -/
private theorem abs_pieceFactor_scaledLengths (x : Piece) (S : Finset Photon) (d : ℝ) {t : Times}
    (ht : t ∈ orth Photon) (σ : Equiv.Perm (Fin (lineCount x.v))) (U : Finset (Fin (lineCount x.v)))
    {τ : ℝ} (hτ : 0 < τ) {s : Fin (lineCount x.v) → ℝ} (hs : s ∈ orth (Fin (lineCount x.v))) :
    |pieceFactor x d (rescaledTimes true S τ t) σ U (scaledLengths S x.v τ s)| =
      (timePower (photonsOf x.v) d t * (∏ g, 2 * s g)) * |monomialIntegrand S x.v d t σ U τ s| := by
  have hJ : (∏ g, 2 * scaledLengths S x.v τ s g) =
      (∏ g, lineFactor S x.v τ g) * ∏ g, 2 * s g := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun g _ => by rw [scaledLengths_eq]; ring)
  have h : pieceFactor x d (rescaledTimes true S τ t) σ U (scaledLengths S x.v τ s) =
      (timePower (photonsOf x.v) d t * (∏ g, 2 * s g)) * monomialIntegrand S x.v d t σ U τ s := by
    rw [pieceFactor, Finset.prod_mul_distrib, hJ]
    change timePower (photonsOf x.v) d (rescaledTimes true S τ t) *
      (∏ i ∈ photonsOf x.v, rescaledTimes true S τ t i) * _ * _ = _
    rw [timePower_rescaledTimes S (photonsOf x.v) d ht hτ]
    unfold monomialIntegrand
    ring
  have hprod : 0 < ∏ g, 2 * s g := Finset.prod_pos fun g _ =>
      mul_pos (by norm_num) (mem_orth.mp hs g)
  rw [h, abs_mul, abs_of_pos (mul_pos (timePower_pos _ d ht) hprod)]

/-- The bound `gapTail` in the lengths. -/
private theorem gapTail_le_lineDensity {n m : ℕ} (f : Fin n ↪ Fin m) (z : Fin m → ℝ)
    (s c : Fin n → ℝ) (hs : s ∈ orth (Fin n))
    (hz : ∀ g, z (f g) = Real.log (s g / c g) / 2) :
    gapTail z ≤ (∏ g, 2 * s g) * ∏ g, lineDensity (c g) (s g) := by
  have hf (g : Fin n) : Real.exp (-|z (f g)| / 9) = (2 * s g) * lineDensity (c g) (s g) := by
    rw [hz, abs_div, abs_of_pos (show 0 < (2 : ℝ) by norm_num), lineDensity]
    rw [show -(|Real.log (s g / c g)| / 2) / 9 = -|Real.log (s g / c g)| / 18 by ring]
    field_simp [(mem_orth.mp hs g).ne']
  simpa only [hf, Finset.prod_mul_distrib] using gapTail_le_prod f z

/-- **The bound of one term**, uniform for small `τ`. -/
private theorem exists_bound_monomialIntegrand (x : Piece) (hx : x.IsAdmissible)
    (hsmall : HasFewLines x.v) (σ : Equiv.Perm (Fin (lineCount x.v)))
    (U : Finset (Fin (lineCount x.v))) (hσ : ∀ g, σ (σ g) = g) (hU : ∀ g ∈ U, σ g = g)
    (S : Finset Photon) (d : ℝ) (hd : d ∈ dimBand) (t : Times) (ht : t ∈ orth Photon) : ∃ M > 0,
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ s ∈ orth (Fin (lineCount x.v)),
      |monomialIntegrand S x.v d t σ U τ s| ≤ M * ∏ g, lineDensity (wordScale S x.v t g) (s g) := by
  have hv : IsClosedCovered x.v := ⟨hx.1, hx.2.1, hx.2.2.1⟩
  let b : ℝ := 1 + ∑ i, t i
  have hb : 1 ≤ b := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (mem_orth.mp ht i).le)
  have htb (i : Photon) : t i ≤ b := by
    have hi : t i ≤ ∑ j, t j :=
      Finset.single_le_sum (fun j _ => (mem_orth.mp ht j).le) (Finset.mem_univ i)
    dsimp [b]
    linarith
  obtain ⟨L, f, M, hM, hcover, hbound⟩ := exists_bound_pieceFactor x hx hsmall σ U hσ hU d hd b hb
  let H := timePower (photonsOf x.v) d t
  have hH : 0 < H := timePower_pos _ d ht
  refine ⟨M / H, div_pos hM hH, ?_⟩
  filter_upwards [eventually_mul_sqrt_le ht] with τ ⟨hτ, hτ1, hτsqrt, hτrel⟩
  intro s hs
  have ha (g : Fin (lineCount x.v)) : 0 < lineFactor S x.v τ g := by
    unfold lineFactor
    split <;> positivity
  have hu : scaledLengths S x.v τ s ∈ orth (Fin (lineCount x.v)) := mem_orth.mpr fun g => by
    rw [scaledLengths_eq]
    exact mul_pos (ha g) (mem_orth.mp hs g)
  obtain ⟨z, hzu, hker⟩ := hbound _ (rescaledTimes_mem_orth S ht hτ)
    (fun i => (rescaledTimes_le S ht hτ hτ1 i).trans (htb i)) _ hu
  have hz (g : Fin (lineCount x.v)) : z (f g) = Real.log (s g / wordScale S x.v t g) / 2 := by
    have h := hzu g
    unfold Layout.gapTimes at h
    rw [gapScale_rescaledTimes hv g (hcover g) S ht hτ hτsqrt hτrel, scaledLengths_eq] at h
    exact eq_log_div_two (ha g) (wordScale_pos S hv ht g) h
  let J := ∏ g, 2 * s g
  let G := ∏ g, lineDensity (wordScale S x.v t g) (s g)
  have hJ : 0 < J := Finset.prod_pos fun g _ => mul_pos (by norm_num) (mem_orth.mp hs g)
  have htail : gapTail z ≤ J * G := gapTail_le_lineDensity f z s _ hs hz
  have hnorm := hker.trans (mul_le_mul_of_nonneg_left htail hM.le)
  rw [abs_pieceFactor_scaledLengths x S d ht σ U hτ hs] at hnorm
  have hmain : |monomialIntegrand S x.v d t σ U τ s| * H ≤ M * G := by
    apply (mul_le_mul_iff_right₀ hJ).mp
    calc
      _ = (H * J) * |monomialIntegrand S x.v d t σ U τ s| := by ring
      _ ≤ M * (J * G) := hnorm
      _ = _ := by ring
  calc
    _ ≤ (M * G) / H := (le_div_iff₀ hH).2 hmain
    _ = _ := by change _ = M / H * G; ring

/-- **A majorant of one term**, uniform for small `τ`: the terms of the mean of the trace of a word
at the scale `τ` are bounded by an integrable function of the lengths. -/
theorem exists_integrable_majorant_monomial (x : Piece) (hx : x.IsAdmissible)
    (hsmall : HasFewLines x.v) (σ : Equiv.Perm (Fin (lineCount x.v)))
    (U : Finset (Fin (lineCount x.v))) (hσ : ∀ g, σ (σ g) = g) (hU : ∀ g ∈ U, σ g = g)
    (S : Finset Photon) (d : ℝ) (hd : d ∈ dimBand) (t : Times) (ht : t ∈ orth Photon) :
    ∃ G : (Fin (lineCount x.v) → ℝ) → ℝ, IntegrableOn G (orth (Fin (lineCount x.v))) ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ s ∈ orth (Fin (lineCount x.v)),
        |monomialIntegrand S x.v d t σ U τ s| ≤ G s := by
  obtain ⟨M, _, hM⟩ := exists_bound_monomialIntegrand x hx hsmall σ U hσ hU S d hd t ht
  exact ⟨_, integrable_prod_lineDensity _ (wordScale_pos S ⟨hx.1, hx.2.1, hx.2.2.1⟩ ht) M, hM⟩

/-- **A majorant uniform in the scale**: for small `τ` the integrand of a word at the scale `τ` is
bounded by an integrable function of the lengths. -/
theorem exists_integrable_majorant_scaled (v : PhotonWord) (hv : IsClosedCovered v)
    (hsmall : HasFewLines v) (S : Finset Photon) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (hf : HasClosedIndices F pr ki v) (d : ℝ) (hd : d ∈ dimBand) (t : Times)
    (ht : t ∈ orth Photon) :
    ∃ G : (Fin (lineCount v) → ℝ) → ℝ, IntegrableOn G (orth (Fin (lineCount v))) ∧
      ∀ᶠ τ in 𝓝[>] 0, ∀ s ∈ orth (Fin (lineCount v)),
        |scaledIntegrand S v d t F pr ki τ s| ≤ G s := by
  have hn := hasFreeIndices_of_hasClosedIndices hf
  let x : Piece := ⟨v, F, pr, ki⟩
  have hx : x.IsAdmissible := ⟨hv.1, hv.2.1, hv.2.2, hn⟩
  obtain ⟨m, a, σ, U, hdata, hexpand⟩ := exists_traceMoment_eq_sum hn
  choose M hM hmono using fun k : Fin m =>
    exists_bound_monomialIntegrand x hx hsmall (σ k) (U k) (hdata k).1 (hdata k).2 S d hd t ht
  let C := ∑ k, |(a k).eval d| * M k
  let c := wordScale S v t
  refine ⟨fun s => C * ∏ g, lineDensity (c g) (s g),
    integrable_prod_lineDensity c (wordScale_pos S hv ht) C, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hmono] with τ hτ
  intro s hs
  have he : scaledIntegrand S v d t F pr ki τ s = (-1 : ℝ) ^ lineCount v *
      ∑ k, (a k).eval d * monomialIntegrand S v d t (σ k) (U k) τ s := by
    unfold scaledIntegrand monomialIntegrand
    rw [hexpand]
    simp only [Finset.mul_sum, lineFactor]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc
    _ ≤ ∑ k, |(a k).eval d * monomialIntegrand S v d t (σ k) (U k) τ s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, (|(a k).eval d| * M k) * ∏ g, lineDensity (c g) (s g) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hτ k s hs) (abs_nonneg _)
    _ = _ := by simp only [C, Finset.sum_mul]

end

end QED.FourLoop.GroupV.Word

end
