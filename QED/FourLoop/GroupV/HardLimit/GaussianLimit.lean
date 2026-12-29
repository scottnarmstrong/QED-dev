/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions
public import QED.FourLoop.GroupV.WordPlacement
import QED.FourLoop.GroupV.WordMomenta
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix

/-!
# The Gaussian data of a word in the hard limit

* `tendsto_scaled_gaussian`: the limits of the determinant, of the pairings, of the means and of the
  exponent at the scale `τ`. The pairing of two lines has the singular part `innerPairing / τ ^ 2`,
  and the limit of the rest is `outerPairing`.
* `card_innerPairs_le`: at most `hardLineCount - hardPhotonCount` pairs of lines can have a nonzero
  `innerPairing`, and fewer if a block has two loose points.

For the limits, the hard coordinates are divided by `τ` (`dilation`). The quadratic form becomes
`regular`, which is continuous in `τ` and is `leadingGram` at `τ = 0`. For the count, a cut between
two blocks separates the hard photons on its two sides, so the pairs stand inside the blocks.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical
open scoped Matrix

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- Matrices in the photons. -/
private abbrev Mat := Matrix Photon Photon ℝ

/-- A vector is supported on a set if it vanishes on its complement. -/
private def Supported (H : Set Photon) (x : Times) : Prop := ∀ i, i ∉ H → x i = 0

/-- Vectors supported on complementary coordinate sets are orthogonal. -/
private theorem supported_dot {H : Set Photon} {x y : Times}
    (hx : Supported H x) (hy : Supported Hᶜ y) : x ⬝ᵥ y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ H
  · rw [hy i (by simpa using hi), mul_zero]
  · rw [hx i hi, zero_mul]

/-- Inverting a matrix that preserves a coordinate partition preserves the partition. -/
private theorem supported_inv_mulVec {L : Mat} (hL : IsUnit L.det) {H : Set Photon}
    (hblock : ∀ i j, (i ∈ H ↔ j ∈ H) ∨ L i j = 0) {x : Times}
    (hx : Supported H x) : Supported H (L⁻¹ *ᵥ x) := by
  let P : Mat := Matrix.diagonal fun i => if i ∈ H then 1 else 0
  have hcomm : P * L = L * P := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases hblock i j with h | h
    · simp [h, mul_comm]
    · simp [h]
  have hinv : P * L⁻¹ = L⁻¹ * P := by
    calc
      P * L⁻¹ = L⁻¹ * (L * P) * L⁻¹ := by
        rw [← mul_assoc L⁻¹ L P, Matrix.nonsing_inv_mul _ hL, one_mul]
      _ = L⁻¹ * P := by
        rw [← hcomm, mul_assoc, mul_assoc P, Matrix.mul_nonsing_inv _ hL, mul_one]
  have hPx : P *ᵥ x = x := by
    ext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ H
    · simp [hi]
    · simp [hi, hx i hi]
  have hPy : P *ᵥ (L⁻¹ *ᵥ x) = L⁻¹ *ᵥ x := by
    rw [Matrix.mulVec_mulVec, hinv, ← Matrix.mulVec_mulVec, hPx]
  intro i hi
  simpa [P, Matrix.mulVec_diagonal, hi] using (congrFun hPy i).symm

/-- The sum of a positive diagonal matrix and weighted squares is positive definite. -/
private theorem weighted_posDef {N : ℕ} {d : Times} (hd : ∀ i, 0 < d i)
    {s : Fin N → ℝ} (hs : AllNonneg s) (r : Fin N → Times) :
    (Matrix.diagonal d + ∑ e, s e • Matrix.vecMulVec (r e) (r e)).PosDef := by
  apply (Matrix.PosDef.diagonal hd).add_posSemidef
  apply Matrix.posSemidef_sum
  intro e _
  exact (by simpa using Matrix.posSemidef_vecMulVec_self_star (r e) :
    (Matrix.vecMulVec (r e) (r e)).PosSemidef).smul (hs e)

/-- A slow line has zero hard part. -/
private theorem hardPart_of_slow {S : Finset Photon} {v : PhotonWord} {e : ℕ}
    (he : ¬IsHardLine S v e) :
    hardPart S v e = 0 := by
  ext i
  by_cases hi : i ∈ S
  · have hn : i ∉ photonsOver v e := fun hm => he ⟨i, Finset.mem_inter.mpr ⟨hm, hi⟩⟩
    simp [hardPart, lineVector, hi, hn]
  · simp [hardPart, hi]

/-- The hard photons of the word. -/
private def hardCoords (S : Finset Photon) (v : PhotonWord) : Set Photon := ↑(S ∩ photonsOf v)

/-- The hard row is supported on the scaled time coordinates. -/
private theorem hardPart_supported (S : Finset Photon) (v : PhotonWord) (e : ℕ) :
    Supported (hardCoords S v) (hardPart S v e) := by
  intro i hi
  by_cases hS : i ∈ S
  · have hv : i ∉ photonsOf v := fun hv => hi (Finset.mem_inter.mpr ⟨hS, hv⟩)
    simp [hardPart, hS, lineVector_eq_zero_of_absent v e (by simpa [photonsOf] using hv)]
  · simp [hardPart, hS]

/-- The slow row is supported on the complementary coordinates. -/
private theorem slowPart_supported (S : Finset Photon) (v : PhotonWord) (e : ℕ) :
    Supported (hardCoords S v)ᶜ (slowPart S v e) := by
  intro i hi
  have h : i ∈ S ∩ photonsOf v := by simpa [hardCoords] using hi
  simp [slowPart, (Finset.mem_inter.mp h).1]

/-- The hard and slow parts add to the original row. -/
private theorem hardPart_add_slowPart (S : Finset Photon) (v : PhotonWord) (e : ℕ) :
    hardPart S v e + slowPart S v e = lineVector v e := by
  ext i
  by_cases hi : i ∈ S <;> simp [hardPart, slowPart, hi]

/-- The corrected row still vanishes on the hard coordinates. -/
private theorem slowLine_supported (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) (e : ℕ) :
    Supported (hardCoords S v)ᶜ (slowLine S v t s e) := by
  intro i hi
  simp [slowLine, Finset.sum_apply, slowPart_supported S v _ i hi]

/-- The vector of a line in `leadingGram`. -/
def leadingVector (S : Finset Photon) (v : PhotonWord) (e : ℕ) : Times :=
  if IsHardLine S v e then hardPart S v e else lineVector v e

/-- The leading form is a sum of squares of the leading rows. -/
private theorem leadingGram_eq (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) :
    leadingGram S v t s = Matrix.diagonal (photonTime v t) +
      ∑ e, s e • Matrix.vecMulVec (leadingVector S v e) (leadingVector S v e) := by
  unfold leadingGram
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : IsHardLine S v e <;> simp [leadingVector, he]

/-- The leading form is positive definite. -/
theorem leadingGram_posDef {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (ht : t ∈ orth Photon) (hs : AllNonneg s) :
    (leadingGram S v t s).PosDef := by
  rw [leadingGram_eq]
  exact weighted_posDef (photonTime_pos v ht) hs (fun e => leadingVector S v e)

/-- A real positive definite matrix is symmetric. -/
private theorem transpose_of_posDef {L : Mat} (hL : L.PosDef) : Lᵀ = L := by
  exact hL.isHermitian.isSymm

/-- A sum of squares of rows supported on either side of a partition is block diagonal. -/
private theorem leadingGram_hardBlocks {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} {H : Set Photon}
    (hr : ∀ e : Fin (lineCount v), Supported H (leadingVector S v e) ∨
      Supported Hᶜ (leadingVector S v e)) :
    ∀ i j, (i ∈ H ↔ j ∈ H) ∨ leadingGram S v t s i j = 0 := by
  intro i j
  by_cases hi : i ∈ H <;> by_cases hj : j ∈ H
  · exact Or.inl (by simp [hi, hj])
  · right
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hsum (e : Fin (lineCount v)) : leadingVector S v e i * leadingVector S v e j = 0 := by
      rcases hr e with h | h
      · rw [h j hj, mul_zero]
      · rw [h i (by simpa using hi), zero_mul]
    simp [leadingGram_eq, Matrix.diagonal_apply_ne _ hij, Matrix.sum_apply, Matrix.vecMulVec_apply,
        hsum]
  · right
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    have hsum (e : Fin (lineCount v)) : leadingVector S v e i * leadingVector S v e j = 0 := by
      rcases hr e with h | h
      · rw [h i hi, zero_mul]
      · rw [h j (by simpa using hj), mul_zero]
    simp [leadingGram_eq, Matrix.diagonal_apply_ne _ hij, Matrix.sum_apply, Matrix.vecMulVec_apply,
        hsum]
  · exact Or.inl (by simp [hi, hj])

/-- On the leading form, slow rows and hard rows are in separate coordinate subspaces. -/
private theorem leadingGram_hard_hardBlocks (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) :
    ∀ i j, (i ∈ hardCoords S v ↔ j ∈ hardCoords S v) ∨ leadingGram S v t s i j = 0 := by
  apply leadingGram_hardBlocks
  intro e
  by_cases he : IsHardLine S v e
  · exact Or.inl (by simpa [leadingVector, he] using hardPart_supported S v e)
  · exact Or.inr (by simpa [leadingVector, he, ← hardPart_add_slowPart S v (e : ℕ),
        hardPart_of_slow he]
      using slowPart_supported S v e)

/-- The inner pairing is zero if the first line is not hard. -/
private theorem innerPairing_slow_left {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} {e f : ℕ} (he : ¬IsHardLine S v e) :
    innerPairing S v t s e f = 0 := by
  simp [innerPairing, leadingPairing, hardPart_of_slow he]

/-- The inner pairing is zero if the second line is not hard. -/
private theorem innerPairing_slow_right {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} {e f : ℕ} (hf : ¬IsHardLine S v f) :
    innerPairing S v t s e f = 0 := by
  simp [innerPairing, leadingPairing, hardPart_of_slow hf]

/-- Rescaling each present hard coordinate by `τ` extracts the determinant power. -/
private def dilation (S : Finset Photon) (v : PhotonWord) (τ : ℝ) : Mat :=
  Matrix.diagonal fun i => if i ∈ S ∩ photonsOf v then τ else 1

/-- The vector of a line after the dilation. -/
private def scaledVector (S : Finset Photon) (v : PhotonWord) (τ : ℝ) (e : ℕ) : Times :=
  if IsHardLine S v e then hardPart S v e + τ • slowPart S v e else lineVector v e

/-- The quadratic form after the dilation, as a function of the scale. -/
private def regular (S : Finset Photon) (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ)
    (τ : ℝ) : Mat :=
  Matrix.diagonal (photonTime v t) + ∑ e, s e •
    Matrix.vecMulVec (scaledVector S v τ e) (scaledVector S v τ e)

/-- At `τ = 0` it is the leading form. -/
private theorem regular_zero (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) :
    regular S v t s 0 = leadingGram S v t s := by
  have h (e : ℕ) : scaledVector S v 0 e = leadingVector S v e := by
    by_cases he : IsHardLine S v e <;> simp [scaledVector, leadingVector, he]
  simp [regular, leadingGram_eq, h]

/-- It is continuous in the scale. -/
private theorem regular_continuous (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) :
    Continuous (regular S v t s) := by
  unfold regular
  refine continuous_const.add (continuous_finsetSum _ fun e _ => ?_)
  have h : Continuous (fun τ => scaledVector S v τ e) := by
    by_cases he : IsHardLine S v e
    · simp only [scaledVector, ite_eq_left he]
      exact continuous_const.add (continuous_id.smul continuous_const)
    · simpa [scaledVector, he] using (continuous_const : Continuous fun _ : ℝ => lineVector v e)
  exact (h.matrix_vecMulVec h).const_smul (s e)

/-- It is positive definite. -/
private theorem regular_posDef {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (ht : t ∈ orth Photon) (hs : AllNonneg s) (τ : ℝ) :
    (regular S v t s τ).PosDef :=
  weighted_posDef (photonTime_pos v ht) hs (fun e => scaledVector S v τ e)

/-- The dilation multiplies the hard part of a line by `τ`. -/
private theorem dilation_hardPart (S : Finset Photon) (v : PhotonWord) (τ : ℝ) (e : ℕ) :
    dilation S v τ *ᵥ hardPart S v e = τ • hardPart S v e := by
  ext i
  rw [dilation, Matrix.mulVec_diagonal]
  by_cases hi : i ∈ S ∩ photonsOf v
  · simp [hi]
  · simp [hi, hardPart_supported S v e i hi]

/-- The dilation does not change the slow part of a line. -/
private theorem dilation_slowPart (S : Finset Photon) (v : PhotonWord) (τ : ℝ) (e : ℕ) :
    dilation S v τ *ᵥ slowPart S v e = slowPart S v e := by
  ext i
  rw [dilation, Matrix.mulVec_diagonal]
  by_cases hi : i ∈ S ∩ photonsOf v
  · simp [hi, slowPart, (Finset.mem_inter.mp hi).1]
  · simp [hi]

/-- The dilation of the scaled vector of a line. -/
private theorem dilation_scaledVector (S : Finset Photon) (v : PhotonWord) (τ : ℝ) (e : ℕ) :
    dilation S v τ *ᵥ scaledVector S v τ e =
      if IsHardLine S v e then τ • lineVector v e else lineVector v e := by
  by_cases he : IsHardLine S v e
  · rw [scaledVector, ite_eq_left he, ite_eq_left he, Matrix.mulVec_add, Matrix.mulVec_smul,
      dilation_hardPart, dilation_slowPart, ← smul_add, hardPart_add_slowPart]
  · have hrow : lineVector v e = slowPart S v e := by
      rw [← hardPart_add_slowPart S v e, hardPart_of_slow he, zero_add]
    simp only [scaledVector, ite_eq_right he, hrow, dilation_slowPart]

/-- The dilation conjugates the regular form to the original scaled matrix. -/
private theorem gram_eq_dilation (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) (τ : ℝ) :
    gram v (rescaledTimes true S τ t) (scaledLengths S v τ s) =
      dilation S v τ * regular S v t s τ * dilation S v τ := by
  let d : Times := fun i => if i ∈ S ∩ photonsOf v then τ else 1
  have htime (i : Photon) : photonTime v (rescaledTimes true S τ t) i =
      d i * photonTime v t i * d i := by
    by_cases hi : Point.photon i ∈ v <;> by_cases hS : i ∈ S <;>
      simp [photonTime, rescaledTimes, d, photonsOf, hi, hS]; ring
  have hr (e : ℕ) (i : Photon) :
      d i * scaledVector S v τ e i = (if IsHardLine S v e then τ •
          lineVector v e else lineVector v e) i := by
    simpa [d, dilation, Matrix.mulVec_diagonal] using congrFun (dilation_scaledVector S v τ e) i
  ext i j
  simp only [gram, regular, dilation, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · by_cases hij : i = j
    · subst j
      simpa [d] using htime i
    · simp [Matrix.diagonal_apply_ne _ hij]
  · apply Finset.sum_congr rfl
    intro e _
    change (scaledLengths S v τ s e) * (lineVector v e i * lineVector v e j) =
      d i * (s e * (scaledVector S v τ e i * scaledVector S v τ e j)) * d j
    rw [show d i * (s e * (scaledVector S v τ e i * scaledVector S v τ e j)) * d j =
      s e * ((d i * scaledVector S v τ e i) * (d j * scaledVector S v τ e j)) by ring, hr, hr]
    by_cases he : IsHardLine S v e <;> simp [scaledLengths, he]; ring

/-- The determinant of the dilation counts the scaled time coordinates. -/
private theorem det_dilation (S : Finset Photon) (v : PhotonWord) (τ : ℝ) :
    (dilation S v τ).det = τ ^ hardPhotonCount S v := by
  have h : Finset.univ.filter (fun i : Photon => i ∈ S ∩ photonsOf v) = S ∩ photonsOf v := by
    ext i
    simp
  rw [dilation, Matrix.det_diagonal, Finset.prod_ite, h]
  simp [hardPhotonCount]

/-- The inverse of the dilation. -/
private theorem dilation_inv (S : Finset Photon) (v : PhotonWord) {τ : ℝ} (hτ : τ ≠ 0) :
    (dilation S v τ)⁻¹ = dilation S v τ⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [dilation, dilation, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S ∩ photonsOf v
    · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ite_eq_left hi,
        inv_mul_cancel₀ hτ]
    · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ite_eq_right hi,
        mul_one]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Factoring the determinant cancels precisely the power in the statement. -/
private theorem det_gram_div (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    (gram v (rescaledTimes true S τ t) (scaledLengths S v τ s)).det /
      τ ^ (2 * hardPhotonCount S v) =
      (regular S v t s τ).det := by
  rw [gram_eq_dilation, Matrix.det_mul, Matrix.det_mul, det_dilation, two_mul, pow_add]
  field_simp

/-- A symmetric matrix can move between the two arguments of a dot product. -/
private theorem dot_swap {M : Mat} (hM : Mᵀ = M) (a b : Times) :
    a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
  simpa only [hM] using Matrix.dotProduct_transpose_mulVec M a b

/-- Applying a weighted square contributes a multiple of its row. -/
private theorem weighted_mulVec {N : ℕ} (d : Times) (s : Fin N → ℝ) (r : Fin N → Times)
    (y : Times) :
    (Matrix.diagonal d + ∑ e, s e • Matrix.vecMulVec (r e) (r e)) *ᵥ y =
      Matrix.diagonal d *ᵥ y + ∑ e, (s e * (r e ⬝ᵥ y)) • r e := by
  rw [Matrix.add_mulVec, Matrix.sum_mulVec]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp [mul_left_comm, mul_comm]

/-- The hard part of a line, multiplied by the inverse of the leading form. -/
private def hardSolution (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) (e : ℕ) : Times :=
  (leadingGram S v t s)⁻¹ *ᵥ hardPart S v e

/-- It has only hard coordinates. -/
private theorem hardSolution_supported {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (hL : IsUnit (leadingGram S v t s).det) (e : ℕ) :
    Supported (hardCoords S v) (hardSolution S v t s e) :=
  supported_inv_mulVec hL (leadingGram_hard_hardBlocks S v t s) (hardPart_supported S v e)

/-- The regular form applied to a leading hard solution adds the slow correction. -/
private theorem regular_mulVec_hard {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (hL : (leadingGram S v t s).PosDef) (τ : ℝ) (e : ℕ) :
    regular S v t s τ *ᵥ hardSolution S v t s e =
      hardPart S v e + τ • (slowPart S v e - slowLine S v t s e) := by
  let y := hardSolution S v t s e
  have hdet : IsUnit (leadingGram S v t s).det := hL.det_pos.ne'.isUnit
  have hsoft (g : ℕ) : slowPart S v g ⬝ᵥ y = 0 := by
    rw [dotProduct_comm]
    exact supported_dot (hardSolution_supported hdet e) (slowPart_supported S v g)
  have hsym : ((leadingGram S v t s)⁻¹)ᵀ = (leadingGram S v t s)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, transpose_of_posDef hL]
  have hhard (g : ℕ) : hardPart S v g ⬝ᵥ y = innerPairing S v t s e g :=
    dot_swap hsym _ _
  have hterm (g : Fin (lineCount v)) :
      (s g * (scaledVector S v τ g ⬝ᵥ y)) • scaledVector S v τ g =
        (s g * (leadingVector S v g ⬝ᵥ y)) • leadingVector S v g +
          τ • ((s g * innerPairing S v t s e g) • slowPart S v g) := by
    by_cases hg : IsHardLine S v g
    · simp only [scaledVector, leadingVector, ite_eq_left hg, add_dotProduct, smul_dotProduct,
        hsoft, smul_zero, add_zero, hhard, smul_add, smul_smul]
      rw [mul_comm (s g * innerPairing S v t s e g)]
    · simp [scaledVector, leadingVector, hg, innerPairing_slow_right hg]
  have hsolve : leadingGram S v t s *ᵥ y = hardPart S v e := by
    change leadingGram S v t s *ᵥ ((leadingGram S v t s)⁻¹ *ᵥ hardPart S v e) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hhat : slowPart S v e - slowLine S v t s e =
      ∑ g : Fin (lineCount v), (s g * innerPairing S v t s e g) • slowPart S v g := by
    simp [slowLine]
  change regular S v t s τ *ᵥ y = _
  rw [regular, weighted_mulVec]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← add_assoc, hhat]
  rw [leadingGram_eq, weighted_mulVec] at hsolve
  rw [hsolve]

/-- In regular coordinates the scaled row is a hard solution plus a slow residual. -/
private theorem dilation_lineVector {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (hL : (leadingGram S v t s).PosDef) {τ : ℝ} (hτ : τ ≠ 0) (e : ℕ) :
    dilation S v τ⁻¹ *ᵥ lineVector v e =
      τ⁻¹ • (regular S v t s τ *ᵥ hardSolution S v t s e) + slowLine S v t s e := by
  rw [regular_mulVec_hard hL, smul_add, smul_smul, inv_mul_cancel₀ hτ, one_smul,
    add_assoc, sub_add_cancel]
  rw [← hardPart_add_slowPart S v e, Matrix.mulVec_add, dilation_hardPart, dilation_slowPart]

/-- The pairing with the inverse of the regular form. -/
private def regularForm (S : Finset Photon) (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ)
    (τ : ℝ) (a b : Times) : ℝ :=
  a ⬝ᵥ ((regular S v t s τ)⁻¹ *ᵥ b)

/-- The regular part of the pairing of two lines. -/
private def regularPairing (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) (e f : ℕ) (τ : ℝ) : ℝ :=
  regularForm S v t s τ (slowLine S v t s e) (slowLine S v t s f)

/-- The two mixed products vanish because a hard solution and a slow residual are orthogonal. -/
private theorem regular_pairing_split {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (hL : (leadingGram S v t s).PosDef) {τ : ℝ}
    (hB : (regular S v t s τ).PosDef) (e f : ℕ) (c : ℝ) :
    let B := regular S v t s τ
    let y := hardSolution S v t s
    let z := slowLine S v t s
    (c • (B *ᵥ y e) + z e) ⬝ᵥ (B⁻¹ *ᵥ (c • (B *ᵥ y f) + z f)) =
      c ^ 2 * innerPairing S v t s e f + regularPairing S v t s e f τ := by
  dsimp only
  let B := regular S v t s τ
  let y := hardSolution S v t s
  let z := slowLine S v t s
  change (c • (B *ᵥ y e) + z e) ⬝ᵥ (B⁻¹ *ᵥ (c • (B *ᵥ y f) + z f)) = _
  have hdet : IsUnit B.det := hB.det_pos.ne'.isUnit
  have hsolve (x : Times) : B⁻¹ *ᵥ (B *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hBdot (a b : Times) : (B *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (B *ᵥ b) := by
    rw [dotProduct_comm (B *ᵥ a), dot_swap (transpose_of_posDef hB) b a]
  have horth (i j : ℕ) : y i ⬝ᵥ z j = 0 :=
    supported_dot (hardSolution_supported hL.det_pos.ne'.isUnit i) (slowLine_supported S v t s j)
  have hsoft (i j : ℕ) : y i ⬝ᵥ slowPart S v j = 0 :=
    supported_dot (hardSolution_supported hL.det_pos.ne'.isUnit i) (slowPart_supported S v j)
  have hcross : (B *ᵥ y e) ⬝ᵥ (B⁻¹ *ᵥ z f) = 0 := by
    rw [hBdot, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, horth]
  have hhard : (B *ᵥ y e) ⬝ᵥ y f = innerPairing S v t s e f := by
    rw [show B *ᵥ y e = hardPart S v e + τ • (slowPart S v e - z e) from regular_mulVec_hard hL τ e,
      add_dotProduct, smul_dotProduct, dotProduct_comm (slowPart S v e - z e),
      dotProduct_sub, hsoft, horth, sub_self, smul_zero, add_zero]
    rfl
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hsolve, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, hhard, hcross, smul_zero]
  rw [dotProduct_comm (z e) (y f), horth]
  simp only [add_zero, zero_add]
  change c * (c * innerPairing S v t s e f) + regularPairing S v t s e f τ = _
  ring

/-- Removing the hard pole leaves a pairing through the regular inverse. -/
private theorem gramInv_eq {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (ht : t ∈ orth Photon) (hs : AllNonneg s) {τ : ℝ} (hτ : τ ≠ 0)
    (e f : ℕ) :
    gramInv v (rescaledTimes true S τ t) (scaledLengths S v τ s) (lineVector v e) (lineVector v f) =
      innerPairing S v t s e f / τ ^ 2 + regularPairing S v t s e f τ := by
  have hL : (leadingGram S v t s).PosDef := leadingGram_posDef ht hs
  have hT : (dilation S v τ⁻¹)ᵀ = dilation S v τ⁻¹ := by
    simp [dilation]
  simp only [gramInv, gram_eq_dilation, Matrix.mul_inv_rev, dilation_inv S v hτ,
      ← Matrix.mulVec_mulVec]
  rw [← hT, Matrix.dotProduct_transpose_mulVec, dotProduct_comm, hT]
  rw [dilation_lineVector hL hτ, dilation_lineVector hL hτ,
      regular_pairing_split hL (regular_posDef ht hs τ)]
  rw [inv_pow, div_eq_inv_mul]

/-- The linear term after the dilation. -/
private def regularSource (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) (τ : ℝ) : Times :=
  ∑ g : Fin (lineCount v), scaledLengths S v τ s g • slowLine S v t s g

/-- The part of the mean of a line that comes from the hard photons. -/
private def hardMeanTerm (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) (e : ℕ) : ℝ :=
  ∑ g : Fin (lineCount v), s g * innerPairing S v t s e g

/-- The residual row of a slow line is its original row. -/
private theorem slowLine_slow {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} {e : ℕ} (he : ¬IsHardLine S v e) :
    slowLine S v t s e = lineVector v e := by
  have hrow := hardPart_add_slowPart S v e
  rw [hardPart_of_slow he, zero_add] at hrow
  simp [slowLine, innerPairing_slow_left he, hrow]

/-- At zero only the slow terms of the rescaled source survive. -/
private theorem regularSource_zero (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) :
    regularSource S v t s 0 = leadingSource S v s := by
  unfold regularSource leadingSource
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : IsHardLine S v g
  · simp [scaledLengths, hg]
  · simp [scaledLengths, hg, slowLine_slow hg]

/-- A length multiplying a hard pole cancels its scale factor. -/
private theorem length_mul_pole (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) {τ : ℝ} (hτ : τ ≠ 0) (e : ℕ) (g : Fin (lineCount v)) :
    scaledLengths S v τ s g * (innerPairing S v t s e g / τ ^ 2) =
        s g * innerPairing S v t s e g := by
  by_cases hg : IsHardLine S v g
  · rw [scaledLengths, ite_eq_left hg]
    field_simp
  · simp [innerPairing_slow_right hg]

/-- The pairing of a row with the source is regular at zero. -/
private theorem gramInv_source_eq {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (ht : t ∈ orth Photon) (hs : AllNonneg s) {τ : ℝ} (hτ : τ ≠ 0)
    (e : ℕ) :
    gramInv v (rescaledTimes true S τ t) (scaledLengths S v τ s) (lineVector v e)
        (source v (scaledLengths S v τ s)) =
      hardMeanTerm S v t s e +
        regularForm S v t s τ (slowLine S v t s e) (regularSource S v t s τ) := by
  calc
    _ = ∑ g : Fin (lineCount v), scaledLengths S v τ s g *
        gramInv v (rescaledTimes true S τ t) (scaledLengths S v τ s) (lineVector v e)
            (lineVector v g) := by
      simp only [source, gramInv, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
        dotProduct_smul, smul_eq_mul]
    _ = _ := by
      simp only [gramInv_eq ht hs hτ, mul_add, length_mul_pole S v t s hτ, Finset.sum_add_distrib,
        hardMeanTerm, regularForm, regularSource, Matrix.mulVec_sum, Matrix.mulVec_smul,
            dotProduct_sum,
        dotProduct_smul, smul_eq_mul, regularPairing]

/-- The source paired with itself is regular at zero. -/
private theorem exponent_eq {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (ht : t ∈ orth Photon) (hs : AllNonneg s) {τ : ℝ} (hτ : τ ≠ 0) :
    exponent v (rescaledTimes true S τ t) (scaledLengths S v τ s) =
      (∑ e : Fin (lineCount v), scaledLengths S v τ s e * hardMeanTerm S v t s e) +
        regularForm S v t s τ (regularSource S v t s τ) (regularSource S v t s τ) := by
  calc
    _ = ∑ e : Fin (lineCount v), scaledLengths S v τ s e *
        gramInv v (rescaledTimes true S τ t) (scaledLengths S v τ s) (lineVector v e)
            (source v (scaledLengths S v τ s)) := by
      let b := (gram v (rescaledTimes true S τ t) (scaledLengths S v τ s))⁻¹ *ᵥ source v
        (scaledLengths S v τ s)
      change source v (scaledLengths S v τ s) ⬝ᵥ b =
        ∑ e : Fin (lineCount v), scaledLengths S v τ s e * (lineVector v e ⬝ᵥ b)
      simp only [source, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    _ = _ := by
      simp only [gramInv_source_eq ht hs hτ, mul_add, Finset.sum_add_distrib, regularForm,
          regularSource,
        sum_dotProduct, smul_dotProduct, smul_eq_mul]

/-- The scaled lengths are continuous in the scale. -/
private theorem continuous_scaledLengths (S : Finset Photon) (v : PhotonWord)
    (s : Fin (lineCount v) → ℝ) (e : Fin (lineCount v)) :
    Continuous (fun τ => scaledLengths S v τ s e) := by
  by_cases he : IsHardLine S v e
  · simp only [scaledLengths, ite_eq_left he]
    exact (continuous_id.pow 2).mul continuous_const
  · simp only [scaledLengths, ite_eq_right he]
    exact continuous_const

/-- The linear term after the dilation is continuous in the scale. -/
private theorem continuous_regularSource (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) :
    Continuous (regularSource S v t s) :=
  continuous_finsetSum _ fun e _ => (continuous_scaledLengths S v s e).smul continuous_const

/-- Positive definiteness gives continuity of the regular inverse and its pairings. -/
private theorem continuous_regularForm {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} (ht : t ∈ orth Photon) (hs : AllNonneg s) {a b : ℝ → Times}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun τ => regularForm S v t s τ (a τ) (b τ)) := by
  have hc := regular_continuous S v t s
  have hi : Continuous (fun τ => (regular S v t s τ)⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hc.matrix_det.inv₀ (fun τ => (regular_posDef ht hs
        τ : (regular S v t s τ).PosDef).det_pos.ne')).smul
      hc.matrix_adjugate
  exact ha.dotProduct (hi.matrix_mulVec hb)

/-- A continuous extension computes the limit along positive scales. -/
private theorem tendsto_right_extension {f g : ℝ → ℝ} {l : ℝ}
    (hg : Continuous g) (hzero : g 0 = l) (heq : ∀ τ > 0, f τ = g τ) :
    Tendsto f (𝓝[>] 0) (𝓝 l) := by
  have h : f =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with τ hτ
    exact heq τ hτ
  rw [tendsto_congr' h, ← hzero]
  exact hg.continuousAt.continuousWithinAt

/-- **The Gaussian data in the limit**: determinant, pairings, means and exponent. -/
theorem tendsto_scaled_gaussian (S : Finset Photon) (v : PhotonWord) (t : Times)
    (ht : t ∈ orth Photon) (s : Fin (lineCount v) → ℝ) (hs : AllNonneg s) :
    0 < (leadingGram S v t s).det ∧
    Tendsto (fun τ : ℝ => (gram v (rescaledTimes true S τ t) (scaledLengths S v τ s)).det /
        τ ^ (2 * hardPhotonCount S v))
      (𝓝[>] 0) (𝓝 (leadingGram S v t s).det) ∧
    (∀ e f : Fin (lineCount v), Tendsto (fun τ : ℝ =>
      gramInv v (rescaledTimes true S τ t) (scaledLengths S v τ s) (lineVector v e)
          (lineVector v f) - innerPairing S v t s e f / τ ^ 2)
      (𝓝[>] 0) (𝓝 (outerPairing S v t s e f))) ∧
    (∀ e : Fin (lineCount v), Tendsto (fun τ : ℝ =>
      lineMean v (rescaledTimes true S τ t) (scaledLengths S v τ s) e)
      (𝓝[>] 0) (𝓝 (leadingMean S v t s e))) ∧
    Tendsto (fun τ : ℝ => exponent v (rescaledTimes true S τ t) (scaledLengths S v τ s)) (𝓝[>] 0)
        (𝓝 (leadingExponent S v t s)) := by
  have hsrc := continuous_regularSource S v t s
  refine ⟨(leadingGram_posDef ht hs : (leadingGram S v t s).PosDef).det_pos, ?_, ?_, ?_, ?_⟩
  · exact tendsto_right_extension (regular_continuous S v t s).matrix_det
      (by rw [regular_zero]) (fun τ hτ => det_gram_div S v t s hτ.ne')
  · intro e f
    apply tendsto_right_extension
      (continuous_regularForm (S := S) ht hs (a := fun _ => slowLine S v t s e)
        (b := fun _ => slowLine S v t s f) continuous_const continuous_const)
    · simp [regularForm, regular_zero, outerPairing, leadingPairing]
    · intro τ hτ
      change _ = regularPairing S v t s e f τ
      rw [gramInv_eq ht hs hτ.ne', add_sub_cancel_left]
  · intro e
    apply tendsto_right_extension
      (g := fun τ => 1 - hardMeanTerm S v t s e -
        regularForm S v t s τ (slowLine S v t s e) (regularSource S v t s τ))
      (continuous_const.sub (continuous_regularForm (S := S) ht hs (a := fun _ =>
        slowLine S v t s e)
        continuous_const hsrc) :
        Continuous (fun τ => 1 - hardMeanTerm S v t s e -
          regularForm S v t s τ (slowLine S v t s e) (regularSource S v t s τ)))
    · simp [regularForm, regular_zero, regularSource_zero, hardMeanTerm, leadingMean,
          leadingPairing]
    · intro τ hτ
      rw [lineMean, gramInv_source_eq ht hs hτ.ne']
      ring
  · apply tendsto_right_extension
      ((continuous_finsetSum _ fun e _ => (continuous_scaledLengths S v s e).mul
        (continuous_const (y := hardMeanTerm S v t s e))).add
          (continuous_regularForm (S := S) ht hs hsrc hsrc))
    · have h (e : Fin (lineCount v)) : scaledLengths S v 0 s e * hardMeanTerm S v t s e = 0 := by
        by_cases he : IsHardLine S v e
        · simp [scaledLengths, he]
        · simp [hardMeanTerm, innerPairing_slow_left he]
      simp [h, regularForm, regular_zero, regularSource_zero, leadingExponent, leadingPairing]
    · intro τ hτ
      exact exponent_eq ht hs hτ.ne'

/-! ### The blocks and the number of pairs -/

/-- One end of a hard photon is in the first part `pre` of a word, and the other end is not. -/
private def OpenHard (S : Finset Photon) (pre : PhotonWord) : Prop :=
  ∃ i ∈ S, pre.count (.photon i) = 1

/-- A line is hard if a hard photon is open at it. -/
private theorem isHardLine_iff_openHard (S : Finset Photon) (v : PhotonWord) (e : ℕ) :
    IsHardLine S v e ↔ OpenHard S (v.take (e + 1)) := by
  simp only [IsHardLine, photonsOver, Finset.Nonempty, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, OpenHard]
  exact exists_congr (fun _ => and_comm)

/-- The blocks produced by the scanner preserve all the points in order. -/
private theorem blocksFrom_flatten (S : Finset Photon) (done cur xs : PhotonWord) :
    (blocksFrom S done cur xs).flatten = cur ++ xs := by
  induction xs generalizing done cur with
  | nil =>
    by_cases h : cur = [] <;> simp [blocksFrom, h]
  | cons x xs ih =>
    by_cases hx : OpenHard S (done ++ [x])
    · unfold OpenHard at hx
      rw [blocksFrom, ite_eq_left hx, ih]
      simp [List.append_assoc]
    · unfold OpenHard at hx
      rw [blocksFrom, ite_eq_right hx, List.flatten_cons, ih]
      simp [List.append_assoc]

/-- Each block is nonempty, ends at a closed prefix, and has open interior prefixes. -/
private def BlockSpec (S : Finset Photon) : PhotonWord → List PhotonWord → Prop
  | _, [] => True
  | pre, B :: bs =>
    B ≠ [] ∧ ¬OpenHard S (pre ++ B) ∧
      (∀ k, 0 < k → k < B.length → OpenHard S (pre ++ B.take k)) ∧
      BlockSpec S (pre ++ B) bs

/-- The scanner extends its current block exactly at open prefixes. -/
private theorem blocksFrom_spec (S : Finset Photon) (pre cur xs : PhotonWord)
    (hwhole : ¬OpenHard S ((pre ++ cur) ++ xs))
    (hcur : ∀ k, 0 < k → k ≤ cur.length → OpenHard S (pre ++ cur.take k)) :
    BlockSpec S pre (blocksFrom S (pre ++ cur) cur xs) := by
  induction xs generalizing pre cur with
  | nil =>
    by_cases hc : cur = []
    · simp [blocksFrom, hc, BlockSpec]
    · rw [blocksFrom, ite_eq_right hc, BlockSpec]
      exact ⟨hc, by simpa using hwhole, fun k hk hkc => hcur k hk hkc.le, trivial⟩
  | cons x xs ih =>
    by_cases hx : OpenHard S ((pre ++ cur) ++ [x])
    · have hh := hx
      unfold OpenHard at hh
      rw [blocksFrom, ite_eq_left hh, List.append_assoc pre cur [x]]
      apply ih pre (cur ++ [x])
      · simpa [List.append_assoc] using hwhole
      · intro k hk hkc
        by_cases h : k ≤ cur.length
        · rw [List.take_append_of_le_length h]
          exact hcur k hk h
        · have hfull : (cur ++ [x]).length ≤ k := by simp at hkc ⊢; omega
          rw [List.take_of_length_le hfull, ← List.append_assoc]
          exact hx
    · have hh := hx
      unfold OpenHard at hh
      rw [blocksFrom, ite_eq_right hh, BlockSpec, List.append_assoc pre cur [x]]
      refine ⟨by simp, by simpa [List.append_assoc] using hx, ?_, ?_⟩
      · intro k hk hkc
        have h : k ≤ cur.length := by simp at hkc; omega
        rw [List.take_append_of_le_length h]
        exact hcur k hk h
      · have hnext := ih (pre ++ (cur ++ [x])) []
          (by simpa [List.append_assoc] using hwhole) (by
            intro k hk hkn
            simp at hkn
            omega)
        simpa only [List.append_nil] using hnext

/-- The number of ends of a photon grows with the length of the first part. -/
private theorem count_take_mono (v : PhotonWord) (i : Photon) {k l : ℕ} (h : k ≤ l) :
    (v.take k).count (.photon i) ≤ (v.take l).count (.photon i) := by
  simpa [List.take_take, Nat.min_eq_left h] using
    (List.take_sublist k (v.take l)).count_le (.photon i)

/-- A part of the word has at most two ends of a photon. -/
private theorem count_le_two {v p : PhotonWord} (hv : IsClosedCovered v) (hp : List.Sublist p v)
    (i : Photon) :
    p.count (.photon i) ≤ 2 := by
  have h := hp.count_le (.photon i)
  rcases hv.2.1 i with hi | hi <;> omega

/-- The hard photons with both ends among the first `k` points. -/
private def finished (S : Finset Photon) (v : PhotonWord) (k : ℕ) : Set Photon :=
  {i | i ∈ S ∧ (v.take k).count (.photon i) = 2}

/-- Before a closed cut, a hard row uses only photons finished by that cut. -/
private theorem hardPart_before {S : Finset Photon} {v : PhotonWord} {e k : ℕ}
    (hv : IsClosedCovered v) (hc : ¬OpenHard S (v.take k)) (he : e + 1 ≤ k) :
    Supported (finished S v k) (hardPart S v e) := by
  intro i hi
  by_cases hS : i ∈ S
  · by_cases hr : i ∈ photonsOver v e
    · have h1 : (v.take (e + 1)).count (.photon i) = 1 := by simpa [photonsOver] using hr
      have hle := count_take_mono v i he
      have hne : (v.take k).count (.photon i) ≠ 1 := fun h => hc ⟨i, hS, h⟩
      have htwo := count_le_two hv (List.take_sublist k v) i
      exact (hi ⟨hS, by omega⟩).elim
    · simp [hardPart, hS, lineVector, hr]
  · simp [hardPart, hS]

/-- After a cut, a finished photon cannot occur in a hard row. -/
private theorem hardPart_after {S : Finset Photon} {v : PhotonWord} {e k : ℕ} (he : k ≤ e + 1) :
    Supported (finished S v k)ᶜ (hardPart S v e) := by
  intro i hi
  have hm : i ∈ finished S v k := by simpa using hi
  obtain ⟨hS, htwo⟩ := hm
  have hle := count_take_mono v i he
  have hr : i ∉ photonsOver v e := by
    intro hr
    have h1 : (v.take (e + 1)).count (.photon i) = 1 := by simpa [photonsOver] using hr
    omega
  simp [hardPart, lineVector, hr, hS]

/-- The leading form separates the hard photons on either side of a closed cut. -/
private theorem leadingGram_cut {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} {k : ℕ} (hv : IsClosedCovered v) (hc : ¬OpenHard S (v.take k)) :
    ∀ i j, (i ∈ finished S v k ↔ j ∈ finished S v k) ∨ leadingGram S v t s i j = 0 := by
  apply leadingGram_hardBlocks
  intro g
  by_cases hg : IsHardLine S v g
  · rw [leadingVector, ite_eq_left hg]
    rcases le_total (g.val + 1) k with h | h
    · exact Or.inl (hardPart_before hv hc h)
    · exact Or.inr (hardPart_after h)
  · right
    intro i hi
    have hm : i ∈ finished S v k := by simpa using hi
    have hr := hardPart_add_slowPart S v g
    rw [hardPart_of_slow hg, zero_add] at hr
    simp [leadingVector, hg, ← hr, slowPart, hm.1]

/-- A hard pairing vanishes whenever a closed cut lies between its lines. -/
private theorem innerPairing_across_cut {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} {e f k : ℕ} (hv : IsClosedCovered v)
    (hL : IsUnit (leadingGram S v t s).det) (hc : ¬OpenHard S (v.take k)) (he : e + 1 ≤ k)
    (hf : k ≤ f + 1) :
    innerPairing S v t s e f = 0 := by
  have hinv := supported_inv_mulVec hL (H := (finished S v k)ᶜ)
    (fun i j => (leadingGram_cut hv hc i j).imp (fun h => by simpa using h.not) id)
    (hardPart_after (S := S) (v := v) hf)
  exact supported_dot (hardPart_before hv hc he) hinv

/-- The number of hard endpoints is the sum of their multiplicities. -/
private theorem hardCore_count (S : Finset Photon) (b : PhotonWord) :
    (hardCore S b).length = ∑ i ∈ S, b.count (.photon i) := by
  induction b with
  | nil => simp [hardCore]
  | cons x b ih =>
    have hcount (i : Photon) : (x :: b).count (.photon i) =
        b.count (.photon i) + (if x = .photon i then 1 else 0) := by
      by_cases h : x = .photon i
      · subst x
        simp
      · simp [h]
    have hweight : (∑ i ∈ S, if x = .photon i then (1 : ℕ) else 0) =
        if IsHardPoint S x then 1 else 0 := by
      cases x <;> simp [IsHardPoint]
    simp only [hcount, Finset.sum_add_distrib, hweight]
    by_cases hx : IsHardPoint S x
    · rw [show hardCore S (x :: b) = x :: hardCore S b by simp [hardCore, hx], List.length_cons, ih,
        ite_eq_left hx]
    · rw [show hardCore S (x :: b) = hardCore S b by simp [hardCore, hx], ih, ite_eq_right hx,
          add_zero]

/-- At a closed prefix, every hard photon in that prefix contributes two endpoints. -/
private theorem closed_hardCore_count {S : Finset Photon} {v p : PhotonWord}
    (hv : IsClosedCovered v) (hp : p <+: v) (hc : ¬OpenHard S p) :
    (hardCore S p).length = 2 * hardPhotonCount S p := by
  calc
    _ = ∑ i ∈ S, if i ∈ photonsOf p then 2 else 0 := by
      rw [hardCore_count]
      apply Finset.sum_congr rfl
      intro i hi
      have hle := count_le_two hv hp.sublist i
      have hne : p.count (.photon i) ≠ 1 := fun h => hc ⟨i, hi, h⟩
      by_cases hm : i ∈ photonsOf p
      · have hm' : Point.photon i ∈ p := by simpa [photonsOf] using hm
        have hpos := List.count_pos_iff.mpr hm'
        rw [ite_eq_left hm]
        omega
      · have hm' : Point.photon i ∉ p := by simpa [photonsOf] using hm
        rw [ite_eq_right hm, List.count_eq_zero_of_not_mem hm']
    _ = _ := by
      have h : S.filter (fun i => i ∈ photonsOf p) = S ∩ photonsOf p := by
        ext i
        simp
      rw [Finset.sum_ite, h]
      simp [hardPhotonCount, mul_comm]

/-- The number of hard points of two pieces. -/
private theorem hardCore_append_length (S : Finset Photon) (p B : PhotonWord) :
    (hardCore S (p ++ B)).length = (hardCore S p).length + (hardCore S B).length := by
  simp [hardCore]

/-- The hard and loose points partition the block length. -/
private theorem block_length (S : Finset Photon) (B : PhotonWord) :
    B.length = (hardCore S B).length + (loosePoints S B).length := by
  simpa [List.countP_eq_length_filter, hardCore, loosePoints] using
    (List.length_eq_countP_add_countP (l := B) (fun x => decide (IsHardPoint S x)))

/-- The hard lines of a word. -/
private def hardLines (S : Finset Photon) (v : PhotonWord) : Finset (Fin (lineCount v)) :=
  Finset.univ.filter fun e => IsHardLine S v e

/-- The lines of `X` between the points `p` and `q`. -/
private def linesBetween {N : ℕ} (X : Finset (Fin N)) (p q : ℕ) : Finset (Fin N) :=
  X.filter fun e => p < e.val + 1 ∧ e.val + 1 < q

/-- The lines of `X` behind the point `p`. -/
private def linesAfter {N : ℕ} (X : Finset (Fin N)) (p : ℕ) : Finset (Fin N) :=
  X.filter fun e => p < e.val + 1

/-- The second point of a line is in the word. -/
private theorem line_before_end {v : PhotonWord} (e : Fin (lineCount v)) :
    e.val + 1 < v.length := by
  have h := e.isLt
  unfold lineCount at h
  omega

/-- An open interior prefix is exactly a hard line inside the block. -/
private theorem isHardLine_of_inside {S : Finset Photon} {v pre B rest : PhotonWord}
    (hw : v = (pre ++ B) ++ rest)
    (hinside : ∀ k, 0 < k → k < B.length → OpenHard S (pre ++ B.take k))
    {e : ℕ} (hp : pre.length < e + 1) (hq : e + 1 < (pre ++ B).length) :
    IsHardLine S v e := by
  rw [isHardLine_iff_openHard, hw, List.take_append_of_le_length hq.le, List.take_append,
    List.take_of_length_le hp.le]
  rw [List.length_append] at hq
  exact hinside _ (by omega) (by omega)

/-- Lines inside two prefix lengths are counted by the open interval of their positions. -/
private theorem linesBetween_card (v : PhotonWord) {p q : ℕ} (hq : q ≤ v.length) :
    (linesBetween (Finset.univ : Finset (Fin (lineCount v))) p q).card = q - p - 1 := by
  rw [← Nat.card_Ioo]
  refine Finset.card_bij (fun e _ => e.val + 1) ?_ ?_ ?_
  · intro e he
    simpa [linesBetween] using he
  · intro e₁ _ e₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    obtain ⟨hpk, hkq⟩ := Finset.mem_Ioo.mp hk
    have he : k - 1 < lineCount v := by unfold lineCount; omega
    refine ⟨⟨k - 1, he⟩, ?_, ?_⟩
    · simp only [linesBetween, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · change k - 1 + 1 = k
      omega

/-- A closed boundary splits the lines to its right from the preceding block. -/
private theorem split_lines {N : ℕ} (X : Finset (Fin N)) {p q : ℕ} (hpq : p ≤ q)
    (hc : ∀ e ∈ X, e.val + 1 ≠ q) :
    (linesAfter X p).card = (linesBetween X p q).card + (linesAfter X q).card := by
  have hd : Disjoint (linesBetween X p q) (linesAfter X q) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    have h₁ := (Finset.mem_filter.mp he).2.2
    have h₂ := (Finset.mem_filter.mp hf).2
    omega
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext e
  simp only [linesBetween, linesAfter, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨he, hp'⟩
    rcases lt_or_gt_of_ne (hc e he) with h | h
    · exact Or.inl ⟨he, hp', h⟩
    · exact Or.inr ⟨he, h⟩
  · rintro (⟨he, hp', _⟩ | ⟨he, hq'⟩)
    · exact ⟨he, hp'⟩
    · exact ⟨he, lt_of_le_of_lt hpq hq'⟩

/-- The first lines of the pairs and their partners occupy distinct lines inside the same block. -/
private theorem card_pairs_in_block_le {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} {σ : Equiv.Perm (Fin (lineCount v))}
    {J : Finset (Fin (lineCount v))} (hv : IsClosedCovered v)
    (hL : IsUnit (leadingGram S v t s).det) (hinvol : ∀ e, σ (σ e) = e) (horder : ∀ e ∈ J, e < σ e)
    (hnonzero : ∀ e ∈ J, innerPairing S v t s e (σ e) ≠ 0) {p q : ℕ} (hq : q ≤ v.length)
    (hc : ¬OpenHard S (v.take q)) :
    2 * (linesBetween J p q).card ≤ q - p - 1 := by
  let L := linesBetween J p q
  have hd : Disjoint L (L.image σ) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hσe
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hσe
    have h₁ := horder f (Finset.mem_filter.mp hf).1
    have h₂ := horder (σ f) (Finset.mem_filter.mp he).1
    rw [hinvol] at h₂
    exact lt_asymm h₁ h₂
  have hsub : L ∪ L.image σ ⊆ linesBetween Finset.univ p q := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hfJ, hlo, hhi⟩ := Finset.mem_filter.mp hf
      have hlt : f.val < (σ f).val := horder f hfJ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
      by_contra! hq'
      exact hnonzero f hfJ (innerPairing_across_cut hv hL hc hhi.le hq')
  calc
    2 * L.card = (L ∪ L.image σ).card := by
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ σ.injective, two_mul]
    _ ≤ (linesBetween Finset.univ p q).card := Finset.card_le_card hsub
    _ = q - p - 1 := linesBetween_card v hq

/-- Parity supplies the stronger count in blocks with zero loose points. -/
private theorem local_pair_budget {n hard loosePoints len : ℕ} (hlen : 0 < len)
    (hpoints : len = hard + loosePoints) (hEven : Even hard) (hpair : 2 * n ≤ len - 1) :
    2 * n + hard ≤ 2 * (len - 1) ∧ (2 ≤ loosePoints → 2 * n + hard < 2 * (len - 1)) := by
  obtain ⟨k, hk⟩ := hEven
  omega

/-- Add the pairing and endpoint bounds over the blocks of the remaining suffix. -/
private theorem pair_budget_of_blocks {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} {σ : Equiv.Perm (Fin (lineCount v))}
    {J : Finset (Fin (lineCount v))} (hv : IsClosedCovered v)
    (hL : IsUnit (leadingGram S v t s).det) (hinvol : ∀ e, σ (σ e) = e) (horder : ∀ e ∈ J, e < σ e)
    (hnonzero : ∀ e ∈ J, innerPairing S v t s e (σ e) ≠ 0) (pre : PhotonWord) (bs : List PhotonWord)
    (hword : v = pre ++ bs.flatten) (hpre : ¬OpenHard S pre) (hbs : BlockSpec S pre bs) :
    2 * (linesAfter J pre.length).card + (hardCore S bs.flatten).length ≤
      2 * (linesAfter (hardLines S v) pre.length).card ∧
    ((∃ B ∈ bs, 2 ≤ (loosePoints S B).length) →
      2 * (linesAfter J pre.length).card + (hardCore S bs.flatten).length <
        2 * (linesAfter (hardLines S v) pre.length).card) := by
  induction bs generalizing pre with
  | nil =>
    have h : ∀ e : Fin (lineCount v), ¬pre.length < e.val + 1 := by
      intro e
      have he := line_before_end e
      simp at hword
      rw [congrArg List.length hword] at he
      omega
    simp [linesAfter, h, hardCore]
  | cons B bs ih =>
    obtain ⟨hB, hclosed, hopen, hrest⟩ := hbs
    let p := pre.length
    let q := (pre ++ B).length
    have hw : v = (pre ++ B) ++ bs.flatten := by simpa [List.append_assoc] using hword
    have hq : q ≤ v.length := by rw [hw, List.length_append]; exact Nat.le_add_right _ _
    have hpq : p ≤ q := by simp [p, q]
    have hc : ¬OpenHard S (v.take q) := by
      change ¬OpenHard S (v.take (pre ++ B).length)
      rw [hw, List.take_left]
      exact hclosed
    have hnot (e : Fin (lineCount v)) (he : IsHardLine S v e) : e.val + 1 ≠ q := by
      intro heq
      rw [isHardLine_iff_openHard, heq] at he
      exact hc he
    have hJ := split_lines J hpq (fun e he =>
      hnot e (by by_contra h; exact hnonzero e he (innerPairing_slow_left h)))
    have hH := split_lines (hardLines S v) hpq (fun e he => hnot e (Finset.mem_filter.mp he).2)
    have hl : (linesBetween (hardLines S v) p q).card = B.length - 1 := by
      have heq : linesBetween (hardLines S v) p q =
          linesBetween (Finset.univ : Finset (Fin (lineCount v))) p q := by
        ext e
        simp only [linesBetween, hardLines, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact And.right
        · intro h
          exact ⟨isHardLine_of_inside hw hopen h.1 h.2, h⟩
      rw [heq, linesBetween_card v hq]
      simp [p, q]
    have hEven : Even (hardCore S B).length := by
      have h₁ := closed_hardCore_count hv ⟨(B :: bs).flatten, hword.symm⟩ hpre
      have h₂ := closed_hardCore_count hv ⟨bs.flatten, hw.symm⟩ hclosed
      rw [hardCore_append_length] at h₂
      exact ⟨hardPhotonCount S (pre ++ B) - hardPhotonCount S pre, by omega⟩
    have hm := card_pairs_in_block_le hv hL hinvol horder hnonzero (p := p) hq hc
    have hlen : q - p - 1 = B.length - 1 := by simp [p, q]
    rw [hlen] at hm
    have hb := local_pair_budget (List.length_pos_iff.mpr hB) (block_length S B) hEven hm
    have htail := ih (pre ++ B) hw hclosed hrest
    rw [show (pre ++ B).length = q from rfl] at htail
    change 2 * (linesAfter J p).card + (hardCore S (B :: bs).flatten).length ≤
        2 * (linesAfter (hardLines S v) p).card ∧ _
    constructor
    · rw [hJ, hH, hl, List.flatten_cons, hardCore_append_length]
      have h₁ := hb.1
      have h₂ := htail.1
      omega
    · rintro ⟨B', hB', hLoose⟩
      change 2 * (linesAfter J p).card + (hardCore S (B :: bs).flatten).length <
        2 * (linesAfter (hardLines S v) p).card
      rw [hJ, hH, hl, List.flatten_cons, hardCore_append_length]
      rcases List.mem_cons.mp hB' with hEq | hMem
      · subst B'
        have h₁ := hb.2 hLoose
        have h₂ := htail.1
        omega
      · have h₁ := hb.1
        have h₂ := htail.2 ⟨B', hMem, hLoose⟩
        omega

/-- **The number of pairs with a nonzero inner pairing** is at most the number of hard lines minus
the number of hard photons. It is smaller if a block has two loose points. -/
theorem card_innerPairs_le (S : Finset Photon) (v : PhotonWord) (hv : IsClosedCovered v) (t : Times)
    (ht : t ∈ orth Photon) (s : Fin (lineCount v) → ℝ) (hs : AllNonneg s)
    (σ : Equiv.Perm (Fin (lineCount v))) (hσ : σ ∈ pairings (lineCount v))
    (J : Finset (Fin (lineCount v)))
    (hJ : J ⊆ Finset.univ.filter fun e : Fin (lineCount v) => e < σ e)
    (hnonzero : ∀ e ∈ J, innerPairing S v t s e (σ e) ≠ 0) :
    J.card + hardPhotonCount S v ≤ hardLineCount S v ∧
      ((∃ B ∈ hardBlocks S v, 2 ≤ (loosePoints S B).length) →
        J.card + hardPhotonCount S v < hardLineCount S v) := by
  have hinvol : ∀ e, σ (σ e) = e := by simpa [pairings] using hσ
  have horder (e : Fin (lineCount v)) (he : e ∈ J) : e < σ e := (Finset.mem_filter.mp (hJ he)).2
  have hL : IsUnit (leadingGram S v t s).det :=
    (leadingGram_posDef ht hs : (leadingGram S v t s).PosDef).det_pos.ne'.isUnit
  have hclosed : ¬OpenHard S v := by
    rintro ⟨i, _, hi⟩
    rcases hv.2.1 i with h | h <;> omega
  have hflat : (hardBlocks S v).flatten = v := by
    simpa [hardBlocks] using blocksFrom_flatten S [] [] v
  have hspec : BlockSpec S [] (hardBlocks S v) :=
    blocksFrom_spec S [] [] v (by simpa using hclosed) (by
      intro k hk hn
      simp at hn
      omega)
  have hbudget := pair_budget_of_blocks hv hL hinvol horder hnonzero [] (hardBlocks S v)
    (by simp [hflat]) (by simp [OpenHard]) hspec
  have hc := closed_hardCore_count hv ⟨[], by simp⟩ hclosed
  have ha (X : Finset (Fin (lineCount v))) : linesAfter X 0 = X := by ext e; simp [linesAfter]
  simp only [List.length_nil, ha, hflat, hc] at hbudget
  change 2 * J.card + 2 * hardPhotonCount S v ≤ 2 * hardLineCount S v ∧
    ((∃ B ∈ hardBlocks S v, 2 ≤ (loosePoints S B).length) →
      2 * J.card + 2 * hardPhotonCount S v < 2 * hardLineCount S v) at hbudget
  refine ⟨?_, ?_⟩
  · have h := hbudget.1
    omega
  · intro h
    have hh := hbudget.2 h
    omega

end

end QED.FourLoop.GroupV.Word

end
