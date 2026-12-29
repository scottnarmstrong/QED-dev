/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordMatrices
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The momenta of a word: denominators and the complete square

* `gram_posDef_and_restrict`: the quadratic form is positive, and photons that are not in the word
  drop out.
* `le_re_denominator`: near the mass shell the denominators have a positive real part.
* `complete_square`: the exponent of a word as a square in the photon momenta plus the exponent on
  the shell.

The momenta have any number of components. The external momentum and the shifts of the photon
momenta are imaginary multiples of one real unit vector `u`.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set Matrix
open QED.DimReg.DilVal
open QED.FourLoop.ProperTime (gaussianExponent)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- Multiplication by an invertible matrix recovers the right-hand side. -/
private theorem mulVec_inv_solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (b : ι → ℝ) :
    M.mulVec (M⁻¹.mulVec b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]

/-- A photon that is not in the word has the coefficient zero in each line. -/
theorem lineVector_eq_zero_of_absent {L : ℕ} (v : List (Point L)) (e : ℕ) {i : Fin L}
    (hi : Point.photon i ∉ v) : lineVector v e i = 0 := by
  have ht : Point.photon i ∉ v.take (e + 1) := fun hm => hi ((List.take_sublist _ _).subset hm)
  simp [lineVector, photonsOver, List.count_eq_zero_of_not_mem ht]

/-- The quadratic form agrees with the identity matrix in the rows and columns of the photons that
are not in the word. -/
theorem gram_of_absent {L : ℕ} (v : List (Point L)) (t : Fin L → ℝ) (s : Fin (lineCount v) → ℝ)
    {i j : Fin L} (h : Point.photon i ∉ v ∨ Point.photon j ∉ v) :
    gram v t s i j = (1 : Matrix (Fin L) (Fin L) ℝ) i j := by
  have hsum : (∑ e : Fin (lineCount v), s e * (lineVector v e i * lineVector v e j)) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rcases h with hi | hj
    · simp [lineVector_eq_zero_of_absent v e hi]
    · simp [lineVector_eq_zero_of_absent v e hj]
  simp only [gram, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, hsum, add_zero]
  obtain rfl | hij := eq_or_ne i j
  · simp [photonTime, h.elim id id]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- A positive time diagonal plus the weighted line forms is positive definite. -/
private theorem gram_posDef (v : List (Point 4)) (t : Times) (s : Fin (lineCount v) → ℝ)
    (ht : t ∈ orth Photon) (hs : ∀ e, 0 ≤ s e) : (gram v t s).PosDef := by
  have hd : ∀ i, 0 < photonTime v t i := by
    intro i
    unfold photonTime
    split
    · exact mem_orth.mp ht i
    · exact zero_lt_one
  refine (Matrix.PosDef.diagonal hd).add_posSemidef (Matrix.posSemidef_sum _ ?_)
  intro e _
  have hrow : (Matrix.vecMulVec (lineVector v e) (lineVector v e)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (lineVector v e)
  exact hrow.smul (hs e)

/-- The part of the matrix with both indices in `T`. -/
private abbrev activeBlock (M : Matrix Photon Photon ℝ) (T : Finset Photon) : Matrix T T ℝ :=
  M.submatrix Subtype.val Subtype.val

/-- An identity block on the complementary indices contributes determinant one. -/
private theorem det_activeBlock (M : Matrix Photon Photon ℝ) (T : Finset Photon)
    (h : ∀ i j, i ∉ T ∨ j ∉ T → M i j = (1 : Matrix Photon Photon ℝ) i j) :
    M.det = (activeBlock M T).det := by
  have hcompl : M.toSquareBlockProp (fun i => i ∉ T) = 1 := by
    ext i j
    change M i.val j.val = _
    rw [h _ _ (Or.inl i.property)]
    simp [Matrix.one_apply, Subtype.ext_iff]
  have htri (i : Photon) (hi : i ∉ T) (j : Photon) (hj : j ∈ T) : M i j = 0 := by
    rw [h _ _ (Or.inl hi), Matrix.one_apply_ne (fun hij : i = j => hi (by rwa [hij]))]
  have hd := M.twoBlockTriangular_det (fun i => i ∈ T) htri
  rw [hcompl, Matrix.det_one, mul_one] at hd
  have hf : Subtype.fintype (fun i : Photon => i ∈ T) = Finset.Subtype.fintype T :=
    Subsingleton.elim _ _
  rw [hf] at hd
  exact hd

/-- A sum supported on the active tags can be indexed by their subtype. -/
private theorem sum_active {R : Type*} [AddCommMonoid R] (T : Finset Photon) (f : Photon → R)
    (hf : ∀ i ∉ T, f i = 0) :
    (∑ i, f i) = ∑ i : T, f i := by
  rw [Finset.sum_coe_sort]
  exact (Finset.sum_subset (Finset.subset_univ T) fun i _ hi => hf i hi).symm

/-- Restricting the full linear system gives the equation on the active block. -/
private theorem inv_mulVec_active (M : Matrix Photon Photon ℝ) (T : Finset Photon) (b : Times)
    (h : ∀ i j, i ∈ T → j ∉ T → M i j = 0)
    (hM : M.PosDef) (hB : (activeBlock M T).PosDef) :
    ∀ i : T, M⁻¹.mulVec b i = (activeBlock M T)⁻¹.mulVec (fun j : T => b j) i := by
  let u := M⁻¹.mulVec b
  let B := activeBlock M T
  have hu : M.mulVec u = b := mulVec_inv_solution M (M.isUnit_iff_isUnit_det.mp hM.isUnit) b
  have hBu : B.mulVec (fun i : T => u i) = fun i : T => b i := by
    funext i
    change (∑ j : T, M i j * u j) = b i
    rw [← congrFun hu i]
    symm
    exact sum_active T (fun j => M i j * u j) fun j hj => by
      rw [h i j i.property hj, zero_mul]
  have hv := mulVec_inv_solution B (B.isUnit_iff_isUnit_det.mp hB.isUnit) (fun i : T => b i)
  exact congrFun (hB.mulVec_injective (hBu.trans hv.symm))

/-- **The form is positive, and photons that are not in the word drop out.** -/
theorem gram_posDef_and_restrict :
    ∀ (v : List (Point 4)) (T : Finset Photon) (t : Times) (s : Fin (lineCount v) → ℝ),
        HasEnds T v → t ∈ orth Photon →
  (∀ e, 0 ≤ s e) → (gram v t s).PosDef ∧ ((gram v t s).submatrix ((↑) : T → Photon) (↑)).PosDef ∧
  (gram v t s).det = ((gram v t s).submatrix ((↑) : T → Photon) (↑)).det ∧
  ∀ a b : Times, (∀ i ∉ T, a i = 0) → (∀ i ∉ T, b i = 0) → gramInv v t s a b =
    dotProduct (fun i : T => a i) (((gram v t s).submatrix ((↑) : T → Photon) (↑))⁻¹.mulVec fun i :
        T => b i) := by
  intro v T t s hEnds ht hs
  let M := gram v t s
  have hM : M.PosDef := gram_posDef v t s ht hs
  have hB : (activeBlock M T).PosDef := hM.submatrix Subtype.val_injective
  have habsent (i : Photon) (hi : i ∉ T) : Point.photon i ∉ v :=
    List.count_eq_zero.mp (by simpa [hi] using hEnds i)
  have hidentity (i j : Photon) (h : i ∉ T ∨ j ∉ T) : M i j = (1 : Matrix Photon Photon ℝ) i j :=
    gram_of_absent v t s (h.imp (habsent i) (habsent j))
  have hcross (i j : Photon) (hi : i ∈ T) (hj : j ∉ T) : M i j = 0 := by
    rw [hidentity i j (Or.inr hj), Matrix.one_apply_ne (fun hij : i = j => hj (hij ▸ hi))]
  refine ⟨hM, hB, det_activeBlock M T hidentity, ?_⟩
  intro a b ha _
  change (∑ i, a i * M⁻¹.mulVec b i) =
    ∑ i : T, a i * (activeBlock M T)⁻¹.mulVec (fun j : T => b j) i
  rw [sum_active T (fun i => a i * M⁻¹.mulVec b i) (fun i hi => by rw [ha i hi, zero_mul])]
  exact Finset.sum_congr rfl fun i _ => by rw [inv_mulVec_active M T b hcross hM hB i]

/-! ### The momenta in any dimension -/

variable {D : ℕ} {T : Finset Photon}

/-- The momenta of the photons: real vectors `x i`, shifted by the imaginary vectors `i b i u`. A
photon that is not in `T` has the momentum zero. -/
def shiftedMomenta (u : Fin D → ℝ) (b : Photon → ℝ) (x : T → Fin D → ℝ) (i : Photon) :
    Fin D → ℂ :=
  if h : i ∈ T then fun μ => x ⟨i, h⟩ μ + b i * (Complex.I * u μ) else 0

/-- The momentum of line `e`: the external momentum `i z u` minus the momenta of the photons over
the line. -/
def momentumOnLine (v : List (Point 4)) (u : Fin D → ℝ) (z : ℝ) (ξ : Photon → Fin D → ℂ) (e : ℕ) :
    Fin D → ℂ :=
  (fun μ => z * (Complex.I * u μ)) - ∑ i ∈ photonsOver v e, ξ i

/-- **The denominators have a positive real part** if the imaginary part `z - ∑ b i` of the energy
on the line is smaller than one. -/
theorem le_re_denominator (v : List (Point 4)) {u : Fin D → ℝ} (hu : u ⬝ᵥ u = 1) (z : ℝ)
    (b : Photon → ℝ) (x : T → Fin D → ℝ) {e : ℕ} (he : photonsOver v e ⊆ T) :
    let q := momentumOnLine v u z (shiftedMomenta u b x) e
    1 - (z - ∑ i ∈ photonsOver v e, b i) ^ 2 ≤ (1 + q ⬝ᵥ q).re := by
  intro q
  have him (μ : Fin D) : (q μ).im = (z - ∑ i ∈ photonsOver v e, b i) * u μ := by
    have h : (∑ i ∈ photonsOver v e, shiftedMomenta u b x i μ).im =
        ∑ i ∈ photonsOver v e, b i * u μ := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [shiftedMomenta, he hi, Complex.mul_im]
    simp only [q, momentumOnLine, Pi.sub_apply, Finset.sum_apply, Complex.sub_im, h, sub_mul,
      Finset.sum_mul]
    simp [Complex.mul_im]
  have hre : (q ⬝ᵥ q).re = ∑ μ, (q μ).re ^ 2 - (z - ∑ i ∈ photonsOver v e, b i) ^ 2 := by
    have h : ∑ μ, (q μ).im ^ 2 = (z - ∑ i ∈ photonsOver v e, b i) ^ 2 := by
      have hu' : ∑ μ, u μ * u μ = 1 := hu
      simp only [him, mul_pow, ← Finset.mul_sum]
      simp only [pow_two (u _), hu', mul_one]
    rw [← h, dotProduct, Complex.re_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [Complex.mul_re]; ring
  rw [Complex.add_re, Complex.one_re, hre]
  linarith [Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) => sq_nonneg (q μ).re]

/-! ### The complete square -/

/-- The complete square in one component. The matrix is a diagonal plus a sum of squares of linear
forms, and `h` is the solution of its linear equation. -/
private theorem component_square {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (τ : ι → ℂ) (s : κ → ℂ) (r : κ → ι → ℂ) (h : ι → ℂ)
    (hh : (Matrix.diagonal τ + ∑ e, s e • Matrix.vecMulVec (r e) (r e)) *ᵥ h = ∑ e, s e • r e)
    (a : ι → ℂ) (w : ℂ) :
    ∑ i, τ i * a i ^ 2 + ∑ e, s e * (w - r e ⬝ᵥ a) ^ 2 =
      (a - w • h) ⬝ᵥ ((Matrix.diagonal τ + ∑ e, s e • Matrix.vecMulVec (r e) (r e)) *ᵥ (a -
          w • h)) +
        w ^ 2 * (∑ e, s e - (∑ e, s e • r e) ⬝ᵥ h) := by
  set M := Matrix.diagonal τ + ∑ e, s e • Matrix.vecMulVec (r e) (r e) with hM
  have hsymm : Mᵀ = M := by
    simp only [hM, Matrix.transpose_add, Matrix.diagonal_transpose, Matrix.transpose_sum,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  have h1 : a ⬝ᵥ (M *ᵥ a) = ∑ i, τ i * a i ^ 2 + ∑ e, s e * (r e ⬝ᵥ a) ^ 2 := by
    simp only [hM, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_sum, dotProduct_smul, Matrix.vecMulVec_mulVec, smul_eq_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_diagonal]; ring
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp only [op_smul_eq_mul, dotProduct_comm a]
      ring
  have h2 : h ⬝ᵥ (M *ᵥ a) = (∑ e, s e • r e) ⬝ᵥ a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hh]
  have h3 : (∑ e, s e • r e) ⬝ᵥ a = ∑ e, s e * (r e ⬝ᵥ a) := by
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have h4 : ∑ e, s e * (w - r e ⬝ᵥ a) ^ 2 =
      w ^ 2 * ∑ e, s e - 2 * w * ∑ e, s e * (r e ⬝ᵥ a) + ∑ e, s e * (r e ⬝ᵥ a) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hh, h1, h2, dotProduct_comm a, dotProduct_comm h, h3, h4]
  ring

/-- The shift of the photon momenta by which the square is complete. -/
def squareShift (v : List (Point 4)) (t : Times) (s : Fin (lineCount v) → ℝ) (u : Fin D → ℝ)
    (z : ℝ) (b : Photon → ℝ) (i : Photon) (μ : Fin D) : ℂ :=
  ((b i - z * ((gram v t s)⁻¹ *ᵥ source v s) i : ℝ) : ℂ) * (Complex.I * u μ)

/-- The photons over a line are photons of the word. -/
theorem photonsOver_subset {v : List (Point 4)} (hEnds : HasEnds T v) (e : ℕ) :
    photonsOver v e ⊆ T := by
  intro i hi
  by_contra h
  have h' := lineVector_eq_zero_of_absent v e (List.count_eq_zero.mp (by simpa [h] using hEnds i))
  simp [lineVector, hi] at h'

/-- A sum over the photons over a line is a sum over the photons of the word with the coefficients
of the line. -/
private theorem sum_photonsOver {v : List (Point 4)} (hEnds : HasEnds T v) (e : ℕ)
    (f : Photon → ℂ) :
    ∑ i ∈ photonsOver v e, f i = ∑ i : T, (lineVector v e i : ℂ) * f i := by
  have habsent (i : Photon) (hi : i ∉ T) : lineVector v e i = 0 :=
    lineVector_eq_zero_of_absent v e (List.count_eq_zero.mp (by simpa [hi] using hEnds i))
  rw [← sum_active T (fun i => (lineVector v e i : ℂ) * f i) fun i hi => by simp [habsent i hi]]
  simp only [lineVector, apply_ite, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul,
    zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **The complete square**: the exponent of a word is a quadratic form in the shifted photon
momenta plus the exponent on the shell, and the momentum of a line is its mean plus a linear form in
the shifted photon momenta. -/
theorem complete_square {v : List (Point 4)} (hEnds : HasEnds T v) (t : Times)
    (s : Fin (lineCount v) → ℝ) (hdet : (gram v t s).det ≠ 0) {u : Fin D → ℝ} (hu : u ⬝ᵥ u = 1)
    (z : ℝ) (b : Photon → ℝ) (x : T → Fin D → ℝ) :
    let ξ := shiftedMomenta u b x
    let q := momentumOnLine v u z ξ
    ∑ i : T, (t i : ℂ) * (ξ i ⬝ᵥ ξ i) + ∑ e : Fin (lineCount v), (s e : ℂ) * (1 + q e ⬝ᵥ q e) =
      gaussianExponent ((gram v t s).submatrix ((↑) : T → Photon) (↑))
        (fun i => squareShift v t s u z b i) x +
        (((∑ e, s e) * (1 - z ^ 2) + z ^ 2 * exponent v t s : ℝ) : ℂ) ∧
    ∀ (e : Fin (lineCount v)) (μ : Fin D), q e μ = ((z * lineMean v t s e : ℝ) : ℂ) *
      (Complex.I * u μ) - ∑ i : T, (lineVector v e i : ℂ) * (x i μ + squareShift v t s u z b i μ) :=
          by
  intro ξ q
  have hmem (i : Photon) : Point.photon i ∈ v ↔ i ∈ T := by
    rw [← List.count_pos_iff, hEnds i]
    split <;> simp_all
  let h : Photon → ℝ := (gram v t s)⁻¹ *ᵥ source v s
  let p (μ : Fin D) : ℂ := Complex.I * u μ
  let a (μ : Fin D) (i : T) : ℂ := x i μ + b i * p μ
  have hp : ∑ μ, p μ ^ 2 = -1 := by
    have hu' : ∑ μ, (u μ : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_one, ← hu, dotProduct, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun μ _ => by push_cast; ring
    simp only [p, mul_pow, Complex.I_sq, ← Finset.mul_sum, hu', mul_one]
  have hξ (i : T) (μ : Fin D) : ξ i μ = a μ i := by simp [ξ, shiftedMomenta, a, p]
  have hq (e : ℕ) (μ : Fin D) :
      q e μ = z * p μ - (fun i : T => (lineVector v e i : ℂ)) ⬝ᵥ a μ := by
    simp only [q, momentumOnLine, Pi.sub_apply, Finset.sum_apply, sum_photonsOver hEnds, hξ, p,
      dotProduct]
  have hshift (μ : Fin D) (i : T) :
      (x i μ : ℂ) + squareShift v t s u z b i μ = a μ i - z * p μ * h i := by
    simp only [squareShift, a, p, h]
    push_cast
    ring
  have hrow (f : Photon → ℝ) (e : Fin (lineCount v)) :
      lineVector v e ⬝ᵥ f = ∑ i : T, lineVector v e i * f i :=
    sum_active T _ fun i hi => by
      rw [lineVector_eq_zero_of_absent v e (mt (hmem i).mp hi), zero_mul]
  refine ⟨?_, fun e μ => ?_⟩
  · let M : Matrix T T ℂ := Matrix.diagonal (fun i : T => (t i : ℂ)) +
      ∑ e, (s e : ℂ) • Matrix.vecMulVec (fun i : T => (lineVector v e i : ℂ)) fun i : T =>
        (lineVector v e i : ℂ)
    have hM (i j : T) : M i j = (gram v t s i j : ℂ) := by
      simp only [M, gram, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sum,
        Complex.ofReal_mul]
      congr 1
      by_cases hij : i = j
      · simp [hij, photonTime, (hmem _).mpr j.2]
      · rw [Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ (Subtype.coe_injective.ne hij),
          Complex.ofReal_zero]
    have hh : M *ᵥ (fun i : T => (h i : ℂ)) =
        ∑ e, (s e : ℂ) • fun i : T => (lineVector v e i : ℂ) := by
      funext i
      have hsolve : ∑ j, gram v t s i j * h j = source v s i :=
        congrFun (mulVec_inv_solution _ (isUnit_iff_ne_zero.mpr hdet) _) i
      rw [sum_active T _ fun j hj => by
        rw [gram_of_absent v t s (Or.inr (mt (hmem j).mp hj)),
          Matrix.one_apply_ne (show (i : Photon) ≠ j from fun hij => hj (hij ▸ i.2)),
          zero_mul]] at hsolve
      have h' := congrArg (Complex.ofReal) hsolve
      simpa [source, Finset.sum_apply, Matrix.mulVec, dotProduct, hM] using h'
    have hQ : (∑ e, (s e : ℂ) • fun i : T => (lineVector v e i : ℂ)) ⬝ᵥ (fun i : T => (h i : ℂ)) =
        (exponent v t s : ℂ) := by
      have h' : exponent v t s = ∑ e, s e * ∑ i : T, lineVector v e i * h i := by
        simp only [exponent, gramInv, ← hrow, source, sum_dotProduct, smul_dotProduct, smul_eq_mul]
        rfl
      simp only [h', sum_dotProduct, smul_dotProduct, smul_eq_mul]
      push_cast
      rfl
    have hc (μ : Fin D) := component_square _ _ _ _ hh (a μ) (z * p μ)
    rw [hQ] at hc
    have hξ' (i : T) : ξ i ⬝ᵥ ξ i = ∑ μ, a μ i ^ 2 := by simp only [dotProduct, hξ, pow_two]
    have hq' (e : ℕ) : q e ⬝ᵥ q e =
        ∑ μ, (z * p μ - (fun i : T => (lineVector v e i : ℂ)) ⬝ᵥ a μ) ^ 2 := by
      simp only [← hq, pow_two]
      rfl
    have hleft : ∑ i : T, (t i : ℂ) * (ξ i ⬝ᵥ ξ i) +
        ∑ e : Fin (lineCount v), (s e : ℂ) * (1 + q e ⬝ᵥ q e) =
        ∑ μ, (∑ i : T, (t i : ℂ) * a μ i ^ 2 + ∑ e : Fin (lineCount v), (s e : ℂ) *
          (z * p μ - (fun i : T => (lineVector v e i : ℂ)) ⬝ᵥ a μ) ^ 2) + ((∑ e, s e : ℝ) : ℂ) := by
      simp only [hξ', hq', mul_add, mul_one, Finset.mul_sum, Finset.sum_add_distrib,
        Complex.ofReal_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin (lineCount v)))]
      ring
    have hright : gaussianExponent ((gram v t s).submatrix ((↑) : T → Photon) (↑))
        (fun i => squareShift v t s u z b i) x = ∑ μ, (a μ - (z * p μ) • fun i : T => (h i : ℂ)) ⬝ᵥ
          (M *ᵥ (a μ - (z * p μ) • fun i : T => (h i : ℂ))) := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hM, hshift, Matrix.submatrix_apply]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    rw [hleft, Finset.sum_congr rfl fun μ _ => hc μ, Finset.sum_add_distrib, ← hright,
      ← Finset.sum_mul]
    simp only [mul_pow, ← Finset.mul_sum, hp]
    push_cast
    ring
  · have hmean : lineMean v t s e = 1 - ∑ i : T, lineVector v e i * h i := by
      rw [← hrow]
      rfl
    simp only [hq, hshift, hmean, dotProduct, mul_sub, Finset.sum_sub_distrib]
    push_cast
    have h' : (z : ℂ) * ∑ i : T, (lineVector v e i : ℂ) * h i * p μ =
        ∑ i : T, (lineVector v e i : ℂ) * (z * p μ * h i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← h', ← Finset.sum_mul]
    ring

end

end QED.FourLoop.GroupV.Word

end
