/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.ChartScaling
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The derivatives of a kernel are sums of cells

`Layout.iteratedPartial_cleared_kernel`: in a chart, each allowed derivative of the cleared kernel,
times the powers of the ratios that belong to it, is a finite sum of monomials of cells. The
coefficients are polynomials in the dimension and do not depend on the point. Each cell has at least
the degree of the derivative, so no negative power of a ratio remains.
-/

@[expose] public section

open QED.DimReg.DilVal
open scoped Classical Topology

namespace QED.FourLoop.ProperTime

noncomputable section

section InitialExpansion

variable {L : Layout}

private theorem axisDegree_cast (L : Layout) (C : Chart) (i : Photon) :
    (axisDegree L C i : ℝ) = (if i ∈ C.hard then 2 else -2) * (C.group i).card := by
  rw [axisDegree, Int.cast_sum]
  calc
    _ = ∑ j, if j ∈ C.group i then (if i ∈ C.hard then 2 else -2 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ C.group i <;> by_cases hi : i ∈ C.hard <;> simp [Layout.slotOrder, hi, hj]
    _ = _ := by rw [sum_indicator]; simp [mul_comm]

private theorem chartT_log (L : Layout) (C : Chart) {r : Times} (hr : r ∈ positiveCube) :
    Real.log (chartT C r) = ∑ i, (axisDegree L C i : ℝ) * Real.log (r i) := by
  rw [chartT, Real.log_prod fun j _ => (times_pos C hr j).ne']
  simp_rw [axis_log_ex (L := L) C hr]
  rw [Finset.sum_comm]
  simp only [axisDegree, Int.cast_sum, Finset.sum_mul]

/-- The clearing weight is the soft fourth powers times the compensating axis power. -/
private theorem chart_weight_factor (L : Layout) (C : Chart) (d : ℝ) {r : Times} (hr :
    r ∈ positiveCube) :
    C.weight d r = softClear C r * chartT C r ^ ((d - 4) / 2) := by
  have hs : 0 < softClear C r := Finset.prod_pos fun j _ => pow_pos (ratio_pos hr j) _
  have hT := chartT_pos C hr
  have hw : 0 < C.weight d r := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (ratio_pos hr j) _
  apply Real.log_injOn_pos hw (mul_pos hs (Real.rpow_pos_of_pos hT _))
  rw [Real.log_mul hs.ne' (Real.rpow_pos_of_pos hT _).ne', Real.log_rpow hT, chartT_log L C hr]
  have hsoft : Real.log (softClear C r) =
      ∑ i, if i ∈ C.hardᶜ then 4 * Real.log (r i) else 0 := by
    rw [softClear, Real.log_prod fun j _ => (pow_pos (ratio_pos hr j) 4).ne', sum_indicator]
    simp only [Real.log_pow, Nat.cast_ofNat]
  rw [hsoft, Finset.mul_sum, ← Finset.sum_add_distrib, Chart.weight,
    Real.log_prod fun j _ => (Real.rpow_pos_of_pos (ratio_pos hr j) _).ne']
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_rpow (ratio_pos hr i), axisDegree_cast]
  by_cases hi : i ∈ C.hard <;> simp [hi] <;> ring

/-- The cleared kernel without the contractions. -/
private def clearedGaussian (L : Layout) (C : Chart) (d : ℝ) (z : L.GapVars) (r : Times) : ℝ :=
  clearedPrefactor L C z r * detRatio L C z r ^ (-d / 2) * Real.exp (-chartQ L C z r)

/-- Removing the axis power from the determinant gives the common factor in every cell. -/
private theorem kernel_cleared_factor (L : Layout) (w : L.WickTerm) (C : Chart) (d : ℝ)
    (z : L.GapVars) {r : Times} (hr : r ∈ positiveCube) :
    C.cleared d (fun t => L.kernel w d t z) r =
      ((2 : ℝ) ^ L.gapCount * clearedGaussian L C d z r *
          L.moment w (C.times r) (L.gapTimes (C.times r) z) : ℝ) := by
  have hT := chartT_pos C hr
  have hU := chartDet_pos L C z hr
  have hdim : (chartT C r) ^ ((d - 4) / 2) * chartT C r * (chartDet L C z r) ^ (-d / 2) =
      (chartT C r)⁻¹ * (detRatio L C z r) ^ (-d / 2) := by
    have h := Real.rpow_add hT ((d - 4) / 2) 1
    rw [Real.rpow_one] at h
    rw [← h, detRatio, Real.div_rpow hU.le hT.le,
      show (d - 4) / 2 + 1 = -1 - (-d / 2) by ring, Real.rpow_sub hT, Real.rpow_neg_one]
    ring
  let t := C.times r
  let u := L.gapTimes t z
  rw [Chart.cleared, chart_weight_factor L C d hr, Layout.kernel, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (softClear C r * (chartT C r) ^ ((d - 4) / 2)) *
    (chartT C r * ((2 : ℝ) ^ L.gapCount * (∏ j, u j)) * (chartDet L C z r) ^ (-d / 2) *
      Real.exp (-chartQ L C z r) * L.moment w t u) =
        (2 : ℝ) ^ L.gapCount * clearedGaussian L C d z r * L.moment w t u
  unfold clearedGaussian clearedPrefactor
  linear_combination
    (softClear C r * (2 : ℝ) ^ L.gapCount * (∏ j, u j) * Real.exp (-chartQ L C z r) *
        L.moment w t u) * hdim

/-- A term for each pair and each mean value of a Wick contraction. -/
private abbrev WickChoice (w : L.WickTerm) :=
  (∀ k : Fin w.pairCount, PairIndex L (w.ends (k, false)) (w.ends (k, true))) ×
    (∀ j : ↥w.means, MeanIndex L j.val)

/-- A numbering of the gaps that take the mean value. -/
private def orderedMeans (w : L.WickTerm) : Fin (Fintype.card ↥w.means) ≃ ↥w.means :=
  (Fintype.equivFin ↥w.means).symm

/-- One choice of a term in each Wick factor determines a cell. -/
private def wickCell (w : L.WickTerm) (q : WickChoice w) : L.Cell :=
  { pairCount := w.pairCount
    ends := w.ends
    triple := fun k => (q.1 k).val
    minor_ne_zero := fun k => (q.1 k).property
    extra := List.ofFn fun k => meanPart (q.2 (orderedMeans w k))
    extra_spec := by
      intro v hv
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
      exact Or.inl (meanPart_ordinary (q.2 (orderedMeans w k))) }

/-- The coefficient of a choice of terms. -/
private def wickCoeff (w : L.WickTerm) (q : WickChoice w) : ℝ :=
  (∏ k, pairCoeff (q.1 k)) * ∏ j : ↥w.means, meanCoeff (q.2 j)

private theorem wickCell_product (w : L.WickTerm) (q : WickChoice w) (t : Times) (u : L.GapVars) :
    ((L.parts (wickCell w q)).map (partValue L t u)).prod =
      (∏ k, partValue L t u (List.ofFn (q.1 k).val)) *
        ∏ j : ↥w.means, partValue L t u (meanPart (q.2 j)) := by
  simp only [Layout.parts, wickCell, List.map_append, List.prod_append, List.map_ofFn,
    List.prod_ofFn, Function.comp_apply]
  rw [← Equiv.prod_comp (orderedMeans w) (fun j => partValue L t u (meanPart (q.2 j)))]

/-- Expand the Wick product by choosing one nonzero minor term for every factor. -/
private theorem moment_cell_sum (w : L.WickTerm) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) :
    L.moment w t u =
      ∑ q : WickChoice w, wickCoeff w q * ((L.parts (wickCell w q)).map (partValue L t u)).prod :=
          by
  unfold Layout.moment
  rw [← Finset.prod_coe_sort w.means (fun j => L.invForm t u (L.gapVec j) (L.source u))]
  simp_rw [pair_sum L ht hu, mean_sum L ht hu]
  rw [Fintype.prod_sum, Fintype.prod_sum, Fintype.sum_mul_sum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [wickCell_product, wickCoeff, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- The undifferentiated cleared kernel is already a finite sum of cells. -/
private theorem kernel_cell_sum (w : L.WickTerm) (C : Chart) (d : ℝ) (z : L.GapVars)
    {r : Times} (hr : r ∈ positiveCube) :
    C.cleared d (fun t => L.kernel w d t z) r =
      ((∑ q : WickChoice w, ((2 : ℝ) ^ L.gapCount * wickCoeff w q) *
          L.monomial (wickCell w q) C d z r : ℝ) : ℂ) := by
  rw [kernel_cleared_factor L w C d z hr]
  apply congrArg Complex.ofReal
  rw [moment_cell_sum w (mem_orth_pos (times_pos C hr))
    (mem_orth_pos fun j => gapTimes_pos (times_pos C hr) z j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  change (2 : ℝ) ^ L.gapCount * clearedGaussian L C d z r *
      (wickCoeff w q * ((L.parts (wickCell w q)).map
        (fun v => chartPart C z v r)).prod) =
    ((2 : ℝ) ^ L.gapCount * wickCoeff w q) *
      (clearedGaussian L C d z r * ((L.parts (wickCell w q)).map (fun v => chartPart C z v r)).prod)
  ring

end InitialExpansion

section CoordinateDerivatives

open Filter Set

variable {L : Layout} {r : Times}

/-- The logarithmic derivative of the normalized determinant in the ratio `i`. -/
private def basisSlope (L : Layout) (C : Chart) (z : L.GapVars) (r : Times) (i : Photon) : ℝ :=
  ∑ b : BasisIndex L, basisCoeff b * (partDegree C i (basisPart b) : ℝ) *
    chartPart C z (basisPart b) r

/-- The derivative of the numerator of the exponent in the ratio `i`, divided by the determinant. -/
private def sourceSlope (L : Layout) (C : Chart) (z : L.GapVars) (r : Times) (i : Photon) : ℝ :=
  ∑ q : SourceIndex L, sourceCoeff q * (partDegree C i (sourcePart q) : ℝ) *
    chartPart C z (sourcePart q) r

private theorem chartQ_sum (L : Layout) (C : Chart) (z : L.GapVars) {r : Times}
    (hr : r ∈ positiveCube) :
    chartQ L C z r = ∑ q : SourceIndex L, sourceCoeff q * chartPart C z (sourcePart q) r :=
  quadratic_sum L (mem_orth_pos (times_pos C hr))
    (mem_orth_pos fun j => gapTimes_pos (times_pos C hr) z j)

/-- Differentiate a sum of Laurent weights and express its derivative using cell factors. -/
private theorem normalized_sum_derivative {α : Type*} [Fintype α] (C : Chart) (z : L.GapVars)
    (v : α → List L.Slot) (c : α → ℝ) (hr : StrictRatios r) (i : Photon) :
    HasDerivAt (fun x => ∑ k, c k * normalizedPart C z (v k) (Function.update r i x))
      (detRatio L C z r * (∑ k, c k * (partDegree C i (v k) : ℝ) * chartPart C z (v k) r) / r i)
      (r i) := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((normalizedPart_scales C z (v k) hr i).derivative hr).const_mul (c k)
  convert h using 1
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [normalizedPart_eq C z (v k) (strictRatios_inside hr)]
  ring

private theorem detRatio_derivative (L : Layout) (C : Chart) (z : L.GapVars)
    (hr : StrictRatios r) (i : Photon) :
    HasDerivAt (fun x => detRatio L C z (Function.update r i x))
      (detRatio L C z r * basisSlope L C z r i / r i) (r i) :=
  (normalized_sum_derivative C z basisPart basisCoeff hr i).congr_of_eventuallyEq
    (Eventually.of_forall fun x => detRatio_sum L C z (Function.update r i x))

private theorem sourceNumerator_derivative (L : Layout) (C : Chart) (z : L.GapVars)
    (hr : StrictRatios r) (i : Photon) :
    HasDerivAt (fun x => sourceNumerator L C z (Function.update r i x))
      (detRatio L C z r * sourceSlope L C z r i / r i) (r i) :=
  normalized_sum_derivative C z sourcePart sourceCoeff hr i

/-- Differentiating the source quotient gives its numerator slope and the determinant correction. -/
private theorem chartQ_derivative (L : Layout) (C : Chart) (z : L.GapVars)
    (hr : StrictRatios r) (i : Photon) :
    HasDerivAt (fun x => chartQ L C z (Function.update r i x))
      ((sourceSlope L C z r i - chartQ L C z r * basisSlope L C z r i) / r i) (r i) := by
  have hp := (detRatio_pos L C z (strictRatios_inside hr)).ne'
  have h := (sourceNumerator_derivative L C z hr i).div (detRatio_derivative L C z hr i)
    (by simpa only [Function.update_eq_self] using hp)
  have hquot : HasDerivAt
      (fun x => sourceNumerator L C z (Function.update r i x) / detRatio L C z (Function.update r i
          x))
      ((sourceSlope L C z r i - chartQ L C z r * basisSlope L C z r i) / r i) (r i) := by
    convert h using 1
    rw [Function.update_eq_self, sourceNumerator_eq L C z (strictRatios_inside hr)]
    field_simp [hp]
  apply hquot.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (hr i).1 (hr i).2] with x hx
  have hs := strictRatios_inside (strictRatios_update hr i hx)
  rw [sourceNumerator_eq L C z hs, mul_div_cancel_left₀ _ (detRatio_pos L C z hs).ne']

private theorem detPower_derivative (L : Layout) (C : Chart) (z : L.GapVars) (p : ℝ)
    (hr : StrictRatios r) (i : Photon) :
    HasDerivAt (fun x => detRatio L C z (Function.update r i x) ^ p)
      (p * detRatio L C z r ^ p * basisSlope L C z r i / r i) (r i) := by
  have hp := (detRatio_pos L C z (strictRatios_inside hr)).ne'
  have h := (detRatio_derivative L C z hr i).rpow_const (p := p)
    (Or.inl (by simpa only [Function.update_eq_self] using hp))
  convert h using 1
  rw [Function.update_eq_self, Real.rpow_sub_one hp]
  field_simp [hp]

/-- The monomial of a cell divided by the ratios of the derivatives that were taken. -/
def jetMonomial (C : Chart) (l : List Photon) (a : L.Cell) (d : ℝ) (z : L.GapVars) (r : Times) :
    ℝ :=
  L.monomial a C d z r / ratioProduct l r

private theorem jetMonomial_normalized (C : Chart) (l : List Photon) (a : L.Cell) (d : ℝ)
    (z : L.GapVars) (hr : r ∈ positiveCube) :
    jetMonomial C l a d z r = (cellNumerator C a z r / ratioProduct l r) *
      detRatio L C z r ^ cellPower a d * Real.exp (-chartQ L C z r) := by
  rw [jetMonomial, monomial_normalized C a d z hr]
  ring

private theorem jetMonomial_cons (C : Chart) (i : Photon) (l : List Photon) (a : L.Cell) (d : ℝ)
    (z : L.GapVars) (r : Times) : jetMonomial C (i :: l) a d z r = jetMonomial C l a d z r / r i :=
        by
  simp only [jetMonomial, ratioProduct_cons, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem jetMonomial_addPart (C : Chart) (l : List Photon) (a : L.Cell) (d : ℝ) (z :
    L.GapVars)
    (r : Times) (v : List L.Slot) (hv : L.IsBasisPart v ∨ L.IsSourcePart v) :
    jetMonomial C l (addPart a v hv) d z r = jetMonomial C l a d z r * chartPart C z v r := by
  simp only [jetMonomial, monomial_addPart]
  ring

/-- The degree of the cell minus the number of derivatives that were taken. -/
def remainingDegree (C : Chart) (l : List Photon) (a : L.Cell) (i : Photon) : ℤ :=
  L.degree a C i - (l.count i : ℤ)

/-- Coordinate differentiation of a single Laurent numerator times the Gaussian factor. -/
private theorem jetMonomial_derivative (C : Chart) (l : List Photon) (a : L.Cell) (d : ℝ) (z :
    L.GapVars)
    (hr : StrictRatios r) (i : Photon) :
    HasDerivAt (fun x => jetMonomial C l a d z (Function.update r i x))
      (((remainingDegree C l a i : ℝ) + cellPower a d * basisSlope L C z r i -
        sourceSlope L C z r i + chartQ L C z r * basisSlope L C z r i) *
          jetMonomial C (i :: l) a d z r) (r i) := by
  have hf := ((cellNumerator_scales C z a hr i).div hr (ratioProduct_scales l hr i)).derivative hr
  have hg := detPower_derivative L C z (cellPower a d) hr i
  have hh := (chartQ_derivative L C z hr i).neg.exp
  have h := (hf.mul hg).mul hh
  apply (HasDerivAt.congr_of_eventuallyEq (f := fun x =>
    (cellNumerator C a z (Function.update r i x) / ratioProduct l (Function.update r i x)) *
      detRatio L C z (Function.update r i x) ^ cellPower a d *
        Real.exp (-chartQ L C z (Function.update r i x))))
  · convert h using 1
    simp only [Pi.mul_apply, Pi.neg_apply, Function.update_eq_self, remainingDegree]
    rw [jetMonomial_cons, jetMonomial_normalized C l a d z (strictRatios_inside hr)]
    ring
  · filter_upwards [Ioo_mem_nhds (hr i).1 (hr i).2] with x hx
    exact jetMonomial_normalized C l a d z (strictRatios_inside (strictRatios_update hr i hx))

end CoordinateDerivatives

section DerivativeExpansion

variable {L : Layout}

-- The four terms come from the numerator, determinant power, source numerator, and source
-- denominator.

/-- The terms of the derivative of a monomial: from the prefactor, the determinant, the exponent and
the denominator of the exponent. -/
abbrev DerivativeChoice (L : Layout) :=
  Unit ⊕ BasisIndex L ⊕ SourceIndex L ⊕ (SourceIndex L × BasisIndex L)

/-- The cell of a term of the derivative. -/
def derivativeCell (a : L.Cell) : DerivativeChoice L → L.Cell
  | .inl _ => a
  | .inr (.inl b) => addPart a (basisPart b) (Or.inl (basisPart_ordinary b))
  | .inr (.inr (.inl q)) => addPart a (sourcePart q) (Or.inr (sourcePart_source q))
  | .inr (.inr (.inr (q, b))) =>
      addPart (addPart a (sourcePart q) (Or.inr (sourcePart_source q)))
        (basisPart b) (Or.inl (basisPart_ordinary b))

/-- The exponent of the determinant in a cell, as a polynomial in the dimension. -/
def cellPowerPolynomial (a : L.Cell) : Polynomial ℝ :=
  Polynomial.C (-1 / 2) * Polynomial.X - Polynomial.C ((L.parts a).length : ℝ)

/-- The value of the polynomial is the exponent of the determinant. -/
private theorem eval_cellPowerPolynomial (a : L.Cell) (d : ℝ) :
    (cellPowerPolynomial a).eval d = cellPower a d := by
  simp only [cellPowerPolynomial, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, cellPower]
  ring

/-- The coefficient of a term of the derivative, a polynomial in the dimension. -/
def derivativeCoeff (C : Chart) (l : List Photon) (a : L.Cell) (i : Photon) :
    DerivativeChoice L → Polynomial ℝ
  | .inl _ => Polynomial.C (remainingDegree C l a i : ℝ)
  | .inr (.inl b) =>
      cellPowerPolynomial a * Polynomial.C (basisCoeff b * (partDegree C i (basisPart b) : ℝ))
  | .inr (.inr (.inl q)) => Polynomial.C (-(sourceCoeff q * (partDegree C i (sourcePart q) : ℝ)))
  | .inr (.inr (.inr (q, b))) =>
      Polynomial.C (sourceCoeff q * (basisCoeff b * (partDegree C i (basisPart b) : ℝ)))

/-- Distribute the coordinate product rule over the determinant and source sums. -/
private theorem derivative_sum_eq (C : Chart) (l : List Photon) (a : L.Cell) (i : Photon) (d : ℝ)
    (z : L.GapVars) {r : Times} (hr : r ∈ positiveCube) :
    (∑ k : DerivativeChoice L, (derivativeCoeff C l a i k).eval d *
      jetMonomial C (i :: l) (derivativeCell a k) d z r) =
        ((remainingDegree C l a i : ℝ) + cellPower a d * basisSlope L C z r i -
          sourceSlope L C z r i + chartQ L C z r * basisSlope L C z r i) *
            jetMonomial C (i :: l) a d z r := by
  let M := jetMonomial C (i :: l) a d z r
  have hb : (∑ b : BasisIndex L,
        (cellPower a d * (basisCoeff b * (partDegree C i (basisPart b) : ℝ))) *
          (M * chartPart C z (basisPart b) r)) =
      cellPower a d * basisSlope L C z r i * M := by
    rw [basisSlope, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hs : (∑ q : SourceIndex L, -(sourceCoeff q * (partDegree C i (sourcePart q) : ℝ)) *
        (M * chartPart C z (sourcePart q) r)) = -sourceSlope L C z r i * M := by
    rw [sourceSlope, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hq : (∑ p : SourceIndex L × BasisIndex L,
        (sourceCoeff p.1 * (basisCoeff p.2 * (partDegree C i (basisPart p.2) : ℝ))) *
          (M * chartPart C z (sourcePart p.1) r * chartPart C z (basisPart p.2) r)) =
      chartQ L C z r * basisSlope L C z r i * M := by
    rw [chartQ_sum L C z hr, basisSlope, Fintype.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, derivativeCell, derivativeCoeff,
    Polynomial.eval_mul, Polynomial.eval_C, eval_cellPowerPolynomial, jetMonomial_addPart]
  change (remainingDegree C l a i : ℝ) * M + (_ + (_ + _)) = _
  rw [hb, hs, hq]
  ring

/-- If the remaining degree is positive at the differentiated coordinate, the new count fits. -/
private theorem cons_counts_le (l : List Photon) (i : Photon) (e : Photon → ℤ)
    (h : ∀ j, (l.count j : ℤ) ≤ e j) (hi : (l.count i : ℤ) < e i) :
    ∀ j, ((i :: l).count j : ℤ) ≤ e j := by
  intro j
  by_cases hj : i = j
  · subst j
    simp only [List.count_cons_self, Nat.cast_add, Nat.cast_one]
    omega
  · simpa [List.count_cons, hj, Ne.symm hj] using h j

/-- A term with insufficient degree after differentiation has identically zero coefficient. -/
private theorem derivativeCoeff_zero (C : Chart) (l : List Photon) (a : L.Cell) (i : Photon)
    (h : ∀ j, (l.count j : ℤ) ≤ L.degree a C j) (k : DerivativeChoice L)
    (hk : ¬ ∀ j, ((i :: l).count j : ℤ) ≤ L.degree (derivativeCell a k) C j) :
    derivativeCoeff C l a i k = 0 := by
  have hincrease (b : L.Cell) (v : List L.Slot) (hv : L.IsBasisPart v ∨ L.IsSourcePart v)
      (hb : ∀ j, (l.count j : ℤ) ≤ L.degree b C j) (j : Photon) :
      (l.count j : ℤ) ≤ L.degree (addPart b v hv) C j := by
    rw [degree_addPart]
    exact (hb j).trans (le_add_of_nonneg_right (partDegree_nonneg C j v hv))
  have hstrict (b : L.Cell) (v : List L.Slot) (hv : L.IsBasisPart v ∨ L.IsSourcePart v)
      (hb : (l.count i : ℤ) ≤ L.degree b C i) (hp : partDegree C i v ≠ 0) :
      (l.count i : ℤ) < L.degree (addPart b v hv) C i := by
    rw [degree_addPart]
    have hn := partDegree_nonneg C i v hv
    omega
  rcases k with _ | b | q | ⟨q, b⟩
  · have he : remainingDegree C l a i = 0 := by
      by_contra hn
      apply hk (cons_counts_le l i (L.degree a C) h _)
      have hi := h i
      unfold remainingDegree at hn
      omega
    simp [derivativeCoeff, he]
  · have he : partDegree C i (basisPart b) = 0 := by
      by_contra hn
      exact hk (cons_counts_le l i _ (hincrease a _ (Or.inl (basisPart_ordinary b)) h)
        (hstrict a _ (Or.inl (basisPart_ordinary b)) (h i) hn))
    simp [derivativeCoeff, he]
  · have he : partDegree C i (sourcePart q) = 0 := by
      by_contra hn
      exact hk (cons_counts_le l i _ (hincrease a _ (Or.inr (sourcePart_source q)) h)
        (hstrict a _ (Or.inr (sourcePart_source q)) (h i) hn))
    simp [derivativeCoeff, he]
  · have he : partDegree C i (basisPart b) = 0 := by
      by_contra hn
      let a' := addPart a (sourcePart q) (Or.inr (sourcePart_source q))
      have ha' := hincrease a (sourcePart q) (Or.inr (sourcePart_source q)) h
      exact hk (cons_counts_le l i _ (hincrease a' _ (Or.inl (basisPart_ordinary b)) ha')
        (hstrict a' _ (Or.inl (basisPart_ordinary b)) (ha' i) hn))
    simp [derivativeCoeff, he]

/-- The terms of the derivative that contain no negative power of a ratio; the others vanish or
cancel. -/
abbrev ValidDerivative (C : Chart) (l : List Photon) (a : L.Cell) (i : Photon) :=
  { k : DerivativeChoice L // ∀ j, ((i :: l).count j : ℤ) ≤ L.degree (derivativeCell a k) C j }

/-- The admissible derivative terms give the entire derivative because all skipped terms vanish. -/
private theorem jetMonomial_derivative_filtered (C : Chart) (l : List Photon) (a : L.Cell)
    (h : ∀ j, (l.count j : ℤ) ≤ L.degree a C j) (d : ℝ) (z : L.GapVars) {r : Times}
    (hr : StrictRatios r) (i : Photon) :
    HasDerivAt (fun x => jetMonomial C l a d z (Function.update r i x))
      (∑ k : ValidDerivative C l a i, (derivativeCoeff C l a i k.val).eval d *
        jetMonomial C (i :: l) (derivativeCell a k.val) d z r) (r i) := by
  have he := sum_nonzero_subtype
    (fun k => ∀ j, ((i :: l).count j : ℤ) ≤ L.degree (derivativeCell a k) C j)
    (fun k => (derivativeCoeff C l a i k).eval d *
      jetMonomial C (i :: l) (derivativeCell a k) d z r)
    (fun k hk => by rw [derivativeCoeff_zero C l a i h k hk, Polynomial.eval_zero, zero_mul])
  rw [he, derivative_sum_eq C l a i d z (strictRatios_inside hr)]
  exact jetMonomial_derivative C l a d z hr i

end DerivativeExpansion

section Iteration

open Filter Set

variable {L : Layout}

/-- A finite expansion with polynomial coefficients and the degree bound for the current jet. -/
structure JetExpansion (L : Layout) (C : Chart) (l : List Photon) where
  Index : Type
  finite : Fintype Index
  cell : Index → L.Cell
  coefficient : Index → Polynomial ℝ
  degree : ∀ k j, (l.count j : ℤ) ≤ L.degree (cell k) C j

/-- The value of the sum. -/
def JetExpansion.eval {C : Chart} {l : List Photon} (E : JetExpansion L C l)
    (d : ℝ) (z : L.GapVars) (r : Times) : ℝ :=
  letI := E.finite
  ∑ k, (E.coefficient k).eval d * jetMonomial C l (E.cell k) d z r

/-- The expansion of the cleared kernel itself. -/
private def JetExpansion.initial (w : L.WickTerm) (C : Chart) : JetExpansion L C [] where
  Index := WickChoice w
  finite := inferInstance
  cell := wickCell w
  coefficient := fun k => Polynomial.C ((2 : ℝ) ^ L.gapCount * wickCoeff w k)
  degree := fun k i => by
    simpa using (L.degree_nonneg_and_even (wickCell w k) C i).1

/-- The expansion after one more derivative in the ratio `i`. -/
def JetExpansion.next {C : Chart} {l : List Photon} (E : JetExpansion L C l) (i : Photon) :
    JetExpansion L C (i :: l) :=
  letI := E.finite
  letI : ∀ k : E.Index, Fintype (ValidDerivative C l (E.cell k) i) := fun _ => inferInstance
  { Index := Σ k : E.Index, ValidDerivative C l (E.cell k) i
    finite := inferInstance
    cell := fun k => derivativeCell (E.cell k.1) k.2.val
    coefficient := fun k => E.coefficient k.1 * derivativeCoeff C l (E.cell k.1) i k.2.val
    degree := fun k => k.2.property }

/-- The value of the next expansion, as a double sum. -/
private theorem JetExpansion.next_eval {C : Chart} {l : List Photon} (E : JetExpansion L C l) (i :
    Photon)
    (d : ℝ) (z : L.GapVars) (r : Times) :
    letI := E.finite
    (E.next i).eval d z r = ∑ k : E.Index, (E.coefficient k).eval d *
      ∑ v : ValidDerivative C l (E.cell k) i, (derivativeCoeff C l (E.cell k) i v.val).eval d *
        jetMonomial C (i :: l) (derivativeCell (E.cell k) v.val) d z r := by
  let fibers (k : E.Index) : Fintype (ValidDerivative C l (E.cell k) i) := inferInstance
  dsimp only [JetExpansion.eval, JetExpansion.next]
  rw [@Fintype.sum_sigma E.Index _ ℝ E.finite fibers _]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Polynomial.eval_mul, mul_assoc]

/-- The next expansion is the derivative of the expansion. -/
theorem JetExpansion.derivative {C : Chart} {l : List Photon} (E : JetExpansion L C l)
    (i : Photon) (d : ℝ) (z : L.GapVars) {r : Times} (hr : StrictRatios r) :
    HasDerivAt (fun x => E.eval d z (Function.update r i x)) ((E.next i).eval d z r) (r i) := by
  rw [E.next_eval]
  exact HasDerivAt.fun_sum (u := @Finset.univ _ E.finite) fun k _ =>
    (jetMonomial_derivative_filtered C l (E.cell k) (E.degree k) d z hr i).const_mul
      ((E.coefficient k).eval d)

/-- Iterating the cell derivative realizes the ordinary derivatives on the open chart. -/
private theorem diff_expansion (w : L.WickTerm) (C : Chart) (l : List Photon) :
    ∃ E : JetExpansion L C l, ∀ d z r, StrictRatios r →
      iteratedPartial l (C.cleared d (fun t => L.kernel w d t z)) r = (E.eval d z r : ℂ) := by
  induction l with
  | nil =>
    refine ⟨JetExpansion.initial w C, ?_⟩
    intro d z r hr
    change C.cleared d (fun t => L.kernel w d t z) r =
      ((∑ q : WickChoice w, (Polynomial.C ((2 : ℝ) ^ L.gapCount * wickCoeff w q)).eval d *
          jetMonomial C [] (wickCell w q) d z r : ℝ) : ℂ)
    rw [kernel_cell_sum w C d z (strictRatios_inside hr)]
    simp only [Polynomial.eval_C, jetMonomial, ratioProduct, List.map_nil, List.prod_nil, div_one]
  | cons i l ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨E.next i, ?_⟩
    intro d z r hr
    have h := (E.derivative i d z hr).ofReal_comp
    have he : (fun x => iteratedPartial l (C.cleared d (fun t =>
        L.kernel w d t z)) (Function.update r i x))
        =ᶠ[𝓝 (r i)] (fun x => (E.eval d z (Function.update r i x) : ℂ)) := by
      filter_upwards [Ioo_mem_nhds (hr i).1 (hr i).2] with x hx
      exact hE d z _ (strictRatios_update hr i hx)
    exact (h.congr_of_eventuallyEq he).deriv

end Iteration

/-- **The derivatives of the cleared kernel**, scaled by the ratios, are finite sums of monomials of
cells of sufficient degree, in every dimension. The coefficients are polynomials in the
dimension. -/
theorem Layout.iteratedPartial_cleared_kernel (L : Layout) (w : L.WickTerm) (C : Chart)
    (l : List Photon) :
    ∃ n : ℕ, ∃ a : Fin n → L.Cell, ∃ b : Fin n → Polynomial ℝ,
      (∀ k i, (l.count i : ℤ) ≤ L.degree (a k) C i) ∧
      ∀ d : ℝ, ∀ z, ∀ r ∈ positiveCube, (∀ i, r i < 1) →
        (∏ i, (r i : ℂ) ^ l.count i) *
            iteratedPartial l (C.cleared d (fun t => L.kernel w d t z)) r =
          ∑ k, (((b k).eval d * L.monomial (a k) C d z r : ℝ) : ℂ) := by
  obtain ⟨E, hE⟩ := diff_expansion w C l
  let n := @Fintype.card E.Index E.finite
  let e : Fin n ≃ E.Index := (@Fintype.equivFin E.Index E.finite).symm
  refine ⟨n, fun k => E.cell (e k), fun k => E.coefficient (e k), fun k => E.degree (e k), ?_⟩
  intro d z r hr hlt
  have hs : StrictRatios r := fun i => ⟨ratio_pos hr i, hlt i⟩
  rw [hE d z r hs]
  have hprod : (∏ i, (r i : ℂ) ^ l.count i) = (ratioProduct l r : ℂ) := by
    rw [ratioProduct_counts]
    push_cast
    rfl
  rw [hprod, ← Complex.ofReal_mul, JetExpansion.eval, Finset.mul_sum]
  rw [@Equiv.sum_comp (Fin n) E.Index ℂ _ E.finite _ e
    (fun k => (((E.coefficient k).eval d * L.monomial (E.cell k) C d z r : ℝ) : ℂ))]
  have hcancel (k : E.Index) :
      ratioProduct l r * ((E.coefficient k).eval d * jetMonomial C l (E.cell k) d z r) =
        (E.coefficient k).eval d * L.monomial (E.cell k) C d z r := by
    rw [jetMonomial]
    calc
      _ = (E.coefficient k).eval d * (L.monomial (E.cell k) C d z r / ratioProduct l r *
          ratioProduct l r) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (ratioProduct_pos l hs).ne']
  simp_rw [hcancel]
  push_cast
  rfl

end

end QED.FourLoop.ProperTime

end
