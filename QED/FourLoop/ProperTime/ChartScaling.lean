/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Degree
public import QED.FourLoop.ProperTime.ChartLogs
public import QED.FourLoop.ProperTime.CauchyBinet

/-!
# Cells and their behaviour under scaling of a ratio

Each parameter of a photon or a gap is a Laurent monomial in the ratios, up to the variables `z`
(`chartWgt_update`). The determinant, the entries of the inverse form and the exponent are finite
sums of products of such parameters (`detRatio_sum`, `pair_sum`, `mean_sum`, `quadratic_sum`), with
one list of slots for each term.
-/

@[expose] public section

open QED.DimReg.DilVal
open scoped Classical Topology

namespace QED.FourLoop.ProperTime

noncomputable section

section ChartWeights

open Filter Set

variable {L : Layout}

/-- Ratios strictly between zero and one lie in the open chart. -/
def StrictRatios (r : Times) : Prop := ∀ i, r i ∈ Ioo (0 : ℝ) 1

/-- Such points lie in the positive cube. -/
theorem strictRatios_inside {r : Times} (hr : StrictRatios r) : r ∈ positiveCube :=
  ⟨⟨fun i => (hr i).1.le, fun i => (hr i).2.le⟩, mem_orth_pos fun i => (hr i).1⟩

/-- Changing one ratio inside the open interval keeps this property. -/
theorem strictRatios_update {r : Times} (hr : StrictRatios r) (i : Photon)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : StrictRatios (Function.update r i x) := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa using hx
  · simpa [Function.update_of_ne hj] using hr j

/-- The parameter of a slot in a chart. -/
def chartWgt (C : Chart) (z : L.GapVars) (r : Times) : L.Slot → ℝ :=
  L.slotWeight (C.times r) (L.gapTimes (C.times r) z)

/-- The parameters are positive. -/
private theorem chartWgt_pos (C : Chart) (z : L.GapVars) {r : Times} (hr : r ∈ positiveCube)
    (v : L.Slot) : 0 < chartWgt C z r v := by
  cases v with
  | inl j => exact times_pos C hr j
  | inr j => exact gapTimes_pos (times_pos C hr) z j

/-- A sum of indicators is a sum over the set. -/
theorem sum_indicator (s : PhotonSet) (f : Photon → ℝ) :
    (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- The part of the logarithm of a slot that does not depend on the ratios. -/
private def slotLogConstant (z : L.GapVars) : L.Slot → ℝ := Sum.elim (fun _ => 0) (fun j => 2 * z j)

/-- The axis log weight has the exponent prescribed by the chart. -/
theorem axis_log_ex (C : Chart) {r : Times} (hr : r ∈ positiveCube) (j : Photon) :
    Real.log (C.times r j) = ∑ i, (L.slotOrder C i (Sum.inl j) : ℝ) * Real.log (r i) := by
  calc
    _ = 2 * (axisSoftLog C r j - axisHardLog C r j) := by linarith [log_times C hr j]
    _ = ∑ i : Photon, 2 * ((if i ∈ softGroups C j then logRatio r i else 0) -
        (if i ∈ hardGroups C j then logRatio r i else 0)) := by
      rw [axisSoftLog, axisHardLog, ← sum_indicator (softGroups C j) (logRatio r),
        ← sum_indicator (hardGroups C j) (logRatio r), ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ C.hard <;> by_cases hj : j ∈ C.group i <;>
        simp [Layout.slotOrder, hardGroups, softGroups, hi, hj, logRatio]

private theorem log_min_one {y : ℝ} (hy : 0 < y) :
    Real.log (min 1 y) = -max 0 (-Real.log y) := by
  by_cases h : 1 ≤ y
  · simp [min_eq_left h, max_eq_left (neg_nonpos.mpr (Real.log_nonneg h))]
  · have hy' := le_of_not_ge h
    simp [min_eq_right hy', max_eq_right (neg_nonneg.mpr (Real.log_nonpos hy.le hy'))]

/-- The gap log weight is the sum of its hard and soft chart exponents and the fibre term. -/
private theorem gap_log_ex (C : Chart) (z : L.GapVars) {r : Times} (hr : r ∈ positiveCube) (j :
    Fin L.gapCount) :
    Real.log (L.gapTimes (C.times r) z j) = 2 * z j +
      ∑ i, (L.slotOrder C i (Sum.inr j) : ℝ) * Real.log (r i) := by
  have hp := gapLength_pos (times_pos C hr) j
  have hm : 0 < min 1 (L.gapLength (C.times r) j) := lt_min zero_lt_one hp
  have hM : 0 < max 1 (L.gapLength (C.times r) j) := zero_lt_one.trans_le (le_max_left _ _)
  have hsum : -(2 * ∑ i ∈ gapHardGroups L C j, logRatio r i) +
      ∑ i ∈ gapSoftGroups L C j, logRatio r i =
      ∑ i, (L.slotOrder C i (Sum.inr j) : ℝ) * Real.log (r i) := by
    rw [← sum_indicator (gapHardGroups L C j) (logRatio r),
      ← sum_indicator (gapSoftGroups L C j) (logRatio r), Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C.hard <;> by_cases hh : j ∈ L.coveredGaps (C.group i) <;>
      by_cases hs : L.active j ⊆ C.group i <;>
      simp [gapHardGroups, gapSoftGroups, Layout.slotOrder, hi, hh, hs, logRatio]
  simp only [Layout.gapTimes, Layout.gapScale]
  rw [Real.log_mul (mul_pos (pow_pos hm _) hM).ne' (Real.exp_pos _).ne',
    Real.log_mul (pow_pos hm _).ne' hM.ne', Real.log_pow, log_min_one hp,
    chart_gap_hard_log C hr j, chart_gap_log C hr j, Real.log_exp, ← hsum]
  push_cast
  ring

private theorem chartWgt_log (C : Chart) (z : L.GapVars) {r : Times} (hr : r ∈ positiveCube)
    (v : L.Slot) : Real.log (chartWgt C z r v) =
      slotLogConstant z v + ∑ i, (L.slotOrder C i v : ℝ) * Real.log (r i) := by
  cases v with
  | inl j => simpa [slotLogConstant, chartWgt, Layout.slotWeight] using axis_log_ex (L := L) C hr j
  | inr j => exact gap_log_ex C z hr j

/-- Each slot is a Laurent monomial in any single ratio when the other ratios are fixed. -/
private theorem chartWgt_update (C : Chart) (z : L.GapVars) {r : Times} (hr : StrictRatios r)
    (i : Photon) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (v : L.Slot) :
    chartWgt C z (Function.update r i x) v = (x / r i) ^ L.slotOrder C i v * chartWgt C z r v := by
  have hri := strictRatios_inside hr
  have hxi := strictRatios_inside (strictRatios_update hr i hx)
  have hp := div_pos hx.1 (hr i).1
  have hpos := chartWgt_pos C z hri v
  apply Real.log_injOn_pos (chartWgt_pos C z hxi v) (mul_pos (zpow_pos hp _) hpos)
  rw [Real.log_mul (zpow_pos hp _).ne' hpos.ne', Real.log_zpow, Real.log_div hx.1.ne' (hr i).1.ne',
    chartWgt_log C z hxi, chartWgt_log C z hri]
  have hsum : (∑ k, (L.slotOrder C k v : ℝ) * Real.log (Function.update r i x k)) -
      (∑ k, (L.slotOrder C k v : ℝ) * Real.log (r k)) =
      (L.slotOrder C i v : ℝ) * (Real.log x - Real.log (r i)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [Function.update_self, mul_sub]
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  linarith

end ChartWeights

section CellSums

open Matrix

variable {L : Layout}

/-- Four slots with linearly independent vectors. -/
abbrev BasisIndex (L : Layout) :=
  {J : Photon → L.Slot // (Matrix.of (L.slotVec ∘ J) : Matrix Photon Photon ℝ).det ≠ 0}

/-- Three slots that complete each of two gaps to a basis. -/
abbrev PairIndex (L : Layout) (j k : Fin L.gapCount) :=
  {J : Fin 3 → L.Slot // L.minor J j * L.minor J k ≠ 0}

/-- The terms of the mean momentum of a gap: a second gap and three slots. -/
abbrev MeanIndex (L : Layout) (j : Fin L.gapCount) := Σ k : Fin L.gapCount, PairIndex L j k

/-- The terms of the exponent: two gaps and three slots. -/
abbrev SourceIndex (L : Layout) := Σ j : Fin L.gapCount, MeanIndex L j

/-- The list of the four slots. -/
def basisPart (j : BasisIndex L) : List L.Slot := List.ofFn j.val

/-- The list of the slots of a term of the mean momentum. -/
def meanPart {j : Fin L.gapCount} (q : MeanIndex L j) : List L.Slot :=
  Sum.inr q.1 :: List.ofFn q.2.val

/-- The list of the slots of a term of the exponent. -/
def sourcePart (q : SourceIndex L) : List L.Slot := Sum.inr q.1 :: meanPart q.2

/-- A basis gives a factor of the first kind. -/
theorem basisPart_ordinary (j : BasisIndex L) : L.IsBasisPart (basisPart j) :=
  ⟨j.val, rfl, j.property⟩

/-- A term of the mean momentum gives a factor of the first kind. -/
theorem meanPart_ordinary {j : Fin L.gapCount} (q : MeanIndex L j) :
    L.IsBasisPart (meanPart q) :=
  ⟨Fin.cons (Sum.inr q.1) q.2.val, (completion_slots q.2.val q.1).symm,
    minor_completion q.2.val q.1 (right_ne_zero_of_mul q.2.property)⟩

/-- A term of the exponent gives a factor of the second kind. -/
theorem sourcePart_source (q : SourceIndex L) : L.IsSourcePart (sourcePart q) :=
  ⟨q.1, q.2.1, q.2.2.val, q.2.2.property, rfl⟩

/-- The coefficient of a term of the determinant. -/
def basisCoeff (j : BasisIndex L) : ℝ :=
  (Matrix.of (L.slotVec ∘ j.val) : Matrix Photon Photon ℝ).det ^ 2 / 24

/-- The coefficient of a term of the inverse form. -/
def pairCoeff {j k : Fin L.gapCount} (q : PairIndex L j k) : ℝ :=
  L.minor q.val j * L.minor q.val k / 6

/-- The coefficient of a term of the mean momentum. -/
def meanCoeff {j : Fin L.gapCount} (q : MeanIndex L j) : ℝ := pairCoeff q.2

/-- The coefficient of a term of the exponent. -/
def sourceCoeff (q : SourceIndex L) : ℝ := meanCoeff q.2

/-- Sum over a subtype when the omitted summands vanish. -/
theorem sum_nonzero_subtype {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (h : ∀ a, ¬ p a → f a = 0) :
    (∑ a : {a // p a}, f a.val) = ∑ a, f a := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f]
  apply Finset.sum_filter_of_ne
  intro a _ ha
  by_contra hp
  exact ha (h a hp)

/-- The four-dimensional Gram determinant is a weighted sum of square basis minors. -/
private theorem determinant_basis_sum (L : Layout) (t : Times) (u : L.GapVars) :
    (L.gram t u).det =
      ∑ q : BasisIndex L, basisCoeff q * ((basisPart q).map (L.slotWeight t u)).prod := by
  let X : Matrix Photon L.Slot ℝ := Matrix.of fun i a => L.slotVec a i
  let Y : Matrix L.Slot Photon ℝ := Matrix.of fun a i => L.slotWeight t u a * L.slotVec a i
  let detRows (J : Photon → L.Slot) := (Matrix.of (L.slotVec ∘ J) : Matrix Photon Photon ℝ).det
  have hA : L.gram t u = X * Y := by
    ext i j
    simp only [Layout.gram, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Matrix.of_apply, X, Y]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hcard : (Fintype.card (Equiv.Perm Photon) : ℝ) = 24 := by
    norm_num [Photon, Fintype.card_perm, Nat.factorial]
  have hsum : 24 * (L.gram t u).det = ∑ J : Photon → L.Slot, detRows J ^ 2 * ∏ i,
      L.slotWeight t u (J i) := by
    rw [hA, ← hcard, det_mul_all_maps]
    apply Finset.sum_congr rfl
    intro J _
    have hX : (X.submatrix id J).det = detRows J :=
      Matrix.det_transpose (Matrix.of (L.slotVec ∘ J))
    have hY : (Y.submatrix J id).det = (∏ i, L.slotWeight t u (J i)) * detRows J :=
      Matrix.det_mul_column (fun i => L.slotWeight t u (J i)) (Matrix.of (L.slotVec ∘ J))
    rw [hX, hY]
    ring
  calc
    (L.gram t u).det = (∑ J : Photon → L.Slot, detRows J ^ 2 * ∏ i, L.slotWeight t u (J i)) / 24 :=
        by
      rw [← hsum]
      ring
    _ = ∑ J : Photon → L.Slot, (detRows J ^ 2 / 24) * ((List.ofFn J).map (L.slotWeight t u)).prod :=
        by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro J _
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
      ring
    _ = _ := by
      symm
      exact sum_nonzero_subtype (fun J => detRows J ≠ 0)
        (fun J => (detRows J ^ 2 / 24) * ((List.ofFn J).map (L.slotWeight t u)).prod)
        (fun J h => by simp [not_not.mp h])

/-- The product of the parameters of a list of slots, divided by the determinant. -/
def partValue (L : Layout) (t : Times) (u : L.GapVars) (v : List L.Slot) : ℝ :=
  (v.map (L.slotWeight t u)).prod / (L.gram t u).det

/-- Each pair covariance is a sum of triple factors, retaining only nonzero minors. -/
theorem pair_sum (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) (j k : Fin L.gapCount) :
    L.invForm t u (L.gapVec j) (L.gapVec k) =
      ∑ q : PairIndex L j k, pairCoeff q * partValue L t u (List.ofFn q.val) := by
  have hA := (layout_matrix_posDef L ht hu).det_pos.ne'
  have hsum := L.six_mul_det_mul_invForm ht hu j k
  let c (J : Fin 3 → L.Slot) := L.minor J j * L.minor J k
  calc
    _ = (∑ J : Fin 3 → L.Slot, (∏ i, L.slotWeight t u (J i)) * L.minor J j * L.minor J k) /
        (6 * (L.gram t u).det) := by rw [← hsum]; field_simp
    _ = ∑ J : Fin 3 → L.Slot, (c J / 6) * partValue L t u (List.ofFn J) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro J _
      simp only [c, partValue, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
      ring
    _ = _ := by
      symm
      exact sum_nonzero_subtype (fun J => c J ≠ 0)
        (fun J => (c J / 6) * partValue L t u (List.ofFn J))
        (fun J h => by simp [not_not.mp h])

/-- Contracting one argument against the source adds one gap weight and completes the basis. -/
theorem mean_sum (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) (j : Fin L.gapCount) :
    L.invForm t u (L.gapVec j) (L.source u) = ∑ q : MeanIndex L j, meanCoeff q *
        partValue L t u (meanPart q) := by
  rw [Fintype.sum_sigma' (fun k (q : PairIndex L j k) =>
    meanCoeff ⟨k, q⟩ * partValue L t u (meanPart ⟨k, q⟩))]
  conv_lhs => unfold Layout.invForm Layout.source
  simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  change (∑ k, u k * L.invForm t u (L.gapVec j) (L.gapVec k)) = _
  apply Finset.sum_congr rfl
  intro k _
  rw [pair_sum L ht hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [meanCoeff, meanPart, partValue, Layout.slotWeight, Sum.elim_inr, List.map_cons,
      List.prod_cons]
  ring

/-- Contracting both arguments against the source gives the quadratic form expansion. -/
theorem quadratic_sum (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) :
    L.exponent t u = ∑ q : SourceIndex L, sourceCoeff q * partValue L t u (sourcePart q) := by
  rw [Fintype.sum_sigma' (fun j (q : MeanIndex L j) =>
    sourceCoeff ⟨j, q⟩ * partValue L t u (sourcePart ⟨j, q⟩))]
  change (∑ j, u j • L.gapVec j) ⬝ᵥ ((L.gram t u)⁻¹.mulVec (L.source u)) = _
  rw [sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change u j * L.invForm t u (L.gapVec j) (L.source u) = _
  rw [mean_sum L ht hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [sourceCoeff, sourcePart, partValue, Layout.slotWeight, Sum.elim_inr, List.map_cons,
      List.prod_cons]
  ring

end CellSums

section CellNormalization

variable {L : Layout}

/-- The power of the ratio `i` in the product of the photon parameters. -/
def axisDegree (L : Layout) (C : Chart) (i : Photon) : ℤ := ∑ j, L.slotOrder C i (Sum.inl j)

/-- The power of the ratio `i` in a list of slots, divided by the product of the photon parameters.
-/
def partDegree (C : Chart) (i : Photon) (v : List L.Slot) : ℤ :=
  listSum (L.slotOrder C i) v - axisDegree L C i

/-- The cell with one more factor. -/
def addPart (a : L.Cell) (v : List L.Slot) (hv : L.IsBasisPart v ∨ L.IsSourcePart v) : L.Cell :=
  { a with
    extra := v :: a.extra
    extra_spec := fun s hs => (List.mem_cons.mp hs).elim (fun he => he.symm ▸ hv) (a.extra_spec s) }

/-- Adding a part adds its exponent relative to the axis product. -/
theorem degree_addPart (a : L.Cell) (v : List L.Slot) (hv : L.IsBasisPart v ∨ L.IsSourcePart v)
    (C : Chart) (i : Photon) : L.degree (addPart a v hv) C i = L.degree a C i + partDegree C i v :=
        by
  simp only [Layout.degree, Layout.parts, addPart, List.flatten_append, List.flatten_cons,
    List.length_append, List.length_cons, axisDegree, partDegree, listSum, List.map_append,
        List.sum_append]
  push_cast
  ring

/-- Degrees are nonnegative even when the cell has arbitrarily many copies of a part. -/
theorem partDegree_nonneg (C : Chart) (i : Photon) (v : List L.Slot)
    (hv : L.IsBasisPart v ∨ L.IsSourcePart v) : 0 ≤ partDegree C i v := by
  let a : L.Cell :=
    { pairCount := 0
      ends := ⟨fun k => Fin.elim0 k.1, fun {x} => Fin.elim0 x.1⟩
      triple := Fin.elim0
      minor_ne_zero := fun k => Fin.elim0 k
      extra := []
      extra_spec := by simp }
  have hdeg (b : L.Cell) : 0 ≤ L.degree b C i :=
    (L.degree_nonneg_and_even b C i).1
  have hrepeat (n : ℕ) : ∃ b : L.Cell,
      L.degree b C i = L.degree a C i + (n : ℤ) * partDegree C i v := by
    induction n with
    | zero => exact ⟨a, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      use addPart b v hv
      rw [degree_addPart, hb, Nat.cast_succ]
      ring
  by_contra! hn
  let N := (L.degree a C i).toNat + 1
  have hN : (N : ℤ) = L.degree a C i + 1 := by simp [N, Int.toNat_of_nonneg (hdeg a)]
  obtain ⟨b, hb⟩ := hrepeat N
  have hmul := mul_le_mul_of_nonneg_left (show partDegree C i v ≤ -1 by omega)
    (show 0 ≤ (N : ℤ) by positivity)
  have h := hdeg b
  rw [hb, hN] at h
  rw [hN, mul_neg_one] at hmul
  omega

/-- The product of the photon parameters in a chart. -/
def chartT (C : Chart) (r : Times) : ℝ := ∏ j, C.times r j

/-- The determinant of the Gaussian form in a chart. -/
def chartDet (L : Layout) (C : Chart) (z : L.GapVars) (r : Times) : ℝ :=
  (L.gram (C.times r) (L.gapTimes (C.times r) z)).det

/-- The determinant divided by the product of the photon parameters, in a chart. -/
def detRatio (L : Layout) (C : Chart) (z : L.GapVars) (r : Times) : ℝ :=
  chartDet L C z r / chartT C r

/-- The exponent in a chart. -/
def chartQ (L : Layout) (C : Chart) (z : L.GapVars) (r : Times) : ℝ :=
  L.exponent (C.times r) (L.gapTimes (C.times r) z)

/-- The product of the photon parameters is positive. -/
theorem chartT_pos (C : Chart) {r : Times} (hr : r ∈ positiveCube) :
    0 < chartT C r := Finset.prod_pos fun j _ => times_pos C hr j

/-- The determinant is positive. -/
theorem chartDet_pos (L : Layout) (C : Chart) (z : L.GapVars) {r : Times}
    (hr : r ∈ positiveCube) : 0 < chartDet L C z r :=
  (layout_matrix_posDef L (mem_orth_pos (times_pos C hr))
    (mem_orth_pos fun j => gapTimes_pos (times_pos C hr) z j)).det_pos

/-- The normalized determinant is positive. -/
theorem detRatio_pos (L : Layout) (C : Chart) (z : L.GapVars) {r : Times}
    (hr : r ∈ positiveCube) : 0 < detRatio L C z r :=
  div_pos (chartDet_pos L C z hr) (chartT_pos C hr)

/-- The product of the parameters of a list of slots, divided by the product of the photon
parameters. -/
def normalizedPart (C : Chart) (z : L.GapVars) (v : List L.Slot) (r : Times) : ℝ :=
  (v.map (chartWgt C z r)).prod / chartT C r

/-- `partValue` in a chart. -/
def chartPart (C : Chart) (z : L.GapVars) (v : List L.Slot) (r : Times) : ℝ :=
  partValue L (C.times r) (L.gapTimes (C.times r) z) v

/-- The two normalizations differ by `detRatio`. -/
theorem normalizedPart_eq (C : Chart) (z : L.GapVars) (v : List L.Slot) {r : Times}
    (hr : r ∈ positiveCube) : normalizedPart C z v r = detRatio L C z r * chartPart C z v r := by
  have hU : (L.gram (C.times r) (L.gapTimes (C.times r) z)).det ≠ 0 :=
    (chartDet_pos L C z hr).ne'
  unfold normalizedPart detRatio chartPart partValue chartWgt chartDet
  field_simp [hU]

/-- The axis-normalized determinant is the sum of the axis-normalized basis products. -/
theorem detRatio_sum (L : Layout) (C : Chart) (z : L.GapVars) (r : Times) :
    detRatio L C z r = ∑ b : BasisIndex L, basisCoeff b * normalizedPart C z (basisPart b) r := by
  unfold detRatio chartDet
  rw [determinant_basis_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  unfold normalizedPart chartWgt
  ring

/-- The exponent times `detRatio`, as a finite sum. -/
def sourceNumerator (L : Layout) (C : Chart) (z : L.GapVars) (r : Times) : ℝ :=
  ∑ q : SourceIndex L, sourceCoeff q * normalizedPart C z (sourcePart q) r

/-- The source numerator over the normalized determinant is the quadratic form. -/
theorem sourceNumerator_eq (L : Layout) (C : Chart) (z : L.GapVars) {r : Times}
    (hr : r ∈ positiveCube) :
    sourceNumerator L C z r = detRatio L C z r * chartQ L C z r := by
  unfold chartQ
  rw [quadratic_sum L (mem_orth_pos (times_pos C hr))
    (mem_orth_pos fun j => gapTimes_pos (times_pos C hr) z j), Finset.mul_sum]
  unfold sourceNumerator
  apply Finset.sum_congr rfl
  intro q _
  rw [normalizedPart_eq C z _ hr]
  unfold chartPart
  ring

/-- The powers of the ratios, not hard, in the weight of a chart. -/
def softClear (C : Chart) (r : Times) : ℝ := ∏ i ∈ C.hardᶜ, r i ^ 4

/-- The prefactor of a monomial in a chart, without the determinant. -/
def clearedPrefactor (L : Layout) (C : Chart) (z : L.GapVars) (r : Times) : ℝ :=
  softClear C r * (∏ j, L.gapTimes (C.times r) z j) / chartT C r

/-- The numerator of the monomial of a cell: a Laurent monomial in the ratios. -/
def cellNumerator (C : Chart) (a : L.Cell) (z : L.GapVars) (r : Times) : ℝ :=
  clearedPrefactor L C z r * ((L.parts a).map (fun v => normalizedPart C z v r)).prod

/-- The power of the normalized determinant in the monomial of a cell. -/
def cellPower (a : L.Cell) (d : ℝ) : ℝ := -d / 2 - (L.parts a).length

/-- A constant denominator comes out of a product over a list. -/
private theorem list_prod_div_length {α : Type*} (f : α → ℝ) (xs : List α) (y : ℝ) :
    (xs.map (fun x => f x / y)).prod = (xs.map f).prod / y ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih, pow_succ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Isolate the Laurent numerator and collect all powers of the normalized determinant. -/
theorem monomial_normalized (C : Chart) (a : L.Cell) (d : ℝ) (z : L.GapVars) {r : Times}
    (hr : r ∈ positiveCube) :
    L.monomial a C d z r =
      cellNumerator C a z r * detRatio L C z r ^ cellPower a d * Real.exp (-chartQ L C z r) := by
  have hp := detRatio_pos L C z hr
  have hpart (v : List L.Slot) :
      ((v.map (L.slotWeight (C.times r) (L.gapTimes (C.times r) z))).prod / chartDet L C z r) =
        normalizedPart C z v r / detRatio L C z r := by
    rw [normalizedPart_eq C z v hr, mul_div_cancel_left₀ _ hp.ne']
    rfl
  change clearedPrefactor L C z r * detRatio L C z r ^ (-d / 2) *
    Real.exp (-chartQ L C z r) * ((L.parts a).map (fun v =>
      (v.map (chartWgt C z r)).prod / chartDet L C z r)).prod = _
  simp_rw [chartWgt, hpart, list_prod_div_length, cellNumerator, cellPower,
    Real.rpow_sub_natCast hp.ne']
  ring

/-- Adding a part multiplies a monomial by that part's determinant-normalized value. -/
theorem monomial_addPart (C : Chart) (a : L.Cell) (d : ℝ) (z : L.GapVars) (r : Times)
    (v : List L.Slot) (hv : L.IsBasisPart v ∨ L.IsSourcePart v) :
    L.monomial (addPart a v hv) C d z r = L.monomial a C d z r * chartPart C z v r := by
  simp only [Layout.monomial, Layout.parts, addPart, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons, chartPart, partValue]
  ring

end CellNormalization

section LaurentFactors

open Filter Set

variable {L : Layout}

/-- Coordinate scaling with integer exponent, restricted to the open ratio interval. -/
def ScalesAs (r : Times) (i : Photon) (e : ℤ) (f : Times → ℝ) : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) 1, f (Function.update r i x) = (x / r i) ^ e * f r

variable {r : Times} {i : Photon}

/-- Degrees add under products. -/
theorem ScalesAs.mul (hr : StrictRatios r) {e₁ e₂ : ℤ} {f₁ f₂ : Times → ℝ}
    (h₁ : ScalesAs r i e₁ f₁) (h₂ : ScalesAs r i e₂ f₂) :
    ScalesAs r i (e₁ + e₂) (fun y => f₁ y * f₂ y) := by
  intro x hx
  simp only [h₁ x hx, h₂ x hx, zpow_add₀ (div_pos hx.1 (hr i).1).ne']
  ring

/-- Degrees subtract under quotients. -/
theorem ScalesAs.div (hr : StrictRatios r) {e₁ e₂ : ℤ} {f₁ f₂ : Times → ℝ}
    (h₁ : ScalesAs r i e₁ f₁) (h₂ : ScalesAs r i e₂ f₂) :
    ScalesAs r i (e₁ - e₂) (fun y => f₁ y / f₂ y) := by
  intro x hx
  simp only [h₁ x hx, h₂ x hx, zpow_sub₀ (div_pos hx.1 (hr i).1).ne', mul_div_mul_comm]

/-- Degrees add under finite products. -/
private theorem ScalesAs.finset_prod {α : Type*} (hr : StrictRatios r) (s : Finset α)
    (e : α → ℤ) (f : α → Times → ℝ) (h : ∀ a ∈ s, ScalesAs r i (e a) (f a)) :
    ScalesAs r i (∑ a ∈ s, e a) (fun y => ∏ a ∈ s, f a y) := by
  induction s using Finset.induction_on with
  | empty => simp [ScalesAs]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul hr
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Degrees add under products over a list. -/
private theorem ScalesAs.list_prod {α : Type*} (hr : StrictRatios r) (s : List α)
    (e : α → ℤ) (f : α → Times → ℝ) (h : ∀ a ∈ s, ScalesAs r i (e a) (f a)) :
    ScalesAs r i (listSum e s) (fun y => (s.map (fun a => f a y)).prod) := by
  induction s with
  | nil => simp [ScalesAs, listSum]
  | cons a s ih =>
    simp only [listSum, List.map_cons, List.sum_cons, List.prod_cons]
    exact (h a (List.mem_cons_self ..)).mul hr (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The derivative of a homogeneous function in its ratio. -/
theorem ScalesAs.derivative (hr : StrictRatios r) {e : ℤ} {f : Times → ℝ}
    (h : ScalesAs r i e f) :
    HasDerivAt (fun x => f (Function.update r i x)) ((e : ℝ) * f r / r i) (r i) := by
  have hp := (hr i).1.ne'
  have hd := (hasDerivAt_id' (r i)).div_const (r i)
  have hz := ((hasDerivAt_zpow e (r i / r i) (Or.inl (div_ne_zero hp hp))).comp
    (h := fun x : ℝ => x / r i) (r i) hd).mul_const (f r)
  have hmodel : HasDerivAt (fun x : ℝ => (x / r i) ^ e * f r) ((e : ℝ) * f r / r i) (r i) := by
    change HasDerivAt (fun x : ℝ => (x / r i) ^ e * f r)
      (((e : ℝ) * (r i / r i) ^ (e - 1)) * (1 / r i) * f r) (r i) at hz
    rw [div_self hp, one_zpow, mul_one] at hz
    convert hz using 1
    ring
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (hr i).1 (hr i).2] with x hx using h x hx

private theorem coordinate_power_scales (hr : StrictRatios r) (i j : Photon) (n : ℕ) :
    ScalesAs r i (if j = i then (n : ℤ) else 0) (fun y => y j ^ n) := by
  intro x _hx
  change (Function.update r i x j) ^ n = (x / r i) ^ (if j = i then (n : ℤ) else 0) * r j ^ n
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, ite_eq_left rfl, zpow_natCast, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ (hr i).1.ne')]
  · simp [hj]

private theorem chartT_scales (L : Layout) (C : Chart) (z : L.GapVars) (hr : StrictRatios r) (i :
    Photon) :
    ScalesAs r i (axisDegree L C i) (chartT C) :=
  ScalesAs.finset_prod hr Finset.univ (fun j => L.slotOrder C i (Sum.inl j)) (fun j y =>
      C.times y j)
    fun j _ _ hx => chartWgt_update C z hr i hx (Sum.inl j)

/-- A normalized list of slots is homogeneous of degree `partDegree`. -/
theorem normalizedPart_scales (C : Chart) (z : L.GapVars) (v : List L.Slot)
    (hr : StrictRatios r) (i : Photon) :
    ScalesAs r i (partDegree C i v) (normalizedPart C z v) := by
  exact (ScalesAs.list_prod hr v (L.slotOrder C i) (fun a y => chartWgt C z y a)
    (fun a _ _ hx => chartWgt_update C z hr i hx a)).div hr (chartT_scales L C z hr i)

private theorem softClear_scales (C : Chart) (hr : StrictRatios r) (i : Photon) :
    ScalesAs r i (if i ∈ C.hard then 0 else 4) (softClear C) := by
  have h := ScalesAs.finset_prod hr C.hardᶜ (fun j => if j = i then (4 : ℤ) else 0)
    (fun j y => y j ^ 4) (fun j _ => coordinate_power_scales hr i j 4)
  change ScalesAs r i _ (fun y => ∏ j ∈ C.hardᶜ, y j ^ (4 : ℕ))
  simpa [Finset.sum_ite_eq', Finset.mem_compl] using h

private theorem listSum_sub_int {α : Type*} (e : α → ℤ) (s : List α) (c : ℤ) :
    listSum (fun a => e a - c) s = listSum e s - (s.length : ℤ) * c := by
  induction s with
  | nil => simp [listSum]
  | cons a s ih =>
    change e a - c + listSum (fun a => e a - c) s = e a + listSum e s - (↑(s.length + 1)) * c
    rw [ih, Nat.cast_succ]
    ring

/-- The Laurent numerator has exactly the coordinate exponents in `Layout.degree`. -/
theorem cellNumerator_scales (C : Chart) (z : L.GapVars) (a : L.Cell)
    (hr : StrictRatios r) (i : Photon) : ScalesAs r i (L.degree a C i) (cellNumerator C a z) := by
  have hu := ScalesAs.finset_prod hr Finset.univ (fun j => L.slotOrder C i (Sum.inr j))
    (fun j y => L.gapTimes (C.times y) z j) (fun j _ _ hx =>
        chartWgt_update C z hr i hx (Sum.inr j))
  have hp := ScalesAs.list_prod hr (L.parts a) (partDegree C i) (fun v => normalizedPart C z v)
    (fun v _ => normalizedPart_scales C z v hr i)
  have h := (((softClear_scales C hr i).mul hr hu).div hr (chartT_scales L C z hr i)).mul hr hp
  have he : (if i ∈ C.hard then 0 else 4) + (∑ j, L.slotOrder C i (Sum.inr j)) -
      axisDegree L C i + listSum (partDegree C i) (L.parts a) = L.degree a C i := by
    change _ + listSum (fun v => listSum (L.slotOrder C i) v - axisDegree L C i) (L.parts a) =
      (if i ∈ C.hard then 0 else 4) + (∑ j, L.slotOrder C i (Sum.inr j)) +
      listSum (L.slotOrder C i) (L.parts a).flatten - ((L.parts a).length + 1 : ℤ) *
          axisDegree L C i
    rw [listSum_sub_int, ← listSum_flatten]
    ring
  exact he ▸ h

/-- The product of the ratios of a list. -/
def ratioProduct (l : List Photon) (r : Times) : ℝ := (l.map r).prod

/-- One more factor in the product of ratios. -/
theorem ratioProduct_cons (i : Photon) (l : List Photon) (r : Times) :
    ratioProduct (i :: l) r = r i * ratioProduct l r := rfl

/-- The product of the ratios of a list, by multiplicity. -/
theorem ratioProduct_counts (l : List Photon) (r : Times) :
    ratioProduct l r = ∏ j, r j ^ l.count j := by
  rw [ratioProduct, Finset.prod_list_map_count]
  exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
    rw [List.count_eq_zero_of_not_mem (fun h => hj (List.mem_toFinset.mpr h)), pow_zero]

/-- The product of the ratios is positive. -/
theorem ratioProduct_pos (l : List Photon) (hr : StrictRatios r) :
    0 < ratioProduct l r := by
  rw [ratioProduct_counts]
  exact Finset.prod_pos fun j _ => pow_pos (hr j).1 _

/-- The product of the ratios of a list is homogeneous. -/
theorem ratioProduct_scales (l : List Photon) (hr : StrictRatios r) (i : Photon) :
    ScalesAs r i (l.count i) (ratioProduct l) := by
  have he : listSum (fun j : Photon => if j = i then (1 : ℤ) else 0) l = (l.count i : ℤ) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change (if j = i then (1 : ℤ) else 0) +
        listSum (fun j : Photon => if j = i then (1 : ℤ) else 0) l = _
      rw [ih, List.count_cons]
      by_cases hj : j = i
      · subst j
        simp [add_comm]
      · simp [hj]
  have h := ScalesAs.list_prod hr l (fun j => if j = i then (1 : ℤ) else 0) (fun j y => y j)
    (fun j _ => by simpa only [pow_one, Nat.cast_one] using coordinate_power_scales hr i j 1)
  exact he ▸ h

end LaurentFactors

end

end QED.FourLoop.ProperTime

end
