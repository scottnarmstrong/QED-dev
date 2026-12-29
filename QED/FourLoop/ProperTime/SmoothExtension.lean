/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Degree
public import QED.FourLoop.ProperTime.ChartLogs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The cells extend smoothly to the closed cube

In a chart the matrix of the Gaussian form, divided by the photon parameters, has entries that are
polynomials in the ratios, and its determinant is positive on the closed cube. So the monomial of a
cell has a smooth extension (`Layout.extendedMonomial`) to a neighbourhood of the closed cube,
jointly in the ratios and the variables of the gaps.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Filter Topology Set
open scoped ContDiff Matrix.Norms.Elementwise

namespace QED.FourLoop.ProperTime

noncomputable section

/-- The strictly open cube, with both inequalities strict in each coordinate. -/
def openCube : Set Times := univ.pi fun _ => Ioo (0 : ℝ) 1

/-- The strictly open cube is open. -/
theorem isOpen_openCube : IsOpen openCube :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- The open cube is dense in the closed cube. -/
theorem closure_openCube : closure openCube = cube := by
  rw [openCube, closure_pi_set]
  simp_rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  ext r
  simp only [Set.mem_pi, mem_univ, forall_const, mem_Icc, cube, Pi.le_def, Pi.zero_apply,
      Pi.one_apply]
  exact forall_and

/-- Points in the open cube meet the positive-coordinate hypotheses on chart expressions. -/
theorem openCube_inside {r : Times} (hr : r ∈ openCube) : r ∈ positiveCube := by
  have h (i : Photon) : r i ∈ Ioo (0 : ℝ) 1 := hr i (mem_univ i)
  exact ⟨⟨fun i => (h i).1.le, fun i => (h i).2.le⟩, mem_orth.mpr fun i => (h i).1⟩

namespace Layout

variable {L : Layout}

/-- A ratio product reduces when its indexing set grows. -/
private theorem ratios_antitone {r : Times} (hr : r ∈ positiveCube) {s t : PhotonSet} (hst :
    s ⊆ t) :
    ∏ i ∈ t, r i ≤ ∏ i ∈ s, r i :=
  Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun i _ => hr.1.1 i) (fun i _ _ => hr.1.2 i)

/-- The integer exponent of a photon length before squaring it. -/
def halfExp (C : Chart) (k i : Photon) : ℤ :=
  if k ∈ C.group i then if i ∈ C.hard then 1 else -1 else 0

/-- The product of integer powers of the ratios. -/
private def ratioProduct (r : Times) (e : Photon → ℤ) : ℝ := ∏ i, r i ^ e i

/-- Positive ratios give a positive product for any integer exponents. -/
private theorem ratioProduct_pos {r : Times} (hr : r ∈ positiveCube) (e : Photon → ℤ) :
    0 < ratioProduct r e := Finset.prod_pos fun i _ => zpow_pos (mem_orth.mp hr.2 i) _

/-- The chart photon length is a single Laurent monomial throughout the positive cube. -/
private theorem sqrt_time_eq (C : Chart) {r : Times} (hr : r ∈ positiveCube) (k : Photon) :
    Real.sqrt (C.times r k) = ratioProduct r (halfExp C k) := by
  have h (i : Photon) : (if k ∈ C.group i then if i ∈ C.hard then r i else (r i)⁻¹ else 1) =
      r i ^ halfExp C k i := by
    by_cases hi : i ∈ C.hard <;> by_cases hk : k ∈ C.group i <;> simp [halfExp, hi, hk]
  simp only [Chart.times, h]
  exact Real.sqrt_sq (ratioProduct_pos hr _).le

/-- Disjoint hard and soft groups identify the two factors of a photon length. -/
private theorem axis_min_max (C : Chart) {r : Times} (hr : r ∈ positiveCube) (k : Photon) :
    min 1 (Real.sqrt (C.times r k)) = ∏ i ∈ hardGroups C k, r i ∧
    max 1 (Real.sqrt (C.times r k)) = (∏ i ∈ softGroups C k, r i)⁻¹ := by
  have hs : Real.sqrt (C.times r k) =
      (∏ i ∈ hardGroups C k, r i) * (∏ i ∈ softGroups C k, r i)⁻¹ := by
    rw [sqrt_time_eq C hr, ratioProduct, hardGroups, softGroups, Finset.prod_filter,
      Finset.prod_filter, ← Finset.prod_inv_distrib, ← Fintype.prod_ite_mem C.hard,
      ← Fintype.prod_ite_mem C.hardᶜ, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ C.hard <;> by_cases hk : k ∈ C.group i <;> simp [halfExp, hi, hk]
  by_cases hh : (hardGroups C k).Nonempty
  · obtain ⟨i, hi, hik⟩ := hh.imp fun i hi => Finset.mem_filter.mp hi
    have he : softGroups C k = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hpk⟩ := Finset.mem_filter.mp hp
      exact Finset.disjoint_left.mp (C.disjoint i hi p (Finset.mem_compl.mp hp)) hik hpk
    have hle : ∏ j ∈ hardGroups C k, r j ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => hr.1.1 j) (fun j _ => hr.1.2 j)
    simp [hs, he, min_eq_right hle, max_eq_left hle]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hh
    have hle : ∏ j ∈ softGroups C k, r j ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => hr.1.1 j) (fun j _ => hr.1.2 j)
    have hp : 0 < ∏ j ∈ softGroups C k, r j :=
      Finset.prod_pos fun j _ => mem_orth.mp hr.2 j
    have hle' : 1 ≤ (∏ j ∈ softGroups C k, r j)⁻¹ := (one_le_inv₀ hp).mpr hle
    simp [hs, he, min_eq_left hle', max_eq_right hle']

/-- The minimum active length gives the hard and soft ratio products for a gap. -/
private theorem gap_min_max (C : Chart) {r : Times} (hr : r ∈ positiveCube) (j : Fin L.gapCount) :
    min 1 (L.gapLength (C.times r) j) = ∏ i ∈ gapHardGroups L C j, r i ∧
    max 1 (L.gapLength (C.times r) j) = (∏ i ∈ gapSoftGroups L C j, r i)⁻¹ := by
  obtain ⟨k, hk, he, hmin⟩ := Layout.exists_gapLength_eq_sqrt (t := C.times r) j
  rw [he]
  constructor
  · obtain ⟨p, hp, hpeq⟩ := exists_hardGroups_eq C j
    have hle := min_le_min_left 1 (hmin p hp)
    rw [(axis_min_max C hr p).1, hpeq] at hle
    refine le_antisymm hle ?_
    rw [(axis_min_max C hr k).1]
    apply ratios_antitone hr
    intro i hi
    obtain ⟨hi, hik⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, Layout.mem_coveredGaps_iff.mpr ⟨k, hk, hik⟩⟩
  · obtain ⟨p, hp, hpeq⟩ := exists_softGroups_eq C j
    have hle := max_le_max_left 1 (hmin p hp)
    rw [(axis_min_max C hr p).2, hpeq] at hle
    refine le_antisymm hle ?_
    rw [(axis_min_max C hr k).2]
    apply inv_anti₀ (Finset.prod_pos fun i _ => mem_orth.mp hr.2 i)
    apply ratios_antitone hr
    intro i hi
    obtain ⟨hi, hsub⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, hsub hk⟩

/-- Each chart time is the monomial with the exponent assigned to its axis slot. -/
private theorem time_eq_ratioProduct (C : Chart) {r : Times} (hr : r ∈ positiveCube) (k : Photon) :
    C.times r k = ratioProduct r (fun i => L.slotOrder C i (.inl k)) := by
  have hs : (Real.sqrt (C.times r k)) ^ 2 = C.times r k :=
    Real.sq_sqrt (by unfold Chart.times; positivity)
  rw [← hs, sqrt_time_eq C hr, ratioProduct, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ C.hard <;> by_cases hk : k ∈ C.group i <;>
    simp [Layout.slotOrder, halfExp, hi, hk, inv_pow]

/-- Gap weights have the assigned exponents times the log-fibre coefficient. -/
private theorem uAt_eq_ratioProduct (C : Chart) {r : Times} (hr : r ∈ positiveCube)
    (z : L.GapVars) (j : Fin L.gapCount) :
    L.gapTimes (C.times r) z j = Real.exp (2 * z j) * ratioProduct r (fun i =>
        L.slotOrder C i (.inr j)) := by
  rw [Layout.gapTimes, Layout.gapScale, (gap_min_max C hr j).1, (gap_min_max C hr j).2,
    mul_comm _ (Real.exp _)]
  congr 1
  rw [gapHardGroups, gapSoftGroups, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_pow,
    ← Finset.prod_inv_distrib, ← Fintype.prod_ite_mem C.hard,
    ← Fintype.prod_ite_mem C.hardᶜ, ← Finset.prod_mul_distrib, ratioProduct]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ C.hard
  · by_cases hj : j ∈ L.coveredGaps (C.group i) <;> simp [Layout.slotOrder, hi, hj]
  · by_cases hj : L.active j ⊆ C.group i <;> simp [Layout.slotOrder, hi, hj]

/-- Products of ratios turn addition and subtraction of integer exponents into products and
quotients. -/
private theorem ratioProduct_add {r : Times} (hr : r ∈ positiveCube) (a b : Photon → ℤ) :
    ratioProduct r (fun i => a i + b i) = ratioProduct r a * ratioProduct r b := by
  simp only [ratioProduct, zpow_add₀ (mem_orth.mp hr.2 _).ne', Finset.prod_mul_distrib]

/-- Exponents subtract under quotients. -/
private theorem ratioProduct_sub {r : Times} (hr : r ∈ positiveCube) (a b : Photon → ℤ) :
    ratioProduct r (fun i => a i - b i) = ratioProduct r a / ratioProduct r b := by
  simp only [ratioProduct, zpow_sub₀ (mem_orth.mp hr.2 _).ne', Finset.prod_div_distrib]

/-- Finite sums of exponents collect the corresponding ratio products. -/
private theorem ratioProduct_sum {r : Times} (hr : r ∈ positiveCube) {ι : Type*}
    (s : Finset ι) (e : ι → Photon → ℤ) :
    ratioProduct r (fun i => ∑ j ∈ s, e j i) = ∏ j ∈ s, ratioProduct r (e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratioProduct]
  | insert j s hj ih => simp only [Finset.sum_insert hj, Finset.prod_insert hj, ratioProduct_add hr,
      ih]

/-- Evaluating nonnegative exponents by natural powers extends the ratio product to zero. -/
def polynomialRatios (r : Times) (e : Photon → ℤ) : ℝ := ∏ i, r i ^ (e i).toNat

/-- For nonnegative exponents the two products agree. -/
private theorem polynomialRatios_eq (r : Times) {e : Photon → ℤ} (he : ∀ i, 0 ≤ e i) :
    polynomialRatios r e = ratioProduct r e := by
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast, Int.toNat_of_nonneg (he i)]

/-- Normalizing a gap by one or two active photon lengths consumes only available powers. -/
private theorem scaled_gap_exponents (C : Chart) {j : Fin L.gapCount}
    {n : ℕ} (hn : 0 < n) (hn' : n ≤ 2) {axes : Fin n → Photon}
    (haxes : ∀ k, axes k ∈ L.active j) (i : Photon) :
    0 ≤ L.slotOrder C i (.inr j) - ∑ k, halfExp C (axes k) i := by
  by_cases hh : i ∈ C.hard
  · by_cases hj : j ∈ L.coveredGaps (C.group i)
    · have hsum : (∑ k, halfExp C (axes k) i) ≤ ∑ _ : Fin n, (1 : ℤ) :=
        Finset.sum_le_sum fun k _ => by by_cases ha : axes k ∈ C.group i <;> simp [halfExp, ha, hh]
      simp [Layout.slotOrder, hh, hj] at hsum ⊢
      omega
    · have hzero (k : Fin n) : axes k ∉ C.group i :=
        fun hk => hj (Layout.mem_coveredGaps_iff.mpr ⟨axes k, haxes k, hk⟩)
      simp [Layout.slotOrder, halfExp, hh, hj, hzero]
  · by_cases hj : L.active j ⊆ C.group i
    · have hall (k : Fin n) : axes k ∈ C.group i := hj (haxes k)
      simp [Layout.slotOrder, halfExp, hh, hj, hall]
      omega
    · have hsum : (∑ k, halfExp C (axes k) i) ≤ ∑ _ : Fin n, (0 : ℤ) :=
        Finset.sum_le_sum fun k _ => by by_cases ha : axes k ∈ C.group i <;> simp [halfExp, ha, hh]
      simpa [Layout.slotOrder, hh, hj] using hsum

/-- The polynomial expression for a gap weight with its photon lengths divided out. -/
def scaledGap (C : Chart) (j : Fin L.gapCount) {n : ℕ} (axes : Fin n → Photon)
    (p : L.GapVars × Times) : ℝ :=
  if ∀ k, axes k ∈ L.active j then
    Real.exp (2 * p.1 j) *
      polynomialRatios p.2 (fun i => L.slotOrder C i (.inr j) - ∑ k, halfExp C (axes k) i)
  else 0

/-- The normalized gap expression agrees with the original on the positive cube. -/
private theorem scaledGap_eq (C : Chart) {r : Times} (hr : r ∈ positiveCube)
    (z : L.GapVars) (j : Fin L.gapCount) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 2) (axes : Fin n →
        Photon) :
    scaledGap C j axes (z, r) =
      L.gapTimes (C.times r) z j * ∏ k, L.gapVec j (axes k) / Real.sqrt (C.times r (axes k)) := by
  classical
  by_cases h : ∀ k, axes k ∈ L.active j
  · have hrow (k : Fin n) : L.gapVec j (axes k) = 1 := by simp [Layout.gapVec, h k]
    rw [scaledGap, ite_eq_left h]
    dsimp only
    rw [polynomialRatios_eq r (scaled_gap_exponents C hn hn' h), ratioProduct_sub hr,
      ratioProduct_sum hr, uAt_eq_ratioProduct C hr]
    simp only [hrow, sqrt_time_eq C hr, div_eq_mul_inv, one_mul, mul_assoc]
    rw [← Finset.prod_inv_distrib]
  · obtain ⟨k, hk⟩ := not_forall.mp h
    have hrow : L.gapVec j (axes k) = 0 := by simp [Layout.gapVec, hk]
    rw [scaledGap, ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hrow, zero_div]),
      mul_zero]

/-- The normalized gap weights are smooth jointly in the ratios and fibre variable. -/
private theorem contDiff_scaledGap (C : Chart) (j : Fin L.gapCount) {n : ℕ} (axes : Fin n →
    Photon) :
    ContDiff ℝ ∞ (scaledGap C j axes) := by
  unfold scaledGap
  split_ifs
  · unfold polynomialRatios
    fun_prop
  · exact contDiff_const

/-- The non-axis part of the matrix after removing one photon length per index. -/
def chartGram (L : Layout) (C : Chart) (p : L.GapVars × Times) : Matrix Photon Photon ℝ :=
  fun i k => ∑ j, scaledGap C j ![i, k] p

/-- The source vector after removing one photon length per index. -/
def chartSource (L : Layout) (C : Chart) (p : L.GapVars × Times) : Times :=
  fun i => ∑ j, scaledGap C j ![i] p

/-- The Gaussian form divided by the photon parameters on both sides, as a function on all of space.
-/
def chartMatrix (L : Layout) (C : Chart) (p : L.GapVars × Times) : Matrix Photon Photon ℝ :=
  1 + chartGram L C p

/-- The determinant of `chartMatrix`. -/
def chartDet (L : Layout) (C : Chart) (p : L.GapVars × Times) : ℝ :=
  (chartMatrix L C p).det

/-- The exponent in terms of `chartMatrix`. -/
def chartQ (L : Layout) (C : Chart) (p : L.GapVars × Times) : ℝ :=
  dotProduct (chartSource L C p) ((chartMatrix L C p)⁻¹.mulVec (chartSource L C p))

/-- Matrix entries are polynomials in the ratios with smooth fibre coefficients. -/
private theorem contDiff_chartGram (L : Layout) (C : Chart) :
    ContDiff ℝ ∞ (chartGram L C) := by
  change ContDiff ℝ ∞ (fun p => (chartGram L C p : Photon → Photon → ℝ))
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun k => ?_
  exact ContDiff.sum fun j _ => contDiff_scaledGap C j ![i, k]

/-- Source entries are polynomials in the ratios with smooth fibre coefficients. -/
private theorem contDiff_chartSource (L : Layout) (C : Chart) :
    ContDiff ℝ ∞ (chartSource L C) :=
  contDiff_pi.mpr fun i => ContDiff.sum fun j _ => contDiff_scaledGap C j ![i]

/-- The matrix is smooth. -/
private theorem contDiff_chartMatrix (L : Layout) (C : Chart) :
    ContDiff ℝ ∞ (chartMatrix L C) := contDiff_const.add (contDiff_chartGram L C)

/-- Determinants are polynomial functions of the entries. -/
private theorem contDiff_det_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix n n ℝ} (h : ∀ i j, ContDiff ℝ ∞ (fun p => A p i j)) :
    ContDiff ℝ ∞ fun p => (A p).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h (σ i) i)

/-- The determinant is smooth. -/
private theorem contDiff_chartDet (L : Layout) (C : Chart) : ContDiff ℝ ∞ (chartDet L C) :=
  contDiff_det_of_entries fun i k =>
    contDiff_pi.mp (contDiff_pi.mp (contDiff_chartMatrix L C) i) k

/-- The matrix remainder on the positive cube is the Gram sum of scaled rows. -/
private theorem chartGram_eq (C : Chart) {r : Times} (hr : r ∈ positiveCube) (z : L.GapVars) :
    chartGram L C (z, r) = ∑ j, L.gapTimes (C.times r) z j • Matrix.vecMulVec
      (fun k => L.gapVec j k / Real.sqrt (C.times r k)) (fun k =>
          L.gapVec j k / Real.sqrt (C.times r k)) := by
  ext i k
  simp only [chartGram, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [scaledGap_eq C hr z j (by decide : 0 < 2) (by decide : 2 ≤ 2)]
    simp [Fin.prod_univ_two, div_mul_div_comm]

/-- The normalized source is the original source divided by the photon lengths. -/
private theorem chartSource_eq (C : Chart) {r : Times} (hr : r ∈ positiveCube) (z : L.GapVars) (i :
    Photon) :
    chartSource L C (z, r) i = L.source (L.gapTimes (C.times r) z) i / Real.sqrt (C.times r i) := by
  simp only [chartSource, Layout.source, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by
    rw [scaledGap_eq C hr z j (by decide : 0 < 1) (by decide : 1 ≤ 2)]
    simp [div_eq_mul_inv, mul_assoc]

/-- The axis part of the layout matrix is diagonal. -/
private theorem matrix_axis_sum (t : Times) :
    (∑ i : Photon, t i • Matrix.vecMulVec (Layout.axis i) (Layout.axis i)) = Matrix.diagonal t := by
  have h (i : Photon) : t i • Matrix.vecMulVec (Layout.axis i) (Layout.axis i) =
      Matrix.single i i (t i) := by
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp_all [Layout.axis, Matrix.vecMulVec_apply, Matrix.single, eq_comm]
  simp only [h, Matrix.sum_single_eq_diagonal]

/-- The original matrix is obtained by restoring a photon length on both sides. -/
private theorem chartMatrix_eq (C : Chart) {r : Times} (hr : r ∈ positiveCube) (z : L.GapVars) :
    let t := C.times r
    let s := fun i => Real.sqrt (t i)
    L.gram t (L.gapTimes t z) =
      Matrix.diagonal s * chartMatrix L C (z, r) * Matrix.diagonal s := by
  dsimp only
  let t := C.times r
  let u := L.gapTimes t z
  let s : Times := fun i => Real.sqrt (t i)
  change L.gram t u = Matrix.diagonal s * chartMatrix L C (z, r) * Matrix.diagonal s
  have hs (i : Photon) : 0 < s i := by
    change 0 < Real.sqrt (C.times r i)
    rw [sqrt_time_eq C hr]
    exact ratioProduct_pos hr _
  have hsq (i : Photon) : s i ^ 2 = t i := Real.sq_sqrt (by unfold t Chart.times; positivity)
  rw [Layout.gram, Fintype.sum_sum_type]
  simp only [Layout.slotWeight, Layout.slotVec, Sum.elim_inl, Sum.elim_inr]
  rw [matrix_axis_sum, chartMatrix, chartGram_eq C hr]
  ext i k
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  change Matrix.diagonal t i k + (∑ j, u j * (L.gapVec j i * L.gapVec j k)) =
    s i * ((1 : Matrix Photon Photon ℝ) i k + ∑ j, u j * (L.gapVec j i / s i *
        (L.gapVec j k / s k))) * s k
  rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · by_cases h : i = k
    · subst k
      simpa [pow_two] using (hsq i).symm
    · simp [h]
  · apply Finset.sum_congr rfl
    intro j _
    field_simp [(hs i).ne', (hs k).ne']

/-- The extended determinant is the original determinant divided by the product of times. -/
private theorem chartDet_eq (C : Chart) {r : Times} (hr : r ∈ positiveCube) (z : L.GapVars) :
    (L.gram (C.times r) (L.gapTimes (C.times r) z)).det =
      (∏ i, C.times r i) * chartDet L C (z, r) := by
  rw [chartMatrix_eq C hr z, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, chartDet]
  have h (i : Photon) : (Real.sqrt (C.times r i)) ^ 2 = C.times r i :=
    Real.sq_sqrt (by unfold Chart.times; positivity)
  rw [← Finset.prod_congr rfl (fun i _ => h i), Finset.prod_pow]
  ring

/-- Scaling by the diagonal lengths leaves the quadratic form invariant. -/
private theorem chartQ_eq (C : Chart) {r : Times} (hr : r ∈ positiveCube) (z : L.GapVars) :
    L.exponent (C.times r) (L.gapTimes (C.times r) z) = chartQ L C (z, r) := by
  let s : Times := fun i => Real.sqrt (C.times r i)
  let b := L.source (L.gapTimes (C.times r) z)
  have hD : (Matrix.diagonal s)⁻¹ = Matrix.diagonal (fun i => (s i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    apply mul_inv_cancel₀
    change Real.sqrt (C.times r i) ≠ 0
    rw [sqrt_time_eq C hr]
    exact (ratioProduct_pos hr _).ne'
  have h₁ : (Matrix.diagonal s)⁻¹.mulVec b = chartSource L C (z, r) := by
    ext i
    rw [hD, Matrix.mulVec_diagonal, chartSource_eq C hr]
    change (s i)⁻¹ * b i = b i / s i
    rw [div_eq_mul_inv, mul_comm]
  have h₂ : Matrix.vecMul b (Matrix.diagonal s)⁻¹ = chartSource L C (z, r) := by
    ext i
    rw [hD, Matrix.vecMul_diagonal, chartSource_eq C hr]
    rfl
  rw [Layout.exponent, Layout.invForm, chartMatrix_eq C hr, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rw [h₁, h₂, chartQ]

/-- The normalized determinant stays positive on the entire closed cube. -/
theorem chartDet_pos (C : Chart) {r : Times} (hr : r ∈ cube) (z : L.GapVars) :
    0 < chartDet L C (z, r) := by
  have hcont : Continuous (fun r => chartGram L C (z, r)) :=
    (contDiff_chartGram L C).continuous.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {r | (chartGram L C (z, r)).PosSemidef} :=
    Matrix.posSemidef_is_closed.preimage hcont
  have hgram : (chartGram L C (z, r)).PosSemidef := by
    apply closure_minimal (s := openCube) _ hclosed (closure_openCube.symm ▸ hr)
    intro q hq
    change (chartGram L C (z, q)).PosSemidef
    rw [chartGram_eq C (openCube_inside hq) z]
    apply Matrix.posSemidef_sum
    intro j _
    have hp : 0 ≤ L.gapTimes (C.times q) z j := by
      rw [uAt_eq_ratioProduct C (openCube_inside hq) z]
      exact (mul_pos (Real.exp_pos _) (ratioProduct_pos (openCube_inside hq) _)).le
    let v : Times := fun k => L.gapVec j k / Real.sqrt (C.times q k)
    have hv : (Matrix.vecMulVec v v).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star v
    exact hv.smul hp
  exact (Matrix.PosDef.one.add_posSemidef hgram).det_pos

/-- The open set on which the determinant is positive. -/
def chartDomain (L : Layout) (C : Chart) : Set (L.GapVars × Times) :=
  {p | 0 < chartDet L C p}

/-- The common domain of the extended monomials is open and contains the closed cube in every fibre.
-/
theorem isOpen_chartDomain (L : Layout) (C : Chart) : IsOpen (chartDomain L C) :=
  isOpen_lt continuous_const (contDiff_chartDet L C).continuous

/-- The scaled quadratic form is smooth wherever the normalized determinant is positive. -/
private theorem contDiffOn_chartQ (L : Layout) (C : Chart) :
    ContDiffOn ℝ ∞ (chartQ L C) (chartDomain L C) := by
  have hmat (i j : Photon) : ContDiff ℝ ∞ (fun p => chartMatrix L C p i j) :=
    contDiff_pi.mp (contDiff_pi.mp (contDiff_chartMatrix L C) i) j
  have hadj (i j : Photon) : ContDiff ℝ ∞ (fun p => (chartMatrix L C p).adjugate i j) := by
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
    exact contDiff_const.mul (contDiff_det_of_entries fun a b =>
        hmat (j.succAbove a) (i.succAbove b))
  have hsrc (i : Photon) : ContDiffOn ℝ ∞ (fun p => chartSource L C p i) (chartDomain L C) :=
    (contDiff_pi.mp (contDiff_chartSource L C) i).contDiffOn
  have hi : ContDiffOn ℝ ∞ (fun p => (chartDet L C p)⁻¹) (chartDomain L C) :=
    (contDiff_chartDet L C).contDiffOn.inv fun p hp => (show 0 < chartDet L C p from hp).ne'
  unfold chartQ
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    smul_eq_mul]
  apply ContDiffOn.sum
  intro i _
  exact (hsrc i).mul (ContDiffOn.sum fun j _ => (hi.mul (hadj i j).contDiffOn).mul (hsrc j))

/-- The factor of a slot that does not depend on the ratios. -/
def slotCoefficient (z : L.GapVars) : L.Slot → ℝ
  | .inl _ => 1
  | .inr j => Real.exp (2 * z j)

/-- A slot weight separates into its fibre coefficient and chart powers. -/
private theorem wgt_eq_ratioProduct (C : Chart) {r : Times} (hr : r ∈ positiveCube) (z : L.GapVars)
    (s : L.Slot) :
    L.slotWeight (C.times r) (L.gapTimes (C.times r) z) s =
      slotCoefficient z s * ratioProduct r (fun i => L.slotOrder C i s) := by
  cases s with
  | inl k => simpa [Layout.slotWeight, slotCoefficient] using time_eq_ratioProduct (L := L) C hr k
  | inr j => exact uAt_eq_ratioProduct C hr z j

/-- A list of slots contributes the sum of its exponents. -/
private theorem prod_slot_weights (C : Chart) {r : Times} (hr : r ∈ positiveCube)
    (z : L.GapVars) (xs : List L.Slot) :
    (xs.map (L.slotWeight (C.times r) (L.gapTimes (C.times r) z))).prod =
      (xs.map (slotCoefficient z)).prod * ratioProduct r (fun i =>
          (xs.map (L.slotOrder C i)).sum) := by
  induction xs with
  | nil => simp [ratioProduct]
  | cons s xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, wgt_eq_ratioProduct C hr, ih,
      ratioProduct_add hr]
    ring

/-- A power of a ratio product scales all its exponents. -/
private theorem ratioProduct_pow {r : Times} (hr : r ∈ positiveCube) (e : Photon → ℤ) (n : ℕ) :
    ratioProduct r (fun i => (n : ℤ) * e i) = (ratioProduct r e) ^ n := by
  induction n with
  | zero => simp [ratioProduct]
  | succ n ih => simp only [Nat.cast_succ, add_mul, one_mul, ratioProduct_add hr, ih, pow_succ]

/-- The clearing factors add four to exactly the soft exponents. -/
private theorem softClear_eq (C : Chart) (r : Times) :
    (∏ i ∈ C.hardᶜ, r i ^ (4 : ℕ)) = ratioProduct r (fun i => if i ∈ C.hard then 0 else 4) := by
  rw [← Fintype.prod_ite_mem C.hardᶜ, ratioProduct]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ C.hard <;> simp [hi]

/-- The factor of the monomial of a cell that does not depend on the ratios. -/
def cellCoefficient (a : L.Cell) (z : L.GapVars) : ℝ :=
  (∏ j, slotCoefficient z (.inr j)) * (((L.parts a).flatten.map (slotCoefficient z)).prod)

/-- The prefactor of a monomial has precisely the degrees `Layout.degree`. -/
private theorem cellPrefactor_eq (a : L.Cell) (C : Chart) {r : Times}
    (hr : r ∈ positiveCube) (z : L.GapVars) :
    (∏ i ∈ C.hardᶜ, r i ^ (4 : ℕ)) * (∏ j, L.gapTimes (C.times r) z j) *
        (((L.parts a).flatten.map (L.slotWeight (C.times r) (L.gapTimes (C.times r) z))).prod) /
      (∏ i, C.times r i) ^ ((L.parts a).length + 1) =
    cellCoefficient a z * polynomialRatios r (L.degree a C) := by
  rw [softClear_eq, prod_slot_weights C hr, polynomialRatios_eq r (fun i =>
      (L.degree_nonneg_and_even a C i).1),
    cellCoefficient]
  simp_rw [uAt_eq_ratioProduct C hr, time_eq_ratioProduct (L := L) C hr]
  rw [Finset.prod_mul_distrib, ← ratioProduct_sum hr (Finset.univ : Finset (Fin L.gapCount)),
    ← ratioProduct_sum hr (Finset.univ : Finset Photon), ← ratioProduct_pow hr]
  unfold Layout.degree
  simp only [ratioProduct_sub hr, ratioProduct_add hr, slotCoefficient,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Collect the denominators of the Wick, source and ordinary parts of a cell. -/
private theorem prod_parts_div (p : List (List L.Slot)) (W : L.Slot → ℝ) (D : ℝ) :
    (p.map (fun xs => (xs.map W).prod / D)).prod = (p.flatten.map W).prod / D ^ p.length := by
  induction p with
  | nil => simp
  | cons xs p ih =>
    simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.map_append, List.prod_append,
      List.length_cons, pow_succ, ih, div_mul_div_comm]
    rw [mul_comm D]

/-- The smooth extension of a cleared cell to the common chart domain. -/
def extendedMonomial (a : L.Cell) (C : Chart) (d : ℝ) (p : L.GapVars × Times) : ℝ :=
  (cellCoefficient a p.1 * polynomialRatios p.2 (L.degree a C)) *
    ((chartDet L C p) ^ (-d / 2) / (chartDet L C p) ^ (L.parts a).length) *
      Real.exp (-chartQ L C p)

/-- The extended cell agrees with the original monomial for positive ratios. -/
theorem extendedMonomial_eq (a : L.Cell) (C : Chart) (d : ℝ)
    {r : Times} (hr : r ∈ positiveCube) (z : L.GapVars) :
    extendedMonomial a C d (z, r) = L.monomial a C d z r := by
  let T : ℝ := ∏ i, C.times r i
  let P := chartDet L C (z, r)
  let E := Real.exp (-chartQ L C (z, r))
  let S := (∏ i ∈ C.hardᶜ, r i ^ (4 : ℕ)) * ∏ j, L.gapTimes (C.times r) z j
  let F := ((L.parts a).flatten.map (L.slotWeight (C.times r) (L.gapTimes (C.times r) z))).prod
  let N := (L.parts a).length
  have hT : 0 < T := Finset.prod_pos fun i _ => by
    change 0 < C.times r i
    rw [time_eq_ratioProduct (L := L) C hr]
    exact ratioProduct_pos hr _
  have hP : 0 < P := chartDet_pos C hr.1 z
  unfold extendedMonomial Layout.monomial
  dsimp only
  rw [← cellPrefactor_eq a C hr, chartDet_eq C hr, chartQ_eq C hr,
    prod_parts_div]
  change (S * F / T ^ (N + 1)) * (P ^ (-d / 2) / P ^ N) * E =
    S / T * (T * P / T) ^ (-d / 2) * E * (F / (T * P) ^ N)
  rw [mul_div_cancel_left₀ _ hT.ne', mul_pow, pow_succ]
  field_simp [hT.ne', hP.ne']

/-- The extended cell is smooth in both the ratios and the fibre variable. -/
theorem contDiffOn_extendedMonomial (a : L.Cell) (C : Chart) (d : ℝ) :
    ContDiffOn ℝ ∞ (extendedMonomial a C d) (chartDomain L C) := by
  have hs (x : L.Slot) : ContDiff ℝ ∞ (fun p : L.GapVars × Times => slotCoefficient p.1 x) := by
    cases x <;> simp only [slotCoefficient] <;> fun_prop
  have hl (xs : List L.Slot) :
      ContDiff ℝ ∞ (fun p : L.GapVars × Times => (xs.map (slotCoefficient p.1)).prod) := by
    induction xs with
    | nil => exact contDiff_const
    | cons x xs ih => exact (hs x).mul ih
  have hc : ContDiff ℝ ∞ (fun p : L.GapVars × Times => cellCoefficient a p.1) :=
    (contDiff_prod fun j _ => hs (.inr j)).mul (hl _)
  have hr : ContDiff ℝ ∞ (fun p : L.GapVars × Times => polynomialRatios p.2 (L.degree a C)) := by
    unfold polynomialRatios
    fun_prop
  have hd := (contDiff_chartDet L C).contDiffOn (s := chartDomain L C)
  have hne (p : L.GapVars × Times) (hp : p ∈ chartDomain L C) : chartDet L C p ≠ 0 :=
    (show 0 < chartDet L C p from hp).ne'
  exact ((hc.contDiffOn.mul hr.contDiffOn).mul
    ((hd.rpow_const_of_ne hne).div (hd.pow _) (fun p hp => pow_ne_zero _ (hne p hp)))).mul
    (contDiffOn_chartQ L C).neg.exp

/-- Integer powers are continuous for positive ratios. -/
private theorem continuousOn_ratioProduct (e : Photon → ℤ) :
    ContinuousOn (fun r => ratioProduct r e) positiveCube :=
  continuousOn_finsetProd _ fun i _ =>
    (continuous_apply i).continuousOn.zpow₀ _ fun _ hr => Or.inl (mem_orth.mp hr.2 i).ne'

/-- The original kernel is continuous at positive ties as a function on the cube. -/
theorem continuousOn_clear_kernel (C : Chart) (d : ℝ) (z : L.GapVars) (w : L.WickTerm) :
    ContinuousOn (C.cleared d (fun t => L.kernel w d t z)) positiveCube := by
  let t := C.times
  let u := fun r => L.gapTimes (t r) z
  let A := fun r => L.gram (t r) (u r)
  let b := fun r => L.source (u r)
  have ht (i : Photon) : ContinuousOn (fun r => t r i) positiveCube :=
    (continuousOn_ratioProduct _).congr fun _ hr => time_eq_ratioProduct (L := L) C hr i
  have hu (j : Fin L.gapCount) : ContinuousOn (fun r => u r j) positiveCube :=
    (continuousOn_const.mul (continuousOn_ratioProduct _)).congr fun _ hr =>
        uAt_eq_ratioProduct C hr z j
  have hA : ContinuousOn A positiveCube := by
    unfold A Layout.gram
    apply continuousOn_finsetSum
    intro a _
    have h : ContinuousOn (fun r => L.slotWeight (t r) (u r) a) positiveCube := by
      cases a with
      | inl i => exact ht i
      | inr j => exact hu j
    exact h.smul continuousOn_const
  have hdet : ContinuousOn (fun r => (A r).det) positiveCube :=
    (continuous_id.matrix_det).comp_continuousOn hA
  have hpos (r : Times) (hr : r ∈ positiveCube) : 0 < (A r).det := by
    change 0 < (L.gram (C.times r) (L.gapTimes (C.times r) z)).det
    rw [chartDet_eq C hr]
    have htp : 0 < ∏ i, C.times r i := Finset.prod_pos fun i _ => by
      rw [time_eq_ratioProduct (L := L) C hr]
      exact ratioProduct_pos hr _
    exact mul_pos htp (chartDet_pos C hr.1 z)
  have hinv : ContinuousOn (fun r => (A r)⁻¹) positiveCube := by
    intro r hr
    have h : ContinuousAt Ring.inverse (A r).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hpos r hr).ne'
    exact (continuousAt_matrix_inv (A r) h).comp_continuousWithinAt (hA r hr)
  have hb : ContinuousOn b positiveCube := by
    unfold b Layout.source
    exact continuousOn_finsetSum _ fun j _ => (hu j).smul continuousOn_const
  have hH {v v' : Times → Times} (hv : ContinuousOn v positiveCube) (hv' :
      ContinuousOn v' positiveCube) :
      ContinuousOn (fun r => L.invForm (t r) (u r) (v r) (v' r)) positiveCube := by
    change ContinuousOn (fun r => dotProduct (v r) ((A r)⁻¹.mulVec (v' r))) positiveCube
    simp only [dotProduct, Matrix.mulVec]
    exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hv).mul
      (continuousOn_finsetSum _ fun j _ =>
        ((continuous_id.matrix_elem i j).comp_continuousOn hinv).mul
          ((continuous_apply j).comp_continuousOn hv'))
  have hQ : ContinuousOn (fun r => L.exponent (t r) (u r)) positiveCube := hH hb hb
  have hmoment : ContinuousOn (fun r => L.moment w (t r) (u r)) positiveCube := by
    unfold Layout.moment
    exact (continuousOn_finsetProd _ fun _ _ => hH continuousOn_const continuousOn_const).mul
      (continuousOn_finsetProd _ fun _ _ => hH continuousOn_const hb)
  have hweight : ContinuousOn (C.weight d) positiveCube := by
    unfold Chart.weight
    exact continuousOn_finsetProd _ fun i _ =>
      (continuous_apply i).continuousOn.rpow_const fun _ hr => Or.inl (mem_orth.mp hr.2 i).ne'
  unfold Chart.cleared
  apply (Complex.continuous_ofReal.comp_continuousOn hweight).mul
  apply Complex.continuous_ofReal.comp_continuousOn
  change ContinuousOn (fun r =>
    (∏ i, t r i) * (∏ j, 2 * u r j) * (A r).det ^ (-d / 2) *
      Real.exp (-L.exponent (t r) (u r)) * L.moment w (t r) (u r)) positiveCube
  exact (((continuousOn_finsetProd _ fun i _ => ht i).mul
    (continuousOn_finsetProd _ fun j _ => continuousOn_const.mul (hu j))).mul
    (hdet.rpow_const fun r hr => Or.inl (hpos r hr).ne')).mul
    (Real.continuous_exp.comp_continuousOn hQ.neg) |>.mul hmoment

end Layout

end

end QED.FourLoop.ProperTime

end
