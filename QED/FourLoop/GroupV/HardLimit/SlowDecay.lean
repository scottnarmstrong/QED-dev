/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.SlowDerivative
public import QED.FourLoop.ProperTime.LaplaceWeights
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Decay of a word in its lengths, and integration by parts

* `abs_slowIntegrand_le_exp`: the integrand of a word is bounded by an exponential in the total
  length of its lines. The exponent of the Gaussian weight grows linearly
  (`sum_lengths_le_exponent`), and the mean is a polynomial in the lengths and the inverse of the
  determinant, which is bounded.
* `integral_zero_line`: for the lines `a`, `0`, `b` that arise from one line by two new unit points,
  the integral over `a` and `b` reduces to words with fewer unit points. This is the derivative of
  `hasDerivAt_slowIntegrand`, integrated by parts against the length of the line.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings laplaceWeight
  integral_integral_laplaceWeight)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-! ### Gaussian bounds -/

/-- The sum over the lines in the Gaussian matrix is positive semidefinite. -/
private theorem posSemidef_sum_lines {v : PhotonWord} {s : Fin (lineCount v) → ℝ}
    (hs : ∀ e, 0 ≤ s e) (E : Finset (Fin (lineCount v))) :
    (∑ e ∈ E, s e • vecMulVec (lineVector v e) (lineVector v e)).PosSemidef := by
  refine Matrix.posSemidef_sum E ?_
  intro e _
  have hr : (vecMulVec (lineVector v e) (lineVector v e)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (lineVector v e)
  exact hr.smul (hs e)

/-- The determinant of a positive definite matrix does not decrease if a matrix of rank one is
added. -/
private theorem det_le_det_add_line {M : Matrix Photon Photon ℝ} (hM : M.PosDef)
    (r : Times) {a : ℝ} (ha : 0 ≤ a) : M.det ≤ (M + a • vecMulVec r r).det := by
  have hdet := det_add_replicateCol_mul_replicateRow (ι := Unit)
    ((isUnit_iff_isUnit_det M).mp hM.isUnit) (a • r) r
  rw [← vecMulVec_eq Unit, smul_vecMulVec, Matrix.mul_assoc, ← replicateCol_mulVec,
    det_unique (n := Unit), Matrix.add_apply, one_apply_eq, replicateRow_mul_replicateCol_apply,
    mulVec_smul, dotProduct_smul, smul_eq_mul] at hdet
  rw [hdet]
  have hr := hM.inv.posSemidef.dotProduct_mulVec_nonneg r
  exact le_mul_of_one_le_right hM.det_pos.le (le_add_of_nonneg_right (mul_nonneg ha hr))

/-- The determinant of the Gaussian matrix is at least the product of the parameters of the photons.
-/
private theorem prod_photonTime_le_det_gram {v : PhotonWord} {t : Times} {s : Fin (lineCount v) → ℝ}
    (ht : t ∈ orth Photon) (hs : ∀ e, 0 ≤ s e) : (∏ i, photonTime v t i) ≤ (gram v t s).det := by
  rw [gram, ← det_diagonal]
  let D := diagonal (photonTime v t)
  have hD : D.PosDef := PosDef.diagonal (photonTime_pos v ht)
  have lower (E : Finset (Fin (lineCount v))) :
      D.det ≤ (D + ∑ e ∈ E, s e • vecMulVec (lineVector v e) (lineVector v e)).det := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert e E he hE =>
      rw [Finset.sum_insert he, add_left_comm D, add_comm (s e • _)]
      exact hE.trans (det_le_det_add_line (hD.add_posSemidef (posSemidef_sum_lines hs E))
        (lineVector v e) (hs e))
  exact lower Finset.univ

/-- The entries of a line vector are not negative. -/
private theorem lineVector_nonneg (v : PhotonWord) (e : ℕ) (i : Photon) : 0 ≤ lineVector v e i := by
  unfold lineVector
  split <;> norm_num

/-- A diagonal entry of the Gaussian matrix is the parameter of the photon plus its source. -/
private theorem gram_apply_self (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ)
    (i : Photon) : gram v t s i i = photonTime v t i + source v s i := by
  simp only [gram, source, Matrix.add_apply, diagonal_apply_eq, Matrix.sum_apply, Finset.sum_apply,
    Matrix.smul_apply, Pi.smul_apply, vecMulVec_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : i ∈ photonsOver v e <;> simp [lineVector, h]

/-- The square of the source of a photon is at most the diagonal entry times the exponent (Cauchy
and Schwarz). -/
private theorem source_mul_self_le {v : PhotonWord} {t : Times} {s : Fin (lineCount v) → ℝ}
    (hA : (gram v t s).PosDef) (i : Photon) :
    source v s i * source v s i ≤ (photonTime v t i + source v s i) * exponent v t s := by
  let x := (gram v t s)⁻¹ *ᵥ source v s
  have hAx : gram v t s *ᵥ x = source v s := by
    rw [show x = (gram v t s)⁻¹ *ᵥ source v s from rfl, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  simpa [exponent, gramInv, hAx, mulVec_single_one, gram_apply_self, dotProduct_comm x (source v s),
      x]
    using hA.star_dotProduct_mulVec_mul_le (Pi.single i 1) x

/-- Each length contributes to the source of at least one photon. -/
private theorem sum_lengths_le_sum_source {v : PhotonWord} (hv : IsClosedCovered v)
    {s : Fin (lineCount v) → ℝ} (hs : ∀ e, 0 ≤ s e) : (∑ e, s e) ≤ ∑ i, source v s i := by
  simp only [source, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨i, hi⟩ := hv.2.2 e e.isLt
  simpa [lineVector, hi] using Finset.single_le_sum
    (s := Finset.univ) (f := fun j => s e * lineVector v e j)
    (fun j _ => mul_nonneg (hs e) (lineVector_nonneg v e j)) (Finset.mem_univ i)

/-- The exponent grows at least linearly in the total length. -/
private theorem sum_lengths_le_exponent {v : PhotonWord} (hv : IsClosedCovered v) {t : Times}
    (ht : t ∈ orth Photon) {s : Fin (lineCount v) → ℝ} (hs : ∀ e, 0 ≤ s e) :
    (∑ e, s e) ≤ 4 * exponent v t s + ∑ i, photonTime v t i := by
  have hA := gram_posDef v ht hs
  have hcomponent (i : Photon) : source v s i ≤ exponent v t s + photonTime v t i := by
    let L := source v s i
    let T := photonTime v t i
    have hL : 0 ≤ L := by
      simp only [L, source, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (hs e) (lineVector_nonneg v e i)
    have hT : 0 < T := photonTime_pos v ht i
    have h : (L - T) * (T + L) ≤ exponent v t s * (T + L) := calc
      _ = L * L - T * T := by ring
      _ ≤ L * L := sub_le_self _ (mul_self_nonneg _)
      _ ≤ _ := by rw [mul_comm (exponent v t s)]; exact source_mul_self_le hA i
    exact sub_le_iff_le_add.mp (le_of_mul_le_mul_right h (add_pos_of_pos_of_nonneg hT hL))
  calc
    _ ≤ ∑ i, source v s i := sum_lengths_le_sum_source hv hs
    _ ≤ ∑ i, (exponent v t s + photonTime v t i) := Finset.sum_le_sum fun i _ => hcomponent i
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-! ### Exponential decay -/

open MvPolynomial in
/-- A bound of a polynomial for values up to `R`, with the sum of the coefficients and the total
degree. -/
private theorem abs_eval_mvPolynomial_le {ι : Type*} (p : MvPolynomial ι ℝ) (z : ι → ℝ)
    {R : ℝ} (hR : 1 ≤ R) (hz : ∀ i, |z i| ≤ R) :
    |eval z p| ≤ (∑ m ∈ p.support, |p.coeff m|) * R ^ p.totalDegree := by
  rw [eval_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  simp only [abs_mul, Finset.abs_prod, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ i ∈ m.support, R ^ m i :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
        pow_le_pow_left₀ (abs_nonneg _) (hz i) _
    _ = R ^ (m.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum m.support m R
    _ ≤ _ := pow_le_pow_right₀ hR (le_totalDegree hm)

/-- A power of the total length is bounded by an exponential. -/
private theorem pow_mul_exp_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (1 + u) ^ n * Real.exp (-u / 4) ≤
      ((8 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (1 / 8)) * Real.exp (-u / 8) := by
  let x : ℝ := (1 + u) / 8
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hp : x ^ n ≤ (n.factorial : ℝ) * Real.exp x := by
    simpa only [mul_comm (Real.exp x)] using
      (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp x hx n)
  have hexp : Real.exp x * Real.exp (-u / 4) = Real.exp (1 / 8) * Real.exp (-u / 8) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [x]
    ring
  calc
    _ = (8 : ℝ) ^ n * (x ^ n * Real.exp (-u / 4)) := by
      rw [← mul_assoc, ← mul_pow, show 8 * x = 1 + u by dsimp [x]; ring]
    _ ≤ (8 : ℝ) ^ n * (((n.factorial : ℝ) * Real.exp x) * Real.exp (-u / 4)) := by
      gcongr
    _ = _ := by rw [mul_assoc (n.factorial : ℝ), hexp]; ring

/-- **The integrand of a word decays exponentially** in the total length of its lines. -/
theorem abs_slowIntegrand_le_exp :
    ∀ v, IsClosedCovered v → ∀ d ∈ dimBand, ∀ t ∈ orth Photon, ∀ F pr ki, ∃ C c : ℝ, 0 < c ∧
      ∀ s : ℕ → ℝ, (∀ e, 0 ≤ s e) →
        |slowIntegrand v d t F pr ki s| ≤
          C * Real.exp (-c * ∑ e ∈ Finset.range (lineCount v), s e) := by
  intro v hv d hd t ht F pr ki
  obtain ⟨p, hp⟩ := exists_polynomial_traceMoment v d F pr ki t
  let D : ℝ := ∏ i, photonTime v t i
  let T : ℝ := ∑ i, photonTime v t i
  let B := max 1 D⁻¹
  let K := ∑ m ∈ p.support, |p.coeff m|
  let n := p.totalDegree
  let M := D ^ (-d / 2) * (K * B ^ n) * Real.exp (T / 4)
  let E := (8 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (1 / 8)
  have hD : 0 < D := Finset.prod_pos fun i _ => photonTime_pos v ht i
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hK : 0 ≤ K := Finset.sum_nonneg fun m _ => abs_nonneg _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hd' : -d / 2 ≤ 0 := by
    have h : (4 : ℝ) ≤ d := hd.1
    linarith
  refine ⟨M * E, 1 / 8, by norm_num, ?_⟩
  intro s hs
  let u (e : Fin (lineCount v)) := s e
  let S : ℝ := ∑ e, u e
  have hu (e : Fin (lineCount v)) : 0 ≤ u e := hs e
  have hS : 0 ≤ S := Finset.sum_nonneg fun e _ => hu e
  have hSrange : S = ∑ e ∈ Finset.range (lineCount v), s e := Fin.sum_univ_eq_sum_range s
      (lineCount v)
  have hRadius : 1 ≤ B * (1 + S) :=
    (le_add_of_nonneg_right hS : (1 : ℝ) ≤ 1 + S).trans
      (le_mul_of_one_le_left (by positivity) hB)
  have hA : D ≤ (gram v t u).det := prod_photonTime_le_det_gram ht hu
  have hvariables (i : Option (Fin (lineCount v))) : |lengthValues v t u i| ≤ B * (1 + S) := by
    cases i with
    | none =>
      rw [lengthValues, abs_of_pos (inv_pos.mpr (hD.trans_le hA))]
      exact ((inv_anti₀ hD hA).trans (le_max_right 1 D⁻¹)).trans
        (le_mul_of_one_le_right hB₀ (le_add_of_nonneg_right hS))
    | some e =>
      rw [lengthValues, abs_of_nonneg (hu e)]
      exact (Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ e)).trans
        ((le_add_of_nonneg_left zero_le_one : S ≤ 1 + S).trans
          (le_mul_of_one_le_left (by positivity) hB))
  have hmoment : |traceMoment v d F pr ki t 1 u| ≤ (K * B ^ n) * (1 + S) ^ n := by
    rw [← hp u]
    calc
      _ ≤ K * (B * (1 + S)) ^ n := abs_eval_mvPolynomial_le p _ hRadius hvariables
      _ = _ := by rw [mul_pow, mul_assoc]
  have hQ : S ≤ 4 * exponent v t u + T := sum_lengths_le_exponent hv ht hu
  have hweight : |gaussianWeight v d t 1 u| ≤
      D ^ (-d / 2) * (Real.exp (T / 4) * Real.exp (-S / 4)) := by
    simp only [gaussianWeight, one_pow, sub_self, mul_zero, zero_add, one_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hD.trans_le hA).le _), abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_add]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hD hA hd')
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (Real.rpow_nonneg hD.le _)
  calc
    |slowIntegrand v d t F pr ki s| = |gaussianWeight v d t 1 u| * |traceMoment v d F pr ki t 1
        u| := abs_mul _ _
    _ ≤ (D ^ (-d / 2) * (Real.exp (T / 4) * Real.exp (-S / 4))) *
        ((K * B ^ n) * (1 + S) ^ n) :=
      mul_le_mul hweight hmoment (abs_nonneg _) (by positivity)
    _ = M * ((1 + S) ^ n * Real.exp (-S / 4)) := by dsimp only [M]; ring
    _ ≤ M * (E * Real.exp (-S / 8)) :=
      mul_le_mul_of_nonneg_left (pow_mul_exp_le hS n) hM
    _ = _ := by rw [← mul_assoc, ← hSrange, show -S / 8 = -(1 / 8) * S by ring]

/-! ### Splitting a line and integration by parts -/

/-- A new unit point does not change the conditions on the photons of a word. -/
private theorem isClosedCovered_insertUnit {v : PhotonWord} (hv : IsClosedCovered v) {e : ℕ}
    (he : e < lineCount v) : IsClosedCovered (insertPoint .unit v e) := by
  have hg := lineCount_insertPoint v .unit he
  have hlen : e + 1 ≤ v.length := by unfold lineCount at he; omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [h, lineCount] at hg
  · intro i
    have hcount : (insertPoint .unit v e).count (.photon i) = v.count (.photon i) := by
      have h := congrArg (List.count (Point.photon i)) (List.take_append_drop (e + 1) v)
      have hne : (Point.unit : Point 4) ≠ Point.photon i := by intro h; cases h
      simpa only [insertPoint, insertIdx_eq_take_append_drop v _ (e + 1) hlen, List.count_append,
        List.count_cons_of_ne hne] using h
    exact hcount ▸ hv.2.1 i
  · intro k hk
    by_cases h : k ≤ e
    · rw [photonsOver_insertUnit, ite_eq_right (not_lt.mpr h)]
      exact hv.2.2 k (h.trans_lt he)
    · rw [photonsOver_insertUnit, ite_eq_left (not_le.mp h)]
      exact hv.2.2 (k - 1) (by omega)

/-- A new unit point does not change the indices of a word. -/
private theorem hasClosedIndices_insertUnit {v : PhotonWord} {F : List (Factor ℝ)}
    {pr ki : Letter ℝ} (hF : HasClosedIndices F pr ki v) {e : ℕ} (he : e < lineCount v) :
    HasClosedIndices F pr ki (insertPoint .unit v e) := by
  have hlen : e + 1 ≤ v.length := by unfold lineCount at he; omega
  refine ⟨hF.1, ?_⟩
  have h := congrArg (List.flatMap (pointFactors pr ki)) (List.take_append_drop (e + 1) v)
  have hsite : (insertPoint .unit v e).flatMap (pointFactors pr ki) =
      v.flatMap (pointFactors pr ki) := by
    simpa only [insertPoint, insertIdx_eq_take_append_drop v _ (e + 1) hlen, List.flatMap_append,
      List.flatMap_cons, pointFactors, List.nil_append] using h
  rw [hsite]
  exact hF.2

/-- The parts of a line that is split once or twice have the same line vector. -/
private theorem lineVector_insertUnit_eq (v : PhotonWord) (e : ℕ) :
    lineVector (insertPoint .unit v e) e = lineVector (insertPoint .unit v e) (e + 1) ∧
      lineVector (insertPoint .unit (insertPoint .unit v e) e) e =
        lineVector (insertPoint .unit (insertPoint .unit v e) e) (e + 2) := by
  constructor <;> unfold lineVector <;> simp [photonsOver_insertUnit]

/-- Two lengths with the same summand may be added. -/
private theorem sum_smul_merge {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    {M : Type*} [AddCommMonoid M] [Module ℝ M] (r : Fin n → M)
    (hr : r ⟨a, ha⟩ = r ⟨b, hb⟩) (s : ℕ → ℝ) (hs : s b = 0) (x y : ℝ) :
    (∑ k : Fin n, Function.update (Function.update s a x) b y k.val • r k) =
      ∑ k : Fin n, Function.update s a (x + y) k.val • r k := by
  let i : Fin n := ⟨a, ha⟩
  let j : Fin n := ⟨b, hb⟩
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨fun h => hab (congrArg Fin.val h).symm, Finset.mem_univ j⟩
  let E := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have replaceBlocks (u : ℕ → ℝ) :
      (∑ k : Fin n, u k.val • r k) = (∑ k ∈ E, u k.val • r k) + u b • r j + u a • r i := by
    rw [show b = j.val from rfl, show a = i.val from rfl,
      Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [replaceBlocks]
  have hE : (∑ k ∈ E, Function.update (Function.update s a x) b y k.val • r k) =
      ∑ k ∈ E, Function.update s a (x + y) k.val • r k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkj, hki, _⟩ := Finset.mem_erase.mp hk |>.imp_right Finset.mem_erase.mp
    have hka : k.val ≠ a := fun h => hki (Fin.ext h)
    have hkb : k.val ≠ b := fun h => hkj (Fin.ext h)
    simp [Function.update_of_ne hka, Function.update_of_ne hkb]
  rw [hE]
  simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
    hs, zero_smul, add_zero, add_smul]
  rw [show r j = r i from hr.symm]
  abel

/-- If two lines have the same line vector, the integrand depends only on the sum of their lengths.
-/
private theorem slowIntegrand_merge (v : PhotonWord) (d : ℝ) (t : Times) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) {a b : ℕ} (ha : a < lineCount v) (hb : b < lineCount v) (hab : a ≠ b)
    (hr : lineVector v a = lineVector v b) (s : ℕ → ℝ) (hs : s b = 0) (x y : ℝ) :
    slowIntegrand v d t F pr ki (Function.update (Function.update s a x) b y) =
      slowIntegrand v d t F pr ki (Function.update s a (x + y)) := by
  let u := Function.update (Function.update s a x) b y
  let w := Function.update s a (x + y)
  have hA : gram v t (fun e => u e) = gram v t (fun e => w e) := by
    unfold gram
    rw [sum_smul_merge ha hb hab (fun e => vecMulVec (lineVector v e) (lineVector v e))
      (by simp only [hr]) s hs x y]
  have hsrc : source v (fun e => u e) = source v (fun e => w e) :=
    sum_smul_merge ha hb hab (fun e => lineVector v e) hr s hs x y
  change slowIntegrand v d t F pr ki u = slowIntegrand v d t F pr ki w
  simp only [slowIntegrand, gaussianWeight, one_pow, sub_self, mul_zero, zero_add, one_mul,
      exponent, traceMoment, wordFactors,
    lineNumerator, lineMean, gramInv, hA, hsrc]

/-- The lengths stay nonnegative if one length is replaced by a nonnegative number. -/
private theorem update_nonneg_of_nonneg {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (e : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ Function.update s e x k := by
  by_cases h : k = e
  · subst k; simpa using hx
  · simpa only [Function.update_of_ne h] using hs k

/-- The lengths stay nonnegative with a new line of length zero. -/
private theorem insertZeroLine_nonneg (p : ℕ) {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (k : ℕ) :
    0 ≤ insertZeroLine p s k := by
  unfold insertZeroLine
  split <;> first | exact hs _ | split <;> first | exact le_rfl | exact hs _

/-- The change of a length before the new line commutes with the insertion of the line. -/
private theorem insertZeroLine_update {p e : ℕ} (he : e < p) (s : ℕ → ℝ) (x : ℝ) :
    insertZeroLine p (Function.update s e x) = Function.update (insertZeroLine p s) e x := by
  funext k
  by_cases hke : k = e
  · subst k
    simp [insertZeroLine, he]
  · rw [Function.update_of_ne hke]
    by_cases h : k < p
    · simp [insertZeroLine, h, Function.update_of_ne hke]
    · by_cases hkp : k = p
      · simp [insertZeroLine, hkp]
      · have hs : k - 1 ≠ e := by omega
        simp [insertZeroLine, h, hkp, Function.update_of_ne hs]

/-- The derivative of the integrand along the whole half-line of one length. -/
private theorem hasDerivAt_slowIntegrand_line {v : PhotonWord} (hv : IsClosedCovered v) (d : ℝ)
    {t : Times} (ht : t ∈ orth Photon) {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hF : HasClosedIndices F pr ki v) {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) {e : ℕ} (he : e < lineCount v)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x => slowIntegrand v d t F pr ki (Function.update s e x))
      (slowIntegrand (insertPoint .unit (insertPoint .unit v e) e) d t F pr ki
        (Function.update (insertZeroLine (e + 1) (insertZeroLine (e + 1) s)) e u) -
        2 * slowIntegrand (insertPoint .unit v e) d t F pr ki (Function.update (insertZeroLine (e +
            1) s) e u)) u := by
  have h := hasDerivAt_slowIntegrand v d t ht F pr ki hv.2.1 hF (Function.update s e u)
      (update_nonneg_of_nonneg hs e hu) e he
  simpa only [Function.update_self, Function.update_idem, insertZeroLine_update (Nat.lt_succ_self
      e)]
    using h

/-- The integrand decays exponentially in the length of one line. -/
private theorem abs_slowIntegrand_line_le {v : PhotonWord} (hv : IsClosedCovered v) {d : ℝ}
    (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) {e : ℕ} (he : e < lineCount v) :
    ∃ C c : ℝ, 0 < c ∧ ∀ x ≥ 0,
      |slowIntegrand v d t F pr ki (Function.update s e x)| ≤ C * Real.exp (-c * x) := by
  obtain ⟨C, c, hc, h⟩ := abs_slowIntegrand_le_exp v hv d hd t ht F pr ki
  refine ⟨max C 0, c, hc, fun x hx => ?_⟩
  have hsum : x ≤ ∑ k ∈ Finset.range (lineCount v), Function.update s e x k := by
    simpa using Finset.single_le_sum
      (fun k (_ : k ∈ Finset.range (lineCount v)) => update_nonneg_of_nonneg hs e hx k)
          (Finset.mem_range.mpr he)
  refine (h _ (update_nonneg_of_nonneg hs e hx)).trans ?_
  exact mul_le_mul (le_max_left _ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr hc.le)))
    (Real.exp_pos _).le (le_max_right _ _)

/-- A continuous function with exponential decay is integrable with every power as a weight. -/
private theorem integrableOn_pow_mul {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (h : ∃ C c : ℝ, 0 < c ∧ ∀ x ≥ 0, |g x| ≤ C * Real.exp (-c * x)) (n : ℕ) :
    IntegrableOn (fun x => x ^ n * g x) (Ioi 0) := by
  obtain ⟨C, c, hc, hbound⟩ := h
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg n)) one_pos hc
  have henv : IntegrableOn (fun x : ℝ => C * (x ^ n * Real.exp (-c * x))) (Ioi 0) := by
    simpa only [IntegrableOn, Real.rpow_natCast, Real.rpow_one] using hint.const_mul C
  apply Integrable.mono' henv
  · have hcont : ContinuousOn (fun x => x ^ n * g x) (Ioi 0) :=
      ((continuous_id.pow n).continuousOn.mul hg).mono Ioi_subset_Ici_self
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 ≤ x := (mem_Ioi.mp hx).le
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx']
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hbound x hx') (pow_nonneg hx' _)

/-- A function with exponential decay, times its argument, tends to zero. -/
private theorem tendsto_length_mul {g : ℝ → ℝ}
    (h : ∃ C c : ℝ, 0 < c ∧ ∀ x ≥ 0, |g x| ≤ C * Real.exp (-c * x)) :
    Tendsto (fun x => x * g x) atTop (𝓝 0) := by
  obtain ⟨C, c, hc, hbound⟩ := h
  apply squeeze_zero_norm' (a := fun x : ℝ => C * (x * Real.exp (-c * x)))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hbound x hx) hx
  · have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
    simpa only [Real.rpow_one, mul_zero] using hlim.const_mul C

/-- The integral over two positive lengths of a function of their sum has the sum as a weight. -/
private theorem integral_integral_add {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hi : IntegrableOn (fun x => x * g x) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), g (x + y)) =
      ∫ u in Ioi (0 : ℝ), u * g u := by
  have hgC : ContinuousOn (fun x => (g x : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn hg
  have hiC : IntegrableOn (laplaceWeight (0 + 0 + 1) (fun x => (g x : ℂ))) (Ioi 0) := by
    change IntegrableOn (fun x : ℝ => (x : ℂ) ^ 1 / (↑(Nat.factorial 1) : ℂ) * (g x : ℂ)) (Ioi 0)
    simpa using hi.ofReal (𝕜 := ℂ)
  apply Complex.ofReal_injective
  simpa [laplaceWeight, ← Complex.ofReal_mul, integral_complex_ofReal] using
    integral_integral_laplaceWeight 0 0 (F := fun x => (g x : ℂ)) hgC hiC

/-- Integration by parts against the length; both ends give no contribution. -/
private theorem integral_mul_deriv {f g₂ g₃ : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (g₃ x - 2 * g₂ x) x)
    (hi : IntegrableOn f (Ioi 0)) (hi₂ : IntegrableOn (fun x => x * g₂ x) (Ioi 0))
    (hi₃ : IntegrableOn (fun x => x * g₃ x) (Ioi 0))
    (htop : Tendsto (fun x => x * f x) atTop (𝓝 0)) :
    (∫ x in Ioi (0 : ℝ), x * g₃ x) =
      2 * (∫ x in Ioi (0 : ℝ), x * g₂ x) - ∫ x in Ioi (0 : ℝ), f x := by
  let g : ℝ → ℝ := fun x => x * g₃ x - 2 * (x * g₂ x)
  have hig : IntegrableOn g (Ioi 0) := hi₃.sub (hi₂.const_mul 2)
  have hderiv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt (fun u => u * f u) (f x + g x) x := by
    have h : HasDerivAt (fun u => u * f u) (1 * f x + x * (g₃ x - 2 * g₂ x)) x :=
      (hasDerivAt_id x).mul (hf x hx)
    convert h using 1
    change f x + (x * g₃ x - 2 * (x * g₂ x)) = 1 * f x + x * (g₃ x - 2 * g₂ x)
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hderiv 0 le_rfl).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x hx.le) (hi.add hig) htop
  change (∫ x in Ioi (0 : ℝ), f x + g x) = 0 - 0 * f 0 at h
  rw [integral_add hi hig] at h
  have hg : (∫ x in Ioi (0 : ℝ), g x) =
      (∫ x in Ioi (0 : ℝ), x * g₃ x) - 2 * ∫ x in Ioi (0 : ℝ), x * g₂ x := by
    unfold g
    rw [integral_sub hi₃ (hi₂.const_mul 2), integral_const_mul]
  rw [hg] at h
  linarith

/-- The integral over the lengths of two lines with the same line vector. -/
private theorem integral_integral_merge (v : PhotonWord) (d : ℝ) (t : Times) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) {a b : ℕ} (ha : a < lineCount v) (hb : b < lineCount v) (hab : a ≠ b)
    (hr : lineVector v a = lineVector v b) (s : ℕ → ℝ) (hs : s b = 0)
    (hc : ContinuousOn (fun x => slowIntegrand v d t F pr ki (Function.update s a x)) (Ici 0))
    (hi : IntegrableOn (fun x => x * slowIntegrand v d t F pr ki (Function.update s a x)) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      slowIntegrand v d t F pr ki (Function.update (Function.update s b y) a x)) =
      ∫ u in Ioi (0 : ℝ), u * slowIntegrand v d t F pr ki (Function.update s a u) := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      slowIntegrand v d t F pr ki (Function.update s a (x + y)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
        rw [← Function.update_comm (β := fun _ : ℕ => ℝ) hab x y s]
        exact slowIntegrand_merge v d t F pr ki ha hb hab hr s hs x y
    _ = _ := integral_integral_add hc hi

/-- **Integration by parts over the parts of a line** that is split by two unit points: the
integrand with two points, integrated over the two outer lengths at the inner length zero, is twice
the integral with one point minus the integral of the word itself. -/
theorem integral_zero_line :
    ∀ v, IsClosedCovered v → ∀ d ∈ dimBand, ∀ t ∈ orth Photon, ∀ F pr ki,
      HasClosedIndices F pr ki v → ∀ s : ℕ → ℝ, (∀ e, 0 ≤ s e) → ∀ e < lineCount v,
      (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        slowIntegrand (insertPoint .unit (insertPoint .unit v e) e) d t F pr ki
          (Function.update (Function.update
            (insertZeroLine (e + 1) (insertZeroLine (e + 1) s)) (e + 2) y) e x)) =
      2 * (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        slowIntegrand (insertPoint .unit v e) d t F pr ki
          (Function.update (Function.update (insertZeroLine (e + 1) s) (e + 1) y) e x)) -
      ∫ x in Ioi (0 : ℝ), slowIntegrand v d t F pr ki (Function.update s e x) := by
  intro v hv d hd t ht F pr ki hF s hs e he
  let v₂ := insertPoint .unit v e
  let v₃ := insertPoint .unit v₂ e
  let s₂ := insertZeroLine (e + 1) s
  let s₃ := insertZeroLine (e + 1) s₂
  let f (x : ℝ) := slowIntegrand v d t F pr ki (Function.update s e x)
  let g₂ (x : ℝ) := slowIntegrand v₂ d t F pr ki (Function.update s₂ e x)
  let g₃ (x : ℝ) := slowIntegrand v₃ d t F pr ki (Function.update s₃ e x)
  have h₂ : lineCount v₂ = lineCount v + 1 := lineCount_insertPoint v _ he
  have he₂ : e < lineCount v₂ := by omega
  have h₃ : lineCount v₃ = lineCount v₂ + 1 := lineCount_insertPoint v₂ _ he₂
  have he₃ : e < lineCount v₃ := by omega
  have hv₂ : IsClosedCovered v₂ := isClosedCovered_insertUnit hv he
  have hv₃ : IsClosedCovered v₃ := isClosedCovered_insertUnit hv₂ he₂
  have hs₂ : ∀ k, 0 ≤ s₂ k := insertZeroLine_nonneg _ hs
  have hs₃ : ∀ k, 0 ≤ s₃ k := insertZeroLine_nonneg _ hs₂
  have hF₂ : HasClosedIndices F pr ki v₂ := hasClosedIndices_insertUnit hF he
  have hF₃ : HasClosedIndices F pr ki v₃ := hasClosedIndices_insertUnit hF₂ he₂
  have hf (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (g₃ x - 2 * g₂ x) x :=
    hasDerivAt_slowIntegrand_line hv d ht hF hs he hx
  have hcf : ContinuousOn f (Ici 0) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn g₂ (Ici 0) := fun x hx =>
    (hasDerivAt_slowIntegrand_line hv₂ d ht hF₂ hs₂ he₂
        (mem_Ici.mp hx)).continuousAt.continuousWithinAt
  have hc₃ : ContinuousOn g₃ (Ici 0) := fun x hx =>
    (hasDerivAt_slowIntegrand_line hv₃ d ht hF₃ hs₃ he₃
        (mem_Ici.mp hx)).continuousAt.continuousWithinAt
  have hdec := abs_slowIntegrand_line_le hv hd ht F pr ki hs he
  have hi : IntegrableOn f (Ioi 0) := by simpa [f] using integrableOn_pow_mul hcf hdec 0
  have hi₂ : IntegrableOn (fun x => x * g₂ x) (Ioi 0) := by
    simpa only [pow_one] using
      integrableOn_pow_mul hc₂ (abs_slowIntegrand_line_le hv₂ hd ht F pr ki hs₂ he₂) 1
  have hi₃ : IntegrableOn (fun x => x * g₃ x) (Ioi 0) := by
    simpa only [pow_one] using
      integrableOn_pow_mul hc₃ (abs_slowIntegrand_line_le hv₃ hd ht F pr ki hs₃ he₃) 1
  have hr := lineVector_insertUnit_eq v e
  have hsplit₂ := integral_integral_merge v₂ d t F pr ki he₂ (show e + 1 < lineCount v₂ by omega)
    (by omega) hr.1 s₂ (by simp [s₂, insertZeroLine]) hc₂ hi₂
  have hsplit₃ := integral_integral_merge v₃ d t F pr ki he₃ (show e + 2 < lineCount v₃ by omega)
    (by omega) hr.2 s₃ (by simp [s₃, s₂, insertZeroLine]) hc₃ hi₃
  change (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
    slowIntegrand v₃ d t F pr ki (Function.update (Function.update s₃ (e + 2) y) e x)) =
      2 * (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        slowIntegrand v₂ d t F pr ki (Function.update (Function.update s₂ (e + 1) y) e x)) -
      ∫ x in Ioi (0 : ℝ), f x
  rw [hsplit₃, hsplit₂]
  exact integral_mul_deriv hf hi hi₂ hi₃ (tendsto_length_mul hdec)

end

end QED.FourLoop.GroupV.Word

end
