/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions
import QED.FourLoop.GroupV.HardLimit.WardIntegrable
import QED.FourLoop.GroupV.HardLimit.WardDerivative
import QED.FourLoop.GroupV.HardLimit.SlowPairings
import QED.FourLoop.GroupV.HardLimit.WordLemmas
import QED.FourLoop.GroupV.WordPlacement
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.List.InsertIdx
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Ward identity for hard words

`hardNumbers_vertex_eq_neg_vector`: for each line of a hard word with at most five lines, the number
of the word with the external vertex in this line is `-1` times the vector part of the line.

The word with the external vertex has one line more. Its integrand depends on the two parts of the
split line only through their sum (`vertexCoeff_add_lengths`), so the integral over the two parts is
the integral over the length of the line times this length. By `hasDerivAt_mul_vectorPart` the sum
of the two integrands is a derivative in the length, and `abs_vectorPart_le` shows that there is no
term from infinity.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical
open Matrix
open QED.FourLoop.GroupV.Word.Matching (hasDerivAt_mul_vectorPart)

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The line before the external vertex is the line `e` of the word. -/
private theorem lineVector_insertPoint_before (c : PhotonWord) (e : ℕ) :
    lineVector (insertPoint .external c e) e = lineVector c e := by
  funext i
  simp [lineVector, photonsOver, insertPoint, List.take_insertIdx_eq_take_of_le _ _ _ _ le_rfl]

/-- The line behind the external vertex is also the line `e` of the word. -/
private theorem lineVector_insertPoint_after (c : PhotonWord) {e : ℕ} (he : e < lineCount c) :
    lineVector (insertPoint .external c e) (e + 1) = lineVector c e := by
  have hc : e + 1 ≤ c.length := by unfold lineCount at he; omega
  have hlen := List.length_insertIdx_of_le_length hc (Point.external : Point 4)
  have hi : e + 1 < (c.insertIdx (e + 1) .external).length := by omega
  have htake : (insertPoint .external c e).take (e + 1 + 1) = c.take (e + 1) ++ [.external] := by
    unfold insertPoint
    rw [List.take_succ_eq_append_getElem hi, List.getElem_insertIdx_self,
      List.take_insertIdx_eq_take_of_le _ _ _ _ le_rfl]
  funext i
  simp [lineVector, photonsOver, htake, List.count_append]

/-- The change of a length before the inserted zero can be done first. -/
private theorem insertZeroLine_update_before (s : ℕ → ℝ) {e p : ℕ} (he : e < p) (x : ℝ) :
    insertZeroLine p (Function.update s e x) = Function.update (insertZeroLine p s) e x := by
  funext f
  rcases lt_trichotomy f p with hf | rfl | hf
  · by_cases h : f = e
    · subst f
      simp [insertZeroLine, he]
    · simp [insertZeroLine, hf, Function.update_of_ne h]
  · simp [insertZeroLine, Function.update_of_ne (ne_of_gt he)]
  · have h : f ≠ e := by omega
    have hprev : f - 1 ≠ e := by omega
    simp [insertZeroLine, not_lt_of_ge hf.le, ne_of_gt hf, Function.update_of_ne h,
      Function.update_of_ne hprev]

/-- The change of one length, for the lengths of finitely many lines. -/
private theorem restrict_update {n : ℕ} (s : ℕ → ℝ) (j : Fin n) (x : ℝ) :
    (fun f : Fin n => Function.update s j.val x f.val) =
      Function.update (fun f : Fin n => s f.val) j x :=
  Function.update_comp_eq_of_injective' s Fin.val_injective j x

/-- Without momentum the factors of a word do not depend on the lengths. -/
private theorem wordFactors_zero_congr (v : PhotonWord) (t : Times) (s u : Fin (lineCount v) → ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) :
    wordFactors v (.idx 0) (.idx 1) t 0 s σ = wordFactors v (.idx 0) (.idx 1) t 0 u σ := by
  simp only [wordFactors, lineNumerator, zero_mul]

/-- The integrand of a word without mass depends on the lengths only through the matrix. -/
private theorem masslessIntegrand_congr_gram (v : PhotonWord) (d : ℝ) (F : List (Factor ℝ))
    (X : Finset (Fin (lineCount v))) (t : Times) (s u : Fin (lineCount v) → ℝ)
    (hA : gram v t s = gram v t u) :
    masslessIntegrand v d F X t s = masslessIntegrand v d F X t u := by
  simp only [masslessIntegrand, gramInv, hA, wordFactors_zero_congr v t s u]

/-- **The word with the external vertex** depends on the two parts of the split line only through
their sum. -/
theorem vertexCoeff_add_lengths (c : PhotonWord) (d : ℝ) (t : Times) (e : ℕ) (he : e < lineCount c)
    (s : ℕ → ℝ) (x y : ℝ) :
    vertexCoeff c d e t (fun f => Function.update (Function.update (insertZeroLine (e + 1) s) (e +
        1) y) e x f) =
      vertexCoeff c d e t (fun f => insertZeroLine (e + 1) (Function.update s e (x + y)) f) := by
  let v := insertPoint .external c e
  have hlen : lineCount v = lineCount c + 1 := lineCount_insertPoint c .external he
  let j : Fin (lineCount v) := ⟨e, by omega⟩
  let k : Fin (lineCount v) := ⟨e + 1, by omega⟩
  let u (f : Fin (lineCount v)) := insertZeroLine (e + 1) s f
  have hjk : j ≠ k := by
    intro h
    have hval : e = e + 1 := congrArg Fin.val h
    omega
  have hrow : lineVector v k = lineVector v j :=
    (lineVector_insertPoint_after c he).trans (lineVector_insertPoint_before c e).symm
  have huk : u k = 0 := by simp [u, k, insertZeroLine]
  unfold vertexCoeff
  congr 1
  apply masslessIntegrand_congr_gram
  rw [insertZeroLine_update_before s (Nat.lt_succ_self e) (x + y)]
  change gram v t (fun f => Function.update (Function.update (insertZeroLine (e + 1) s) k.val y)
      j.val x f.val) =
    gram v t (fun f => Function.update (insertZeroLine (e + 1) s) j.val (x + y) f.val)
  rw [restrict_update (Function.update (insertZeroLine (e + 1) s) k.val y) j x,
    restrict_update (insertZeroLine (e + 1) s) k y,
    restrict_update (insertZeroLine (e + 1) s) j (x + y)]
  change gram v t (Function.update (Function.update u k y) j x) =
    gram v t (Function.update u j (x + y))
  rw [gram_update (s := Function.update u k y) j x, gram_update (s := u) k y,
    gram_update (s := u) j (x + y), Function.update_of_ne hjk, huk, sub_zero, hrow,
    add_assoc, ← add_smul, show y + (x - u j) = x + y - u j by ring]

/-! ### Decay in one length -/

/-- The lengths with the whole length before the external vertex have a zero behind it. -/
private theorem lengthsAfterInsert_external (c : PhotonWord) {e : ℕ} (he : e < lineCount c)
    (s : ℕ → ℝ) :
    lengthsAfterInsert c .external e (fun f => s f.val) = fun f =>
        insertZeroLine (e + 1) s f.val := by
  have hlen := lineCount_insertPoint c .external he
  funext f
  have hline : f.val < lineCount c + 1 := by simpa only [hlen] using f.isLt
  rcases lt_trichotomy f.val (e + 1) with hf | hf | hf
  · have hle : f.val ≤ e := by omega
    have hlt : f.val < lineCount c := by omega
    simp [lengthsAfterInsert, insertZeroLine, hf, hle, hlt, hf.ne]
  · simp [lengthsAfterInsert, insertZeroLine, hf]
  · have hlt : f.val - 1 < lineCount c := by omega
    have hnle : ¬ f.val ≤ e := by omega
    simp [lengthsAfterInsert, insertZeroLine, hf.not_gt, hf.ne', hnle, hlt]

/-- The matrix of one line is positive semidefinite. -/
private theorem lineVector_form_nonneg (r : Times) : (vecMulVec r r).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star r

/-- The determinant is linear in the length of one line. -/
private theorem det_rank_one {M : Matrix Photon Photon ℝ} (hM : M.PosDef) (r : Times) (x : ℝ) :
    (M + x • vecMulVec r r).det = M.det * (1 + x * (r ⬝ᵥ (M⁻¹ *ᵥ r))) := by
  rw [← smul_vecMulVec, vecMulVec_eq Unit,
    det_add_replicateCol_mul_replicateRow ((isUnit_iff_isUnit_det M).mp hM.isUnit),
    Matrix.mul_assoc, ← replicateCol_mulVec, det_unique (n := Unit), Matrix.add_apply,
    one_apply_eq, replicateRow_mul_replicateCol_apply, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- A negative power of the determinant falls like the same power of `1 + x` in the length `x` of a
line that is not zero. -/
private theorem det_rank_decay {M : Matrix Photon Photon ℝ} (hM : M.PosDef) {r : Times} (hr : r ≠ 0)
    {p : ℝ} (hp : p ≤ 0) :
    ∃ D : ℝ, ∀ x : ℝ, 0 ≤ x →
      (M + x • vecMulVec r r).det ^ p ≤ D * (1 + x) ^ p := by
  let q := r ⬝ᵥ (M⁻¹ *ᵥ r)
  have hq : 0 < q := by
    simpa only [q, star_trivial] using hM.inv.dotProduct_mulVec_pos hr
  let a := min M.det (M.det * q)
  have ha : 0 < a := lt_min hM.det_pos (mul_pos hM.det_pos hq)
  refine ⟨a ^ p, fun x hx => ?_⟩
  have hlower : a * (1 + x) ≤ (M + x • vecMulVec r r).det := calc
    _ = a + a * x := by ring
    _ ≤ M.det + (M.det * q) * x :=
      add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)
    _ = _ := by rw [det_rank_one hM r x]; dsimp only [q]; ring
  rw [← Real.mul_rpow ha.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hlower hp

/-- The inverse of a positive definite matrix solves the linear equation. -/
private theorem mulVec_inv_solve {M : Matrix Photon Photon ℝ} (hM : M.PosDef) (a : Times) :
    M *ᵥ (M⁻¹ *ᵥ a) = a := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det M).mp hM.isUnit), one_mulVec]

/-- The quadratic form of the inverse becomes smaller if a positive semidefinite matrix is added. -/
private theorem inverse_quadratic_le {M R : Matrix Photon Photon ℝ} (hM : M.PosDef)
    (hR : R.PosSemidef) (a : Times) :
    a ⬝ᵥ ((M + R)⁻¹ *ᵥ a) ≤ a ⬝ᵥ (M⁻¹ *ᵥ a) := by
  let y := (M + R)⁻¹ *ᵥ a
  let z := M⁻¹ *ᵥ a
  have hy : (M + R) *ᵥ y = a := mulVec_inv_solve (hM.add_posSemidef hR) a
  have hz : M *ᵥ z = a := mulVec_inv_solve hM a
  have hzy : z ⬝ᵥ (M *ᵥ y) = a ⬝ᵥ y := by
    simpa only [star_trivial, hz, dotProduct_comm y a] using
      hM.isHermitian.star_dotProduct_mulVec_comm z y
  have hyy : y ⬝ᵥ (M *ᵥ y) ≤ a ⬝ᵥ y := calc
    _ ≤ y ⬝ᵥ (M *ᵥ y) + y ⬝ᵥ (R *ᵥ y) := le_add_of_nonneg_right (by
      simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg y)
    _ = _ := by rw [← dotProduct_add, ← add_mulVec, hy, dotProduct_comm]
  have hsq := hM.posSemidef.dotProduct_mulVec_nonneg (z - y)
  simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, hz, hzy,
    dotProduct_comm z a, dotProduct_comm y a] at hsq
  change a ⬝ᵥ y ≤ a ⬝ᵥ z
  linarith only [hsq, hyy]

/-- The pairings with the inverse stay bounded if a positive semidefinite matrix is added. -/
private theorem inverse_pair_abs_le {M R : Matrix Photon Photon ℝ} (hM : M.PosDef)
    (hR : R.PosSemidef) (a b : Times) :
    |a ⬝ᵥ ((M + R)⁻¹ *ᵥ b)| ≤ ((a ⬝ᵥ (M⁻¹ *ᵥ a)) + (b ⬝ᵥ (M⁻¹ *ᵥ b))) / 2 := by
  let N := (M + R)⁻¹
  have hN : N.PosDef := (hM.add_posSemidef hR).inv
  have hsym : b ⬝ᵥ (N *ᵥ a) = a ⬝ᵥ (N *ᵥ b) := by
    simpa only [star_trivial] using hN.isHermitian.star_dotProduct_mulVec_comm b a
  have hplus := hN.posSemidef.dotProduct_mulVec_nonneg (a + b)
  have hminus := hN.posSemidef.dotProduct_mulVec_nonneg (a - b)
  simp only [star_trivial, mulVec_add, dotProduct_add, add_dotProduct, hsym] at hplus
  simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, hsym] at hminus
  have ha : a ⬝ᵥ (N *ᵥ a) ≤ a ⬝ᵥ (M⁻¹ *ᵥ a) := inverse_quadratic_le hM hR a
  have hb : b ⬝ᵥ (N *ᵥ b) ≤ b ⬝ᵥ (M⁻¹ *ᵥ b) := inverse_quadratic_le hM hR b
  change |a ⬝ᵥ (N *ᵥ b)| ≤ _
  exact abs_le.mpr ⟨by linarith only [hplus, ha, hb], by linarith only [hminus, ha, hb]⟩

/-- The integrand of a word without mass falls like the power `-d / 2` of the length of a line. -/
private theorem abs_masslessIntegrand_update_le (v : PhotonWord) (d : ℝ) (hd : -d / 2 ≤ 0)
    (F : List (Factor ℝ)) (X : Finset (Fin (lineCount v))) (t : Times) (ht : t ∈ orth Photon)
    (s : Fin (lineCount v) → ℝ) (hs : ∀ f, 0 ≤ s f) (j : Fin (lineCount v))
    (hj : lineVector v j ≠ 0) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x →
      |masslessIntegrand v d F X t (Function.update s j x)| ≤ C * (1 + x) ^ (-d / 2) := by
  let s0 := Function.update s j 0
  let M := gram v t s0
  let R := vecMulVec (lineVector v j) (lineVector v j)
  have hs0 (f : Fin (lineCount v)) : 0 ≤ s0 f := by
    by_cases h : f = j <;> simp [s0, h, hs]
  have hM : M.PosDef := gram_posDef v ht hs0
  obtain ⟨D, hD⟩ := det_rank_decay hM hj hd
  let q (f : Fin (lineCount v)) := lineVector v f ⬝ᵥ (M⁻¹ *ᵥ lineVector v f)
  have hq (f : Fin (lineCount v)) : 0 ≤ q f := by
    simpa only [q, star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg (lineVector v f)
  let bound (σ : Equiv.Perm (Fin (lineCount v))) (f : Fin (lineCount v)) :=
    if f < σ f then (q f + q (σ f)) / 4 else 1
  let trace (σ : Equiv.Perm (Fin (lineCount v))) :=
    wordTrace d (fun a b : ℝ => -(a * b)) 1 (F ++ wordFactors v (.idx 0) (.idx 1) t 0 s0 σ)
  let K := ∑ σ ∈ pairingsOff (lineCount v) X, (∏ f, bound σ f) * |trace σ|
  have hK : 0 ≤ K := by
    refine Finset.sum_nonneg (fun σ _ => mul_nonneg (Finset.prod_nonneg ?_) (abs_nonneg _))
    intro f _
    dsimp only [bound]
    split
    · exact div_nonneg (add_nonneg (hq _) (hq _)) (by norm_num)
    · exact zero_le_one
  refine ⟨D * K, fun x hx => ?_⟩
  let sx := Function.update s j x
  have hA : gram v t sx = M + x • R := by
    simpa only [s0, M, R, sx, Function.update_idem, Function.update_self, sub_zero] using
      gram_update (s := s0) j x
  have hR : (x • R).PosSemidef := (lineVector_form_nonneg (lineVector v j)).smul hx
  have hdet : 0 ≤ (gram v t sx).det := by
    rw [hA]
    exact (hM.add_posSemidef hR).det_pos.le
  let term (σ : Equiv.Perm (Fin (lineCount v))) (f : Fin (lineCount v)) :=
    if f < σ f then gramInv v t sx (lineVector v f) (lineVector v (σ f)) / 2 else 1
  have hterm (σ : Equiv.Perm (Fin (lineCount v))) (f : Fin (lineCount v)) :
      |term σ f| ≤ bound σ f := by
    by_cases hf : f < σ f
    · simp only [term, bound, ite_eq_left hf, abs_div, abs_of_pos (show 0 < (2 : ℝ) by norm_num),
        gramInv, hA]
      have hpair := inverse_pair_abs_le hM hR (lineVector v f) (lineVector v (σ f))
      change |lineVector v f ⬝ᵥ ((M + x • R)⁻¹ *ᵥ lineVector v (σ f))| ≤
          (q f + q (σ f)) / 2 at hpair
      linarith only [hpair]
    · simp [term, bound, hf]
  have hsum : |∑ σ ∈ pairingsOff (lineCount v) X, (∏ f, term σ f) * trace σ| ≤ K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun f _ => abs_nonneg _) (fun f _ => hterm σ f)) (abs_nonneg _)
  change |masslessIntegrand v d F X t sx| ≤ _
  simp only [masslessIntegrand, wordFactors_zero_congr v t sx s0, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow,
    one_mul, abs_of_nonneg (Real.rpow_nonneg hdet _)]
  calc
    _ ≤ (gram v t sx).det ^ (-d / 2) * K :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hdet _)
    _ ≤ (D * (1 + x) ^ (-d / 2)) * K :=
      mul_le_mul_of_nonneg_right (by rw [hA]; exact hD x hx) hK
    _ = (D * K) * (1 + x) ^ (-d / 2) := mul_right_comm _ _ _

/-- **The vector part of the line `e`** falls like the power `-d / 2` of the length of `e`. -/
theorem abs_vectorPart_le (c : PhotonWord) (hc : IsHardWord c) (d : ℝ) (hd : d ∈ dimBand)
    (t : Times) (ht : t ∈ orth Photon) (e : ℕ) (he : e < lineCount c) (s : ℕ → ℝ)
    (hs : ∀ f, 0 ≤ s f) :
    ∃ C : ℝ, ∀ x, 0 ≤ x → |vectorPart c d e t (fun f => Function.update s e x f)| ≤
        C * (1 + x) ^ (-d / 2) := by
  let v := insertPoint .external c e
  have hlen : lineCount v = lineCount c + 1 := lineCount_insertPoint c .external he
  let j : Fin (lineCount v) := ⟨e, by omega⟩
  let u (f : Fin (lineCount v)) := insertZeroLine (e + 1) s f.val
  have hu (f : Fin (lineCount v)) : 0 ≤ u f := by
    dsimp only [u, insertZeroLine]
    split
    · exact hs _
    · split
      · exact le_rfl
      · exact hs _
  obtain ⟨i, hi⟩ := hc.1.2.2 e he
  have hj : lineVector v j ≠ 0 := by
    have hr : lineVector v j i = 1 := by
      change lineVector (insertPoint .external c e) e i = 1
      rw [lineVector_insertPoint_before]
      simp [lineVector, hi]
    intro h
    have hz : lineVector v j i = 0 := congrFun h i
    exact one_ne_zero (hr.symm.trans hz)
  have hd' : -d / 2 ≤ 0 := by
    have h : (4 : ℝ) ≤ d := hd.1
    linarith
  let X : Finset (Fin (lineCount v)) := Finset.univ.filter fun f => f.val = e ∨ f.val = e + 1
  obtain ⟨K, hK⟩ := abs_masslessIntegrand_update_le v d hd' [externalFactor] X t ht u hu j hj
  refine ⟨K / |-(4 * d)|, fun x hx => ?_⟩
  have hlen' : lengthsAfterInsert c .external e (fun f => Function.update s e x f.val) =
      Function.update u j x := by
    rw [lengthsAfterInsert_external c he, insertZeroLine_update_before s (Nat.lt_succ_self e) x]
    exact restrict_update (insertZeroLine (e + 1) s) j x
  rw [vectorPart, hlen', abs_div, abs_neg, ← mul_div_right_comm]
  exact div_le_div_of_nonneg_right (hK x hx) (abs_nonneg _)

/-- The lengths with one more length at the place `e`. -/
private abbrev insertLength {n : ℕ} (e : Fin (n + 1)) :
    ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) e).symm

/-- This preserves the measure. -/
private theorem measurePreserving_insertLength {n : ℕ} (e : Fin (n + 1)) :
    MeasurePreserving (insertLength e) ((lengthsMeasure n).prod rayMeasure) (lengthsMeasure (n +
        1)) := by
  simp only [lengthsMeasure_eq_pi]
  exact ((measurePreserving_piFinSuccAbove (fun _ => rayMeasure) e).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) e)).comp Measure.measurePreserving_swap

/-- The lengths with two more lengths one after the other. -/
private abbrev insertTwoLengths {n : ℕ} (e : Fin (n + 1)) :
    (((Fin n → ℝ) × ℝ) × ℝ) ≃ᵐ (Fin (n + 2) → ℝ) :=
  ((insertLength e).prodCongr (MeasurableEquiv.refl ℝ)).trans (insertLength e.succ)

/-- This preserves the measure. -/
private theorem measurePreserving_insertTwoLengths {n : ℕ} (e : Fin (n + 1)) :
    MeasurePreserving (insertTwoLengths e) (((lengthsMeasure n).prod rayMeasure).prod rayMeasure)
        (lengthsMeasure (n + 2)) :=
  (measurePreserving_insertLength e.succ).comp
    ((measurePreserving_insertLength e).prod (MeasurePreserving.id rayMeasure))

/-- Two numbers `x`, `y` go to the sum `x + y` and `x`. -/
private abbrev sumShear : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.shearAddRight ℝ).trans MeasurableEquiv.prodComm

/-- The same map with a parameter. -/
private abbrev sumCoordinates {α : Type*} [MeasurableSpace α] :
    ((α × ℝ) × ℝ) ≃ᵐ ((α × ℝ) × ℝ) :=
  MeasurableEquiv.prodAssoc.trans <|
    ((MeasurableEquiv.refl α).prodCongr sumShear).trans MeasurableEquiv.prodAssoc.symm

/-- The pairs `(u, x)` with `0 < x < u`. -/
private def positiveSlice {α : Type*} : Set ((α × ℝ) × ℝ) := {p | p.2 ∈ Ioo 0 p.1.2}

/-- This map takes the pairs of positive numbers to the pairs `(u, x)` with `0 < x < u` and
preserves the measure. -/
private theorem measurePreserving_sumCoordinates {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] :
    MeasurePreserving (sumCoordinates (α := α)) ((μ.prod rayMeasure).prod rayMeasure)
      (((μ.prod volume).prod volume).restrict positiveSlice) := by
  have hs : MeasurePreserving sumShear (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prod_add volume volume)
  have ha := measurePreserving_prodAssoc μ (volume : Measure ℝ) (volume : Measure ℝ)
  have hfull : MeasurePreserving (sumCoordinates (α := α))
      ((μ.prod volume).prod volume) ((μ.prod volume).prod volume) :=
    (ha.symm MeasurableEquiv.prodAssoc).comp (((MeasurePreserving.id μ).prod hs).comp ha)
  have hp : sumCoordinates ⁻¹' (positiveSlice (α := α)) = (univ ×ˢ Ioi 0) ×ˢ Ioi 0 := by
    ext p
    change (0 < p.1.2 ∧ p.1.2 < p.1.2 + p.2) ↔
      ((p.1.1 ∈ (univ : Set α) ∧ 0 < p.1.2) ∧ 0 < p.2)
    simp
  simpa only [hp, ← Measure.prod_restrict, Measure.restrict_univ] using
    hfull.restrict_preimage_emb (sumCoordinates (α := α)).measurableEmbedding positiveSlice

/-- The integral of a constant over `0 < x < u` is `u` times the constant. -/
private theorem integral_slice (u a : ℝ) :
    (∫ x, (Ioo 0 u).indicator (fun _ => a) x) = (Ioi 0).indicator (fun _ => u * a) u := by
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, measureReal_def,
    Real.volume_Ioo, sub_zero]
  by_cases hu : 0 < u
  · rw [indicator_of_mem (show u ∈ Ioi 0 from hu), ENNReal.toReal_ofReal hu.le]
  · rw [indicator_of_notMem (show u ∉ Ioi 0 from hu), ENNReal.ofReal_of_nonpos (le_of_not_gt hu),
      ENNReal.toReal_zero, zero_mul]

/-- **The integral over the two parts of a line** of a function of their sum is the integral over
the sum times this function. -/
private theorem integral_lengthsMerged {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (F : α → ℝ → ℝ)
    (hF : Integrable (fun p : (α × ℝ) × ℝ => F p.1.1 (p.1.2 +
      p.2)) ((μ.prod rayMeasure).prod rayMeasure)) :
    Integrable (fun p : α × ℝ => p.2 * F p.1 p.2) (μ.prod rayMeasure) ∧
      (∫ p : (α × ℝ) × ℝ, F p.1.1 (p.1.2 + p.2) ∂(μ.prod rayMeasure).prod rayMeasure) =
        ∫ p : α × ℝ, p.2 * F p.1 p.2 ∂μ.prod rayMeasure := by
  let G (p : (α × ℝ) × ℝ) := F p.1.1 p.1.2
  let K := (positiveSlice (α := α)).indicator G
  have hS : MeasurableSet (positiveSlice (α := α)) :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
  have hRay : MeasurableSet ((univ : Set α) ×ˢ Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hp := measurePreserving_sumCoordinates μ
  have hK : Integrable K ((μ.prod volume).prod volume) :=
    (integrable_indicator_iff hS).mpr
      ((hp.integrable_comp_emb sumCoordinates.measurableEmbedding).mp hF)
  have hslice (p : α × ℝ) :
      (∫ x : ℝ, K (p, x)) = (univ ×ˢ Ioi 0).indicator (fun q : α × ℝ => q.2 * F q.1 q.2) p := by
    change (∫ x : ℝ, (Ioo 0 p.2).indicator (fun _ => F p.1 p.2) x) = _
    rw [integral_slice]
    by_cases hu : 0 < p.2 <;> simp [hu]
  have hrestrict : (μ.prod volume).restrict ((univ : Set α) ×ˢ Ioi (0 : ℝ)) =
      μ.prod rayMeasure := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  constructor
  · have hi := (integrable_indicator_iff hRay).mp (by
      simpa only [hslice] using hK.integral_prod_left)
    simpa only [IntegrableOn, hrestrict] using hi
  · calc
      _ = ∫ p in positiveSlice, G p ∂(μ.prod volume).prod volume :=
        hp.integral_comp sumCoordinates.measurableEmbedding G
      _ = ∫ p, K p ∂(μ.prod volume).prod volume := (integral_indicator hS).symm
      _ = _ := by rw [integral_prod _ hK]; simp_rw [hslice, integral_indicator hRay, hrestrict]

/-- If `a + x * v` is the derivative of a function that is zero at both ends, the integral of
`x * v` is `-1` times the integral of `a`. -/
private theorem integral_of_mul_derivative {n : ℕ}
    (a : (Fin n → ℝ) × ℝ → ℝ) (v P : (Fin n → ℝ) → ℝ → ℝ)
    (ha : Integrable a ((lengthsMeasure n).prod rayMeasure))
    (hv : Integrable (fun p => p.2 * v p.1 p.2) ((lengthsMeasure n).prod rayMeasure))
    (hd : ∀ r ∈ orth (Fin n), ∀ x ≥ 0,
      HasDerivAt (fun y => y * P r y) (a (r, x) + x * v r x) x)
    (hlim : ∀ r ∈ orth (Fin n), Tendsto (fun x => x * P r x) atTop (𝓝 0)) :
    (∫ p, p.2 * v p.1 p.2 ∂(lengthsMeasure n).prod rayMeasure) =
      -(∫ p, a p ∂(lengthsMeasure n).prod rayMeasure) := by
  have h : Integrable (fun p => a p + p.2 * v p.1 p.2) ((lengthsMeasure n).prod rayMeasure) :=
      ha.add hv
  have hzero : (∫ p, a p + p.2 * v p.1 p.2 ∂(lengthsMeasure n).prod rayMeasure) = 0 := by
    rw [integral_prod _ h]
    refine (integral_congr_ae ?_).trans (integral_zero (Fin n → ℝ) ℝ)
    filter_upwards [h.prod_right_ae, ae_restrict_mem (μ := volume)
      (measurableSet_orth (ι := Fin n))] with r hr hro
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (hd r hro) hr (hlim r hro)
  rw [integral_add ha hv] at hzero
  linarith

/-- If `f` falls like the power `-d / 2` with `d ≥ 4`, then `x * f x` tends to zero. -/
private theorem tendsto_mul_zero_of_decay {d C : ℝ} (hd : 4 ≤ d) (f : ℝ → ℝ)
    (h : ∀ x ≥ 0, |f x| ≤ C * (1 + x) ^ (-d / 2)) :
    Tendsto (fun x => x * f x) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (by simpa using h 0 le_rfl)
  have htop : Tendsto (fun x : ℝ => 1 + x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hpow := (tendsto_rpow_neg_atTop (by linarith : 0 < d / 2 - 1)).comp htop
  have hlim : Tendsto (fun x : ℝ => C * (1 + x) ^ (-(d / 2 - 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using hpow.const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hpos : 0 < 1 + x := by linarith
  calc
    ‖x * f x‖ = x * |f x| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
    _ ≤ x * (C * (1 + x) ^ (-d / 2)) := mul_le_mul_of_nonneg_left (h x hx) hx
    _ ≤ (1 + x) * (C * (1 + x) ^ (-d / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC (Real.rpow_nonneg hpos.le _))
    _ = C * (1 + x) ^ (-(d / 2 - 1)) := by
      rw [show -(d / 2 - 1) = 1 + (-d / 2) by ring, Real.rpow_add hpos, Real.rpow_one]
      ring

/-- The other numbering does not change lengths that are given for all numbers. -/
private theorem reindexLines_restrict {m k : ℕ} (h : m = k) (s : ℕ → ℝ) :
    reindexLines h (fun j => s j.val) = fun j => s j.val := by
  subst k
  rfl

/-- The lengths `r` with a zero at the place `e`, for all numbers. -/
private def extendedLengths {n : ℕ} (e : Fin (n + 1)) (r : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n + 1 then e.insertNth (α := fun _ => ℝ) 0 r ⟨j, hj⟩ else 0

/-- With the length `x` in place of the zero these are the lengths with `x` inserted. -/
private theorem restrict_extendedLengths {n : ℕ} (e : Fin (n + 1)) (r : Fin n → ℝ) (x : ℝ) :
    (fun j : Fin (n + 1) => Function.update (extendedLengths e r) e.val x j.val) =
      e.insertNth x r := by
  rw [restrict_update]
  have h : (fun j : Fin (n + 1) => extendedLengths e r j.val) = e.insertNth 0 r := by
    funext j
    simp [extendedLengths, j.isLt]
  rw [h, Fin.update_insertNth]

/-- A zero that is inserted and then changed to `y` is an inserted length `y`. -/
private theorem restrict_insert {n : ℕ} (p : Fin (n + 1)) (s : ℕ → ℝ) (y : ℝ) :
    (fun j : Fin (n + 1) => Function.update (insertZeroLine p.val s) p.val y j.val) =
      p.insertNth y (fun j : Fin n => s j.val) := by
  funext j
  rcases p.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩
  · simp
  · rw [Fin.insertNth_apply_succAbove]
    by_cases hj : j.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
      have hlt : j.val < p.val := hj
      simp [insertZeroLine, Function.update_of_ne hlt.ne, hlt]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hj)]
      have hle : p.val ≤ j.val := le_of_not_gt hj
      have hgt : p.val < j.val + 1 := by omega
      simp [insertZeroLine, hgt.ne', Nat.not_lt_of_ge hgt.le]

/-- The two parts of the line `e` as two inserted lengths. -/
private theorem restrict_split {n : ℕ} (e : Fin (n + 1)) (r : Fin n → ℝ) (x y : ℝ) :
    (fun j : Fin (n + 2) =>
      Function.update (Function.update (insertZeroLine (e.val + 1) (extendedLengths e r)) (e.val +
          1) y)
        e.val x j.val) = e.succ.insertNth y (e.insertNth x r) := by
  change (fun j : Fin (n + 2) => Function.update
    (Function.update (insertZeroLine e.succ.val (extendedLengths e r)) e.succ.val y) e.castSucc.val
      x j.val) = _
  rw [restrict_update _ e.castSucc, restrict_insert e.succ]
  rw [← Fin.succAbove_succ_self e, ← Fin.insertNth_update, ← restrict_update,
      restrict_extendedLengths]

/-- These lengths are not negative. -/
private theorem extendedLengths_nonneg {n : ℕ} (e : Fin (n + 1)) (r : Fin n → ℝ)
    (hr : r ∈ orth (Fin n)) : ∀ j, 0 ≤ extendedLengths e r j := by
  have hi : ∀ i : Fin (n + 1), 0 ≤ e.insertNth (α := fun _ => ℝ) 0 r i := by
    refine (Fin.forall_iff_succAbove e).mpr ⟨by simp, ?_⟩
    intro j
    rw [Fin.insertNth_apply_succAbove]
    exact (mem_orth.mp hr j).le
  intro j
  unfold extendedLengths
  split
  · exact hi _
  · exact le_rfl

/-- The integral for the word with the external vertex is `-1` times the integral for the number
`a`. -/
private theorem integral_vertexCoeff_eq_neg {c : PhotonWord} (hc : IsHardWord c)
    (hg : lineCount c ≤ 5) {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) {e : ℕ}
    (he : e < lineCount c)
    (ha : IntegrableOn (vectorCoeff c d ⟨e, he⟩ t) (orth (Fin (lineCount c))))
    (hv : IntegrableOn (vertexCoeff c d e t) (orth (Fin (lineCount (insertPoint .external c e))))) :
    (∫ s in orth (Fin (lineCount (insertPoint .external c e))), vertexCoeff c d e t s) =
      -(∫ s in orth (Fin (lineCount c)), vectorCoeff c d ⟨e, he⟩ t s) := by
  let n := lineCount c - 1
  have hn : n + 1 = lineCount c := by dsimp [n]; omega
  have hm : n + 2 = lineCount (insertPoint .external c e) := by
    rw [lineCount_insertPoint c .external he, ← hn]
  let i : Fin (n + 1) := ⟨e, by simpa only [hn] using he⟩
  let E := (insertLength i).trans (reindexLines hn)
  let L := (insertTwoLengths i).trans (reindexLines hm)
  have hE : MeasurePreserving E ((lengthsMeasure n).prod rayMeasure)
      (lengthsMeasure (lineCount c)) :=
    (measurePreserving_reindexLines hn).comp (measurePreserving_insertLength i)
  have hL : MeasurePreserving L (((lengthsMeasure n).prod rayMeasure).prod rayMeasure)
      (lengthsMeasure (lineCount (insertPoint .external c e))) :=
    (measurePreserving_reindexLines hm).comp (measurePreserving_insertTwoLengths i)
  let a := vectorCoeff c d ⟨e, he⟩ t ∘ E
  let v (r : Fin n → ℝ) (u : ℝ) :=
    vertexCoeff c d e t (fun f => insertZeroLine (e +
        1) (Function.update (extendedLengths i r) e u) f)
  let P (r : Fin n → ℝ) (x : ℝ) :=
    vectorPart c d e t (fun f => Function.update (extendedLengths i r) e x f)
  have ha_apply (r : Fin n → ℝ) (x : ℝ) :
      a (r, x) = vectorCoeff c d ⟨e,
          he⟩ t (fun f => Function.update (extendedLengths i r) e x f) := by
    change vectorCoeff c d ⟨e, he⟩ t (reindexLines hn (i.insertNth x r)) = _
    rw [← restrict_extendedLengths, reindexLines_restrict]
  have hcollapse : vertexCoeff c d e t ∘ L = fun p => v p.1.1 (p.1.2 + p.2) := by
    funext p
    rcases p with ⟨⟨r, x⟩, y⟩
    change vertexCoeff c d e t (reindexLines hm (i.succ.insertNth y (i.insertNth x r))) = _
    rw [← restrict_split, reindexLines_restrict]
    exact vertexCoeff_add_lengths c d t e he (extendedLengths i r) x y
  have ha' : Integrable a ((lengthsMeasure n).prod rayMeasure) :=
    (hE.integrable_comp_emb E.measurableEmbedding).mpr ha
  have hv' : Integrable (vertexCoeff c d e t ∘ L)
      (((lengthsMeasure n).prod rayMeasure).prod rayMeasure) :=
    (hL.integrable_comp_emb L.measurableEmbedding).mpr hv
  have hmerge := integral_lengthsMerged (lengthsMeasure n) v (hcollapse ▸ hv')
  have hderiv (r : Fin n → ℝ) (hr : r ∈ orth (Fin n)) (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun y => y * P r y) (a (r, x) + x * v r x) x := by
    have hnon : ∀ j, 0 ≤ Function.update (extendedLengths i r) e x j := by
      intro j
      by_cases hj : j = e
      · simpa [hj] using hx
      · rw [Function.update_of_ne hj]
        exact extendedLengths_nonneg i r hr j
    rw [ha_apply]
    simpa only [Function.update_self, Function.update_idem, v, P] using
      hasDerivAt_mul_vectorPart c hc d t ht e he (Function.update (extendedLengths i r) e x) hnon
  have hlim (r : Fin n → ℝ) (hr : r ∈ orth (Fin n)) :
      Tendsto (fun x => x * P r x) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := abs_vectorPart_le c hc d hd t ht e he (extendedLengths i r)
        (extendedLengths_nonneg i r hr)
    exact tendsto_mul_zero_of_decay hd.1 (P r) hC
  calc
    _ = ∫ p, (vertexCoeff c d e t ∘ L) p ∂((lengthsMeasure n).prod rayMeasure).prod rayMeasure :=
      (hL.integral_comp L.measurableEmbedding (vertexCoeff c d e t)).symm
    _ = ∫ p, v p.1.1 (p.1.2 + p.2) ∂((lengthsMeasure n).prod rayMeasure).prod rayMeasure := by
      rw [hcollapse]
    _ = ∫ p, p.2 * v p.1 p.2 ∂(lengthsMeasure n).prod rayMeasure := hmerge.2
    _ = -(∫ p, a p ∂(lengthsMeasure n).prod rayMeasure) :=
      integral_of_mul_derivative a v P ha' hmerge.1 hderiv hlim
    _ = _ := congrArg Neg.neg (hE.integral_comp E.measurableEmbedding (vectorCoeff c d ⟨e, he⟩ t))

/-- **The Ward identity for the hard words with at most five lines**: the integrands of the four
numbers are integrable, and `v = -a` for each line. -/
theorem hardNumbers_vertex_eq_neg_vector : WardIdentityUpTo 5 := by
  intro c hc hg d hd t ht e he
  obtain ⟨ha, hb, hv, hg'⟩ := integrableOn_coeffs c hc hg d hd t ht e he
  refine ⟨ha, hb, hv, hg', ?_⟩
  have h := integral_vertexCoeff_eq_neg hc hg hd ht he ha hv
  simp only [hardNumbers, dite_eq_left he, h, mul_neg]

end

end QED.FourLoop.GroupV.Word

end
