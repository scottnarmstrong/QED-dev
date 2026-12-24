/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtChargeRoute
public import QED.ChainProof.SetEFixedCt
public import QED.ThreeLoopE.SetECtNumChg

/-!
# The charge projections of the inner vertex graphs as contour values

At zero transfer and on the shell, for parameters `Q` with an admissible shift `σ`:

* `exists_chTwo`: the two-loop graph `innerRep s j`, with the integrand
  `linkTwoK Q * seCtChg s j`;
* `exists_chOne`: the one-loop vertex, with the integrand `linkOneK Q * seCtChgOne 0`;
* `exists_chLine`: the one-loop vertex with a `fermionCt` on the line `l`, with the integrand
  `linkOneK Q * (-δ₂ * seCtChgOne 0 + (δ₂ - δ_m) * seCtChgHalf l)`, where the two `seCtChgHalf l`
  add up to `seCtChgOne 1`.

In each case the `ε → 0⁺` limit of the projection exists and is the stated power of `m` times the
contour value.
-/

public section

open Complex Filter Topology Matrix
open QED.WickModel QED.TwoLoop.Enumeration QED.TwoLoop.Relabel
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop.Insertion (vertexValue contractionValue₂_d1At3)
open QED.Integration.TwoLoop (class5LoopMatrix)
open QED.ChainProof.SetECtLine QED.ChainProof.SetESplit QED.ChainProof.SetEEnum
open QED.ChainProof.SetEFixed QED.ChainProof.SetECtNumLink

namespace QED.ChainProof.SetECtProj

/-! ### The traces -/

private theorem den_seg (s : Fin 2) (k₁ k₂ : Fin 4 → ℂ) (i : Fin 3) :
    dotV (seCtMom2 s k₁ k₂ (seCtSeg2 s i)) (seCtMom2 s k₁ k₂ (seCtSeg2 s i)) + 1 =
      seCtDen2 s k₁ k₂ (seCtSeg2 s i) := by
  revert s
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> fin_cases i <;> simp [seCtDen2, seCtSeg2]

private theorem line_two_fst (s : Fin 2) (j : Fin 3) (δ₂ δm : ℂ) (k₁ k₂ : Fin 4 → ℂ)
    (r : Fin 2 → Fin 4) :
    (seCtLine (seCtOrd2 s) j 1 (fun i => seCtSlot δ₂ δm (seCtCoeff j i) (seCtQ2 s j k₁ k₂ i) 0
      ((0 : Fin 4 → ℕ) i)) r 0).fst =
    ((∏ i, seCtDen2 s k₁ k₂ (seCtSeg2 s i)) * seCtDen2 s k₁ k₂ (seCtSeg2 s j))⁻¹ •
      (gamma (r (seCtOrd2 s 3)) * seCtChgSeg s j k₁ k₂ 2 * gamma (r (seCtOrd2 s 2)) *
        seCtChgSeg s j k₁ k₂ 1 * gamma (r (seCtOrd2 s 1)) * seCtChgSeg s j k₁ k₂ 0 *
          gamma (r (seCtOrd2 s 0))) := by
  have hS : ∀ i : Fin 4, (seCtSlot δ₂ δm (seCtCoeff j i) (seCtQ2 s j k₁ k₂ i) 0
      ((0 : Fin 4 → ℕ) i)).fst = (seCtDen2 s k₁ k₂ (seCtSeg2 s (j.predAbove i)))⁻¹ •
        sdUnitNumerator (seCtMom2 s k₁ k₂ (seCtSeg2 s (j.predAbove i))) := fun i => by
    rw [← den_seg]; rfl
  have hV : ∀ i : Fin 5, (twoVert s j 1 r 0 i).fst = seCtVertex (seCtOrd2 s) j r 0 i :=
    fun i => by simp [twoVert]
  rw [seCtLine_two]
  simp only [TrivSqZeroExt.fst_mul, hS, hV, Fin.prod_univ_three, seCtChgSeg]
  generalize hD : (fun i => seCtDen2 s k₁ k₂ (seCtSeg2 s i)) = D
  generalize hN : (fun i => sdUnitNumerator (seCtMom2 s k₁ k₂ (seCtSeg2 s i))) = N
  have hD' : ∀ i, seCtDen2 s k₁ k₂ (seCtSeg2 s i) = D i := fun i => congrFun hD i
  have hN' : ∀ i, sdUnitNumerator (seCtMom2 s k₁ k₂ (seCtSeg2 s i)) = N i := fun i => congrFun hN i
  simp only [hD', hN']
  fin_cases j
  · change gamma (r (seCtOrd2 s 3)) * ((D 2)⁻¹ • N 2) * gamma (r (seCtOrd2 s 2)) *
      ((D 1)⁻¹ • N 1) * gamma (r (seCtOrd2 s 1)) * ((D 0)⁻¹ • N 0) * gamma 0 *
        ((D 0)⁻¹ • N 0) * gamma (r (seCtOrd2 s 0)) = (D 0 * D 1 * D 2 * D 0)⁻¹ •
      (gamma (r (seCtOrd2 s 3)) * N 2 * gamma (r (seCtOrd2 s 2)) * N 1 * gamma (r (seCtOrd2 s 1)) *
        (N 0 * gamma 0 * N 0) * gamma (r (seCtOrd2 s 0)))
    simp only [mul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; ring
  · change gamma (r (seCtOrd2 s 3)) * ((D 2)⁻¹ • N 2) * gamma (r (seCtOrd2 s 2)) *
      ((D 1)⁻¹ • N 1) * gamma 0 * ((D 1)⁻¹ • N 1) * gamma (r (seCtOrd2 s 1)) *
        ((D 0)⁻¹ • N 0) * gamma (r (seCtOrd2 s 0)) = (D 0 * D 1 * D 2 * D 1)⁻¹ •
      (gamma (r (seCtOrd2 s 3)) * N 2 * gamma (r (seCtOrd2 s 2)) * (N 1 * gamma 0 * N 1) *
        gamma (r (seCtOrd2 s 1)) * N 0 * gamma (r (seCtOrd2 s 0)))
    simp only [mul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; ring
  · change gamma (r (seCtOrd2 s 3)) * ((D 2)⁻¹ • N 2) * gamma 0 * ((D 2)⁻¹ • N 2) *
      gamma (r (seCtOrd2 s 2)) * ((D 1)⁻¹ • N 1) * gamma (r (seCtOrd2 s 1)) *
        ((D 0)⁻¹ • N 0) * gamma (r (seCtOrd2 s 0)) = (D 0 * D 1 * D 2 * D 2)⁻¹ •
      (gamma (r (seCtOrd2 s 3)) * (N 2 * gamma 0 * N 2) * gamma (r (seCtOrd2 s 2)) * N 1 *
        gamma (r (seCtOrd2 s 1)) * N 0 * gamma (r (seCtOrd2 s 0)))
    simp only [mul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; ring

private theorem fst_sum_smul {ι : Type*} (t : Finset ι) (c : ι → ℂ) (f : ι → SeCtDual) :
    (∑ i ∈ t, c i • f i).fst = ∑ i ∈ t, c i • (f i).fst := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_smul, ih]

theorem seCtChTwo_eq (s : Fin 2) (j : Fin 3) (δ₂ δm : ℂ) (k₁ k₂ : Fin 4 → ℂ) :
    seCtChTwo s j 1 0 δ₂ δm k₁ k₂ = seCtChg s j k₁ k₂ := by
  rw [seCtChTwo, seCtChg, seCtCh, chP, seCtContract, fst_sum_smul, seCtChgNum, mul_assoc]
  congr 1
  simp only [line_two_fst, smul_comm _ (((∏ i, seCtDen2 s k₁ k₂ (seCtSeg2 s i)) *
    seCtDen2 s k₁ k₂ (seCtSeg2 s j))⁻¹)]
  rw [← Finset.smul_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The part of `seCtChgOne 1` with the insertion on the line `l`. -/
noncomputable def seCtChgHalf (l : Fin 2) (k : Fin 4 → ℂ) : ℂ :=
  let q := sdUnitNumerator (sdUnitRestMomentum - k)
  (dotV k k)⁻¹ * (seCtDen1 k 1 ^ 3)⁻¹ * ((1 + gamma 0) * ∑ r : Fin 4, sdTraceMetricSign r •
    (gamma r * (q ^ (l.val + 1) * gamma 0 * q ^ (1 - l.val + 1)) * gamma r)).trace

theorem sum_seCtChgHalf (k : Fin 4 → ℂ) : ∑ l, seCtChgHalf l k = seCtChgOne 1 k := by
  simp only [Fin.sum_univ_two, seCtChgHalf, seCtChgOne, seCtChgOneNum, ← mul_add,
    ← Matrix.trace_add, ← Finset.sum_add_distrib, ← smul_add, ← Matrix.add_mul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

private theorem ch_one (w : Fin 3 → ℂ) (S : Fin 2 → SeCtDual) : seCtCh seCtOrd1 0 w S =
    ((1 + gamma 0) * ∑ r : Fin 4, sdTraceMetricSign r • ((w 2 • gamma r) * (S 1).fst *
      (w 1 • gamma 0) * (S 0).fst * (w 0 • gamma r))).trace := by
  rw [seCtCh, chP, seCtContract, fst_sum_smul,
    ← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [seCtLine_one, Fin.prod_univ_one]
  simp only [TrivSqZeroExt.fst_mul, oneVert, TrivSqZeroExt.fst_inl]
  rfl

theorem seCtChOneV_zero (δ₂ δm : ℂ) (k : Fin 4 → ℂ) :
    seCtChOneV 1 0 δ₂ δm k = seCtChgOne 0 k := by
  have hS : ∀ i : Fin 2, (seCtSlot δ₂ δm (seCtCoeff (0 : Fin 1) i) (sdUnitRestMomentum - k) 0
      ((0 : Fin 2 → ℕ) i)).fst = (seCtDen1 k 1)⁻¹ • sdUnitNumerator (sdUnitRestMomentum - k) :=
    fun i => rfl
  rw [seCtChOneV, ch_one, seCtChgOne, seCtChgOneNum, mul_assoc]
  congr 1
  simp only [hS, Pi.one_apply, one_smul]
  rw [← smul_eq_mul (α := ℂ), ← Matrix.trace_smul, ← Matrix.mul_smul, Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, Nat.sub_self,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  rw [pow_two, mul_inv]
  ring

theorem seCtChOneV_line (l : Fin 2) (δ₂ δm : ℂ) {k : Fin 4 → ℂ} (hk : seCtDen1 k 1 ≠ 0) :
    seCtChOneV 1 (Pi.single l 1) δ₂ δm k =
      -δ₂ * seCtChgOne 0 k + (δ₂ - δm) * seCtChgHalf l k := by
  have hk' : dotV (sdUnitRestMomentum - k) (sdUnitRestMomentum - k) + 1 ≠ 0 := hk
  set P := (seCtDen1 k 1)⁻¹ • sdUnitNumerator (sdUnitRestMomentum - k) with hP
  have h0 : ∀ c, (seCtProp c (sdUnitRestMomentum - k) 0).fst = P := fun c => rfl
  have h1 : ∀ c, (seCtSlot δ₂ δm c (sdUnitRestMomentum - k) 0 1).fst =
      -δ₂ • P + (δ₂ - δm) • (P * P) := fun c => by
    rw [seCtSlot_one hk', zero_add, pow_one, pow_two, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_mul, h0]
  have h2 : seCtChgOne 0 k = (dotV k k)⁻¹ * ((1 + gamma 0) * ∑ r : Fin 4, sdTraceMetricSign r •
      (gamma r * P * gamma 0 * P * gamma r)).trace := by
    rw [← seCtChOneV_zero 0 0, seCtChOneV, ch_one]
    simp only [Pi.one_apply, one_smul]
    rfl
  have h3 : seCtChgHalf l k = (dotV k k)⁻¹ * ((1 + gamma 0) * ∑ r : Fin 4, sdTraceMetricSign r •
      (gamma r * P ^ (l.val + 1) * gamma 0 * P ^ (1 - l.val + 1) * gamma r)).trace := by
    simp only [seCtChgHalf]
    rw [mul_assoc]
    congr 1
    rw [← smul_eq_mul (α := ℂ), ← Matrix.trace_smul, ← Matrix.mul_smul, Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hP, smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    fin_cases l <;> simp <;> field_simp
  rw [seCtChOneV, ch_one, h2, h3]
  simp only [Pi.one_apply, one_smul]
  have key : ∀ (A B C : Fin 4 → SeSpinMatrix), (∀ r, A r = -δ₂ • B r + (δ₂ - δm) • C r) →
      (dotV k k)⁻¹ * ((1 + gamma 0) * ∑ r, sdTraceMetricSign r • A r).trace =
        -δ₂ * ((dotV k k)⁻¹ * ((1 + gamma 0) * ∑ r, sdTraceMetricSign r • B r).trace) +
        (δ₂ - δm) * ((dotV k k)⁻¹ * ((1 + gamma 0) * ∑ r, sdTraceMetricSign r • C r).trace) := by
    intro A B C h
    simp only [h, smul_add, Finset.sum_add_distrib, Matrix.mul_add, Matrix.trace_add]
    simp only [smul_comm (sdTraceMetricSign _) (_ : ℂ), ← Finset.smul_sum, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    ring
  refine key _ _ _ fun r => ?_
  fin_cases l
  · change gamma r * P * gamma 0 * (seCtSlot δ₂ δm _ _ 0 1).fst * gamma r = _
    rw [h1]
    change _ = _ + _ • (gamma r * P ^ 1 * gamma 0 * P ^ 2 * gamma r)
    simp only [pow_one, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · change gamma r * (seCtSlot δ₂ δm _ _ 0 1).fst * gamma 0 * P * gamma r = _
    rw [h1]
    change _ = _ + _ • (gamma r * P ^ 2 * gamma 0 * P ^ 1 * gamma r)
    simp only [pow_one, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-! ### The graphs -/

variable {Q : Params} {σ : ℝ}

private theorem Shift.unit (hσ : Shift Q σ) : Shift { Q with δ₁ := 1 } σ :=
  ⟨hσ.hm, hσ.pos, hσ.lt_one, hσ.lt_mγ, hσ.lt_Λ⟩

private theorem isWeight_unit (Q : Params) {k : Wick.VertexKind} (h : k = .gauge ∨ k = .gaugeCt) :
    IsWeight { Q with δ₁ := 1 } k 1 := by
  rcases h with h | h
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨h, by simp⟩

private theorem cv₂_eq_link {L N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
    (Q : Params) (hL : loopCount C = L) {row : Line C → Fin L → ℤ} {ext : Line C → Fin 2 → ℤ}
    (hrow : ∀ v s, inflowZ C (fun f => row f s) v = 0)
    (hext : ∀ v r, inflowZ C (fun f => ext f r) v + extZ C v r = 0)
    (hdet : ∀ e : Fin L → Line C, Function.Injective e → (∀ r, IsChord (e r)) →
      IsUnit (Matrix.of fun r s => row (e r) s).det) (p' p : Fin 4 → ℝ) (μ a b : Fin 4) :
    cv₂ Q C p' p μ a b = QED.TwoLoop.jointEnergyFirstIntegral L fun ℓ =>
      linkIntegrand Q C row ext ℓ p' p μ a b :=
  contractionValue₂_eq_of_rows Q hL hrow hext hdet p' p _ _ _

private theorem link_two (Q : Params) (s : Fin 2) (j : Fin 3) (p' p : Fin 4 → ℝ) (μ a b : Fin 4) :
    cv₂ Q (seTwoG s j 0) p' p μ a b = QED.TwoLoop.jointEnergyFirstIntegral 2 fun ℓ =>
      linkIntegrand Q (seTwoG s j 0) (fun f => class5LoopMatrix (innerRep s j) (idxTwoG f))
        (fun f => extTwo j (idxTwoG f)) ℓ p' p μ a b :=
  cv₂_eq_link (C := seTwoG s j 0) Q (SetECtNumLink.loopCount_seTwoG s j 0) (inflow_rowTwoG s j 0)
    (inflow_extTwoG s j 0) (det_rowTwoG s j 0) p' p μ a b

private theorem link_one (Q : Params) (p' p : Fin 4 → ℝ) (μ a b : Fin 4) :
    cv₂ Q (seOneGG 0) p' p μ a b = QED.TwoLoop.jointEnergyFirstIntegral 1 fun ℓ =>
      linkIntegrand Q (seOneGG 0) (rowU _ (-1)) (extU _ (aft _ 1)) ℓ p' p μ a b :=
  cv₂_eq_link (C := seOneGG 0) Q (SetECtNumLink.loopCount_seOneGG 0) (inflow_rowGG 0)
    (inflow_extGG 0) (det_rowU _ (.inr rfl)) p' p μ a b

private theorem link_line (Q : Params) (l : Fin 2) (p' p : Fin 4 → ℝ) (μ a b : Fin 4) :
    cv₂ Q (seOneGF 0 l) p' p μ a b = QED.TwoLoop.jointEnergyFirstIntegral 1 fun ℓ =>
      linkIntegrand Q (seOneGF 0 l) (rowU _ (-1)) (extU _ (aft _ ((seIns1 l).succAbove 1))) ℓ
        p' p μ a b :=
  cv₂_eq_link (C := seOneGF 0 l) Q (SetECtNumLink.loopCount_seOneGF 0 l) (inflow_rowGF 0 l)
    (inflow_extGF 0 l) (det_rowU _ (.inr rfl)) p' p μ a b

/-- The two-loop graph is `seTwoG s j 0` with unit `δ₁`. -/
private theorem cv₂_innerRep (Q : Params) (s : Fin 2) (j : Fin 3) :
    cv₂ Q (innerRep s j).rep = cv₂ { Q with δ₁ := 1 } (seTwoG s j 0) := by
  rw [cv₂_toGK _ (cycle_seTwoG s j 0) (isOnePI_seTwoG s j 0) (rep_isOnePI (innerRep s j)) _ _
    (toGK_seTwoG s j 0) (SetEFixed.loopCount_seTwoG s j 0), ctWK_seKG, ofReal_one, one_smul]
  exact cv₂_gauge_congr Q 1 _ (fun _ => rfl) (by revert s j; decide +kernel)

private theorem unit_eps (h1 : Q.δ₁ = 1) (ε : ℝ) :
    ({ Q with ε := ε } : Params) = { { Q with ε := ε } with δ₁ := 1 } := by rw [← h1]

private theorem chTwo_aux (hσ : Shift Q σ) (h1 : Q.δ₁ = 1) (s : Fin 2) (j : Fin 3) :
    ∃ v, ContourValue (L := 2) (fun _ => σ)
        (fun k => linkTwoK Q (k 0) (k 1) * seCtChg s j (cx (k 0)) (cx (k 1))) v ∧
      Tendsto (fun ε => chP (cv₂ { Q with ε := ε } (seTwoG s j 0) (restMomentum Q.m)
        (restMomentum Q.m))) (𝓝[>] 0) (𝓝 ((Q.m : ℂ) ^ 8 * v)) :=
  contourValue_chTwo (Q := Q) (routeTwoG s j 0) Function.surjective_id
    (f := j.castSucc.succAbove) Fin.succAbove_right_injective
    (by revert s j; decide +kernel) (by revert s j; decide +kernel) hσ
    (X := fun ε => cv₂ { Q with ε := ε } (seTwoG s j 0))
    (fun ε _ => link_two { Q with ε := ε } s j)
    (G := seCtChg s j) fun ℓ hk hD => by
      rw [← seCtChTwo_eq s j Q.δ₂ Q.δm]
      exact chLink_two_zero (Q := { Q with ε := 0 }) (routeTwoG s j 0)
        (by clear hk hD; revert s j; decide +kernel) (fun _ _ => rfl) hσ.hm.ne' rfl ℓ hk hD 1
        fun i => by
          rw [unit_eps h1]
          exact isWeight_unit { Q with ε := 0 } (by clear hk hD; revert s j i; decide +kernel)

/-- **The two-loop graphs.** -/
theorem exists_chTwo (hσ : Shift Q σ) (s : Fin 2) (j : Fin 3) :
    ∃ v, ContourValue (L := 2) (fun _ => σ)
        (fun k => linkTwoK Q (k 0) (k 1) * seCtChg s j (cx (k 0)) (cx (k 1))) v ∧
      Tendsto (fun ε => chP (cv₂ { Q with ε := ε } (innerRep s j).rep (restMomentum Q.m)
        (restMomentum Q.m))) (𝓝[>] 0) (𝓝 ((Q.m : ℂ) ^ 8 * v)) := by
  obtain ⟨v, h1, h2⟩ := chTwo_aux hσ.unit rfl s j
  refine ⟨v, h1, h2.congr fun ε => ?_⟩
  rw [cv₂_innerRep]

/-- The one-loop vertex at the parameters `Q`. -/
@[expose] noncomputable def oneV (Q : Params) : VertexFun := fun p' p μ =>
  Matrix.of fun i j => vertexValue Q p' p μ i j

/-- The one-loop vertex is `seOneGG 0` with unit `δ₁`. -/
private theorem oneV_eq (Q : Params) : oneV Q = cv₂ { Q with δ₁ := 1 } (seOneGG 0) := by
  rw [cv₂_toGK _ (cycle_seOneGG 0) (isOnePI_seOneGG 0) isOnePI_toGK_repD1At3 _ _
    (toGK_seOneGG 0) ((SetEFixed.loopCount_seOneGG 0).1.trans
      (SetEFixed.loopCount_seOneGG 0).2.symm), ctWK_seKGG]
  have h := cv₂_toGK { Q with δ₁ := 1 } cycle_repD1At3 repD1At3_isOnePI isOnePI_toGK_repD1At3
    (Equiv.refl (Fin 3)) (fun _ => rfl) toGK_repD1At3_refl (SetEFixed.loopCount_seOneGG 0).2.symm
  rw [ctWK_ggC, ofReal_one, one_smul] at h
  rw [← h]
  simp only [mul_one, ofReal_one, one_smul]
  funext p' p μ
  ext i j
  simp only [cv₂, Matrix.of_apply]
  rw [contractionValue₂_d1At3 _ (by simp)]
  simp only [ofReal_one, one_mul]
  rfl

private theorem chOne_aux (hσ : Shift Q σ) (h1 : Q.δ₁ = 1) :
    ∃ v, ContourValue (L := 1) (fun _ => σ)
        (fun k => linkOneK Q (k 0) * seCtChgOne 0 (cx (k 0))) v ∧
      Tendsto (fun ε => chP (cv₂ { Q with ε := ε } (seOneGG 0) (restMomentum Q.m)
        (restMomentum Q.m))) (𝓝[>] 0) (𝓝 ((Q.m : ℂ) ^ 4 * v)) := by
  have R : OneRoute (openGG 0) (rowU _ (-1)) (extU _ (aft _ 1)) fun i => decide (i = 1) :=
    ⟨by decide +kernel, rfl, fun _ => rfl, .inr rfl⟩
  exact contourValue_chOne (Q := Q) R 0 (by decide) hσ
    (X := fun ε => cv₂ { Q with ε := ε } (seOneGG 0))
    (fun ε _ => link_one { Q with ε := ε })
    (G := seCtChgOne 0) fun ℓ hk hD => by
      rw [← seCtChOneV_zero Q.δ₂ Q.δm]
      exact chLink_one_zero (Q := { Q with ε := 0 }) R
        (by clear hk hD; decide +kernel) hσ.hm.ne' rfl ℓ hk hD 1
        fun i => by
          rw [unit_eps h1]
          exact isWeight_unit { Q with ε := 0 } (by clear hk hD; revert i; decide +kernel)

/-- **The one-loop vertex.** -/
theorem exists_chOne (hσ : Shift Q σ) :
    ∃ v, ContourValue (L := 1) (fun _ => σ)
        (fun k => linkOneK Q (k 0) * seCtChgOne 0 (cx (k 0))) v ∧
      Tendsto (fun ε => chP (oneV { Q with ε := ε } (restMomentum Q.m) (restMomentum Q.m)))
        (𝓝[>] 0) (𝓝 ((Q.m : ℂ) ^ 4 * v)) := by
  obtain ⟨v, h1, h2⟩ := chOne_aux hσ.unit rfl
  refine ⟨v, h1, h2.congr fun ε => ?_⟩
  rw [oneV_eq]

/-- The `fermionCt` graph is `seOneGF 0 l` with unit `δ₁`. -/
private theorem cv₂_lineRep (Q : Params) (l : Fin 2) :
    cv₂ { Q with δ₁ := 1 } (lineRep l) = cv₂ { Q with δ₁ := 1 } (seOneGF 0 l) := by
  rw [cv₂_toGK _ (cycle_seOneGF 0 l) (isOnePI_seOneGF 0 l) (isOnePI_lineRep l) _ _
    (toGK_seOneGF 0 l) (SetEFixed.loopCount_seOneGF 0 l), ctWK_seKGF, ofReal_one, one_smul]

/-- **The one-loop vertex with a `fermionCt` on the line `l`**, for unit `δ₁`. -/
theorem exists_chLine (hσ : Shift Q σ) (h1 : Q.δ₁ = 1) (l : Fin 2) :
    ∃ v, ContourValue (L := 1) (fun _ => σ) (fun k => linkOneK Q (k 0) *
        (-(Q.δ₂ : ℂ) * seCtChgOne 0 (cx (k 0)) + (Q.δ₂ - Q.δm) * seCtChgHalf l (cx (k 0)))) v ∧
      Tendsto (fun ε => chP (cv₂ { Q with ε := ε } (lineRep l) (restMomentum Q.m)
        (restMomentum Q.m))) (𝓝[>] 0) (𝓝 ((Q.m : ℂ) ^ 4 * v)) := by
  have hQ := unit_eps h1
  have R : OneRoute (openGF 0 l) (rowU _ (-1)) (extU _ (aft _ ((seIns1 l).succAbove 1)))
      fun i => decide (l.predAbove i = 1) :=
    ⟨by revert l; decide +kernel, rfl, fun _ => rfl, .inr rfl⟩
  have h := contourValue_chOne (Q := Q) R (![2, 0] l) (by clear R; revert l; decide +kernel) hσ
    (X := fun ε => cv₂ { Q with ε := ε } (seOneGF 0 l))
    (fun ε _ => link_line { Q with ε := ε } l)
    (G := fun k => -(Q.δ₂ : ℂ) * seCtChgOne 0 k + (Q.δ₂ - Q.δm) * seCtChgHalf l k)
    fun ℓ hk hD => by
      have hD' : seCtDen1 (cx (-ℓ)) 1 ≠ 0 := by
        change dotV _ _ + 1 ≠ 0
        rw [cx_neg_mom]; exact hD
      rw [← seCtChOneV_line l Q.δ₂ Q.δm hD']
      exact chLink_one_insert (Q := { Q with ε := 0 }) l R
        (by clear hk hD hD' R; revert l; decide +kernel)
        (by clear hk hD hD' R; revert l; decide +kernel) hσ.hm.ne' rfl ℓ hk hD 1
        fun i => by
          rw [hQ]
          exact isWeight_unit { Q with ε := 0 }
            (by clear hk hD hD' R; revert l i; decide +kernel)
  obtain ⟨v, h2, h3⟩ := h
  refine ⟨v, h2, h3.congr fun ε => ?_⟩
  rw [hQ, cv₂_lineRep]

end QED.ChainProof.SetECtProj

end
