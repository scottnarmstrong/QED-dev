/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtSmoothFermion
public import QED.GradedProof.X0OneCtVertex

/-!
# The other counterterm graphs of set (e): limits differentiable at the rest pair

`SmoothVertex` at fixed `m_γ, Λ > 0` for the graphs with a `gaugeCt` and the level-`1` graphs:
`smoothVertex_seTwoG` (30 graphs), `smoothVertex_seOneGF` (6), `smoothVertex_seOneGG` (3),
`smoothVertex_sVal` (5). The reductions to the two-loop classes `innerRep s j` and to the order-`e⁵`
counterterm classes are those of `QED/ChainProof/SetEFixedCt.lean`.

* `smoothVertex_class`: the open two-loop classes, from `exists_tendsto_diff`.
* `smoothVertex_ctClass`: the counterterm classes. For `δ₂`, `δ_m`, `δ₃` one uses
  `smoothLim_of_kinds`. The `δ₁` classes are multiples of the one-loop vertex, which has one
  line too few for that lemma; with `D = k² + m² - iε`,
  `D⁻¹ (m - k̸) = D⁻² k² (m - k̸) + D⁻² m² (m - k̸) - iε D⁻² (m - k̸)` on the outgoing
  line writes it as three products `pieceOne` (`vertexValue_split`).
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.WickModel QED.TwoLoop.Enumeration

namespace QED.ChainProof.SetECtSmooth

open QED.ChainProof.SetEFixed QED.ChainProof.SetEEnum QED.ChainProof.SetECtLine
open QED.ChainProof.SetESplit
open QED.ChainProof.SetCPauli (AffMat clsVal sVal sCls sVal_apply toGK)
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero QED.TwoLoop.Bridge
open QED.TwoLoop.CountertermLimit QED.TwoLoop.Insertion QED.TwoLoop.Relabel
open QED.TwoLoop.ClassIntegrable (openClasses)
open QED.GradedProof.X0 (AffPoly)
open QED.GradedProof.X1D
open QED.Integration.TwoLoop (class5LoopMatrixPV castLoopMatrix lineDenom
  noSubdivergenceRefined_two_loopMatrixPV_iff)

/-! ### The two-loop classes -/

/-- **The open two-loop classes.** -/
theorem smoothVertex_class (P : Params) (hm : 0 < P.m) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) {c : Class5}
    (hc : c ∈ openClasses) : SmoothVertex P.m fun ε => cv₂ { P with ε := ε } c.rep := by
  intro μ i j
  set mom : (Fin 2 → Fin 4 → ℝ) → Fin 8 → Fin 4 → ℝ := fun y => pvMomentaE c (y 1) (y 0)
  have hmomc : ContinuousAt mom (pairY (restMomentum P.m) (restMomentum P.m)) :=
    (continuous_pi fun i => continuous_ext c _).continuousAt
  have hc₀ : 0 < 3 / 4 * min (P.m ^ 2 / 4) (min P.mγ P.Λ ^ 2) :=
    mul_pos (by norm_num) (lt_min (by positivity) (pow_pos (lt_min hmγ hΛ) 2))
  have hV := eventually_symanzikV_ge (α := castLoopMatrix (class5LoopMatrixPV c)) hmomc (pvMasses P)
    hc₀ fun z hz hz1 hU => QED.TwoLoop.ClassLimit.symanzikV_open_ge hc P hmγ hΛ
      (dot_restMomentum (m := P.m)) (dot_restMomentum (m := P.m)) (dot_rest_sub_rest P.m) hz hz1 hU
  set N : (Fin 2 → Fin 4 → ℝ) → (Fin 2 → Fin 4 → ℝ) → ℂ := fun y ℓ =>
    QED.TwoLoop.ClassLimit.twoLoopNorm * classNumeratorE c P (fun _ => y 0) (fun _ => y 1)
      (fun _ => y 0 - y 1) (fun _ => i) (fun _ => j) (fun _ => μ) ℓ
  have h := exists_tendsto_diff (castLoopMatrix (class5LoopMatrixPV c)) (pvMasses P)
    (by norm_num : 7 ≤ 7) ((noSubdivergenceRefined_two_loopMatrixPV_iff c).mpr hc) (mom := mom)
    (fun i μ => isLoopPoly_ext c _ μ)
    (N := N) (fun ℓ => (isLoopPoly_classNumeratorE_ext hc P _ _ _ ℓ).const_mul _)
    (fun y => (QED.TwoLoop.ClassIntegrable.isLoopPoly_classNumeratorE hc P _ _ _ _ _ _).const_mul _)
    (fun y => (QED.TwoLoop.ClassIntegrable.refinedBound_classNumeratorE hc P _ _ _ _ _
      _).const_mul _) (half_pos hc₀) hV
  refine h.congr fun y ε hε => ?_
  simp only [cv₂, Matrix.of_apply]
  rw [QED.TwoLoop.ClassLimit.contractionValue₂_open_eq_classRouting hc { P with ε := ε } hε.ne'
    (pOut := fun _ => y 0) (pIn := fun _ => y 1) (kIn := fun _ => y 0 - y 1) (by simp)]
  congr 1
  funext ℓ
  simp only [N, pvDenomE, mul_assoc]
  rfl

/-! ### The one-loop vertex -/

theorem covMat_dot_smul (m : ℝ) : CovMat 3 fun k =>
    ((Minkowski.dot k k : ℝ) : ℂ) • QED.TwoLoop.Bridge.electronNumerator m k := by
  refine ⟨fun q i j => ?_, fun hL u => ?_⟩
  · have h := (QED.GradedProof.X0.AffPoly.dot 1 q).mul (AffMat.electronNumerator m q i j)
    simpa only [one_smul, add_comm _ q, Matrix.smul_apply, smul_eq_mul] using h
  · rw [hL.dot_mulVec, Matrix.mul_smul, Matrix.smul_mul, hL.mul_electronNumerator_mul]

/-- **The one-loop vertex as three products with a doubled outgoing line.** -/
theorem vertexValue_split (P : Params) {ε : ℝ} (hε : 0 < ε) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    vertexValue { P with ε := ε } p' p μ i j =
      pieceOne P (fun k => ((Minkowski.dot k k : ℝ) : ℂ) • electronNumerator P.m k)
          (electronNumerator P.m) 2 1 ε p' p μ i j +
        pieceOne P (fun k => ((P.m ^ 2 : ℝ) : ℂ) • electronNumerator P.m k)
          (electronNumerator P.m) 2 1 ε p' p μ i j +
        (-((ε : ℂ) * I)) * pieceOne P (electronNumerator P.m) (electronNumerator P.m) 2 1
          ε p' p μ i j := by
  have hA := CovMat.electronNumerator P.m
  have key : vertexEntry { P with ε := ε } p' p μ i j = fun k =>
      denOne P 2 1 p p' ε k * numOne P
          (fun k => ((Minkowski.dot k k : ℝ) : ℂ) • electronNumerator P.m k)
          (electronNumerator P.m) p p' μ k i j +
        denOne P 2 1 p p' ε k * numOne P (fun k => ((P.m ^ 2 : ℝ) : ℂ) • electronNumerator P.m k)
          (electronNumerator P.m) p p' μ k i j +
        (-((ε : ℂ) * I)) * (denOne P 2 1 p p' ε k * numOne P (electronNumerator P.m)
          (electronNumerator P.m) p p' μ k i j) := by
    funext k
    have hD := QED.TwoLoop.Bridge.propDenom_ne_zero (M := P.m) hε.ne' (p' + k)
    change QED.OneLoop.vertexIntegrand P.e P.m P.mγ P.Λ ε p' p μ k i j = _
    rw [vertexIntegrand_eq_vertexChain, photonPropagator_eq_scalar _ _ hε.ne',
      vertexChain_smul_photon, QED.TwoLoop.CountertermLimit.electronPropagator_eq_smul,
      QED.TwoLoop.CountertermLimit.electronPropagator_eq_smul]
    simp only [numOne, denOne, vertexChain_smul_out, vertexChain_smul_in, Matrix.smul_apply,
      smul_eq_mul]
    have e : ((propDenom P.m ε (p' + k))⁻¹) = ((propDenom P.m ε (p' + k))⁻¹) ^ 2 *
        (((Minkowski.dot (p' + k) (p' + k) : ℝ) : ℂ) + ((P.m ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I) := by
      have e' : (((Minkowski.dot (p' + k) (p' + k) : ℝ) : ℂ) + ((P.m ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I) =
          propDenom P.m ε (p' + k) := by simp only [propDenom, ofReal_add]
      rw [e']
      field_simp
    generalize vertexChain P.e μ (electronNumerator P.m (p' + k)) (electronNumerator P.m (p + k))
      (pvPhotonNum P.mγ P.Λ) i j = V
    linear_combination ((propDenom P.mγ ε k)⁻¹ * (propDenom P.Λ ε k)⁻¹ *
      (propDenom P.m ε (p + k))⁻¹ * V) * e
  unfold vertexValue
  rw [key]
  exact SetCPauli.energyFirstIntegral_three _
    (integrable_pieceOne P (covMat_dot_smul P.m) hA (by norm_num) (by norm_num) hε p p' μ i j)
    (integrable_pieceOne P (hA.smul _) hA (by norm_num) (by norm_num) hε p p' μ i j)
    (integrable_pieceOne P hA hA (by norm_num) (by norm_num) hε p p' μ i j)

/-! ### The counterterm classes -/

section Classes

variable (P : Params) (hm : 0 < P.m) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
include hm hmγ hΛ

theorem smoothVertex_vertexValue : SmoothVertex P.m fun ε p' p μ =>
    Matrix.of fun i j => vertexValue { P with ε := ε } p' p μ i j := by
  have hA := CovMat.electronNumerator P.m
  have h21 : ((2, 1) : ℕ × ℕ) ∈ ([(2, 1), (2, 2), (1, 2), (1, 3), (3, 1)] : List (ℕ × ℕ)) := by simp
  refine (((smoothVertex_pieceOne P hm hmγ hΛ h21 (covMat_dot_smul P.m) hA (by norm_num)).add
    (smoothVertex_pieceOne P hm hmγ hΛ h21 (hA.smul ((P.m ^ 2 : ℝ) : ℂ)) hA (by norm_num))).add
    ((smoothVertex_pieceOne P hm hmγ hΛ h21 hA hA (by norm_num)).smul_tendsto
      (f := fun ε => -((ε : ℂ) * I)) tendsto_eps_mul_I.neg)).congr fun ε hε p' p μ => ?_
  ext i j
  exact vertexValue_split P hε p' p μ i j

theorem smoothVertex_d2In : SmoothVertex P.m fun ε => cv₂ { P with ε := ε } repD2In := by
  intro μ i j
  obtain ⟨h1, h2⟩ := sq_min_le P hmγ hΛ
  refine (smoothLim_of_kinds (by norm_num) kindsD2In (massesD2In P) hm (lt_min hmγ hΛ)
    (dot_restMomentum (m := P.m)) (dot_restMomentum (m := P.m)) (dot_rest_sub_rest P.m)
    (fun i hi => by fin_cases i <;> simp_all [kindsD2In, massesD2In])
    (fun i hi => by fin_cases i <;> simp_all [kindsD2In, massesD2In])
    (by decide) (by decide) (by decide) (fun y k => numD2In P (y 0) (y 1) μ k i j)
    (fun k => isLoopPoly_numD2In_y P _ _ _ k) (fun y => isLoopPoly_numD2In P _ _ _ _ _)
    (fun ε y k => vertexChain P.e μ (QED.OneLoop.electronPropagator P.m ε (y 0 + k))
      (electronInsertion P.m ε P.δ₂ P.δm (y 1 + k))
      (QED.OneLoop.photonPropagator P.mγ P.Λ ε k) i j)
    (fun ε hε y ℓ => by
      rw [integrand_d2In_eq P hε.ne', Matrix.smul_apply, smul_eq_mul]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, kindsD2In, massesD2In,
        LineKind.lineMom, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring)).congr fun y ε _ => ?_
  exact (contractionValue₂_repD2In { P with ε := ε } (pOut := fun _ => y 0) (pIn := fun _ => y 1)
    (kIn := fun _ => y 0 - y 1) (by simp) (fun _ => i) (fun _ => j) (fun _ => μ)).symm

theorem smoothVertex_d2Out : SmoothVertex P.m fun ε => cv₂ { P with ε := ε } repD2Out := by
  intro μ i j
  obtain ⟨h1, h2⟩ := sq_min_le P hmγ hΛ
  refine (smoothLim_of_kinds (by norm_num) kindsD2Out (massesD2In P) hm (lt_min hmγ hΛ)
    (dot_restMomentum (m := P.m)) (dot_restMomentum (m := P.m)) (dot_rest_sub_rest P.m)
    (fun i hi => by fin_cases i <;> simp_all [kindsD2Out, massesD2In])
    (fun i hi => by fin_cases i <;> simp_all [kindsD2Out, massesD2In])
    (by decide) (by decide) (by decide) (fun y k => numD2Out P (y 0) (y 1) μ k i j)
    (fun k => isLoopPoly_numD2Out_y P _ _ _ k) (fun y => isLoopPoly_numD2Out P _ _ _ _ _)
    (fun ε y k => vertexChain P.e μ (electronInsertion P.m ε P.δ₂ P.δm (y 0 + k))
      (QED.OneLoop.electronPropagator P.m ε (y 1 + k))
      (QED.OneLoop.photonPropagator P.mγ P.Λ ε k) i j)
    (fun ε hε y ℓ => by
      rw [integrand_d2Out_eq P hε.ne', Matrix.smul_apply, smul_eq_mul]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, kindsD2Out, massesD2In,
        LineKind.lineMom, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring)).congr fun y ε _ => ?_
  exact (contractionValue₂_repD2Out { P with ε := ε } (pOut := fun _ => y 0) (pIn := fun _ => y 1)
    (kIn := fun _ => y 0 - y 1) (by simp) (fun _ => i) (fun _ => j) (fun _ => μ)).symm

theorem smoothVertex_d3Slot0 : SmoothVertex P.m fun ε => cv₂ { P with ε := ε } repD3Slot0 := by
  intro μ i j
  obtain ⟨h1, h2⟩ := sq_min_le P hmγ hΛ
  refine (smoothLim_of_kinds (by norm_num) kindsD3 (massesD3 P) hm (lt_min hmγ hΛ)
    (dot_restMomentum (m := P.m)) (dot_restMomentum (m := P.m)) (dot_rest_sub_rest P.m)
    (fun i hi => by fin_cases i <;> simp_all [kindsD3, massesD3])
    (fun i hi => by fin_cases i <;> simp_all [kindsD3, massesD3])
    (by decide) (by decide) (by decide) (fun y k => numD3 P (y 0) (y 1) μ k i j)
    (fun k => isLoopPoly_numD3_y P _ _ _ k) (fun y => isLoopPoly_numD3 P _ _ _ _ _)
    (fun ε y k => vertexChain P.e μ (QED.OneLoop.electronPropagator P.m ε (y 0 + k))
      (QED.OneLoop.electronPropagator P.m ε (y 1 + k)) (photonInsertion P.δ₃ P.mγ P.Λ ε k) i j)
    (fun ε hε y ℓ => by
      rw [integrand_d3_eq P hε.ne', Matrix.smul_apply, smul_eq_mul]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, kindsD3, massesD3,
        LineKind.lineMom, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring)).congr fun y ε _ => ?_
  exact (contractionValue₂_repD3Slot0 { P with ε := ε } (pOut := fun _ => y 0) (pIn := fun _ => y 1)
    (kIn := fun _ => y 0 - y 1) (by simp) (fun _ => i) (fun _ => j) (fun _ => μ)).symm

theorem smoothVertex_d3Slot1 : SmoothVertex P.m fun ε => cv₂ { P with ε := ε } repD3Slot1 := by
  intro μ i j
  refine (smoothVertex_d3Slot0 P hm hmγ hΛ μ i j).congr fun y ε _ => ?_
  exact (contractionValue₂_d3Slot0_eq_d3Slot1 { P with ε := ε } (pOut := fun _ => y 0)
    (pIn := fun _ => y 1) (kIn := fun _ => y 0 - y 1) (by simp) (fun _ => i)
    (fun _ => j) (fun _ => μ))

theorem smoothVertex_d1At1 : SmoothVertex P.m fun ε => cv₂ { P with ε := ε } repD1At1 := by
  intro μ i j
  refine ((smoothVertex_vertexValue P hm hmγ hΛ μ i j).const_mul (P.δ₁ : ℂ)).congr fun y ε _ => ?_
  exact (contractionValue₂_d1At1 { P with ε := ε } (pOut := fun _ => y 0) (pIn := fun _ => y 1)
    (kIn := fun _ => y 0 - y 1) (by simp) (fun _ => i) (fun _ => j) (fun _ => μ)).symm

theorem smoothVertex_d1At2 : SmoothVertex P.m fun ε => cv₂ { P with ε := ε } repD1At2 := by
  intro μ i j
  refine ((smoothVertex_vertexValue P hm hmγ hΛ μ i j).const_mul (P.δ₁ : ℂ)).congr fun y ε _ => ?_
  exact (contractionValue₂_d1At2 { P with ε := ε } (pOut := fun _ => y 0) (pIn := fun _ => y 1)
    (kIn := fun _ => y 0 - y 1) (by simp) (fun _ => i) (fun _ => j) (fun _ => μ)).symm

theorem smoothVertex_d1At3 : SmoothVertex P.m fun ε => cv₂ { P with ε := ε } repD1At3 := by
  intro μ i j
  refine ((smoothVertex_vertexValue P hm hmγ hΛ μ i j).const_mul (P.δ₁ : ℂ)).congr fun y ε _ => ?_
  exact (contractionValue₂_d1At3 { P with ε := ε } (pOut := fun _ => y 0) (pIn := fun _ => y 1)
    (kIn := fun _ => y 0 - y 1) (by simp) (fun _ => i) (fun _ => j) (fun _ => μ)).symm

/-- **The seven counterterm classes of order `e⁵`.** -/
theorem smoothVertex_ctClass (c : CtClass) :
    SmoothVertex P.m fun ε => cv₂ { P with ε := ε } c.rep := by
  cases c
  · exact smoothVertex_d2In P hm hmγ hΛ
  · exact smoothVertex_d2Out P hm hmγ hΛ
  · exact smoothVertex_d3Slot0 P hm hmγ hΛ
  · exact smoothVertex_d3Slot1 P hm hmγ hΛ
  · exact smoothVertex_d1At1 P hm hmγ hΛ
  · exact smoothVertex_d1At2 P hm hmγ hΛ
  · exact smoothVertex_d1At3 P hm hmγ hΛ

end Classes

/-! ### The graphs of a family -/

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F) (hM : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
include hM hmγ hΛ

/-- **The 30 two-loop graphs with a level-`0` `gaugeCt`.** -/
theorem smoothVertex_seTwoG (s : Fin 2) (j : Fin 3) (v : Fin 5) :
    SmoothVertex (Φ.mass Φ.openLine) fun ε => clsVal { P with ε := ε } Φ D (seTwoG s j v) 0 :=
  SmoothVertex.clsVal_of_eq P Φ D (seTwoG s j v) (innerRep s j).rep (cycle_seTwoG s j v) 0
    (fun δ => δ) (fun Q => by
      rw [cv₂_toGK Q (cycle_seTwoG s j v) (isOnePI_seTwoG s j v) (rep_isOnePI (innerRep s j)) _ _
        (toGK_seTwoG s j v) (loopCount_seTwoG s j v), ctWK_seKG])
    (smoothVertex_class (ctParamsLevel P Φ D 0) hM hmγ hΛ (innerRep_mem s j))

/-- **The 6 one-loop graphs with a level-`0` `gaugeCt` and a level-`0` `fermionCt`.** -/
theorem smoothVertex_seOneGF (v : Fin 3) (l : Fin 2) :
    SmoothVertex (Φ.mass Φ.openLine) fun ε => clsVal { P with ε := ε } Φ D (seOneGF v l) 0 := by
  refine SmoothVertex.clsVal_of_eq P Φ D (seOneGF v l) (lineRep l) (cycle_seOneGF v l) 0
    (fun δ => δ) (fun Q => by
      rw [cv₂_toGK Q (cycle_seOneGF v l) (isOnePI_seOneGF v l) (isOnePI_lineRep l) _ _
        (toGK_seOneGF v l) (loopCount_seOneGF v l), ctWK_seKGF]) ?_
  fin_cases l
  · exact smoothVertex_d2In (ctParamsLevel P Φ D 0) hM hmγ hΛ
  · exact smoothVertex_d2Out (ctParamsLevel P Φ D 0) hM hmγ hΛ

/-- **The 3 one-loop graphs with two level-`0` `gaugeCt`.** -/
theorem smoothVertex_seOneGG (v : Fin 3) :
    SmoothVertex (Φ.mass Φ.openLine) fun ε => clsVal { P with ε := ε } Φ D (seOneGG v) 0 := by
  refine SmoothVertex.clsVal_of_eq P Φ D (seOneGG v) (toGK repD1At3) (cycle_seOneGG v) 0
    (fun δ => δ * δ) (fun Q => by
      rw [cv₂_toGK Q (cycle_seOneGG v) (isOnePI_seOneGG v) isOnePI_toGK_repD1At3 _ _
        (toGK_seOneGG v) ((loopCount_seOneGG v).1.trans (loopCount_seOneGG v).2.symm),
        ctWK_seKGG]) ?_
  have h : (fun ε => cv₂ { ctParamsLevel P Φ D 0 with ε := ε } (toGK repD1At3)) =
      fun ε => cv₂ { { ctParamsLevel P Φ D 0 with δ₁ := 1 } with ε := ε } repD1At3 := by
    funext ε
    rw [cv₂_toGK _ cycle_repD1At3 repD1At3_isOnePI isOnePI_toGK_repD1At3 (Equiv.refl (Fin 3))
      (fun _ => rfl) toGK_repD1At3_refl (loopCount_seOneGG v).2.symm, ctWK_ggC, ofReal_one,
      one_smul, cv₂_gauge_congr _ 1 (toGK repD1At3) (by decide) (by decide +kernel)]
  rw [h]
  exact smoothVertex_ctClass { ctParamsLevel P Φ D 0 with δ₁ := 1 } hM hmγ hΛ .d1At3

/-- **The 5 level-`1` graphs**, at any counterterms. -/
theorem smoothVertex_sVal (k : Fin 5) :
    SmoothVertex (Φ.mass Φ.openLine) fun ε p' p μ => sVal { P with ε := ε } Φ D p' p μ k :=
  (smoothVertex_ctClass (ctParamsLevel P Φ D 1) hM hmγ hΛ (sCls k)).congr fun ε _ p' p μ => by
    ext i j
    exact sVal_apply _ Φ D p' p μ k i j

end Main

end QED.ChainProof.SetECtSmooth

end
