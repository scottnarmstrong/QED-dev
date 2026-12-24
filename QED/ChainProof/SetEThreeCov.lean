/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeDiffDiag
public import QED.ChainProof.SetECtProjSum
import QED.ChainProof.HCClasses
import QED.ChainProof.SetDCovParam
import QED.ChainProof.SetDWardParamEuclidean
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Covariance of the limits of the three-loop diagrams

`covFamily_seDiag`: for all `f`, `j`, the limits `ε → 0` of `seDiag f j` form a covariant family,
given an allocation of the exponents and the inequality of the minors. Each diagram is covariant
alone: the numerator is one word in the `γ` matrices with contracted photon indices
(`limWord_map`), and the bound of `V` is invariant (`limVal_map`). Reflections are included.
-/

@[expose] public section

open Complex Matrix MeasureTheory MvPolynomial Filter Topology
open QED.WickModel (Params)
open QED.Dirac QED.ChainProof.SetDWard QED.ThreeLoopE.SetETrace
open QED.Integration.LoopParam QED.Integration.LoopWick QED.ThreeLoopD.SetDTrace
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.ChainProof.SetECtLine QED.ChainProof.SetEEnum QED.ChainProof.SetEFixed
open QED.ChainProof.SetALinkV QED.TwoLoop.LimitCovariance
open QED.ChainProof.SetECtProj (valE)
open QED.TwoLoop.Bridge (electronNumerator)

namespace QED.ChainProof.SetEThree

variable {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}

/-! ### The word of the diagram -/

/-- The open line is multilinear in its seven vertices. -/
noncomputable def line13L (E : Fin 6 → SeSpinMatrix) :
    MultilinearMap ℂ (fun _ : Fin 7 => SeSpinMatrix) SeSpinMatrix where
  toFun G := line13 G E
  map_update_add' {h} G i x y := by
    obtain rfl : h = instDecidableEqFin 7 := Subsingleton.elim _ _
    fin_cases i <;> simp [line13, Function.update, Matrix.mul_add, Matrix.add_mul]
  map_update_smul' {h} G i c x := by
    obtain rfl : h = instDecidableEqFin 7 := Subsingleton.elim _ _
    fin_cases i <;> simp [line13, Function.update]

/-- The vertices: the external one, and the six photon vertices. -/
theorem seCtVertex_eq_insertNth {n l : ℕ} (ord : Fin (n + 1) → Fin l) (j : Fin n)
    (r : Fin l → Fin 4) (μ : Fin 4) : seCtVertex ord j r μ =
      j.succ.castSucc.insertNth (gamma μ) fun v => gamma (r (ord v)) := by
  refine Fin.eq_insertNth_iff.2 ⟨by simp [seCtVertex], funext fun v => ?_⟩
  have h : (j.succ.castSucc.succAbove v).val ≠ j.val + 1 := fun h =>
    Fin.succAbove_ne j.succ.castSucc v (Fin.ext (by simpa using h))
  simp only [Fin.removeNth, seCtVertex, h, ite_false, Fin.predAbove_succAbove]

/-- The metric is invariant: the contraction of one photon. -/
theorem sum_sign_mul (hS : IsSpinLift L S T) (x y : Fin 4) :
    ∑ a, sdTraceMetricSign a * ((L a x : ℂ) * (L a y : ℂ)) =
      ∑ a, sdTraceMetricSign a * (((1 : Matrix (Fin 4) (Fin 4) ℝ) a x : ℂ) *
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) a y : ℂ)) := by
  have h : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
      ∑ a, sdTraceMetricSign a * ((M a x : ℂ) * (M a y : ℂ)) =
      ((∑ a, ∑ b, M a x * M b y * Minkowski.metric a b : ℝ) : ℂ) := fun M => by
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [SetECtNumLink.OpenData.metric_eq, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  rw [h, h, hS.lorentz_right]
  simp [Matrix.one_apply]

/-- **The photon contraction is invariant** for a multilinear map of the photon vertices, when
every photon meets two of them. -/
theorem photon_sum_map {n l : ℕ} (hS : IsSpinLift L S T) (ord : Fin n → Fin l)
    (hord : ∀ c, ∃ v w, v ≠ w ∧ Finset.univ.filter (fun i => ord i = c) = {v, w})
    (f : MultilinearMap ℂ (fun _ : Fin n => SeSpinMatrix) SeSpinMatrix) :
    ∑ r : Fin l → Fin 4, (∏ c, sdTraceMetricSign (r c)) • f (fun v => S * gamma (r (ord v)) * T) =
      ∑ r : Fin l → Fin 4, (∏ c, sdTraceMetricSign (r c)) • f fun v => gamma (r (ord v)) := by
  have h : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, ∑ r : Fin l → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
      f (fun v => ∑ z, (M (r (ord v)) z : ℂ) • gamma z) = ∑ z : Fin n → Fin 4,
        (∏ c, ∑ a, sdTraceMetricSign a * ∏ v with ord v = c, (M a (z v) : ℂ)) •
          f fun v => gamma (z v) := fun M => by
    simp only [MultilinearMap.map_sum, MultilinearMap.map_smul_univ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_smul, Fintype.prod_sum]
    refine congrArg (· • _) (Finset.sum_congr rfl fun r _ => ?_)
    rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise Finset.univ ord]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun v hv => ?_)
    rw [(Finset.mem_filter.1 hv).2]
  have h1 := h 1
  simp only [Matrix.one_apply, apply_ite (fun x : ℝ => (x : ℂ)), ofReal_one, ofReal_zero, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
  simp only [hS.mul_gamma_mul]
  rw [h L, h1]
  refine Finset.sum_congr rfl fun z _ => congrArg (· • _) (Finset.prod_congr rfl fun c _ => ?_)
  obtain ⟨v, w, hvw, hc⟩ := hord c
  simpa only [hc, Finset.prod_pair hvw, Matrix.one_apply, apply_ite (fun x : ℝ => (x : ℂ)),
    ofReal_one, ofReal_zero] using sum_sign_mul hS (z v) (z w)

/-- Every photon has two ends, for all ten families. -/
theorem photonOrder_pair : ∀ f c, ∃ v w, v ≠ w ∧
    Finset.univ.filter (fun i => seTracePhotonOrder f i = c) = {v, w} := by decide +kernel

/-- The numerator of the diagram as a matrix, for given electron numerators. -/
noncomputable def limWord (f : Fin 10) (j : Fin 5) (E : Fin 6 → SeSpinMatrix) (μ : Fin 4) :
    SeSpinMatrix :=
  ∑ r : Fin 3 → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
    line13 (seCtVertex (seTracePhotonOrder f) j r μ) E

/-- **Covariance of the word**, for all fifty diagrams. -/
theorem limWord_map (hS : IsSpinLift L S T) (f : Fin 10) (j : Fin 5) (E : Fin 6 → SeSpinMatrix)
    (μ : Fin 4) : S * limWord f j E μ * T = vecAct L (limWord f j fun i => S * E i * T) μ := by
  set E' : Fin 6 → SeSpinMatrix := fun i => S * E i * T
  let F := (line13L E').curryMid j.succ.castSucc
  have hF : ∀ r a, line13 (seCtVertex (seTracePhotonOrder f) j r a) E' =
      F (gamma a) fun v => gamma (r (seTracePhotonOrder f v)) := fun r a => by
    rw [seCtVertex_eq_insertNth]; rfl
  have hc : ∀ r, S * line13 (seCtVertex (seTracePhotonOrder f) j r μ) E * T =
      F (S * gamma μ * T) fun v => S * gamma (r (seTracePhotonOrder f v)) * T := fun r => by
    have e : (fun i => S * seCtVertex (seTracePhotonOrder f) j r μ i * T) =
        j.succ.castSucc.insertNth (S * gamma μ * T)
          fun v => S * gamma (r (seTracePhotonOrder f v)) * T := by
      rw [seCtVertex_eq_insertNth]
      exact Fin.eq_insertNth_iff.2 ⟨by simp, funext fun v => by simp [Fin.removeNth]⟩
    trans line13 (fun i => S * seCtVertex (seTracePhotonOrder f) j r μ i * T) E'
    · simp only [line13, hS.mul_mul_mul, E']
    · rw [e]; rfl
  simp only [limWord, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hc]
  rw [photon_sum_map hS _ (photonOrder_pair f), hS.mul_gamma_mul]
  simp only [vecAct, limWord, hF, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => smul_comm _ _ _

/-- The external momenta of the lines transform with `p'` and `p`. -/
theorem limP_map (j : Fin 5) (p' p : Fin 4 → ℝ) :
    limP j (L *ᵥ p') (L *ᵥ p) = fun i => L *ᵥ limP j p' p i := by
  funext i
  unfold limP
  split_ifs <;> simp

/-- **Covariance of the numerator**, for all fifty diagrams. -/
theorem limPoly_map (hS : IsSpinLift L S T) (f : Fin 10) (j : Fin 5) (m : ℝ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) (k : Fin 3 → Fin 4 → ℝ) :
    S * Matrix.of (fun s t => loopParamEval (limPoly f j m (L *ᵥ p') (L *ᵥ p) μ s t)
      fun i => L *ᵥ k i) * T =
      vecAct L (fun a => Matrix.of fun s t => loopParamEval (limPoly f j m p' p a s t) k) μ := by
  have h : ∀ (q' q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (a : Fin 4),
      Matrix.of (fun s t => loopParamEval (limPoly f j m q' q a s t) ℓ) = limWord f j
        (fun i => electronNumerator m
          (lineMomentum (limA f j) (limP j q' q) (i.castLE (by decide)) ℓ)) a := fun q' q ℓ a => by
    ext s t
    simp only [Matrix.of_apply, limPoly_eval, limWord, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
  have hl : ∀ i, lineMomentum (limA f j) (limP j (L *ᵥ p') (L *ᵥ p)) i (fun s => L *ᵥ k s) =
      L *ᵥ lineMomentum (limA f j) (limP j p' p) i k := fun i => by
    have e : ∀ (q : Fin 12 → Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ), lineMomentum (limA f j) q i ℓ =
        ∑ s, limA f j i s • ℓ s + q i := fun q ℓ => by funext μ; simp [lineMomentum]
    rw [limP_map, e, e, Matrix.mulVec_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  simp only [h, limWord_map hS, hl, hS.mul_electronNumerator_mul]

/-! ### The parametric value -/

/-- Integrability of the kernel of `pvL`. -/
abbrev KernelInt {l n : ℕ} (a : Fin (n + 1) → Fin l → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin l × Fin 4) ℂ) : Prop :=
  Integrable (fun z : (Fin n → ℝ) × (Fin l → Fin 4 → ℝ) =>
    euclNumeratorKernelLoopParam a p M P 0 z.1 z.2) ((volume.restrict (simplexSet n)).prod volume)

/-- The kernel of `pvL` is integrable from the majorant and a lower bound of `V`. -/
theorem integrable_kernel_of_majorant {l n : ℕ} {a : Fin (n + 1) → Fin l → ℝ}
    {p : Fin (n + 1) → Fin 4 → ℝ} {M : Fin (n + 1) → ℝ} {P : MvPolynomial (Fin l × Fin 4) ℂ}
    (hspan : ∀ y : Fin l → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0) {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      c ≤ symanzikV a p M (simplexPoint x))
    (hDom : Integrable (fun z : (Fin n → ℝ) × (Fin l → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam a p P c z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) : KernelInt a p M P := by
  refine hDom.mono' (sd_measurable_euclNumeratorKernel a p M P 0).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
    (ae_posDef_loopParam a hspan)] with z hz
  have hQ : 0 ≤ euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2 := by
    rw [sd_euclQuad_eq_weighted_lineSquares]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((simplexPoint_mem_stdSimplex hz.1).1 i)
      (Finset.sum_nonneg fun μ _ => sq_nonneg _)
  have hv := hV z.1 hz.1 hz.2.det_pos.ne'
  simp only [euclNumeratorKernelLoopParam, euclNumeratorMajorantLoopParam, ofReal_zero, zero_mul,
    sub_zero, norm_mul, norm_inv, norm_pow, ← ofReal_add, norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) _)) (norm_nonneg _)

/-- `pvL` of a finite linear combination. -/
theorem pvL_combination {ι : Type*} [Fintype ι] {l n : ℕ} (a : Fin (n + 1) → Fin l → ℝ)
    (q : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ) (w : ι → ℂ)
    {R : ι → MvPolynomial (Fin l × Fin 4) ℂ} (hR : ∀ i, KernelInt a q M (R i)) :
    pvL a q M (∑ i, C (w i) * R i) = ∑ i, w i * pvL a q M (R i) := by
  rw [SetDCov.pvL_finsetSum_cov _ _ _ _ _ fun i _ => ?_]
  · simp only [SetDCov.pvL_C_mul_cov]
  · simpa only [euclNumeratorKernelLoopParam, map_mul, eval_C, mul_assoc] using
      (hR i).const_mul (w i)

/-- A linear identity between numerators at Lorentz mapped momenta passes through `pvL`. -/
theorem pvL_sum_map {ι κ : Type*} [Fintype ι] [Fintype κ] {l n : ℕ} (hS : IsSpinLift L S T)
    (a : Fin (n + 1) → Fin l → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)
    (hspan : ∀ y : Fin l → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hgap : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      0 < symanzikV a p M (simplexPoint x))
    {P : ι → MvPolynomial (Fin l × Fin 4) ℂ} {Q : κ → MvPolynomial (Fin l × Fin 4) ℂ}
    {d : ℕ} (hd : d + 4 * l < 2 * (n + 1)) (hPd : ∀ i, (P i).totalDegree ≤ d)
    (hP : ∀ i, KernelInt a (fun i => L *ᵥ p i) M (P i)) (hQ : ∀ i, KernelInt a p M (Q i))
    (c : ι → ℂ) (v : κ → ℂ) (he : ∀ k, ∑ i, c i * loopParamEval (P i) (fun s => L *ᵥ k s) =
      ∑ i, v i * loopParamEval (Q i) k) :
    ∑ i, c i * pvL a (fun i => L *ᵥ p i) M (P i) = ∑ i, v i * pvL a p M (Q i) := by
  rw [← pvL_combination _ _ _ c hP, ← pvL_combination _ _ _ v hQ]
  refine SetDCov.pvL_map_of_eval hS a p M _ _ hspan hgap ?_ fun k => by
    simpa only [loopParamEval, map_sum, map_mul, eval_C] using he k
  refine (Nat.add_le_add_right (totalDegree_finsetSum_le fun i _ => ?_) _).trans_lt hd
  exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hPd i)

/-- The parametric value of `seDiag f j` without the factor `limK`. -/
noncomputable def limVal (f : Fin 10) (j : Fin 5) (m mγ Λ : ℝ) : VertexFun := fun p' p μ =>
  Matrix.of fun s t => pvL (limA f j) (limP j p' p) (limM m mγ Λ) (limPoly f j m p' p μ s t)

/-- **Covariance of the parametric value**, for all fifty diagrams, on or off the mass shell, from
the gap at the pair `p', p` only. -/
theorem limVal_map (hS : IsSpinLift L S T) (f : Fin 10) (j : Fin 5) {k : ℕ}
    (b : Fin k → Fin 3 → ℤ) (cls : Fin 12 → Fin k)
    (hr : ∀ i, limRow f j (limCls i) = b (cls i) ∨ limRow f j (limCls i) = -b (cls i))
    (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - limDeg i) x * 3) 13)
    {m mγ Λ c : ℝ} (hc : 0 < c) {p' p : Fin 4 → ℝ}
    (hV : ∀ x ∈ simplexSet 11, symanzikU (limA f j) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (limA f j) (limP j p' p) (limM m mγ Λ) (simplexPoint x)) (μ : Fin 4) :
    S * limVal f j m mγ Λ (L *ᵥ p') (L *ᵥ p) μ * T = vecAct L (limVal f j m mγ Λ p' p) μ := by
  have hD := fun q' q a s t => integrable_majorant_of_grows (fun i => limRow f j (limCls i)) b cls
    hr (grows_limPoly f j m q' q a s t) (by decide) hCrit (limA_span f j) hc
  have hV' : ∀ x ∈ simplexSet 11, symanzikU (limA f j) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (limA f j) (limP j (L *ᵥ p') (L *ᵥ p)) (limM m mγ Λ) (simplexPoint x) := by
    rw [limP_map]
    simpa only [SetDCov.symanzikV_map hS] using hV
  ext s t
  have h := pvL_sum_map hS (limA f j) (limP j p' p) (limM m mγ Λ) (limA_span f j)
    (fun x hx hU => hc.trans_le (hV x hx hU)) (d := 6)
    (P := fun x : Fin 4 × Fin 4 => limPoly f j m (L *ᵥ p') (L *ᵥ p) μ x.1 x.2)
    (Q := fun a => limPoly f j m p' p a s t) (by decide)
    (fun x => (grows_limPoly f j m _ _ μ x.1 x.2).1)
    (fun x => by
      rw [← limP_map]
      exact integrable_kernel_of_majorant (limA_span f j) hc hV' (hD _ _ μ x.1 x.2))
    (fun a => integrable_kernel_of_majorant (limA_span f j) hc hV (hD _ _ a s t))
    (fun x => S s x.1 * T x.2 t) (fun a => (L μ a : ℂ)) fun k => by
      have h := congrFun (congrFun (limPoly_map hS f j m p' p μ k) s) t
      simp only [Matrix.mul_apply, vecAct, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Finset.sum_mul] at h
      rw [← h, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← limP_map, Fintype.sum_prod_type, Finset.sum_comm] at h
  simp only [Matrix.mul_apply, vecAct, Matrix.sum_apply, Matrix.smul_apply, limVal, Matrix.of_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The limits of `seDiag f j` form a covariant family**, for all fifty diagrams, from an
allocation of the exponents and the inequality of the minors. -/
theorem covFamily_seDiag (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (n : ℕ) (hm : 0 < Φ.mass Φ.openLine)
    (hmγ : 0 < P.mγ) (hΛ : P.mγ ≤ P.Λ) (f : Fin 10) (j : Fin 5) {k : ℕ} (b : Fin k → Fin 3 → ℤ)
    (cls : Fin 12 → Fin k)
    (hr : ∀ i, limRow f j (limCls i) = b (cls i) ∨ limRow f j (limCls i) = -b (cls i))
    (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - limDeg i) x * 3) 13)
    (hw : ∀ i k l r, limMinor (limRow f j) limU i k l r ^ 2 ≤
      limMinor (limRow f j) (limW j) i k l r ^ 2) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim (valE P Φ D (seDiag f j) n)) := by
  have hc : 0 < (min (Φ.mass Φ.openLine) P.mγ / 2) ^ 2 := by positivity
  have hgap := fun p' p (h : IsPairQ (Φ.mass Φ.openLine) p' p) x (hx : x ∈ simplexSet 11) hU =>
    limV_ge f j hw (β := min (Φ.mass Φ.openLine) P.mγ / 2) (by positivity)
      (by linarith [min_le_left (Φ.mass Φ.openLine) P.mγ])
      (by linarith [min_le_right (Φ.mass Φ.openLine) P.mγ]) hΛ h.1 h.2.1 h.2.2.2.2.le
      (simplexPoint_mem_stdSimplex hx).1 (simplexPoint_mem_stdSimplex hx).2 hU
  have hL : ∀ p' p, IsPairQ (Φ.mass Φ.openLine) p' p → EntryLim (valE P Φ D (seDiag f j) n) p' p
      (limK (SetCLink.ctParamsLevel P Φ D n) •
        limVal f j (Φ.mass Φ.openLine) P.mγ P.Λ p' p) := fun p' p h μ s t =>
    tendsto_seDiag P Φ D n f j b cls hr hCrit hc (hgap p' p h) μ s t
  refine covFamily_entryLim hm (fun p' p h => ⟨_, hL p' p h⟩)
    fun L S T hS p' p h h0 h1 V W hV hW μ => ?_
  rw [hV.unique (hL p' p h), hW.unique (hL _ _ (isPairQ_map hS h h0 h1)), SetEFixed.vecAct_smul,
    Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    limVal_map hS f j b cls hr hCrit hc (hgap p' p h)]

end QED.ChainProof.SetEThree

end
