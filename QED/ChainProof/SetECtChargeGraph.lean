/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjValue
public import QED.ChainProof.SetECtNumLinkProj

/-!
# The charge projection of an open-line graph at zero transfer as a contour value

`chP V = tr ((1 + γ⁰) V⁰)` is the projection of a vertex at the rest pair that the charge condition
fixes. This file is the analogue for `chP` of `OpenData.linkProj_eq_seCtTrace` and of
`contourValue_graph`, without a transfer derivative:

* `OpenData.chP_eq_seCtCh`: the projection of the integrand is the trace `seCtCh`;
* **`contourValue_charge`**: the projection has an `ε → 0⁺` limit, and the limit divided by
  `m ^ (4 L)` is a contour value.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Matrix
open QED.WickModel
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.JointIntegralInvariance (matrixAct matrixAct_apply
  integral_comp_linearMap_of_abs_det_eq_one)
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop.Insertion (photonScalar)
open QED.ThreeLoopD.SetDTrace (sdTraceMetricSign)
open QED.ThreeLoopE.SetETrace
open QED.ChainProof.SetECtLine (lineProd rowMom)

namespace QED.ChainProof.SetECtNumLink

/-- The trace with `1 + γ⁰` of the time component of a vertex. -/
noncomputable def chP (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ((1 + Dirac.gamma 0) * V 0).trace

theorem chP_eq_sum (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    chP V = ∑ i, ∑ j, (1 + Dirac.gamma 0) i j * V 0 j i := by
  simp only [chP, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

theorem chP_smul (z : ℂ) (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    chP (fun μ => z • V μ) = z * chP V := by
  simp [chP]

/-- The charge trace of a line with slots `S i`, without the photon denominators. -/
noncomputable def seCtCh {n L : ℕ} (ord : Fin (n + 1) → Fin L) (j : Fin n)
    (w : Fin (n + 2) → ℂ) (S : Fin (n + 1) → SeCtDual) : ℂ :=
  chP fun μ => (seCtContract ord j w S μ).fst

variable {n L : ℕ} {κ : Fin (n + 1) → Wick.VertexKind}

namespace OpenData

variable {C : Contraction 1 1 κ} (O : OpenData C L)

/-- **The charge projection of the integrand.** The notation is that of `linkProj_integrand`. -/
theorem chP_integrand (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (row : Line C → Fin L → ℤ) (ext : Line C → Fin 2 → ℤ) (ℓ : Fin L → Fin 4 → ℝ)
    (side : Fin n → Bool) (q : Fin n → Fin 4 → ℝ) (k : Fin L → Fin 4 → ℝ)
    (hside : ∀ i, ext (.inl (O.line i)) = if side i then ![0, 1] else ![1, 0])
    (hphot : ∀ c, ext (.inr (O.phot c)) = ![0, 0])
    (hq : ∀ i, q i = restU + ∑ s, row (.inl (O.line i)) s • ℓ s)
    (hk : ∀ c, k c = ∑ s, row (.inr (O.phot c)) s • ℓ s)
    (hD : ∀ i, dotV (cx (q i)) (cx (q i)) + 1 ≠ 0) :
    chP (linkIntegrand Q C row ext (fun s => Q.m • ℓ s) (restMomentum Q.m) (restMomentum Q.m)) =
      (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
        (∏ c, (1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • k c)) *
        chP fun μ => (∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
          O.dualLine Q (fun i => coef (side i)) q 0 μ r).fst := by
  set z := (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
    (∏ c, (1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • k c)) with hz
  have hsum : ∀ g : Line C, ∑ s, row g s • Q.m • ℓ s = Q.m • ∑ s, row g s • ℓ s := fun g => by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => smul_comm _ _ _
  have key : ∀ μ, Jet (fun t => linkIntegrand Q C row ext (fun s => Q.m • ℓ s)
      (Q.m • (restU + (t / 2) • axis 0)) (Q.m • (restU - (t / 2) • axis 0)) μ)
      (z • ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
        O.dualLine Q (fun i => coef (side i)) q 0 μ r) := by
    intro μ
    let a : Fin 3 := 0
    let p : ℝ → Fin 4 → ℝ := fun t => Q.m • (restU - (t / 2) • axis a)
    let p' : ℝ → Fin 4 → ℝ := fun t => Q.m • (restU + (t / 2) • axis a)
    have hline : ∀ t i, rowMom row ext (p t) (p' t) (fun s => Q.m • ℓ s) (.inl (O.line i)) =
        Q.m • (q i + (t * coef (side i)) • axis a) := by
      intro t i
      simp only [rowMom, hside, hsum, hq, coef, p, p']
      cases side i <;> simp <;> module
    have hph : ∀ t c, rowMom row ext (p t) (p' t) (fun s => Q.m • ℓ s) (.inr (O.phot c)) =
        Q.m • k c := by
      intro t c
      simp only [rowMom, hphot, hsum, hk]
      simp
    have hprev : ∀ t i, prev (p t) (fun i => Q.m • (q i + (t * coef (side i)) • axis a)) i =
        Q.m • (prev restU q i + (t * prev (-1 / 2) (fun i => coef (side i)) i) • axis a) := by
      intro t i
      refine Fin.cases ?_ (fun i => rfl) i
      simp only [prev, Fin.cases_zero, p]
      module
    have hform : (fun t => linkIntegrand Q C row ext (fun s => Q.m • ℓ s) (p' t) (p t) μ) =
        fun t => z • ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
          lineProd n (fun i => vtxM Q (κ (O.ord i)) (O.lab μ r (O.ord i))
            (Q.m • (prev restU q i + (t * prev (-1 / 2) (fun i => coef (side i)) i) • axis a)))
          (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m 0
            (Q.m • (q i + (t * coef (side i)) • axis a))) := by
      funext t
      ext i j
      simp only [linkIntegrand, Matrix.of_apply, O.regulatedAmplitude_eq, hline, hph, hprev, hε,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hz, mul_assoc]
    change Jet (fun t => linkIntegrand Q C row ext (fun s => Q.m • ℓ s) (p' t) (p t) μ) _
    rw [hform]
    refine Jet.smul z (Jet.sum _ fun r => Jet.smul _ (Jet.lineProd n (fun i => ?_) fun i => ?_))
    · exact jet_vtxM Q _ _ _ _ a
    · rw [mul_smul]
      exact (jet_electronPropagator hm (q i) (coef (side i)) a (hD i)).smul (1 / I)
  rw [← chP_smul]
  refine congrArg chP (funext fun μ => ?_)
  have h := (key μ).1
  simp only [zero_div, zero_smul, add_zero, sub_zero, ← restMomentum_eq] at h
  rw [h, TrivSqZeroExt.fst_smul]

/-- **The charge projection as a trace `seCtCh`**, if the ordered product is `z` times
`seCtLine`. -/
theorem chP_eq_seCtCh (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (row : Line C → Fin L → ℤ) (ext : Line C → Fin 2 → ℤ) (ℓ : Fin L → Fin 4 → ℝ)
    (side : Fin n → Bool) (q : Fin n → Fin 4 → ℝ) (k : Fin L → Fin 4 → ℝ)
    (hside : ∀ i, ext (.inl (O.line i)) = if side i then ![0, 1] else ![1, 0])
    (hphot : ∀ c, ext (.inr (O.phot c)) = ![0, 0])
    (hq : ∀ i, q i = restU + ∑ s, row (.inl (O.line i)) s • ℓ s)
    (hk : ∀ c, k c = ∑ s, row (.inr (O.phot c)) s • ℓ s)
    (hD : ∀ i, dotV (cx (q i)) (cx (q i)) + 1 ≠ 0)
    {N : ℕ} (od : Fin (N + 1) → Fin L) (j : Fin N) (w : Fin (N + 2) → ℂ)
    (S : Fin (N + 1) → SeCtDual) (z : ℂ)
    (h : ∀ μ r, O.dualLine Q (fun i => coef (side i)) q 0 μ r = z • seCtLine od j w S r μ) :
    chP (linkIntegrand Q C row ext (fun s => Q.m • ℓ s) (restMomentum Q.m) (restMomentum Q.m)) =
      (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
        (∏ c, (1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • k c)) * z * seCtCh od j w S := by
  rw [O.chP_integrand Q hm hε row ext ℓ side q k hside hphot hq hk hD, mul_assoc _ z]
  congr 1
  rw [seCtCh, ← chP_smul]
  refine congrArg chP (funext fun μ => ?_)
  rw [← TrivSqZeroExt.fst_smul]
  congr 1
  simp only [h, seCtContract, Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _

end OpenData

end QED.ChainProof.SetECtNumLink

namespace QED.ChainProof.SetECtProj

open QED.ChainProof.SetECtNumLink

variable {n L : ℕ} {κ : Fin (n + 1) → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C L}
  {Q : Params} {row : Line C → Fin L → ℤ} {side : Fin n → Bool} {ext : Line C → Fin 2 → ℤ}

variable (O Q row side) in
/-- **The charge projection of the integrand** at zero transfer, `ε = 0` and complex loop
momenta. -/
noncomputable def chF (w : Fin L → Fin 4 → ℂ) : ℂ :=
  ∑ i, ∑ j, (1 + Dirac.gamma 0) i j *
    (projLines O Q row side).ratF 0 (projNum O Q row side 0 0 j i) 0 0 w

theorem analyticAt_chF {w : Fin L → Fin 4 → ℂ}
    (h : ∀ x, (projLines O Q row side).den 0 0 0 w x ≠ 0) :
    AnalyticAt ℂ (chF O Q row side) w := by
  have hw : AnalyticAt ℂ (fun w : Fin L → Fin 4 → ℂ => ((0 : ℂ), w)) w :=
    analyticAt_const.prod analyticAt_id
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul ((ProjLines.analyticAt_ratF (numer_projNum O Q row side 0 0 j i)
      (ε := 0) (x := (0, w)) h).comp hw)

/-- At real loop momenta `chF` is the projection of the integrand. -/
theorem chF_eq (R : Route O ext side) (ℓ : Fin L → Fin 4 → ℝ)
    (hD : ∀ x, (projLines O Q row side).den 0 0 0 (fun s μ => (ℓ s μ : ℂ)) x ≠ 0) :
    chF O Q row side (fun s μ => (ℓ s μ : ℂ)) =
      chP (linkIntegrand { Q with ε := 0 } C row ext ℓ (restMomentum Q.m) (restMomentum Q.m)) := by
  rw [chP_eq_sum, chF]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := linkIntegrand_eq_ratF Q R 0 0 0 ℓ 0 j i (by simpa using hD)
  simp only [zero_div, zero_smul, add_zero, sub_zero, ofReal_zero] at h
  rw [h]

/-- For `ε > 0` no denominator vanishes at real loop momenta. -/
theorem den_real_ne_zero (R : Route O ext side) {ε : ℝ} (hε : 0 < ε) (ℓ : Fin L → Fin 4 → ℝ)
    (x : Fin n ⊕ Fin L × Bool) :
    (projLines O Q row side).den 0 ε 0 (fun s μ => (ℓ s μ : ℂ)) x ≠ 0 := by
  intro h
  have h4 := congrArg Complex.im h
  have h5 : (projLines O Q row side).den 0 ε 0 (fun s μ => (ℓ s μ : ℂ)) x =
      ((Minkowski.dot (fun ν => ((projLines O Q row side).qx 0 0 (fun s μ => (ℓ s μ : ℂ)) x ν).re)
        (fun ν => ((projLines O Q row side).qx 0 0 (fun s μ => (ℓ s μ : ℂ)) x ν).re) +
          (projLines O Q row side).M x ^ 2 : ℝ) : ℂ) - ε * I := by
    push_cast
    rw [dot_eq, ProjLines.den]
    have : cx (fun ν => ((projLines O Q row side).qx 0 0 (fun s μ => (ℓ s μ : ℂ)) x ν).re) =
        (projLines O Q row side).qx 0 0 (fun s μ => (ℓ s μ : ℂ)) x := by
      rcases x with l | c
      · have e := qx_projLines (row := row) Q R 0 0 ℓ l
        rw [ofReal_zero] at e
        rw [e]; rfl
      · have e := qx_projLines_phot (row := row) Q R 0 0 ℓ c 0 0
        rw [ofReal_zero] at e
        rw [e]; rfl
    rw [this]
  rw [h5, sub_im, ofReal_im, im_ofReal_mul, I_im] at h4
  simp only [mul_one, zero_sub, zero_im, neg_eq_zero] at h4
  exact hε.ne' h4

/-- **The charge projection of an open-line graph as a contour value**, at the loop momenta
`m N k`. The `ε → 0⁺` limit exists. -/
theorem contourValue_charge (T : Route O ext side) (hm : 0 < Q.m)
    (hd : (projLines O Q row side).PowerCount (projDeg κ O)) {N : Matrix (Fin L) (Fin L) ℤ}
    (hN : IsUnit N.det) {β : Fin L → ℝ} (hβ : ∀ s, β s ≠ 0)
    (hb : (projLines O Q row side).Gap fun s => Q.m * ∑ r, N s r * β r)
    {X : ℝ → SetEFixed.VertexFun}
    (hX : ∀ ε, 0 < ε → ∀ p' p μ i j, X ε p' p μ i j = jointEnergyFirstIntegral L fun ℓ =>
      linkIntegrand { Q with ε := ε } C row ext ℓ p' p μ i j)
    {R : (Fin L → Fin 4 → ℝ) → ℂ}
    (hR : ∀ k : Fin L → Fin 4 → ℝ, (∀ s, dotV (cx (k s)) (cx (k s)) ≠ 0) →
      (∀ x, (projLines O Q row side).den 0 0 0
        (fun s => cx (Q.m • matrixAct (Fin 4 → ℝ) N k s)) x ≠ 0) →
      chP (linkIntegrand { Q with ε := 0 } C row ext (fun s =>
        Q.m • matrixAct (Fin 4 → ℝ) N k s) (restMomentum Q.m) (restMomentum Q.m)) = R k) :
    ∃ v, ContourValue β R v ∧
      Tendsto (fun ε => chP (X ε (restMomentum Q.m) (restMomentum Q.m))) (𝓝[>] 0)
        (𝓝 ((Q.m : ℂ) ^ (4 * L) * v)) := by
  set b : Fin L → ℝ := fun s => Q.m * ∑ r, N s r * β r with hbdef
  let T' : (Fin L → Fin 4 → ℂ) →ₗ[ℂ] (Fin L → Fin 4 → ℂ) :=
    { toFun := fun w s μ => Q.m * ∑ r, (N s r : ℂ) * w r μ
      map_add' := fun w w' => by
        funext s μ; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun z w => by
        funext s μ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring }
  have hT : ∀ a k, T' (shiftPt a β k) = shiftPt a b (Q.m • matrixAct (Fin 4 → ℝ) N k) := by
    intro a k
    funext s μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp only [T', LinearMap.coe_mk, AddHom.coe_mk, shiftPt, Fin.cons_zero, Pi.smul_apply,
        matrixAct_apply, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, hbdef,
        smul_eq_mul]
      push_cast
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by ring
    · simp [T', shiftPt, matrixAct_apply, Finset.sum_apply]
  have hint : ∀ i j, Integrable fun ℓ => (projLines O Q row side).ratF 0
      (projNum O Q row side 0 0 j i) 0 0 (shiftPt I b ℓ) := fun i j =>
    (ProjLines.hasDerivAt_ratF (numer_projNum O Q row side 0 0 j i) hd hb).1
  have h1 : Integrable fun ℓ => chF O Q row side (shiftPt I b ℓ) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _
  have h2 : I ^ L * ∫ ℓ, chF O Q row side (shiftPt I b ℓ) = ∑ i, ∑ j,
      (1 + Dirac.gamma 0) i j * (I ^ L * ∫ ℓ, (projLines O Q row side).ratF 0
        (projNum O Q row side 0 0 j i) 0 0 (shiftPt I b ℓ)) := by
    simp only [chF]
    have hi : ∀ i, Integrable fun ℓ => ∑ j, (1 + Dirac.gamma 0) i j *
        (projLines O Q row side).ratF 0 (projNum O Q row side 0 0 j i) 0 0 (shiftPt I b ℓ) :=
      fun i => integrable_finsetSum _ fun j _ => (hint i j).const_mul _
    rw [integral_finsetSum _ fun i _ => hi i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    ring
  have hlim : Tendsto (fun ε => chP (X ε (restMomentum Q.m) (restMomentum Q.m))) (𝓝[>] 0)
      (𝓝 (I ^ L * ∫ ℓ, chF O Q row side (shiftPt I b ℓ))) := by
    rw [h2]
    simp only [chP_eq_sum]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    have h := (ProjLines.tendsto_ratF (numer_projNum O Q row side 0 0 j i) hd hb).self_of_nhds
    rw [ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hX ε hε]
    congr 1
    funext ℓ
    have h3 := linkIntegrand_eq_ratF (row := row) Q T 0 ε 0 ℓ 0 j i
      (fun x => by rw [ofReal_zero]; exact den_real_ne_zero (row := row) T hε ℓ x)
    simp only [zero_div, zero_smul, add_zero, sub_zero, ofReal_zero] at h3
    exact h3.symm
  have hmne : Q.m ≠ 0 := hm.ne'
  have hmne' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hmne
  have hmp := measurePreserving_of_abs_det (abs_det_matrixAct hN).2
  refine ⟨((Q.m : ℂ) ^ (4 * L))⁻¹ * (I ^ L * ∫ ℓ, chF O Q row side (shiftPt I b ℓ)),
    ⟨fun w => chF O Q row side (T' w), fun ℓ => ?_, fun ℓ hℓ => ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb (Q.m • matrixAct (Fin 4 → ℝ) N ℓ)
    refine ⟨δ, hδ, fun a ha => ?_⟩
    have h3 := analyticAt_chF (hD a ha)
    rw [← hT] at h3
    exact h3.comp (T'.toContinuousLinearMap.analyticAt _)
  · obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb (Q.m • matrixAct (Fin 4 → ℝ) N ℓ)
    have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < δ := nhdsWithin_le_nhds
      ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ))
    filter_upwards [eventually_dotV_ne_zero hβ hℓ, hev] with a h3 h4
    have h5 := hD a (by simpa using h4)
    have e : shiftPt a b (Q.m • matrixAct (Fin 4 → ℝ) N ℓ) =
        fun s μ => ((Q.m • matrixAct (Fin 4 → ℝ) N (realPt a β ℓ) s) μ : ℂ) := by
      rw [← hT, shiftPt_ofReal]
      funext s μ
      simp [T', matrixAct_apply, Finset.sum_apply]
    rw [e] at h5
    rw [hT, e, ← hR _ h3 h5]
    exact chF_eq T _ h5
  · simp only [hT]
    exact hmp.integrable_comp_of_integrable
      (((integrable_comp_smul_iff volume _ hmne).2 h1))
  · simp only [hT]
    rw [integral_comp_linearMap_of_abs_det_eq_one volume _ (abs_det_matrixAct hN).2
      fun ℓ => chF O Q row side (shiftPt I b (Q.m • ℓ)),
      Measure.integral_comp_smul volume (fun ℓ => chF O Q row side (shiftPt I b ℓ)) Q.m,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm L 4, abs_of_pos (inv_pos.2 (pow_pos hm _)), Complex.real_smul]
    push_cast
    ring
  · rwa [mul_inv_cancel_left₀ (pow_ne_zero _ hmne')]

end QED.ChainProof.SetECtProj

end
