/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjGraph
public import QED.ChainProof.SetECtProjParam
public import QED.TwoLoop.JointIntegralInvariance
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The value of a real integrand on the shifted contour

`ContourValue β R v`: `v` is `I ^ L` times the integral over the contour `k⁰ = β + i k⁴` of the
analytic continuation in the energies of the function `R` of real loop momenta. The continuation
is unique, so these values add (`ContourValue.sum`) and `v` is the parametric value `pvL` of every
rational representation `P / ∏ᵢ Dᵢ` of `R` (`ContourValue.eq_pvL`).

`contourValue_graph`: the projection `linkProj m A` of an open-line graph, divided by `m ^ (4 L)`,
is the value of its projected integrand at the loop momenta `m N k`, for an integer matrix `N`
of determinant `±1`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Matrix
open QED.WickModel
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.JointIntegralInvariance (matrixAct matrixAct_apply det_matrixAct_real
  det_matrixAct_pi abs_intCast_det_eq_one integral_comp_linearMap_of_abs_det_eq_one)
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.Integration.LoopParam (pvL)
open QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetEFixed (EntryLim)

namespace QED.ChainProof.SetECtProj

variable {L : ℕ}

/-- The real loop momenta with energies `a ℓ⁰ + b`. -/
def realPt (a : ℝ) (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) : Fin L → Fin 4 → ℝ :=
  fun s => Fin.cons (a * ℓ s 0 + b s) fun j => ℓ s j.succ

theorem shiftPt_ofReal (a : ℝ) (b : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    shiftPt a b ℓ = fun s μ => (realPt a b ℓ s μ : ℂ) := by
  funext s μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [shiftPt, realPt]

/-- `v` is the integral over the contour `k⁰ = β + i k⁴` of the continuation of `R`. -/
def ContourValue (β : Fin L → ℝ) (R : (Fin L → Fin 4 → ℝ) → ℂ) (v : ℂ) : Prop :=
  ∃ F : (Fin L → Fin 4 → ℂ) → ℂ,
    (∀ ℓ, ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, |a.re| < δ → AnalyticAt ℂ F (shiftPt a β ℓ)) ∧
    (∀ ℓ, (∀ s, ℓ s 0 ≠ 0) → ∀ᶠ a : ℝ in 𝓝[≠] 0, F (shiftPt a β ℓ) = R (realPt a β ℓ)) ∧
    (Integrable fun k => F (shiftPt I β k)) ∧ v = I ^ L * ∫ k, F (shiftPt I β k)

theorem ae_energy_ne_zero : ∀ᵐ ℓ : Fin L → Fin 4 → ℝ, ∀ s, ℓ s 0 ≠ 0 :=
  ae_all_iff.2 fun s => (Measure.quasiMeasurePreserving_eval (fun _ : Fin L =>
    (volume : Measure (Fin 4 → ℝ))) s).ae 
      (Measure.ae_eval_ne (μ := fun _ : Fin 4 => (volume : Measure ℝ)) 0 0)

/-- The continuation is unique on the contour. -/
theorem continuation_unique {β : Fin L → ℝ} {F G : (Fin L → Fin 4 → ℂ) → ℂ}
    {ℓ : Fin L → Fin 4 → ℝ}
    (hF : ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, |a.re| < δ → AnalyticAt ℂ F (shiftPt a β ℓ))
    (hG : ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, |a.re| < δ → AnalyticAt ℂ G (shiftPt a β ℓ))
    (h : ∀ᶠ a : ℝ in 𝓝[≠] 0, F (shiftPt a β ℓ) = G (shiftPt a β ℓ)) :
    F (shiftPt I β ℓ) = G (shiftPt I β ℓ) := by
  obtain ⟨δ, hδ, hF⟩ := hF
  obtain ⟨δ', hδ', hG⟩ := hG
  set U : Set ℂ := Complex.reLm ⁻¹' Set.Ioo (-min δ δ') (min δ δ')
  have hU : ∀ a ∈ U, |a.re| < min δ δ' := fun a ha => abs_lt.2 ha
  have hs : ∀ a, AnalyticAt ℂ (fun a => shiftPt a β ℓ) a := fun a =>
    (differentiable_shiftPt β ℓ).analyticAt a
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (f := fun a => F (shiftPt a β ℓ)) (g := fun a => G (shiftPt a β ℓ)) (U := U)
    (z₀ := ((0 : ℝ) : ℂ))
    (fun a ha => (hF a ((hU a ha).trans_le (min_le_left _ _))).comp
      (f := fun a => shiftPt a β ℓ) (hs a))
    (fun a ha => (hG a ((hU a ha).trans_le (min_le_right _ _))).comp
      (f := fun a => shiftPt a β ℓ) (hs a))
    ((convex_Ioo _ _).linear_preimage _).isPreconnected ?_ ?_ ?_
  · simpa [U] using hm
  · have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] (((0 : ℝ) : ℂ))) :=
      continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
        fun t ht => ofReal_injective.ne ht
    exact ht.frequently h.frequently
  · simpa [U] using hm

/-! ### Rational integrands -/

namespace ProjLines

variable {ι : Type*} [Finite ι] {S : ProjLines L ι}

/-- Under `Gap` no denominator vanishes at `a ℓ⁰ + b` for `a` near the imaginary axis. -/
theorem den_ne_zero_strip {b : Fin L → ℝ} (hb : S.Gap b) (ℓ : Fin L → Fin 4 → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, |a.re| < δ → ∀ i, S.den 0 0 0 (shiftPt a b ℓ) i ≠ 0 := by
  have h : ∀ᶠ x : ℝ in 𝓝 0, ∀ i, (x * rowv (S.row i) ℓ 0 + S.off b i) ^ 2 < S.M i ^ 2 := by
    refine eventually_all.2 fun i => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simpa using hb i
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun a ha i h0 => ?_⟩
  have h1 := hball (y := a.re) (by simpa using ha) i
  have h2 := den_shiftPt_real (S := S) (a := 0) 0 0 a b ℓ i
  rw [ofReal_zero, h0, shiftDen] at h2
  set r := rowv (S.row i) ℓ 0
  set Y := ∑ j : Fin 3, (rowv (S.row i) ℓ j.succ + S.q i j.succ + 0 * S.c i *
    if j = 0 then 1 else 0) ^ 2 with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr := congrArg Complex.re h2
  have hi := congrArg Complex.im h2
  simp [pow_two, mul_re, mul_im] at hr hi
  have hi' : (a.re * r + S.off b i) * (a.im * r) = 0 := by linarith
  rcases mul_eq_zero.1 hi' with h3 | h3
  · rw [h3] at hr h1
    nlinarith [sq_nonneg (a.im * r)]
  · rw [h3] at hr
    nlinarith

theorem analyticAt_polyF {m : ℕ} {S : ProjLines L (Fin (m + 1))}
    {P : MvPolynomial (Fin L × Fin 4) ℂ} {w : Fin L → Fin 4 → ℂ}
    (h : ∀ i, S.den 0 0 0 w i ≠ 0) : AnalyticAt ℂ (S.polyF P) w := by
  have hw : AnalyticAt ℂ (fun w : Fin L → Fin 4 → ℂ => ((0 : ℂ), w)) w :=
    analyticAt_const.prod analyticAt_id
  refine AnalyticAt.mul ?_ (Finset.analyticAt_fun_prod _ fun i _ =>
    ((analyticAt_den (S := S) (a := 0) 0 i (0, w)).comp hw).inv (h i))
  exact AnalyticAt.aeval_mvPolynomial (f := fun (w : Fin L → Fin 4 → ℂ) (j : Fin L × Fin 4) =>
    w j.1 j.2) (fun j => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j.2).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin L => Fin 4 → ℂ) j.1)).analyticAt w) P

end ProjLines

/-- The square of a loop momentum does not vanish at `a ℓ⁰ + β` for small `a ≠ 0`. -/
theorem eventually_dotV_ne_zero {β : Fin L → ℝ} (hβ : ∀ s, β s ≠ 0) {ℓ : Fin L → Fin 4 → ℝ}
    (hℓ : ∀ s, ℓ s 0 ≠ 0) : ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ s,
      dotV (cx (realPt a β ℓ s)) (cx (realPt a β ℓ s)) ≠ 0 := by
  refine eventually_all.2 fun s => ?_
  have h : HasDerivAt (fun a : ℝ => -(a * ℓ s 0 + β s) ^ 2 + ∑ c : Fin 3, ℓ s c.succ ^ 2)
      (-(2 * β s * ℓ s 0)) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const (ℓ s 0)).add_const (β s)).pow 2).neg.add_const
      (∑ c : Fin 3, ℓ s c.succ ^ 2)
    exact h1.congr_deriv (by simp)
  have h2 := h.eventually_ne (c := 0) (by simpa using ⟨hβ s, hℓ s⟩)
  filter_upwards [h2] with a ha h0
  refine ha ?_
  rw [ProjLines.dotV_self] at h0
  simp only [cx, realPt, Fin.cons_zero, Fin.cons_succ] at h0
  exact_mod_cast h0

namespace ContourValue

variable {β : Fin L → ℝ}

theorem sum {κ : Type*} (s : Finset κ) {R : κ → (Fin L → Fin 4 → ℝ) → ℂ} {v : κ → ℂ}
    (h : ∀ i ∈ s, ContourValue β (R i) (v i)) :
    ContourValue β (fun k => ∑ i ∈ s, R i k) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => ⟨1, one_pos, fun _ _ => analyticAt_const⟩, by simp, by simp,
      by simp⟩
  | insert i s hi ih =>
    obtain ⟨F, hF, hR, hint, hv⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨F', hF', hR', hint', hv'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    refine ⟨fun w => F w + F' w, fun ℓ => ?_, fun ℓ hℓ => ?_, hint.add hint', ?_⟩
    · obtain ⟨δ, hδ, h1⟩ := hF ℓ
      obtain ⟨δ', hδ', h2⟩ := hF' ℓ
      exact ⟨min δ δ', lt_min hδ hδ', fun a ha => (h1 a (ha.trans_le (min_le_left _ _))).add
        (h2 a (ha.trans_le (min_le_right _ _)))⟩
    · filter_upwards [hR ℓ hℓ, hR' ℓ hℓ] with a h1 h2 using by rw [h1, h2]
    · rw [integral_add hint hint', hv, hv', mul_add]

/-- **The parametric value.** `P / ∏ᵢ Dᵢ` has to represent `R` at the real momenta where no
denominator and no square `k_s²` vanishes. -/
theorem eq_pvL {R : (Fin L → Fin 4 → ℝ) → ℂ} {v : ℂ} (h : ContourValue β R v)
    (hβ : ∀ s, β s ≠ 0) {m : ℕ} {S : ProjLines L (Fin (m + 1))}
    {P : MvPolynomial (Fin L × Fin 4) ℂ} (hb : S.Gap β)
    (hdeg : P.totalDegree + 4 * L < 2 * (m + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, (S.row i s : ℝ) * y s = 0) → y = 0)
    (hP : ∀ k : Fin L → Fin 4 → ℝ, (∀ s, dotV (cx (k s)) (cx (k s)) ≠ 0) →
      (∀ i, S.den 0 0 0 (fun s => cx (k s)) i ≠ 0) → S.polyF P (fun s => cx (k s)) = R k) :
    v = pvL S.α S.q S.M P := by
  obtain ⟨F, hF, hR, hint, rfl⟩ := h
  have hae : ∀ᵐ ℓ : Fin L → Fin 4 → ℝ, F (shiftPt I β ℓ) = S.polyF P (shiftPt I β ℓ) := by
    filter_upwards [ae_energy_ne_zero] with ℓ hℓ
    obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb ℓ
    refine continuation_unique (hF ℓ) ⟨δ, hδ, fun a ha =>
      ProjLines.analyticAt_polyF (hD a ha)⟩ ?_
    have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < δ := nhdsWithin_le_nhds
      ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ))
    filter_upwards [hR ℓ hℓ, eventually_dotV_ne_zero hβ hℓ, hev] with a h1 h2 h3
    have h4 := hD a (by simpa using h3)
    rw [h1]
    rw [shiftPt_ofReal] at h4 ⊢
    exact (hP _ h2 h4).symm
  rw [integral_congr_ae hae]
  exact ProjLines.integral_eq_pvL hb hdeg hspan (hint.congr hae)

end ContourValue

/-! ### Open-line graphs -/

theorem measurePreserving_of_abs_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [(volume : Measure E).IsAddHaarMeasure] {f : E →ₗ[ℝ] E} (hf : |LinearMap.det f| = 1) :
    MeasurePreserving f := by
  have h0 : LinearMap.det f ≠ 0 := fun h => by simp [h] at hf
  refine ⟨f.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ h0, abs_inv, hf, inv_one,
    ENNReal.ofReal_one, one_smul]

theorem abs_det_matrixAct {N : Matrix (Fin L) (Fin L) ℤ} (hN : IsUnit N.det) :
    |LinearMap.det (matrixAct ℝ N)| = 1 ∧ |LinearMap.det (matrixAct (Fin 4 → ℝ) N)| = 1 := by
  rw [det_matrixAct_real, det_matrixAct_pi, abs_pow, abs_intCast_det_eq_one hN, one_pow]
  exact ⟨rfl, rfl⟩

variable {n : ℕ} {κ : Fin (n + 1) → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C L}
  {Q : Params} {row : Line C → Fin L → ℤ} {side : Fin n → Bool} {ext : Line C → Fin 2 → ℤ}

/-- **Power counting.** It is enough that some electron lines without `fermionCt` at their head
give the missing power of each photon momentum, the photon momenta being an integer change of
variables. -/
theorem powerCount_of_pick {N : Matrix (Fin L) (Fin L) ℤ} (hN : IsUnit N.det)
    (hph : ∀ c, row (.inr (O.phot c)) = N c) {t : ℕ} {f : Fin t → Fin n}
    (hf : Function.Injective f) (hκ : ∀ i, κ (O.ord (f i).succ) ≠ .fermionCt)
    (h : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : Fin L → E),
      ∏ c, (1 + ‖rowv (N c) ℓ‖) ≤ ∏ i, (1 + ‖rowv (row (.inl (O.line (f i)))) ℓ‖)) :
    (projLines O Q row side).PowerCount (projDeg κ O) := by
  have hle : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : Fin L → E),
      (projLines O Q row side).maj (projDeg κ O) ℓ ≤
        ∏ c, ((1 + ‖matrixAct E N ℓ c‖) ^ 5)⁻¹ := by
    intro E _ _ ℓ
    have e1 : ∀ c, matrixAct E N ℓ c = rowv (N c) ℓ := fun c => by
      simp [matrixAct_apply, rowv, Int.cast_smul_eq_zsmul]
    set x : Fin n → ℝ := fun i => (1 + ‖rowv (row (.inl (O.line i))) ℓ‖) ^ projDeg κ O (.inl i) *
      ((1 + ‖rowv (row (.inl (O.line i))) ℓ‖) ^ 2)⁻¹
    have hx0 : ∀ i, 0 ≤ x i := fun i => by positivity
    have hx1 : ∀ i, x i ≤ 1 := fun i => by
      simp only [x, ← div_eq_mul_inv]
      refine div_le_one_of_le₀ (pow_le_pow_right₀ (by linarith [norm_nonneg (rowv (row
        (.inl (O.line i))) ℓ)]) ?_) (by positivity)
      simp only [projDeg, Sum.elim_inl]
      split_ifs <;> norm_num
    have h1 : ∏ i, x i ≤ ∏ i, (1 + ‖rowv (row (.inl (O.line (f i)))) ℓ‖)⁻¹ := by
      calc ∏ i, x i = (∏ i ∈ Finset.univ.image f, x i) * ∏ i ∈ (Finset.univ.image f)ᶜ, x i :=
            (Finset.prod_mul_prod_compl _ _).symm
        _ ≤ ∏ i ∈ Finset.univ.image f, x i := mul_le_of_le_one_right
            (Finset.prod_nonneg fun i _ => hx0 i) (Finset.prod_le_one₀ (fun i _ => hx0 i)
              fun i _ => hx1 i)
        _ = _ := by
            rw [Finset.prod_image fun i _ j _ hij => hf hij]
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [x, projDeg, Sum.elim_inl, hκ i, ite_false, add_zero, pow_one]
            field_simp
    unfold ProjLines.maj
    simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, projLines,
      Sum.elim_inl, Sum.elim_inr, hph, e1, projDeg, Pi.zero_apply, pow_zero, one_mul]
    rw [Finset.prod_inv_distrib] at h1
    have h2 := inv_anti₀ (Finset.prod_pos fun c _ => by positivity) (h E ℓ)
    calc _ ≤ (∏ c, (1 + ‖rowv (N c) ℓ‖))⁻¹ * ∏ c, (((1 + ‖rowv (N c) ℓ‖) ^ 2)⁻¹ *
          ((1 + ‖rowv (N c) ℓ‖) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = _ := by
          rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun c _ => by field_simp
  have key : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
      [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure],
      Module.finrank ℝ E < 5 → |LinearMap.det (matrixAct E N)| = 1 →
      Integrable ((projLines O Q row side).maj (projDeg κ O) (E := E)) := by
    intro E _ _ _ _ _ _ hE hdet
    have h1 : Integrable fun x : E => ((1 + ‖x‖) ^ 5)⁻¹ := by
      refine (integrable_one_add_norm (μ := (volume : Measure E)) (r := 5)
        (by exact_mod_cast hE)).congr (.of_forall fun x => ?_)
      simp only
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
      norm_num
    have h2 : Integrable fun k : Fin L → E => ∏ c, ((1 + ‖k c‖) ^ 5)⁻¹ :=
      Integrable.fintype_prod fun _ => h1
    refine ((measurePreserving_of_abs_det hdet).integrable_comp_of_integrable h2).mono' ?_
      (.of_forall fun ℓ => ?_)
    · refine Continuous.aestronglyMeasurable (continuous_finsetProd _ fun i _ => ?_)
      have := continuous_rowv (E := E) ((projLines O Q row side).row i)
      exact ((continuous_const.add this.norm).pow _).mul
        (((continuous_const.add this.norm).pow 2).inv₀ fun ℓ =>
          pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne')
    · rw [Real.norm_eq_abs, abs_of_nonneg (ProjLines.maj_nonneg _ _)]
      exact hle E ℓ
  exact ⟨key ℝ (by simp) (abs_det_matrixAct hN).1, key (Fin 4 → ℝ) (by simp)
    (abs_det_matrixAct hN).2⟩

theorem analyticAt_projF {w : Fin L → Fin 4 → ℂ}
    (h : ∀ x, (projLines O Q row side).den 0 0 0 w x ≠ 0) :
    AnalyticAt ℂ (projF O Q row side) w := by
  have hw : AnalyticAt ℂ (fun w : Fin L → Fin 4 → ℂ => ((0 : ℂ), w)) w :=
    analyticAt_const.prod analyticAt_id
  have han := fun (a : Fin 3) (μ i j : Fin 4) => ProjLines.analyticAt_ratF
    (numer_projNum O Q row side a μ i j) (ε := 0) (x := (0, w)) fun x => by
      rw [den_zero Q 0 a 0]; exact h x
  unfold projF
  simp only [seLin_eq_sum (projVec _ _ _ _ _)]
  refine Finset.analyticAt_fun_sum _ fun k _ => AnalyticAt.mul ?_ analyticAt_const
  rcases k with ⟨μ, i, j⟩ | ⟨a, μ, i, j⟩
  · exact (han 0 μ i j).comp hw
  · exact analyticAt_const.mul (((ContinuousLinearMap.apply ℂ ℂ
      ((1 : ℂ), (0 : Fin L → Fin 4 → ℂ))).analyticAt _).comp ((han a μ i j).fderiv.comp hw))

/-- **The projection of an open-line graph as a contour value**, at the loop momenta `m N k`. -/
theorem contourValue_graph (T : Route O ext side) (hm : 0 < Q.m)
    (hd : (projLines O Q row side).PowerCount (projDeg κ O)) {N : Matrix (Fin L) (Fin L) ℤ}
    (hN : IsUnit N.det) {β : Fin L → ℝ} (hβ : ∀ s, β s ≠ 0)
    (hb : (projLines O Q row side).Gap fun s => Q.m * ∑ r, N s r * β r)
    {X : ℝ → SetEFixed.VertexFun}
    (hX : ∀ ε, 0 < ε → ∀ p' p μ i j, X ε p' p μ i j = jointEnergyFirstIntegral L fun ℓ =>
      linkIntegrand { Q with ε := ε } C row ext ℓ p' p μ i j)
    {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ᶠ x in 𝓝 (restMomentum Q.m, restMomentum Q.m), EntryLim X x.1 x.2 (A x.1 x.2))
    {R : (Fin L → Fin 4 → ℝ) → ℂ}
    (hR : ∀ k : Fin L → Fin 4 → ℝ, (∀ s, dotV (cx (k s)) (cx (k s)) ≠ 0) →
      (∀ x, (projLines O Q row side).den 0 0 0
        (fun s => cx (Q.m • matrixAct (Fin 4 → ℝ) N k s)) x ≠ 0) →
      linkProj Q.m (linkIntegrand { Q with ε := 0 } C row ext fun s =>
        Q.m • matrixAct (Fin 4 → ℝ) N k s) = R k) :
    ContourValue β R (((Q.m : ℂ) ^ (4 * L))⁻¹ * linkProj Q.m A) := by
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
  obtain ⟨h1, h2⟩ := linkProj_eq_integral Q T hd hb hX hA
  have hmne : Q.m ≠ 0 := hm.ne'
  have hmp := measurePreserving_of_abs_det (abs_det_matrixAct hN).2
  refine ⟨fun w => projF O Q row side (T' w), fun ℓ => ?_, fun ℓ hℓ => ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb (Q.m • matrixAct (Fin 4 → ℝ) N ℓ)
    refine ⟨δ, hδ, fun a ha => ?_⟩
    have h3 := analyticAt_projF (hD a ha)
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
    exact projF_eq_linkProj { Q with ε := 0 } T rfl _ h5
  · simp only [hT]
    exact hmp.integrable_comp_of_integrable
      (((integrable_comp_smul_iff volume _ hmne).2 h1))
  · simp only [hT]
    rw [integral_comp_linearMap_of_abs_det_eq_one volume _ (abs_det_matrixAct hN).2
      fun ℓ => projF O Q row side (shiftPt I b (Q.m • ℓ)), h2,
      Measure.integral_comp_smul volume (fun ℓ => projF O Q row side (shiftPt I b ℓ)) Q.m,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm L 4, abs_of_pos (inv_pos.2 (pow_pos hm _)), Complex.real_smul]
    push_cast
    ring

end QED.ChainProof.SetECtProj

end
