/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispCtLoBAsm
public import QED.ChainProof.SetCRegDispCtLoBSpec
public import QED.ChainProof.SetCRegDispCtLoBCD
public import QED.ChainProof.SetCRegMainBDT
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed-momentum values for the mass part of set (c)
-/

public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace QED.ChainProof.CtLoB

open QED.WickModel (Params)
open QED.ChainProof.SetCRegDisp (bubWt integral_bubWt_eq)
open QED.TwoLoop.VPHalfAtAssembly (cOne logSum uCoef specMu)
open QED.OneLoop.VertexLimit (kappa ae_feynmanMeasure Ioc_prod_subset)
open QED.Integration (feynmanMeasure)

/-- `undValJ − 2m dblValJ` at `q² = s`. -/
@[expose] noncomputable def combVal (e m s : ℝ) (j : ℕ) {k : ℕ}
    (Ms : Fin (k + 2) → ℝ) (d : Fin 2) : ℂ :=
  I * ((π ^ 2 / 6 : ℝ) : ℂ) * (4 * kappa e * ((s : ℂ) * (4 * (m : ℂ) ^ 2 + (s : ℂ)) ^ 2)) *
    ((∫ z, (undKernJ m s j Ms z - 2 * m ^ 2 * dblKernJ m s j Ms d z) ∂feynmanMeasure : ℝ) : ℂ)

/-- The spectral integrand of flavour mass `M` at `x`. -/
@[expose] noncomputable def cbSpecX (Q : Params) (s : ℝ) (d : Fin 2) (M x : ℝ) : ℂ :=
  ((x * (1 - x) : ℝ) : ℂ)⁻¹ * combVal Q.e Q.m s 2 (specMs Q.mγ Q.Λ (specMu M x)) d

/-- **Fixed-`q` value of `CB` at `δ₂ = 0`, `x`-form.** -/
@[expose] noncomputable def cbFixValX (Q : Params) (d : Fin 2) (s : ℝ) : ℂ :=
  I * (((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ) * (-((Q.δm * Q.m : ℝ) : ℂ)) *
    ((I * cOne Q * (1 / 6) * logSum Q 0) * combVal Q.e Q.m s 1 (phMs Q) d -
      ∫ x in (0 : ℝ)..1, asmPhi Q (cbSpecX Q s d) x)

/-- **Fixed-`q` value, `v`-form.** -/
@[expose] noncomputable def cbFixValV (Q : Params) (d : Fin 2) (s : ℝ) : ℂ :=
  I * (-((Q.δm * Q.m : ℝ) : ℂ)) *
    (I * ((π ^ 2 / 6 : ℝ) : ℂ) *
      (4 * kappa Q.e * ((s : ℂ) * (4 * (Q.m : ℂ) ^ 2 + (s : ℂ)) ^ 2))) *
    ((((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ) * (I * cOne Q * (1 / 6) * logSum Q 0) *
        ((∫ z, (undKernJ Q.m s 1 (phMs Q) z - 2 * Q.m ^ 2 * dblKernJ Q.m s 1 (phMs Q) d z)
          ∂feynmanMeasure : ℝ) : ℂ) +
      3 * (I * cOne Q) * ∑ f : Fin 3, (Q.loopCoeff f : ℂ) *
        (specFlavourW Q.m (Q.mass f) Q.mγ Q.Λ s d : ℂ))

/-- **The `q → 0` value.** -/
@[expose] noncomputable def cbZeroVal (Q : Params) (d : Fin 2) : ℂ :=
  I * (-((Q.δm * Q.m : ℝ) : ℂ)) *
    (I * ((π ^ 2 / 6 : ℝ) : ℂ) * (4 * kappa Q.e * (64 * (Q.m : ℂ) ^ 6))) *
    ((((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ) * (I * cOne Q * (1 / 6) * logSum Q 0) *
        ((∫ z, (undKernJ Q.m 0 1 (phMs Q) z - 2 * Q.m ^ 2 * dblKernJ Q.m 0 1 (phMs Q) d z)
          ∂feynmanMeasure : ℝ) : ℂ) +
      3 * (I * cOne Q) * ∑ f : Fin 3, (Q.loopCoeff f : ℂ) *
        (specFlavourW Q.m (Q.mass f) Q.mγ Q.Λ 0 d : ℂ))

theorem undValJ_sub_dblValJ {e m M₀ : ℝ} (hm : 0 < m) (hM₀ : 0 < M₀) (p' p : Fin 4 → ℝ)
    (hs : 0 ≤ Minkowski.dot (p' - p) (p' - p)) {k j : ℕ} (hj : j ≤ k + 2)
    {Ms : Fin (k + 2) → ℝ} (hMs : ∀ i, M₀ ≤ Ms i) (d : Fin 2) :
    undValJ e m p' p j Ms - 2 * (m : ℂ) * dblValJ e m p' p j Ms d =
      combVal e m (Minkowski.dot (p' - p) (p' - p)) j Ms d := by
  unfold undValJ dblValJ combVal
  rw [integral_sub (integrable_undKernJ hm hs hM₀ hj hMs)
    ((integrable_dblKernJ hm hs hM₀ hj hMs d).const_mul _), integral_const_mul]
  push_cast
  ring

private theorem combVal_eq_mul_combW (e m s : ℝ) (Ms : Fin 5 → ℝ) (d : Fin 2) :
    combVal e m s 2 Ms d =
      (I * ((π ^ 2 / 6 : ℝ) : ℂ) * (4 * kappa e * ((s : ℂ) * (4 * (m : ℂ) ^ 2 + s) ^ 2))) *
        (combW m s Ms d : ℂ) := rfl

theorem two_mul_le_specMu_hB {M x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * M ≤ specMu M x := by
  have ht : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have ht4 : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
  unfold specMu
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ ht).2 ?_)
  calc (2 * M) ^ 2 * (x * (1 - x)) = M ^ 2 * (4 * (x * (1 - x))) := by ring
    _ ≤ M ^ 2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht4 (sq_nonneg M)

private theorem measurable_combKern_specMu (m s M mγ Λ : ℝ) (d : Fin 2) :
    Measurable fun p : ℝ × (ℝ × ℝ) => combKern m s (specMs mγ Λ (specMu M p.1)) d p.2 := by
  have hMi : ∀ i, Measurable fun x : ℝ => specMs mγ Λ (specMu M x) i := by
    intro i
    fin_cases i <;> simp [specMs, specMu]
    fun_prop
  have hk : ∀ i, Measurable fun p : ℝ × (ℝ × ℝ) =>
      QED.TwoLoop.VPUnitNested.kDen m (specMs mγ Λ (specMu M p.1) i) s p.2 := by
    intro i
    have := (hMi i).comp (measurable_fst : Measurable (Prod.fst : ℝ × (ℝ × ℝ) → ℝ))
    unfold QED.TwoLoop.VPUnitNested.kDen QED.TwoLoop.VPUnitNested.kC
    fun_prop
  have hP := Finset.measurable_prod Finset.univ fun i _ => hk i
  have hS := Finset.measurable_sum Finset.univ fun i _ => (hk i).inv
  unfold combKern undKernJ dblKernJ dblKernA dblKernB dblLineWt QED.TwoLoop.VPUnitNested.kC
  split_ifs
  all_goals
    refine Measurable.sub (Measurable.div (by fun_prop) hP)
      (Measurable.mul measurable_const (Measurable.sub
        (Measurable.div (Measurable.mul (by fun_prop) hS) hP) (Measurable.div (by fun_prop) hP)))

theorem integrableOn_bubWt_cbSpecX (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ)
    (hΛ : 0 < Q.Λ) {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M) (d : Fin 2) :
    IntegrableOn (fun x => (bubWt x : ℂ) * cbSpecX Q s d M x) (Ioo 0 1) := by
  let K := I * ((π ^ 2 / 6 : ℝ) : ℂ) *
    (4 * kappa Q.e * ((s : ℂ) * (4 * (Q.m : ℂ) ^ 2 + s) ^ 2))
  have hWm : Measurable fun x => combW Q.m s (specMs Q.mγ Q.Λ (specMu M x)) d :=
    ((measurable_combKern_specMu Q.m s M Q.mγ Q.Λ d).stronglyMeasurable.integral_prod_right'
      (ν := feynmanMeasure)).measurable
  let M₀ := min (min Q.mγ Q.Λ) (2 * M)
  have hM₀ : 0 < M₀ := lt_min (lt_min hmγ hΛ) (by positivity)
  let C₀ := 6 / min (M₀ ^ 2) 1 ^ 4 + 2 * Q.m ^ 2 * (30 / (min (M₀ ^ 2) 1 ^ 5 *
    (3 / 4 * min (1 ^ 2) (Q.m ^ 2))) + 12 / (min (M₀ ^ 2) 1 ^ 4 *
      (3 / 4 * min (1 ^ 2) (Q.m ^ 2))))
  let C := C₀ * feynmanMeasure.real univ
  simp only [cbSpecX, combVal_eq_mul_combW]
  refine Measure.integrableOn_of_bounded (M := ‖K‖ * C / M ^ 2) measure_Ioo_lt_top.ne
    ((by
      have hb : Measurable bubWt := by unfold bubWt; fun_prop
      have hx : Measurable fun x : ℝ => x * (1 - x) := by fun_prop
      change Measurable fun x => (bubWt x : ℂ) * (((x * (1 - x) : ℝ) : ℂ)⁻¹ *
        (K * (combW Q.m s (specMs Q.mγ Q.Λ (specMu M x)) d : ℂ)))
      exact (Complex.measurable_ofReal.comp hb).mul
        ((Complex.measurable_ofReal.comp hx).inv.mul
          (measurable_const.mul (Complex.measurable_ofReal.comp hWm)))
      ) : Measurable _).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx => ?_)
  have ht : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  set μ := specMu M x
  have hμ : 2 * M ≤ μ := two_mul_le_specMu_hB hx
  have hMs : ∀ i, M₀ ≤ specMs Q.mγ Q.Λ μ i := by
    have hγ : M₀ ≤ Q.mγ := (min_le_left _ _).trans (min_le_left _ _)
    have hΛ' : M₀ ≤ Q.Λ := (min_le_left _ _).trans (min_le_right _ _)
    have hμ' : M₀ ≤ μ := (min_le_right _ _).trans hμ
    intro i
    fin_cases i <;> first | exact hγ | exact hΛ' | exact hμ'
  have hb : ∀ᵐ z ∂feynmanMeasure, ‖combKern Q.m s (specMs Q.mγ Q.Λ μ) d z‖ ≤ C₀ / μ ^ 2 := by
    filter_upwards [ae_feynmanMeasure] with z hz
    rw [Real.norm_eq_abs]
    exact abs_combKern_le hm hs hM₀ hMs (Ioc_prod_subset hz) d
  have hW : ‖combW Q.m s (specMs Q.mγ Q.Λ μ) d‖ ≤ C / μ ^ 2 := by
    unfold combW
    refine (norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    dsimp [C]
    ring
  have hwt : ‖(bubWt x : ℂ)‖ ≤ 1 := by
    have e : (bubWt x : ℂ) = ((1 - 2 * x : ℝ) : ℂ) *
        QED.TwoLoop.VPHalfAtAssembly.wOne x := by
      simp only [bubWt, QED.TwoLoop.VPHalfAtAssembly.wOne, Complex.ofReal_mul]
    rw [e]
    exact norm_wOne_mul_le hx
  have hμsq : μ ^ 2 = M ^ 2 / (x * (1 - x)) := by
    exact Real.sq_sqrt (div_nonneg (sq_nonneg M) ht.le)
  change ‖(bubWt x : ℂ) * (((x * (1 - x) : ℝ) : ℂ)⁻¹ *
    (K * (combW Q.m s (specMs Q.mγ Q.Λ μ) d : ℂ)))‖ ≤ ‖K‖ * C / M ^ 2
  have ht_norm : ‖x * (1 - x)‖ = x * (1 - x) := Real.norm_of_nonneg ht.le
  simp only [norm_mul, norm_inv, Complex.norm_real, ht_norm] at hwt ⊢
  calc _ ≤ 1 * ((x * (1 - x))⁻¹ * (‖K‖ * (C / μ ^ 2))) := by gcongr
    _ = _ := by rw [hμsq]; field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne', hM.ne']

private theorem scaled_integral_cbSpecX (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ)
    (hΛ : 0 < Q.Λ) {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M) (d : Fin 2) :
    (((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ) *
        (∫ x in Ioo (0 : ℝ) 1, (bubWt x : ℂ) * cbSpecX Q s d M x) =
      -3 * (I * ((π ^ 2 / 6 : ℝ) : ℂ) *
        (4 * kappa Q.e * ((s : ℂ) * (4 * (Q.m : ℂ) ^ 2 + s) ^ 2))) *
          (specFlavourW Q.m M Q.mγ Q.Λ s d : ℂ) := by
  let g : ℝ → ℂ := fun t => combVal Q.e Q.m s 2 (specMs Q.mγ Q.Λ (√(M ^ 2 * t))) d
  have hH : ∀ x ∈ Ioo (0 : ℝ) 1,
      cbSpecX Q s d M x = ((x * (1 - x) : ℝ) : ℂ)⁻¹ * g (1 / (x * (1 - x))) := by
    intro x _
    have e : specMu M x = √(M ^ 2 * (1 / (x * (1 - x)))) := by
      unfold specMu
      rw [div_eq_mul_inv, one_div]
    simp only [cbSpecX, g, e]
  have hv := (integral_bubWt_eq (integrableOn_bubWt_cbSpecX Q hm hmγ hΛ hs hM d) hH).2
  rw [hv, specFlavourW, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  simp only [g, combVal_eq_mul_combW]
  have hg (v : ℝ) :
      √(M ^ 2 * QED.ChainProof.SetCK.setCKSpecMass v) = QED.TwoLoop.VPHalf.specMass M v := by
    unfold QED.ChainProof.SetCK.setCKSpecMass QED.TwoLoop.VPHalf.specMass
    congr 1
    ring
  simp only [hg]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext v
  have hr : QED.ChainProof.SetCK.setCKSpecRho v = QED.TwoLoop.VPUnit.rho v := rfl
  rw [hr]
  push_cast
  ring

theorem cbFixValX_eq_V (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ)
    (hM₁ : Q.m ≤ Q.M₁) (hM₂ : Q.m ≤ Q.M₂) {s : ℝ} (hs : 0 ≤ s) (d : Fin 2) :
    cbFixValX Q d s = cbFixValV Q d s := by
  have hmass (f : Fin 3) : 0 < Q.mass f := by
    fin_cases f
    · exact hm
    · exact hm.trans_le hM₁
    · exact hm.trans_le hM₂
  let B : ℂ := (((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ)
  let K := I * ((π ^ 2 / 6 : ℝ) : ℂ) *
    (4 * kappa Q.e * ((s : ℂ) * (4 * (Q.m : ℂ) ^ 2 + s) ^ 2))
  have hu (x : ℝ) : uCoef Q x = I * cOne Q * (bubWt x : ℂ) := by
    unfold uCoef bubWt QED.TwoLoop.VPHalfAtAssembly.wOne
    push_cast
    ring
  have hint : B * (∫ x in (0 : ℝ)..1, asmPhi Q (cbSpecX Q s d) x) =
      -3 * (I * cOne Q) * K *
        ∑ f : Fin 3, (Q.loopCoeff f : ℂ) * (specFlavourW Q.m (Q.mass f) Q.mγ Q.Λ s d : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp only [asmPhi, hu, mul_assoc]
    rw [integral_finsetSum]
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [integral_const_mul]
      have h := scaled_integral_cbSpecX Q hm hmγ hΛ hs (hmass f) d
      change B * _ = -3 * K * _ at h
      calc _ = ((Q.loopCoeff f : ℂ) * (I * cOne Q)) *
            (B * ∫ x in Ioo (0 : ℝ) 1, (bubWt x : ℂ) * cbSpecX Q s d (Q.mass f) x) := by
              ring
        _ = _ := by rw [h]; ring
    · exact fun f _ => (((integrableOn_bubWt_cbSpecX Q hm hmγ hΛ hs (hmass f) d).const_mul
        (cOne Q)).const_mul I).const_mul _
  unfold cbFixValX cbFixValV combVal
  change I * B * _ * (_ - _) = _
  rw [mul_assoc I B]
  calc _ = I * (-((Q.δm * Q.m : ℝ) : ℂ)) *
      (B * ((I * cOne Q * (1 / 6) * logSum Q 0) *
        (K * ((∫ z, (undKernJ Q.m s 1 (phMs Q) z - 2 * Q.m ^ 2 * dblKernJ Q.m s 1 (phMs Q) d z)
          ∂feynmanMeasure : ℝ) : ℂ))) -
        B * (∫ x in (0 : ℝ)..1, asmPhi Q (cbSpecX Q s d) x)) := by ring
    _ = _ := by rw [hint]; dsimp only [B, K]; ring

end QED.ChainProof.CtLoB
