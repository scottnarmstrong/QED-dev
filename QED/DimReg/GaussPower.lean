/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussExist
import QED.DimReg.FacetConv
import QED.DimReg.WeightPole
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Decay by a power of the mass

The constants of some lines are `a i + b i t` with `b i ≥ 0`. A label without numerators has an
integrand that contains `exp (-t X)`, where `X = ∑ b i x i`. By the inequality of the weighted
means `X ^ θ` is at least a constant times `∏ x i ^ q i`, if `∑ q i = θ` and `q i = 0` whenever
`b i = 0`. So the integral is at most a constant times `t ^ (-θ)`, if it converges at one `t₀`
with the real powers `n i - q i`.

* `exists_integral_gauss_le`: this bound, with one constant for all `d` between `d₁` and `d₂`;
* `RowsPos`: a condition on the rows of a family with which the integral with real powers
  converges (`Family.integrable_of_rows`);
* `DecayOn`: functions of `d` and `t` with such a bound that are convex in `d`. By `DecayOn.sub_le`
  their differences in `d` have the same bound times the distance;
* `exists_decayOn`: the values of labels are such functions.
-/

@[expose] public section

open Matrix Set MeasureTheory QED.DimReg.LineCont QED.DimReg.Sector
open QED.DimReg.DilVal (orth mem_orth HasVal)
open QED.DimReg.ThreeLoop (mellinZeroExtend mellinZeroExtend_apply mellinZeroExtend_off)

namespace QED.DimReg

/-! ### Two inequalities -/

/-- The exponential function is smaller than each negative power. -/
theorem rpow_mul_exp_neg_le (θ : ℝ) (h : 0 ≤ θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y →
    y ^ θ * Real.exp (-y) ≤ C := by
  refine ⟨(⌈θ⌉₊.factorial : ℝ) * Real.exp 1, by positivity, fun y hy => ?_⟩
  have h1 : y ^ θ ≤ (1 + y) ^ ⌈θ⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hy (by linarith) h).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil θ))
  have h2 := Real.pow_div_factorial_le_exp (1 + y) (by linarith) ⌈θ⌉₊
  rw [div_le_iff₀ (by positivity), Real.exp_add] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
  linarith

/-- **A product of powers is at most a power of a linear form.** -/
theorem exists_prod_rpow_le {N : ℕ} {b q : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) (hq : ∀ i, 0 ≤ q i)
    (hqb : ∀ i, q i ≠ 0 → 0 < b i) (h0 : 0 < ∑ i, q i) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ x : Fin N → ℝ,
      (∀ i, 0 ≤ x i) → ∏ i, x i ^ q i ≤ (κ * ∑ i, b i * x i) ^ ∑ i, q i := by
  set θ := ∑ i, q i with hθ
  have hw (i : Fin N) : 0 ≤ q i / θ := div_nonneg (hq i) h0.le
  have hk (i : Fin N) : 0 ≤ q i / θ / b i := div_nonneg (hw i) (hb i)
  refine ⟨∑ i, q i / θ / b i, Finset.sum_nonneg fun i _ => hk i, fun x hx => ?_⟩
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i => q i / θ) x
    (fun i _ => hw i) (by rw [← Finset.sum_div, ← hθ, div_self h0.ne']) fun i _ => hx i
  have h2 : ∑ i, q i / θ * x i ≤ (∑ i, q i / θ / b i) * ∑ i, b i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hx i)
    by_cases hi : q i = 0
    · rw [hi, zero_div]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => hk i) (hb i)
    · have h3 := Finset.single_le_sum (fun i _ => hk i) (Finset.mem_univ i)
      calc q i / θ = q i / θ / b i * b i := (div_mul_cancel₀ _ (hqb i hi).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (hb i)
  have h4 : ∏ i, x i ^ q i = (∏ i, x i ^ (q i / θ)) ^ θ := by
    rw [← Real.finsetProd_rpow _ _ fun i _ => Real.rpow_nonneg (hx i) _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (hx i), div_mul_cancel₀ _ h0.ne']
  rw [h4]
  exact Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx i) _)
    (h1.trans h2) h0.le

/-! ### Functions with a bound by a power -/

/-- **A function of `d` and `t` that decays like `t ^ (-θ)`**: for `d` in `S` and `t ≥ T` it lies
between `0` and `C t ^ (-θ)`, and it is convex in `d`. -/
structure DecayOn (S : Set ℝ) (T C θ : ℝ) (I : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ d ∈ S, ∀ t, T ≤ t → 0 ≤ I d t
  le : ∀ d ∈ S, ∀ t, T ≤ t → I d t ≤ C * t ^ (-θ)
  convex : ∀ t, T ≤ t → ConvexOn ℝ S fun d => I d t

namespace DecayOn

variable {S S' : Set ℝ} {T C C' θ : ℝ} {I : ℝ → ℝ → ℝ}

theorem mono (h : DecayOn S T C θ I) (hT : 0 ≤ T) (hS : S' ⊆ S) (hc : Convex ℝ S')
    (hC : C ≤ C') : DecayOn S' T C' θ I :=
  ⟨fun d hd => h.nonneg d (hS hd), fun d hd t ht => (h.le d (hS hd) t ht).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (hT.trans ht) _)),
    fun t ht => (h.convex t ht).subset hS hc⟩

theorem const_mul (h : DecayOn S T C θ I) {a : ℝ} (ha : 0 ≤ a) :
    DecayOn S T (a * C) θ fun d t => a * I d t :=
  ⟨fun d hd t ht => mul_nonneg ha (h.nonneg d hd t ht), fun d hd t ht => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.le d hd t ht) ha, fun t ht => (h.convex t ht).smul ha⟩

/-- **The differences in `d` have the same bound**: a convex function with a bound has a bounded
slope inside its interval. -/
theorem sub_le {d₀ δ : ℝ} (hδ : 0 < δ) (h : DecayOn (Icc (d₀ - δ) (d₀ + δ)) T C θ I) {d d' t : ℝ}
    (hd : |d - d₀| < δ / 2) (hd' : |d' - d₀| < δ / 2) (ht : T ≤ t) :
    |I d t - I d' t| ≤ 4 * C / δ * |d - d'| * t ^ (-θ) := by
  have hs : Metric.ball d₀ δ ⊆ Icc (d₀ - δ) (d₀ + δ) := by
    rw [← Real.closedBall_eq_Icc]
    exact Metric.ball_subset_closedBall
  have hb (e : ℝ) (he : dist e d₀ < δ) : |I e t| ≤ C * t ^ (-θ) := by
    rw [abs_of_nonneg (h.nonneg e (hs he) t ht)]
    exact h.le e (hs he) t ht
  have h1 := ((h.convex t ht).subset hs (convex_ball _ _)).lipschitzOnWith_of_abs_le
    (half_pos hδ) hb
  have hm (e : ℝ) (he : |e - d₀| < δ / 2) : e ∈ Metric.ball d₀ (δ - δ / 2) := by
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  have h2 := h1.dist_le_mul d (hm d hd) d' (hm d' hd')
  have h3 : 0 ≤ C * t ^ (-θ) := (abs_nonneg _).trans (hb d₀ (by rwa [dist_self]))
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h2
  refine h2.trans_eq ?_
  field_simp
  ring

end DecayOn

/-! ### The convergence with real powers -/

/-- **The condition on the rows** for the powers `ν` and the half dimension `D`: they are positive
after `r` raisings by exponents of degree `L`. Each raising goes with two dimensions more. -/
def RowsPos {N : ℕ} (F : FacetFamily N) (L : ℕ) : ℕ → (Fin N → ℝ) → ℝ → Prop
  | 0, ν, D => ∀ u ∈ F.U, 0 < ∑ i : Fin N, (u.getD i 0 : ℝ) * ν i + (u.getD N 0 : ℝ) * D
  | r + 1, ν, D => ∀ t ∈ F.G, ∑ i : Fin N, t.1.getD i 0 = L →
      RowsPos F L r (fun i => ν i + (t.1.getD i 0 : ℝ)) (D + 1)

section Split

variable {N : ℕ} {W : WeightFamily N} (S : W.Split)

theorem integrable_split_rpow : ∀ {r : ℕ} {ν : Fin N → ℝ} {D : ℝ}, RowsPos W.F S.l r ν D →
    IntegrableOn (fun x => (∏ i, x i ^ (ν i - 1)) * (S.evU x ^ r * W.g x ^ (-(D + r))))
      (orth (Fin N))
  | 0, ν, D, h => by
    have h1 : LPConvergent W.g (fun i => (ν i : ℂ)) ((2 * D : ℝ) : ℂ) := by
      refine W.lpConvergent (FacetFamily.lpConvergent_of_slack _ fun u hu => ?_)
      rw [re_slack]
      simpa using h u hu
    have h2 : IntegrableOn (fun x => ‖lpIntegrand W.g (fun i => (ν i : ℂ))
      ((2 * D : ℝ) : ℂ) x‖) (posOrthant N) := h1.norm
    refine h2.congr_fun (fun x hx => ?_) (measurableSet_posOrthant _)
    change ‖lpIntegrand _ _ _ x‖ = _
    rw [norm_lpIntegrand _ _ _ hx (W.g_pos hx)]
    simp
  | r + 1, ν, D, h => by
    have h1 (l : NPoly) (hl : ∀ t ∈ l, t ∈ S.U) : IntegrableOn (fun x =>
        (∏ i, x i ^ (ν i - 1)) * (wEval W.c l x * S.evU x ^ r *
          W.g x ^ (-(D + (r + 1 : ℕ))))) (orth (Fin N)) := by
      induction l with
      | nil => simp [wEval]
      | cons t l ih =>
        have h3 := integrable_split_rpow (h t (S.mem_G_of_U (hl t List.mem_cons_self))
          (by simpa using S.degU t (hl t List.mem_cons_self)))
        have h6 : IntegrableOn _ (orth (Fin N)) :=
          (h3.const_mul (W.c t.1)).add (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))
        refine h6.congr_fun (fun x hx => ?_) (measurableSet_posOrthant _)
        have h4 : ∏ i, x i ^ (ν i + (t.1.getD i 0 : ℝ) - 1) =
            (∏ i, x i ^ (ν i - 1)) * mono t.1 x := by
          rw [mono, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [add_sub_right_comm, Real.rpow_add (mem_orth.1 hx i), Real.rpow_natCast]
        have h5 : -(D + 1 + (r : ℝ)) = -(D + (r + 1 : ℕ)) := by push_cast; ring
        simp only [Pi.add_apply, h4, h5, wEval, List.map_cons, List.sum_cons]
        ring
    refine (h1 S.U fun _ h => h).congr_fun (fun x _ => ?_) (measurableSet_posOrthant _)
    simp only [WeightFamily.Split.evU, pow_succ]
    ring

/-- The Schwinger integral with real powers converges. -/
theorem integrable_psi_rpow {d : ℝ} {r : ℕ} {ν : Fin N → ℝ} (hd : 0 ≤ d)
    (h : RowsPos W.F S.l r ν (d / 2)) :
    IntegrableOn (fun x => (∏ i, x i ^ (ν i - 1)) * S.psi d x) (orth (Fin N)) := by
  obtain ⟨C, -, hC⟩ := rpow_mul_exp_neg_le (d / 2 + r) (by positivity)
  refine Integrable.mono' ((integrable_split_rpow S h).const_mul (C * Real.exp 1)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (S.continuousOn_psi d))
      (measurableSet_posOrthant _)
    exact continuousOn_finsetProd _ fun i _ x hx =>
      ((continuousAt_apply i x).rpow_const (Or.inl (mem_orth.1 hx i).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem (measurableSet_posOrthant _)] with x hx
    have hx' : x ∈ orth (Fin N) := hx
    have h0 : 0 ≤ ∏ i, x i ^ (ν i - 1) :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mem_orth.1 hx' i).le _
    have h1 := S.U_pos hx'
    have h2 : 0 ≤ S.evΦ x / S.evU x := div_nonneg (S.Φ_nonneg hx') h1.le
    have h3 : 0 ≤ S.psi d x := mul_nonneg (Real.rpow_nonneg h1.le _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg h0 h3), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have h5 : W.g x = S.evU x * (1 + S.evΦ x / S.evU x) := by
      rw [S.eval_G]
      field_simp
    have h6 : 0 < 1 + S.evΦ x / S.evU x := by linarith
    have h4 : S.evU x ^ r * W.g x ^ (-(d / 2 + r)) =
        S.evU x ^ (-(d / 2)) * (1 + S.evΦ x / S.evU x) ^ (-(d / 2 + r)) := by
      rw [h5, Real.mul_rpow h1.le h6.le, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add h1]
      norm_num
    have h7 := hC _ h6.le
    rw [neg_add, Real.exp_add, Real.exp_neg 1] at h7
    rw [h4, mul_left_comm, WeightFamily.Split.psi]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1.le _)
    have h8 := Real.rpow_pos_of_pos h6 (d / 2 + r)
    rw [Real.rpow_neg h6.le, ← div_eq_mul_inv, le_div_iff₀ h8]
    have h9 := Real.exp_pos 1
    calc _ = (1 + S.evΦ x / S.evU x) ^ (d / 2 + r) *
          ((Real.exp 1)⁻¹ * Real.exp (-(S.evΦ x / S.evU x))) * Real.exp 1 := by
            field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 h9.le

end Split

namespace GaussForm

variable {L K N : ℕ} {g : Fin N ↪ Fin K} {s : ℝ}

/-- **The parameter integral with the real powers `ν` converges**, if the rows are positive. -/
theorem Family.integrable_of_rows {E : GaussForm L K} (A : E.Family g s) {d : ℝ} (hd : 0 ≤ d)
    {r : ℕ} {ν : Fin N → ℝ} (h : RowsPos A.W.F L r ν (d / 2)) :
    IntegrableOn (fun x => (∏ i, x i ^ (ν i - 1)) * E.gauss d s (mellinZeroExtend g x))
      (orth (Fin N)) :=
  (integrable_psi_rpow A.S hd (by rwa [A.l_eq])).congr_fun (fun x hx => by
    simp only [A.gauss_eq hx, WeightFamily.Split.psi]) (measurableSet_posOrthant _)

/-! ### The bound -/

variable {E : ℝ → GaussForm L K} {a b : Fin N → ℝ}

theorem continuous_det_extend (E : GaussForm L K) (g : Fin N ↪ Fin K) :
    Continuous fun x : Fin N → ℝ => (loopBlock (E.Q (mellinZeroExtend g x))).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [loopBlock, Q, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun h _ => Continuous.mul ?_ continuous_const
  by_cases hh : h ∈ range g
  · obtain ⟨i, rfl⟩ := hh
    simp only [mellinZeroExtend_apply]
    exact continuous_apply i
  · simp only [mellinZeroExtend_off _ _ hh]
    exact continuous_const

/-- The dependence on `t` and on `d`. -/
theorem gauss_eq_mul (hB : ∀ t t', (E t).B = (E t').B) (hm : ∀ t i, (E t).m (g i) = a i + b i * t)
    {x : Fin N → ℝ} {t₀ : ℝ} (hx : 0 < (loopBlock ((E t₀).Q (mellinZeroExtend g x))).det)
    (d d₀ t : ℝ) : (E t).gauss d s (mellinZeroExtend g x) =
      (loopBlock ((E t₀).Q (mellinZeroExtend g x))).det ^ (-((d - d₀) / 2)) *
        Real.exp (-((t - t₀) * ∑ i, b i * x i)) * (E t₀).gauss d₀ s (mellinZeroExtend g x) := by
  have h1 : (E t).Q (mellinZeroExtend g x) = (E t₀).Q (mellinZeroExtend g x) := by
    simp only [Q, hB t t₀]
  have h2 : ∑ h, mellinZeroExtend g x h * (E t).m h =
      ∑ h, mellinZeroExtend g x h * (E t₀).m h + (t - t₀) * ∑ i, b i * x i := by
    rw [sum_extend_mul, sum_extend_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm, hm]
    ring
  rw [gauss, gauss, h1, h2, show -d / 2 = -((d - d₀) / 2) + -d₀ / 2 by ring, Real.rpow_add hx,
    mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

/-- **The integral of a label decays like a power of `t`.** The lines with a number `q i ≠ 0` have
a constant that grows with `t`. If the integrals with the real powers `n i - q i` converge at `t₀`
in the dimensions `d₁` and `d₂`, then the integral with the powers `n` is at most
`C t ^ (-∑ q i)`, with the same `C` for all `d` between `d₁` and `d₂`. -/
theorem exists_integral_gauss_le (hB : ∀ t t', (E t).B = (E t').B)
    (hm : ∀ t i, (E t).m (g i) = a i + b i * t) (hb : ∀ i, 0 ≤ b i) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hU : ∀ x ∈ orth (Fin N), 0 < (loopBlock ((E t₀).Q (mellinZeroExtend g x))).det)
    {q : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i) (hqb : ∀ i, q i ≠ 0 → 0 < b i) (h0 : 0 < ∑ i, q i)
    {n : Fin N → ℤ} {d₁ d₂ : ℝ}
    (h1 : IntegrableOn (fun x => (∏ i, x i ^ ((n i : ℝ) - q i - 1)) *
      (E t₀).gauss d₁ s (mellinZeroExtend g x)) (orth (Fin N)))
    (h2 : IntegrableOn (fun x => (∏ i, x i ^ ((n i : ℝ) - q i - 1)) *
      (E t₀).gauss d₂ s (mellinZeroExtend g x)) (orth (Fin N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d ∈ Icc d₁ d₂, ∀ t : ℝ, 2 * t₀ ≤ t →
      IntegrableOn (fun x => (∏ i, x i ^ (n i - 1)) * (E t).gauss d s (mellinZeroExtend g x))
        (orth (Fin N)) ∧
      0 ≤ ∫ x in orth (Fin N), (∏ i, x i ^ (n i - 1)) * (E t).gauss d s (mellinZeroExtend g x) ∧
      ∫ x in orth (Fin N), (∏ i, x i ^ (n i - 1)) * (E t).gauss d s (mellinZeroExtend g x) ≤
        C * t ^ (-∑ i, q i) := by
  obtain ⟨κ, hκ, hX⟩ := exists_prod_rpow_le hb hq hqb h0
  set θ := ∑ i, q i with hθ
  obtain ⟨C₀, hC₀, hC⟩ := rpow_mul_exp_neg_le θ h0.le
  have hO : MeasurableSet (orth (Fin N)) := measurableSet_posOrthant N
  set H : ℝ → (Fin N → ℝ) → ℝ := fun d x => (∏ i, x i ^ ((n i : ℝ) - q i - 1)) *
    (E t₀).gauss d s (mellinZeroExtend g x) with hH
  have hgpos (d t : ℝ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
      0 ≤ (E t).gauss d s (mellinZeroExtend g x) := by
    have h := hU x hx
    refine mul_nonneg (Real.rpow_nonneg ?_ _) (Real.exp_pos _).le
    simp only [Q, hB t t₀] at h ⊢
    exact h.le
  have hHpos (d : ℝ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) : 0 ≤ H d x :=
    mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mem_orth.1 hx i).le _)
      (hgpos d t₀ hx)
  have hpow {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) : ∏ i, x i ^ (n i - 1) =
      (∏ i, x i ^ q i) * ∏ i, x i ^ ((n i : ℝ) - q i - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_add (mem_orth.1 hx i), ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hfac (d t : ℝ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
      (∏ i, x i ^ (n i - 1)) * (E t).gauss d s (mellinZeroExtend g x) =
        (∏ i, x i ^ q i) * ((loopBlock ((E t₀).Q (mellinZeroExtend g x))).det ^
          (-((d - d₁) / 2)) * Real.exp (-((t - t₀) * ∑ i, b i * x i))) * H d₁ x := by
    rw [hpow hx, gauss_eq_mul hB hm (hU x hx) d d₁ t]
    ring
  refine ⟨C₀ * (2 * κ) ^ θ * ((∫ x in orth (Fin N), H d₁ x) + ∫ x in orth (Fin N), H d₂ x),
    mul_nonneg (by positivity) (add_nonneg (setIntegral_nonneg hO fun x hx => hHpos _ hx)
      (setIntegral_nonneg hO fun x hx => hHpos _ hx)), fun d hd t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hle {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
      (∏ i, x i ^ (n i - 1)) * (E t).gauss d s (mellinZeroExtend g x) ≤
        C₀ * (2 * κ) ^ θ * t ^ (-θ) * (H d₁ x + H d₂ x) := by
    have hx0 (i : Fin N) : 0 ≤ x i := (mem_orth.1 hx i).le
    set X := ∑ i, b i * x i with hXdef
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (hx0 i)
    have h3 : (∏ i, x i ^ q i) * Real.exp (-((t - t₀) * X)) ≤
        C₀ * (2 * κ) ^ θ * t ^ (-θ) := by
      have h4 : Real.exp (-((t - t₀) * X)) ≤ Real.exp (-(t / 2 * X)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hX0))
      have h5 : (κ * X) ^ θ = (2 * κ) ^ θ * t ^ (-θ) * (t / 2 * X) ^ θ := by
        rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le, ← Real.mul_rpow (by positivity)
          (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
      calc _ ≤ (κ * X) ^ θ * Real.exp (-(t / 2 * X)) :=
            mul_le_mul (hX x hx0) h4 (Real.exp_pos _).le (by positivity)
        _ = (2 * κ) ^ θ * t ^ (-θ) * ((t / 2 * X) ^ θ * Real.exp (-(t / 2 * X))) := by
            rw [h5]; ring
        _ ≤ (2 * κ) ^ θ * t ^ (-θ) * C₀ :=
            mul_le_mul_of_nonneg_left (hC _ (by positivity)) (by positivity)
        _ = _ := by ring
    have h6 : (E t₀).gauss d s (mellinZeroExtend g x) ≤ (E t₀).gauss d₁ s (mellinZeroExtend g x) +
        (E t₀).gauss d₂ s (mellinZeroExtend g x) := by
      simp only [gauss, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [add_comm]
      exact WeightFamily.Params.rpow_le_add (hU x hx) (by linarith [hd.2]) (by linarith [hd.1])
    have h7 : (∏ i, x i ^ (n i - 1)) * (E t).gauss d s (mellinZeroExtend g x) =
        (∏ i, x i ^ q i) * Real.exp (-((t - t₀) * X)) * H d x := by
      rw [hpow hx, gauss_eq_mul hB hm (hU x hx) d d t, sub_self, zero_div, neg_zero,
        Real.rpow_zero]
      ring
    rw [h7]
    refine mul_le_mul h3 ?_ (hHpos d hx) (by positivity)
    simp only [hH, ← mul_add]
    exact mul_le_mul_of_nonneg_left h6
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx0 i) _)
  have hpos {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
      0 ≤ (∏ i, x i ^ (n i - 1)) * (E t).gauss d s (mellinZeroExtend g x) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => zpow_nonneg (mem_orth.1 hx i).le _) (hgpos d t hx)
  have hdom := (h1.add h2).const_mul (C₀ * (2 * κ) ^ θ * t ^ (-θ))
  have hint : IntegrableOn (fun x => (∏ i, x i ^ (n i - 1)) *
      (E t).gauss d s (mellinZeroExtend g x)) (orth (Fin N)) := by
    refine Integrable.mono' hdom ?_ ?_
    · have h8 : Measurable fun x : Fin N → ℝ => (∏ i, x i ^ q i) *
          ((loopBlock ((E t₀).Q (mellinZeroExtend g x))).det ^ (-((d - d₁) / 2)) *
            Real.exp (-((t - t₀) * ∑ i, b i * x i))) := by
        have h9 := (continuous_det_extend (E t₀) g).measurable
        fun_prop
      refine (h8.aestronglyMeasurable.mul h1.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem hO] with x hx
      exact (hfac d t hx).symm
    · filter_upwards [ae_restrict_mem hO] with x hx
      rw [Real.norm_of_nonneg (hpos hx)]
      exact hle hx
  refine ⟨hint, setIntegral_nonneg hO fun x hx => hpos hx,
    (setIntegral_mono_on hint hdom hO fun x hx => hle hx).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_add' h1 h2]
  ring

/-- A label without numerators whose integral converges has this integral as its value. -/
theorem Valued.val_eq_integral {E : GaussForm L K} {d : ℝ} (hv : E.Valued g d s) {n : Fin K → ℤ}
    (hn : ∀ i, 1 ≤ n (g i)) (hn' : ∀ b ∉ range g, n b = 0)
    (hi : IntegrableOn (fun x => (∏ i, x i ^ (n (g i) - 1)) *
      E.gauss d s (mellinZeroExtend g x)) (orth (Fin N))) :
    E.val g d s n = (((∏ i, (Real.Gamma (n (g i)))⁻¹) * ∫ x in orth (Fin N),
      (∏ i, x i ^ (n (g i) - 1)) * E.gauss d s (mellinZeroExtend g x) : ℝ) : ℂ) := by
  have hk : Lift g n 0 := ⟨fun i => by simpa using hn i, fun b hb => by simpa using hn' b hb⟩
  have h0 : IntegrableOn (fun x => (((∏ i, (Real.Gamma (n (g i)))⁻¹) *
      ((∏ i, x i ^ (n (g i) - 1)) * E.gauss d s (mellinZeroExtend g x)) : ℝ) : ℂ))
      (orth (Fin N)) := (hi.const_mul _).ofReal
  have h1 := HasVal.of_integrableOn h0
  have h2 := h1.congr (g' := E.dens g d s n 0) fun x _ => by
    rw [dens, F3cJet.insPow_zero]
    simp only [Pi.zero_apply, Nat.cast_zero, add_zero, Finset.prod_mul_distrib]
    push_cast [← Complex.Gamma_ofReal]
    ring
  rw [(hv.isVal (fun b hb => (hn' b hb).le) 0 hk).unique h2, integral_complex_ofReal,
    integral_const_mul]

/-- The integrand is convex in `d`. -/
theorem gauss_convex (E : GaussForm L K) {y : Fin K → ℝ} (hy : 0 < (loopBlock (E.Q y)).det) :
    ConvexOn ℝ univ fun d : ℝ => E.gauss d s y := by
  have h1 := ((convexOn_rpow_left hy).comp_linearMap (LinearMap.mul ℝ ℝ (-1 / 2))).smul
    (Real.exp_pos (-(∑ h, y h * E.m h) - s * schur (E.Q y))).le
  rw [preimage_univ] at h1
  refine h1.congr fun d _ => ?_
  simp only [Function.comp_apply, LinearMap.mul_apply', smul_eq_mul, gauss]
  rw [mul_comm, show -1 / 2 * d = -d / 2 by ring]

/-- **The value of a convergent label decays like a power of `t`.** The rows are positive for the
real powers `n i - q i`, where `q i ≠ 0` only for lines whose constant grows with `t`. The value is
a function of `d` and `t` that is convex in `d`, for all `d` between `d₁` and `d₂` for which the
values exist. -/
theorem exists_decayOn (hB : ∀ t t', (E t).B = (E t').B)
    (hm : ∀ t i, (E t).m (g i) = a i + b i * t) (hb : ∀ i, 0 ≤ b i) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (A : (E t₀).Family g s) {q : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i) (hqb : ∀ i, q i ≠ 0 → 0 < b i)
    (h0 : 0 < ∑ i, q i) {n : Fin K → ℤ} (hn : ∀ i, 1 ≤ n (g i)) (hn' : ∀ b ∉ range g, n b = 0)
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) {r₁ r₂ : ℕ}
    (h1 : RowsPos A.W.F L r₁ (fun i => (n (g i) : ℝ) - q i) (d₁ / 2))
    (h2 : RowsPos A.W.F L r₂ (fun i => (n (g i) : ℝ) - q i) (d₂ / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ I : ℝ → ℝ → ℝ, DecayOn (Icc d₁ d₂) (2 * t₀) C (∑ i, q i) I ∧
      ∀ d ∈ Icc d₁ d₂, ∀ t : ℝ, 2 * t₀ ≤ t → (E t).Valued g d s → (E t).val g d s n = I d t := by
  have hU (x : Fin N → ℝ) (hx : x ∈ orth (Fin N)) :
      0 < (loopBlock ((E t₀).Q (mellinZeroExtend g x))).det := by
    rw [A.evalU x hx]
    exact A.S.U_pos hx
  obtain ⟨C, hC, h⟩ := exists_integral_gauss_le hB hm hb ht₀ hU hq hqb h0
    (n := fun i => n (g i)) (A.integrable_of_rows hd₁ h1) (A.integrable_of_rows hd₂ h2)
  have hΓ : 0 ≤ ∏ i, (Real.Gamma (n (g i)))⁻¹ := Finset.prod_nonneg fun i _ =>
    inv_nonneg.2 (Real.Gamma_pos_of_pos (by exact_mod_cast hn i)).le
  have hD : DecayOn (Icc d₁ d₂) (2 * t₀) C (∑ i, q i) fun d t => ∫ x in orth (Fin N),
      (∏ i, x i ^ (n (g i) - 1)) * (E t).gauss d s (mellinZeroExtend g x) := by
    refine ⟨fun d hd t ht => (h d hd t ht).2.1, fun d hd t ht => (h d hd t ht).2.2,
      fun t ht => ⟨convex_Icc _ _, fun d hd d' hd' α β hα hβ hαβ => ?_⟩⟩
    have h3 := (h d hd t ht).1
    have h4 := (h d' hd' t ht).1
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h3.const_mul α) (h4.const_mul β)]
    refine setIntegral_mono_on (h _ (convex_Icc _ _ hd hd' hα hβ hαβ) t ht).1
      ((h3.const_mul α).add (h4.const_mul β)) (measurableSet_posOrthant N) fun x hx => ?_
    have h5 : 0 < (loopBlock ((E t).Q (mellinZeroExtend g x))).det := by
      have h := hU x hx
      simp only [Q, hB t t₀] at h ⊢
      exact h
    have h6 := ((E t).gauss_convex (s := s) h5).2 (mem_univ d) (mem_univ d') hα hβ hαβ
    simp only [smul_eq_mul] at h6
    refine (mul_le_mul_of_nonneg_left h6 (Finset.prod_nonneg fun i _ =>
      zpow_nonneg (mem_orth.1 hx i).le _)).trans_eq ?_
    ring
  exact ⟨_, mul_nonneg hΓ hC, _, hD.const_mul hΓ, fun d hd t ht hv =>
    hv.val_eq_integral hn hn' (h d hd t ht).1⟩

end GaussForm

end QED.DimReg

end
