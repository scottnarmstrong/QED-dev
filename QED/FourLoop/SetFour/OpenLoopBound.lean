/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenLoopPoint
public import QED.TotalProof.LblRemCore
import QED.FourLoop.SetFourA.Num.TailTriangle
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Group IV(c): the bounds of the light-by-light loop

With `K = 1 + ‖k₁‖ + ‖k₃‖` and `m = min 1 (‖k₁‖, ‖k₃ - k₁‖, ‖k₃‖)`:

* `loopTensor_bound`: `‖loopTensor k₁ k₃‖ ≤ C m K^(-3/4)`;
* `loopTensor_mass`: the change of `r • loopTensor (r k₁) (r k₃)` between `r` and `t ≤ 1` is at most
  `C t^(1/4) log (t / r) m K^(-3/4)`.

If `m < 1`, then the loop at the nearest point where one photon momentum is zero is subtracted; it
vanishes there. The bounds at one point of the Feynman triangle are integrated with the weight
`(x₀ x₁ x₂)^(-7/8)`, which is integrable (`integrableOn_weightX`). They hold in a complex
neighbourhood of the common factor, so the second bound follows by a Cauchy estimate.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl QED.ThreeLoopD.SetDTrace
open QED.FourLoop.InnerLight (sqC)
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.OpenPhoton

/-! ### The weight -/

theorem inner_of_mem {p : ℝ × ℝ} (hp : p ∈ feynTri) : Inner p.1 p.2 :=
  ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩

/-- The power `-7/8` on the unit interval. -/
private noncomputable def cutPow : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun s => s ^ (-(7 / 8) : ℝ)

private theorem cutPow_nonneg (s : ℝ) : 0 ≤ cutPow s :=
  indicator_nonneg (fun _ h => Real.rpow_nonneg h.1.le _) s

private theorem integrable_cutPow : Integrable fun p : ℝ × ℝ => cutPow p.1 * cutPow p.2 := by
  have h : Integrable cutPow := by
    rw [cutPow, integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  exact h.mul_prod h

private theorem measurable_weightX : Measurable fun p : ℝ × ℝ => weightX p.1 p.2 := by
  unfold weightX prodX
  fun_prop

/-- The weight is integrable over the triangle. -/
theorem integrableOn_weightX : IntegrableOn (fun p : ℝ × ℝ => weightX p.1 p.2) feynTri := by
  have h1 := integrable_cutPow
  have h2 := SetFourA.Num.Tail.preserving_flipLast.integrable_comp_of_integrable h1
  have h3 := SetFourA.Num.Tail.preserving_flipFirst.integrable_comp_of_integrable h2
  refine (((h1.add h2).add h3).const_mul 3).integrableOn.mono'
    measurable_weightX.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => ?_)
  obtain ⟨hx, hy, hz⟩ := inner_of_mem hp
  obtain ⟨x, y⟩ := p
  simp only at hx hy hz
  have hi : Inner x y := ⟨hx, hy, hz⟩
  rw [Real.norm_of_nonneg (weightX_nonneg hi)]
  have cut {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : cutPow s = s ^ (-(7 / 8) : ℝ) :=
    indicator_of_mem (show s ∈ Ioc (0 : ℝ) 1 from ⟨h0, h1⟩) _
  have big {s : ℝ} (h : 1 / 3 ≤ s) : s ^ (-(7 / 8) : ℝ) ≤ 3 := by
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) h (by norm_num)).trans ?_
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num :
      (7 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 3)
  have cx := cut hx (by linarith)
  have cy := cut hy (by linarith)
  have cz := cut hz (by linarith)
  have ew : weightX x y = cutPow x * cutPow y * cutPow (1 - x - y) := by
    rw [cx, cy, cz, weightX, prodX, Real.mul_rpow (by positivity) hz.le,
      Real.mul_rpow hx.le hy.le]
  change weightX x y ≤ 3 * (cutPow x * cutPow y + cutPow x * cutPow (1 - x - y) +
    cutPow y * cutPow (1 - y - x))
  rw [ew, show 1 - y - x = 1 - x - y by ring]
  have nx := cutPow_nonneg x
  have ny := cutPow_nonneg y
  have nz := cutPow_nonneg (1 - x - y)
  have a1 := mul_nonneg nx ny
  have a2 := mul_nonneg nx nz
  have a3 := mul_nonneg ny nz
  have hbig : 1 / 3 ≤ x ∨ 1 / 3 ≤ y ∨ 1 / 3 ≤ 1 - x - y := by
    by_contra! h
    linarith [h.1, h.2.1, h.2.2]
  rcases hbig with h | h | h
  · have := mul_le_mul_of_nonneg_right (cx.trans_le (big h)) a3
    linarith
  · have := mul_le_mul_of_nonneg_right (cy.trans_le (big h)) a2
    linarith
  · have := mul_le_mul_of_nonneg_right (cz.trans_le (big h)) a1
    linarith

/-! ### Measurability in the Feynman parameters -/

section Meas

private theorem meas_word (H : Fin 5 → Mat) {S : ℝ × ℝ → Fin 5 → Mat}
    (hS : ∀ l i j, Measurable fun s => S s l i j) : Measurable fun s => loopWord H (S s) := by
  have m {A B : ℝ × ℝ → Mat} (hA : ∀ i j, Measurable fun s => A s i j)
      (hB : ∀ i j, Measurable fun s => B s i j) (i j : Fin 4) :
      Measurable fun s => (A s * B s) i j := by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ => (hA i l).mul (hB l j)
  have c (A : Mat) (i j : Fin 4) : Measurable fun _ : ℝ × ℝ => A i j := measurable_const
  have h := m (m (m (m (m (m (m (m (m (c (H 0)) (hS 0)) (c (H 1))) (hS 1)) (c (H 2))) (hS 2))
    (c (H 3))) (hS 3)) (c (H 4))) (hS 4)
  exact Finset.measurable_fun_sum Finset.univ fun i _ => h i i

private theorem meas_update {S : ℝ × ℝ → Fin 5 → Mat}
    (hS : ∀ l i j, Measurable fun s => S s l i j) (n : Fin 5) (A : Mat) (l : Fin 5)
    (i j : Fin 4) : Measurable fun s => Function.update (S s) n A l i j := by
  by_cases h : l = n
  · subst h
    simp only [Function.update_self]
    exact measurable_const
  · simp only [Function.update_of_ne h]
    exact hS l i j

private theorem measurable_termC (σ : Fin 6) (j : Fin 4) (w₁ w₃ : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : Measurable fun p : ℝ × ℝ => termC σ j w₁ w₃ p.1 p.2 a u ρ := by
  have hl (q : Fin 3) (μ : Fin 4) : Measurable fun p : ℝ × ℝ => lineC w₁ w₃ p.1 p.2 q μ := by
    simp only [lineC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hb (q : Fin 3) : Measurable fun p : ℝ × ℝ => (bary p.1 p.2 q : ℂ) := by
    refine measurable_ofReal.comp ?_
    fin_cases q <;> simp [bary] <;> fun_prop
  have hd : Measurable fun p : ℝ × ℝ => denC w₁ w₃ p.1 p.2 := by
    unfold denC sqC
    exact measurable_const.add (Finset.measurable_fun_sum _ fun q _ =>
      (hb q).mul (Finset.measurable_fun_sum _ fun μ _ => (hl q μ).pow_const 2))
  have hS (l : Fin 5) (i i' : Fin 4) : Measurable fun p : ℝ × ℝ =>
      numE 1 (lineC w₁ w₃ p.1 p.2 (loopLine σ j l)) i i' := by
    simp only [numE, slashE, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.sub (Finset.measurable_fun_sum _ fun μ _ => (hl _ μ).mul_const _)
  set H := loopVertex σ j a u ρ
  have n0 : Measurable fun p : ℝ × ℝ => loopNum₀ H fun l =>
      numE 1 (lineC w₁ w₃ p.1 p.2 (loopLine σ j l)) := meas_word H hS
  have n2 : Measurable fun p : ℝ × ℝ => loopNum₂ H fun l =>
      numE 1 (lineC w₁ w₃ p.1 p.2 (loopLine σ j l)) := by
    unfold loopNum₂
    exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
      Finset.measurable_fun_sum _ fun _ _ => meas_word H (meas_update (meas_update hS _ _) _ _)
  have n4 : Measurable fun p : ℝ × ℝ => loopNum₄ H fun l =>
      numE 1 (lineC w₁ w₃ p.1 p.2 (loopLine σ j l)) := by
    unfold loopNum₄
    refine Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
      Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ => ?_
    split_ifs
    · exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
        meas_word H (meas_update (meas_update (meas_update (meas_update hS _ _) _ _) _ _) _ _)
    · exact measurable_const
  have hw : Measurable fun p : ℝ × ℝ => (loopWeight σ j p.1 p.2 : ℂ) := by
    refine measurable_ofReal.comp ?_
    simp only [loopWeight, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fun_prop
  exact hw.mul ((((n0.const_mul 2).div (hd.pow_const 3)).add
    (n2.div ((hd.pow_const 2).const_mul 2))).add (n4.div (hd.const_mul 4)))

end Meas

/-! ### The loop as an integral over the triangle -/

/-- The sign of an order, and zero for the slots without the external momentum. -/
noncomputable def slotSign (σ : Fin 6) (j : Fin 4) : ℂ :=
  sdTraceRouteSign σ * if j ∈ sdTraceActiveSlots σ then 1 else 0

private theorem norm_slotSign (σ : Fin 6) (j : Fin 4) : ‖slotSign σ j‖ ≤ 1 := by
  have h : ‖sdTraceRouteSign σ‖ = 1 := by fin_cases σ <;> simp [sdTraceRouteSign]
  rw [slotSign, norm_mul, h, one_mul]
  split_ifs <;> simp

/-- The loop at fixed Feynman parameters with the momenta `τ k`, times `τ`. -/
noncomputable def scaled (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) (τ : ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ σ, ∑ j, slotSign σ j * (τ * termC σ j (τ • castE k₁) (τ • castE k₃) p.1 p.2 a u ρ)

private theorem scaled_real (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) (t : ℝ) (p : ℝ × ℝ) :
    scaled k₁ k₃ a u ρ t p = (t : ℂ) * loopParam (t • k₁) (t • k₃) p.1 p.2 a u ρ := by
  have hs (σ : Fin 6) (f : Fin 4 → ℂ) : ((sdTraceActiveSlots σ).map f).sum =
      ∑ j, (if j ∈ sdTraceActiveSlots σ then 1 else 0) * f j := by
    fin_cases σ <;> simp [sdTraceActiveSlots, Fin.sum_univ_four, add_assoc]
  have hc (k : E4) : (t : ℂ) • castE k = castE (t • k) := by
    funext μ
    simp [castE]
  simp only [scaled, loopParam, hs, loopTerm_eq, hc, slotSign, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => by ring

private theorem measurable_scaled (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) (τ : ℂ) :
    Measurable (scaled k₁ k₃ a u ρ τ) :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    ((measurable_termC _ _ _ _ _ _ _).const_mul _).const_mul _

/-- The indices of the loop. -/
private abbrev Ix := (Fin 3 → Fin 4) × Fin 4 × Fin 4

/-- One constant for all orders, slots and indices. -/
private theorem sum_signs_le {ι : Type*} [Fintype ι]
    {C : Fin 6 → Fin 4 → ι → ℝ} (hC : ∀ σ j i, 0 ≤ C σ j i) {X : ℝ}
    (hX : 0 ≤ X) (i : ι) {f : Fin 6 → Fin 4 → ℂ} (h : ∀ σ j, ‖f σ j‖ ≤ C σ j i * X) :
    ‖∑ σ, ∑ j, slotSign σ j * f σ j‖ ≤ (∑ σ, ∑ j, ∑ i, C σ j i) * X := by
  simp only [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun σ _ => norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_slotSign σ j)).trans ((h σ j).trans ?_)
  have hf : ∀ i' ∈ (Finset.univ : Finset ι), 0 ≤ C σ j i' * X :=
    fun i' _ => mul_nonneg (hC σ j i') hX
  exact Finset.single_le_sum hf (Finset.mem_univ i)

private theorem scaled_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k₁ k₃ : E4) (i : Ix) (p : ℝ × ℝ) (t : ℝ) (τ : ℂ),
    p ∈ feynTri → 0 < t → t ≤ 1 → ‖τ - t‖ ≤ t / 4 → ‖scaled k₁ k₃ i.1 i.2.1 i.2.2 τ p‖ ≤
      C * (weightX p.1 p.2 * t ^ (1 / 4 : ℝ) * (1 + ‖k₁‖ + ‖k₃‖) ^ (-(3 / 4) : ℝ)) := by
  choose C hC h using fun σ j (i : Ix) => exists_plain_le σ j i.1 i.2.1 i.2.2
  refine ⟨∑ σ, ∑ j, ∑ i, C σ j i, Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => hC σ j i, fun k₁ k₃ i p t τ hp ht0 ht hτ => ?_⟩
  have hw := weightX_nonneg (inner_of_mem hp)
  refine sum_signs_le hC (by positivity) i fun σ j => ?_
  refine (h σ j i p.1 p.2 t k₁ k₃ τ (inner_of_mem hp) ht0 ht hτ).trans_eq ?_
  ring

private theorem scaled_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k₁ k₃ v₁ v₃ : E4) (i : Ix) (p : ℝ × ℝ)
    (t δ K : ℝ) (τ : ℂ), p ∈ feynTri → 0 < t → t ≤ 1 → ‖τ - t‖ ≤ t / 4 → 0 < δ → ‖v₁‖ ≤ δ →
      ‖v₃‖ ≤ δ → 1 ≤ K → (∀ s ∈ Icc (0 : ℝ) 1, K ≤ 1 + ‖k₁ + s • v₁‖ + ‖k₃ + s • v₃‖) →
      ‖scaled (k₁ + v₁) (k₃ + v₃) i.1 i.2.1 i.2.2 τ p - scaled k₁ k₃ i.1 i.2.1 i.2.2 τ p‖ ≤
        C * (weightX p.1 p.2 * t ^ (1 / 4 : ℝ) * (δ * K ^ (-(3 / 4) : ℝ))) := by
  choose C hC h using fun σ j (i : Ix) => exists_diff_le σ j i.1 i.2.1 i.2.2
  refine ⟨∑ σ, ∑ j, ∑ i, C σ j i, Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => hC σ j i,
    fun k₁ k₃ v₁ v₃ i p t δ K τ hp ht0 ht hτ hδ h₁ h₃ hK hs => ?_⟩
  have hw := weightX_nonneg (inner_of_mem hp)
  simp only [scaled, ← Finset.sum_sub_distrib, ← mul_sub]
  refine sum_signs_le hC (by positivity) i fun σ j => ?_
  refine (h σ j i p.1 p.2 t δ K k₁ k₃ v₁ v₃ τ (inner_of_mem hp) ht0 ht hτ hδ h₁ h₃ hK hs).trans_eq
    ?_
  ring

private theorem scaled_diff (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) {p : ℝ × ℝ}
    (hp : p ∈ feynTri) {t : ℝ} (ht0 : 0 < t) {τ : ℂ} (hτ : ‖τ - t‖ ≤ t / 4) :
    DifferentiableAt ℂ (fun z => scaled k₁ k₃ a u ρ z p) τ :=
  DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun j _ =>
    (differentiableAt_factor σ j a u ρ k₁ k₃ (inner_of_mem hp) ht0 hτ).const_mul _

private theorem self_near {t : ℝ} (ht0 : 0 < t) : ‖(t : ℂ) - t‖ ≤ t / 4 := by
  rw [sub_self, norm_zero]
  positivity

/-- The iterated integral of a complex function over the triangle. -/
private theorem integral_tri {f : ℝ × ℝ → ℂ} (hf : IntegrableOn f feynTri) :
    ∫ p in feynTri, f p = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f (x, y) := by
  have hi : Integrable (feynTri.indicator f) (volume.prod volume) :=
    (integrable_indicator_iff measurableSet_feynTri).2 hf
  rw [← integral_indicator measurableSet_feynTri, Measure.volume_eq_prod, integral_prod _ hi,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hx]
    rw [intervalIntegral.integral_of_le (by linarith [hx.2]), integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have e : (x, y) ∈ feynTri ↔ y ∈ Ioo (0 : ℝ) (1 - x) :=
      ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
    by_cases hy : y ∈ Ioo (0 : ℝ) (1 - x)
    · simp only [indicator_of_mem hy, indicator_of_mem (e.2 hy)]
    · simp only [indicator_of_notMem hy, indicator_of_notMem fun h => hy (e.1 h)]
  · simp only [indicator_of_notMem hx]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    exact indicator_of_notMem (fun h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩) _

private theorem scaled_integral (k₁ k₃ : E4) (i : Ix) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) :
    IntegrableOn (scaled k₁ k₃ i.1 i.2.1 i.2.2 t) feynTri ∧
      ∫ p in feynTri, scaled k₁ k₃ i.1 i.2.1 i.2.2 t p =
        t • loopTensor (t • k₁) (t • k₃) i.1 i.2.1 i.2.2 := by
  obtain ⟨C, -, h⟩ := scaled_le
  have hi : IntegrableOn (scaled k₁ k₃ i.1 i.2.1 i.2.2 t) feynTri := by
    refine ((integrableOn_weightX.mul_const (t ^ (1 / 4 : ℝ) *
      (1 + ‖k₁‖ + ‖k₃‖) ^ (-(3 / 4) : ℝ))).const_mul C).mono'
      (measurable_scaled ..).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => ?_)
    rw [← mul_assoc (weightX _ _)]
    exact h k₁ k₃ i p t t hp ht0 ht (self_near ht0)
  refine ⟨hi, ?_⟩
  rw [integral_tri hi]
  simp only [scaled_real, intervalIntegral.integral_const_mul, loopTensor, Complex.real_smul]

/-! ### The nearest point with a vanishing photon momentum -/

/-- The three smallnesses and the decay. -/
private noncomputable def size (k₁ k₃ : E4) : ℝ :=
  min 1 (min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) * (1 + ‖k₁‖ + ‖k₃‖) ^ (-(3 / 4) : ℝ)

private theorem half_rpow {K : ℝ} (hK : 1 ≤ K) :
    (K / 2) ^ (-(3 / 4) : ℝ) ≤ 2 * K ^ (-(3 / 4) : ℝ) := by
  rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num :
    (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)

/-- If one photon momentum is smaller than `1`, there is a point near by where the loop vanishes at
every scale. -/
private theorem exists_soft {k₁ k₃ : E4} (hm : min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖) < 1) :
    ∃ l₁ l₃ : E4, (∀ (t : ℝ) a u ρ, loopTensor (t • l₁) (t • l₃) a u ρ = 0) ∧
      ‖k₁ - l₁‖ ≤ min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖) ∧ ‖k₃ - l₃‖ ≤ min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (1 + ‖k₁‖ + ‖k₃‖) / 2 ≤
        1 + ‖l₁ + s • (k₁ - l₁)‖ + ‖l₃ + s • (k₃ - l₃)‖ := by
  set m := min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖) with hmdef
  have hm0 : 0 ≤ m := le_min (norm_nonneg _) (le_min (norm_nonneg _) (norm_nonneg _))
  have hcases : m = ‖k₁‖ ∨ m = ‖k₃ - k₁‖ ∨ m = ‖k₃‖ := by
    rcases min_choice ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖) with h | h
    · exact .inl h
    · rcases min_choice ‖k₃ - k₁‖ ‖k₃‖ with h' | h'
      · exact .inr (.inl (h.trans h'))
      · exact .inr (.inr (h.trans h'))
  rcases hcases with h | h | h
  · refine ⟨0, k₃, fun t a u ρ => ?_, by simp [h], by simpa using hm0, fun s _ => ?_⟩
    · rw [smul_zero]
      exact loopTensor_zero_first _ a u ρ
    · have := norm_nonneg ((0 : E4) + s • (k₁ - 0))
      rw [sub_self, smul_zero, add_zero]
      linarith [norm_nonneg k₃]
  · refine ⟨k₁, k₁, fun t a u ρ => loopTensor_zero_second _ a u ρ, by simpa using hm0, h.ge,
      fun s _ => ?_⟩
    have := norm_nonneg (k₁ + s • (k₃ - k₁))
    rw [sub_self, smul_zero, add_zero]
    have h2 : ‖k₃‖ ≤ ‖k₃ - k₁‖ + ‖k₁‖ := by simpa using norm_add_le (k₃ - k₁) k₁
    linarith [norm_nonneg k₁]
  · refine ⟨k₁, 0, fun t a u ρ => ?_, by simpa using hm0, by simp [h], fun s _ => ?_⟩
    · rw [smul_zero]
      exact loopTensor_zero_third _ a u ρ
    · have := norm_nonneg ((0 : E4) + s • (k₃ - 0))
      rw [sub_self, smul_zero, add_zero]
      linarith [norm_nonneg k₁]

/-- **The integrand** behind both bounds: analytic in the common factor, with the softness and the
decay, and with the loop as its integral. -/
private theorem exists_integrand : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k₁ k₃ : E4) (i : Ix),
    ∃ F : ℂ → ℝ × ℝ → ℂ,
      (∀ p ∈ feynTri, ∀ (t : ℝ) (τ : ℂ), 0 < t → t ≤ 1 → ‖τ - t‖ ≤ t / 4 →
        DifferentiableAt ℂ (fun z => F z p) τ ∧
          ‖F τ p‖ ≤ C * size k₁ k₃ * t ^ (1 / 4 : ℝ) * weightX p.1 p.2) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → IntegrableOn (F t) feynTri ∧
        ∫ p in feynTri, F t p = t • loopTensor (t • k₁) (t • k₃) i.1 i.2.1 i.2.2 := by
  obtain ⟨C, hC, h⟩ := scaled_le
  obtain ⟨C', hC', h'⟩ := scaled_sub_le
  refine ⟨C + C' * 2, by positivity, fun k₁ k₃ i => ?_⟩
  set m := min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖) with hm
  have hm0 : 0 ≤ m := le_min (norm_nonneg _) (le_min (norm_nonneg _) (norm_nonneg _))
  set K := 1 + ‖k₁‖ + ‖k₃‖ with hK
  have hK1 : 1 ≤ K := by linarith [norm_nonneg k₁, norm_nonneg k₃]
  have hsz : size k₁ k₃ = min 1 m * K ^ (-(3 / 4) : ℝ) := rfl
  have hP : 0 ≤ K ^ (-(3 / 4) : ℝ) := by positivity
  by_cases hm1 : 1 ≤ m
  · refine ⟨scaled k₁ k₃ i.1 i.2.1 i.2.2, fun p hp t τ ht0 ht hτ =>
      ⟨scaled_diff _ _ _ _ _ hp ht0 hτ, (h k₁ k₃ i p t τ hp ht0 ht hτ).trans ?_⟩,
      fun t ht0 ht => scaled_integral k₁ k₃ i ht0 ht⟩
    have hw := weightX_nonneg (inner_of_mem hp)
    rw [hsz, min_eq_left hm1, one_mul]
    have h0 : 0 ≤ C' * 2 * (K ^ (-(3 / 4) : ℝ) * t ^ (1 / 4 : ℝ) * weightX p.1 p.2) := by positivity
    calc C * (weightX p.1 p.2 * t ^ (1 / 4 : ℝ) * K ^ (-(3 / 4) : ℝ))
        ≤ C * (weightX p.1 p.2 * t ^ (1 / 4 : ℝ) * K ^ (-(3 / 4) : ℝ)) +
          C' * 2 * (K ^ (-(3 / 4) : ℝ) * t ^ (1 / 4 : ℝ) * weightX p.1 p.2) :=
          le_add_of_nonneg_right h0
      _ = _ := by ring
  · push Not at hm1
    obtain ⟨l₁, l₃, hl, d₁, d₃, hs⟩ := exists_soft hm1
    have e₁ : l₁ + (k₁ - l₁) = k₁ := by abel
    have e₃ : l₃ + (k₃ - l₃) = k₃ := by abel
    refine ⟨fun τ p => scaled k₁ k₃ i.1 i.2.1 i.2.2 τ p - scaled l₁ l₃ i.1 i.2.1 i.2.2 τ p,
      fun p hp t τ ht0 ht hτ => ⟨(scaled_diff _ _ _ _ _ hp ht0 hτ).sub
        (scaled_diff _ _ _ _ _ hp ht0 hτ), ?_⟩, fun t ht0 ht => ?_⟩
    · have hw := weightX_nonneg (inner_of_mem hp)
      rw [hsz, min_eq_right hm1.le]
      rcases hm0.eq_or_lt with hz | hpos
      · have z₁ : k₁ = l₁ := by
          rw [← hm, ← hz] at d₁
          exact sub_eq_zero.1 (norm_le_zero_iff.1 d₁)
        have z₃ : k₃ = l₃ := by
          rw [← hm, ← hz] at d₃
          exact sub_eq_zero.1 (norm_le_zero_iff.1 d₃)
        simp only [← z₁, ← z₃, sub_self, norm_zero]
        positivity
      · rcases le_or_gt 2 K with hK2 | hK2
        · have h1 := h' l₁ l₃ (k₁ - l₁) (k₃ - l₃) i p t m (K / 2) τ hp ht0 ht hτ hpos d₁ d₃
            (by linarith) hs
          rw [e₁, e₃] at h1
          refine h1.trans ?_
          have h2 := half_rpow hK1
          have h0 : 0 ≤ C * (m * K ^ (-(3 / 4) : ℝ) * t ^ (1 / 4 : ℝ) * weightX p.1 p.2) := by
            positivity
          calc _ ≤ C' * (weightX p.1 p.2 * t ^ (1 / 4 : ℝ) * (m * (2 * K ^ (-(3 / 4) : ℝ)))) := by
                gcongr
            _ ≤ C' * (weightX p.1 p.2 * t ^ (1 / 4 : ℝ) * (m * (2 * K ^ (-(3 / 4) : ℝ)))) +
                C * (m * K ^ (-(3 / 4) : ℝ) * t ^ (1 / 4 : ℝ) * weightX p.1 p.2) :=
                le_add_of_nonneg_right h0
            _ = _ := by ring
        · have h1 := h' l₁ l₃ (k₁ - l₁) (k₃ - l₃) i p t m 1 τ hp ht0 ht hτ hpos d₁ d₃ le_rfl
            fun s _ => by
              have n1 := norm_nonneg (l₁ + s • (k₁ - l₁))
              have n3 := norm_nonneg (l₃ + s • (k₃ - l₃))
              linarith
          rw [e₁, e₃, Real.one_rpow] at h1
          refine h1.trans ?_
          have h2 : (1 : ℝ) ≤ 2 * K ^ (-(3 / 4) : ℝ) := by
            refine le_trans ?_ (half_rpow hK1)
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith)
              (by norm_num)
          have h0 : 0 ≤ C * (m * K ^ (-(3 / 4) : ℝ) * t ^ (1 / 4 : ℝ) * weightX p.1 p.2) := by
            positivity
          calc _ ≤ C' * (weightX p.1 p.2 * t ^ (1 / 4 : ℝ) * (m * (2 * K ^ (-(3 / 4) : ℝ)))) := by
                gcongr
            _ ≤ C' * (weightX p.1 p.2 * t ^ (1 / 4 : ℝ) * (m * (2 * K ^ (-(3 / 4) : ℝ)))) +
                C * (m * K ^ (-(3 / 4) : ℝ) * t ^ (1 / 4 : ℝ) * weightX p.1 p.2) :=
                le_add_of_nonneg_right h0
            _ = _ := by ring
    · obtain ⟨i1, v1⟩ := scaled_integral k₁ k₃ i ht0 ht
      obtain ⟨i2, v2⟩ := scaled_integral l₁ l₃ i ht0 ht
      refine ⟨i1.sub i2, ?_⟩
      rw [integral_sub i1 i2, v1, v2, hl, smul_zero, sub_zero]

/-! ### The two bounds -/

/-- The change of an analytic function with the scale. -/
private theorem scale_change {G : ℂ → ℂ} {r t B : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (h : ∀ s ∈ Icc r t, ∀ τ : ℂ, ‖τ - s‖ ≤ s / 4 → DifferentiableAt ℂ G τ ∧ ‖G τ‖ ≤ B) :
    ‖G r - G t‖ ≤ 4 * B * Real.log (t / r) := by
  have ht : 0 < t := hr.trans_le hrt
  have hd (s : ℝ) (hs : s ∈ Icc r t) : ‖deriv G s‖ ≤ 4 * B / s := by
    have hs0 : 0 < s := hr.trans_le hs.1
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (s : ℂ)) (f := G)
      (C := B) (by positivity : 0 < s / 4)
      (DifferentiableOn.diffContOnCl fun z hz => (h s hs z (by
        have h1 := Metric.closure_ball_subset_closedBall hz
        rwa [mem_closedBall_iff_norm] at h1)).1.differentiableWithinAt)
      fun z hz => (h s hs z (mem_sphere_iff_norm.1 hz).le).2
    refine h1.trans_eq ?_
    field_simp
  have hmem (y : ℝ) (hy : y ∈ Icc (Real.log r) (Real.log t)) : Real.exp y ∈ Icc r t :=
    ⟨(Real.log_le_iff_le_exp hr).1 hy.1, (Real.le_log_iff_exp_le ht).1 hy.2⟩
  have h2 := (convex_Icc (Real.log r) (Real.log t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ => G (Real.exp y)) (f' := fun y : ℝ => (Real.exp y : ℝ) • deriv G (Real.exp y))
    (C := 4 * B) (fun y hy => by
      have h3 := (h _ (hmem y hy) (Real.exp y)
        (self_near (Real.exp_pos y))).1.hasDerivAt.comp_ofReal
      exact (h3.scomp y (Real.hasDerivAt_exp y)).hasDerivWithinAt)
    (fun y hy => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos y).le]
      refine (mul_le_mul_of_nonneg_left (hd _ (hmem y hy)) (Real.exp_pos y).le).trans_eq ?_
      field_simp)
    (right_mem_Icc.2 (Real.log_le_log hr hrt)) (left_mem_Icc.2 (Real.log_le_log hr hrt))
  simp only [Real.exp_log hr, Real.exp_log ht] at h2
  rwa [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hr hrt)),
    ← Real.log_div ht.ne' hr.ne'] at h2

private theorem weight_nonneg : 0 ≤ ∫ p in feynTri, weightX p.1 p.2 :=
  setIntegral_nonneg measurableSet_feynTri fun _ hp => weightX_nonneg (inner_of_mem hp)

/-- **The softness and the decay of the light-by-light loop.** -/
theorem loopTensor_bound : ∃ C : ℝ, ∀ k₁ k₃ : E4, ∀ a u ρ, ‖loopTensor k₁ k₃ a u ρ‖ ≤
    C * min 1 (min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) * (1 + ‖k₁‖ + ‖k₃‖) ^ (-(3 / 4) : ℝ) := by
  obtain ⟨C, -, h⟩ := exists_integrand
  refine ⟨C * ∫ p in feynTri, weightX p.1 p.2, fun k₁ k₃ a u ρ => ?_⟩
  obtain ⟨F, hF, hv⟩ := h k₁ k₃ (a, u, ρ)
  obtain ⟨-, e⟩ := hv 1 one_pos le_rfl
  simp only [one_smul] at e
  rw [← e]
  refine (norm_integral_le_of_norm_le (integrableOn_weightX.const_mul (C * size k₁ k₃))
    (ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => ?_)).trans_eq ?_
  · have h1 := (hF p hp 1 _ one_pos le_rfl (self_near one_pos)).2
    rwa [Real.one_rpow, mul_one] at h1
  · rw [integral_const_mul, size]
    ring

/-- **The change of the light-by-light loop with the mass.** -/
theorem loopTensor_mass : ∃ C : ℝ, ∀ k₁ k₃ : E4, ∀ a u ρ, ∀ r t : ℝ, 0 < r → r ≤ t → t ≤ 1 →
    ‖r • loopTensor (r • k₁) (r • k₃) a u ρ - t • loopTensor (t • k₁) (t • k₃) a u ρ‖ ≤
      C * t ^ (1 / 4 : ℝ) * Real.log (t / r) *
        min 1 (min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) * (1 + ‖k₁‖ + ‖k₃‖) ^ (-(3 / 4) : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_integrand
  refine ⟨4 * C * ∫ p in feynTri, weightX p.1 p.2, fun k₁ k₃ a u ρ r t hr hrt ht => ?_⟩
  have ht0 := hr.trans_le hrt
  obtain ⟨F, hF, hv⟩ := h k₁ k₃ (a, u, ρ)
  obtain ⟨i1, v1⟩ := hv r hr (hrt.trans ht)
  obtain ⟨i2, v2⟩ := hv t ht0 ht
  simp only at v1 v2
  rw [← v1, ← v2, ← integral_sub i1 i2]
  have hsz : 0 ≤ size k₁ k₃ := by
    unfold size
    positivity
  refine (norm_integral_le_of_norm_le (integrableOn_weightX.const_mul
    (4 * (C * size k₁ k₃ * t ^ (1 / 4 : ℝ)) * Real.log (t / r)))
    (ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => ?_)).trans_eq ?_
  · have hw := weightX_nonneg (inner_of_mem hp)
    refine (scale_change (G := fun z => F z p)
      (B := C * size k₁ k₃ * t ^ (1 / 4 : ℝ) * weightX p.1 p.2) hr hrt
      fun s hs τ hτ => ?_).trans_eq (by ring)
    have hs0 := hr.trans_le hs.1
    obtain ⟨h1, h2⟩ := hF p hp s τ hs0 (hs.2.trans ht) hτ
    refine ⟨h1, h2.trans ?_⟩
    have h3 : s ^ (1 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hs0.le hs.2 (by norm_num)
    gcongr
  · rw [integral_const_mul, size]
    ring

end QED.FourLoop.OpenPhoton

end
