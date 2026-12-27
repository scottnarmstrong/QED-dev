/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimLimit
public import QED.DimReg.PathGram
public import QED.FourLoop.LoopC.Link
public import QED.FourLoop.LoopC.Numerator
public import QED.FourLoop.LoopC.PathPos

/-!
# Group IV(c): convergence of the products

The mean of a product over the reflection of the loop momentum is `mean`.

* `MeanBound`: a bound of the mean by an integrable function, uniform near `d = 4` and near the
  loop mass; `PathConv`: convergence of a product with the real parts of the lines;
* `measurable_frac`, `measurable_mean`: the products and their means are measurable;
* `MeanBound.majorant`, `MeanBound.integrable_four`: the bound gives a majorant for `d → 4`, and
  the mean is integrable at `d = 4`;
* `PathConv.integrable_frac`: the product is integrable without the real parts;
* `tendsto_mean`: **the mean is continuous** at `d = 4`, at the loop mass and where the additional
  component is zero.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace
open QED.FourLoop.LoopB.Link (ae_comb_ne_zero ae_halfSpace)
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.LoopC

variable {τ : List (Factor Mom) × Term} {M : ℝ}

/-- **A bound of the mean of a product**: an integrable function of the momenta and a decrease in
the additional component, uniform near the dimension `4` and the loop mass `M`. -/
def MeanBound (M : ℝ) (τ : List (Factor Mom) × Term) : Prop :=
  ∃ (G : (Fin 4 → Fin 4 → ℝ) → ℝ) (δ : ℝ), 0 < δ ∧
    (Integrable fun k => G k * ∏ i, (1 + ‖k i‖) ^ δ) ∧
    ∀ᶠ z : ℝ × ℝ in 𝓝 (4, M), ∀ᵐ k, ∀ t, 0 ≤ t →
      ‖mean z.1 z.2 τ (k, t)‖ ≤ G k * (1 + t) ^ (-δ)

/-- **Convergence on the path**: the product converges with the real parts of the lines. -/
def PathConv (M : ℝ) (τ : List (Factor Mom) × Term) : Prop :=
  ∀ᶠ z : ℝ × ℝ in toFour ×ˢ 𝓝 M, Integrable (fun x =>
    ‖numer (z.1 : ℂ) (z.2 : ℂ) (gramAt path 2 x) τ‖ /
      ∏ h, ((formU z.2).lineAt (gramAt path 2 x) h).re ^ powers τ h) (dimMeasure z.1 2)

/-! ### Measurability -/

theorem measurable_numer (d M : ℝ) (τ : List (Factor Mom) × Term) :
    Measurable fun x => numer (d : ℂ) (M : ℂ) (gramAt path 2 x) τ := by
  simp only [← aeval_numer d M (gramAt_symm path 2 _) (gramAt_ext path 2 _) τ]
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact Finset.measurable_fun_sum _ fun m _ => (Finset.measurable_fun_prod _ fun h _ =>
    (measurable_lineAt (formU M) 2 (measurable_pathShiftOn _) h).pow_const _).const_mul _

/-- A product is measurable. -/
theorem measurable_frac (d M : ℝ) (τ : List (Factor Mom) × Term) :
    Measurable fun x => frac d M (gramAt path 2 x) τ :=
  (measurable_numer d M τ).div (Finset.measurable_fun_prod _ fun h _ =>
    (measurable_lineAt (formU M) 2 (measurable_pathShiftOn _) h).pow_const _)

theorem measurable_reflect (i : Fin 4) : Measurable (reflect i) :=
  (measurePreserving_reflect (d := 5) (by norm_num) i i).measurable

/-- The mean of a product is measurable. -/
theorem measurable_mean (d M : ℝ) (τ : List (Factor Mom) × Term) : Measurable (mean d M τ) :=
  ((measurable_frac d M τ).add ((measurable_frac d M τ).comp (measurable_reflect 2))).div_const _

/-! ### Consequences of the bounds -/

/-- **The mean of each product has a majorant**, uniform for `d → 4` and near `M`. -/
theorem MeanBound.majorant (h : MeanBound M τ) : ∃ G δ,
    Majorant (toFour ×ˢ 𝓝 M) (fun z x => mean z.1 z.2 τ x) G δ := by
  obtain ⟨G, δ, hδ, hG, hb⟩ := h
  refine ⟨G, δ, hδ, .of_forall fun z => (measurable_mean z.1 z.2 τ).aestronglyMeasurable, hG, ?_⟩
  have hl : toFour ×ˢ 𝓝 M ≤ 𝓝 ((4 : ℝ), M) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  filter_upwards [hl hb] with z hz
  filter_upwards [ae_halfSpace hz] with x hx
  exact hx.1 x.2 hx.2.le

/-- **The mean of each product is integrable at `d = 4`.** -/
theorem MeanBound.integrable_four (h : MeanBound M τ) :
    Integrable fun k : Fin 4 → Fin 4 → ℝ => mean 4 M τ (k, 0) := by
  obtain ⟨G, δ, hδ, hG, hb⟩ := h
  have hm := (measurable_mean 4 M τ).comp
    (measurable_id.prodMk (measurable_const (a := (0 : ℝ))) :
      Measurable fun k : Fin 4 → Fin 4 → ℝ => (k, (0 : ℝ)))
  refine hG.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hb.self_of_nhds] with k hk
  have h1 : ‖mean 4 M τ (k, 0)‖ ≤ G k := by simpa using hk 0 le_rfl
  have h2 : 1 ≤ ∏ i, (1 + ‖k i‖) ^ δ := Finset.prod_induction _ (1 ≤ ·)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ =>
      Real.one_le_rpow (by linarith [norm_nonneg (k i)]) hδ.le
  exact h1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h1) h2)

/-- On the path the real parts of the lines with a power are positive. -/
theorem path_pos_powers (hM : 1 / 2 < M) (h : IsTerm τ) {d : ℝ} : ∀ᵐ x ∂dimMeasure d 2,
    ∀ a : Fin 15, 0 < powers τ a → 0 < ((formU M).lineAt (gramAt path 2 x) a).re := by
  filter_upwards [path_pos hM] with x hx a ha
  by_cases h5 : a ∈ range linesU
  · obtain ⟨i, rfl⟩ := h5
    exact hx i
  · exact absurd (powers_off h a h5) ha.ne'

/-- **Each product is integrable on the path**, for `d > 4` near `4`. -/
theorem PathConv.integrable_frac (hM : 1 / 2 < M) (h : IsTerm τ) (hp : PathConv M τ) :
    ∀ᶠ z : ℝ × ℝ in toFour ×ˢ 𝓝 M,
      Integrable (fun x => frac z.1 z.2 (gramAt path 2 x) τ) (dimMeasure z.1 2) := by
  filter_upwards [hp, tendsto_snd.eventually (lt_mem_nhds hM)] with z h1 h2
  refine h1.mono' (measurable_frac z.1 z.2 τ).aestronglyMeasurable ?_
  filter_upwards [path_pos_powers h2 h] with x hx
  have hpos (a : Fin 15) : 0 < ((formU z.2).lineAt (gramAt path 2 x) a).re ^ powers τ a := by
    rcases Nat.eq_zero_or_pos (powers τ a) with h0 | h0
    · rw [h0, pow_zero]
      exact one_pos
    · exact pow_pos (hx a h0) _
  rw [frac, norm_div, norm_prod]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (Finset.prod_pos fun a _ => hpos a)
    (Finset.prod_le_prod₀ (fun a _ => (hpos a).le) fun a _ => ?_)
  rw [norm_pow]
  rcases Nat.eq_zero_or_pos (powers τ a) with h0 | h0
  · rw [h0, pow_zero, pow_zero]
  · exact pow_le_pow_left₀ (hx a h0).le (Complex.re_le_norm _) _

/-! ### Continuity -/

/-- The numerators are continuous in the dimension, the mass and the scalar products. -/
theorem continuous_numer (τ : List (Factor Mom) × Term) :
    Continuous fun p : ℂ × ℂ × (Fin 5 → Fin 5 → ℂ) => numer p.1 p.2.1 p.2.2 τ := by
  let d : C(ℂ × ℂ × (Fin 5 → Fin 5 → ℂ), ℂ) := ⟨fun p => p.1, by fun_prop⟩
  let m : C(ℂ × ℂ × (Fin 5 → Fin 5 → ℂ), ℂ) := ⟨fun p => p.2.1, by fun_prop⟩
  let G : Fin 5 → Fin 5 → C(ℂ × ℂ × (Fin 5 → Fin 5 → ℂ), ℂ) := fun a b =>
    ⟨fun p => p.2.2 a b, by fun_prop⟩
  have h (p : ℂ × ℂ × (Fin 5 → Fin 5 → ℂ)) : numer d m G τ p = numer p.1 p.2.1 p.2.2 τ :=
    map_numer ((Pi.evalRingHom (fun _ : ℂ × ℂ × (Fin 5 → Fin 5 → ℂ) => ℂ) p).comp
      ContinuousMap.coeFnRingHom) d m G τ
  exact (numer d m G τ).continuous.congr h

theorem continuous_line (k : Fin 4 → Fin 4 → ℝ) (h : Fin 15) :
    Continuous fun p : ℝ × ℝ => (formU p.1).lineAt (gramAt path 2 (k, p.2)) h := by
  refine continuous_lineAt path 2 k h (fun _ => rfl) ?_
  have e (m : ℝ) : (formU m).m h =
      (LoopB.Unions.secC.var h).a + (LoopB.Unions.secC.var h).b * m ^ 2 := rfl
  simp only [e]
  fun_prop

/-- **Continuity of a product** at `d = 4`, at `M` and at `t = 0`, for momenta where no line is
zero. -/
theorem tendsto_frac (hM : 1 / 2 < M) (h : IsTerm τ) {k : Fin 4 → Fin 4 → ℝ}
    (hk : ∀ i, momOf (coefC i) k ≠ 0) : Tendsto (fun z : (ℝ × ℝ) × ℝ =>
      frac z.1.1 z.1.2 (gramAt path 2 (k, z.2)) τ) ((toFour ×ˢ 𝓝 M) ×ˢ 𝓝[>] 0)
        (𝓝 (frac 4 M (gramAt path 2 (k, 0)) τ)) := by
  have hl : (toFour ×ˢ 𝓝 M) ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 ((4, M), 0) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact Filter.prod_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl) nhdsWithin_le_nhds
  have h1 : Continuous fun z : (ℝ × ℝ) × ℝ =>
      numer (z.1.1 : ℂ) (z.1.2 : ℂ) (gramAt path 2 (k, z.2)) τ := by
    refine (continuous_numer τ).comp (f := fun z : (ℝ × ℝ) × ℝ =>
      ((z.1.1 : ℂ), (z.1.2 : ℂ), gramAt path 2 (k, z.2))) ?_
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
    exact continuous_pi fun a => continuous_pi fun b =>
      (continuous_gramAt path 2 k a b).comp continuous_snd
  have h2 : Continuous fun z : (ℝ × ℝ) × ℝ =>
      ∏ h, (formU z.1.2).lineAt (gramAt path 2 (k, z.2)) h ^ powers τ h :=
    continuous_finsetProd _ fun h _ => ((continuous_line k h).comp
      (f := fun z : (ℝ × ℝ) × ℝ => (z.1.2, z.2)) (by fun_prop)).pow _
  have h3 : ∏ h, (formU M).lineAt (gramAt path 2 (k, 0)) h ^ powers τ h ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
    by_cases h5 : a ∈ range linesU
    · obtain ⟨i, rfl⟩ := h5
      refine pow_ne_zero _ fun h0 => (re_pos hM i (k, 0) (hk i)).ne' ?_
      rw [h0, Complex.zero_re]
    · rw [powers_off h a h5, pow_zero]
      exact one_ne_zero
  have h4 := (h1.tendsto ((4, M), 0)).div (h2.tendsto ((4, M), 0)) h3
  exact (h4.mono_left hl).congr fun z => rfl

/-- After the reflection of the loop momentum the lines vanish only on a set of measure zero. -/
theorem ae_reflect_ne_zero (h : Fin 13) :
    ∀ᵐ k : Fin 4 → Fin 4 → ℝ, momOf (coefC h) (Function.update k 2 (-k 2)) ≠ 0 := by
  have key : ∀ h : Fin 13, ∃ i : Fin 4, (if i = 2 then -coefC h i.castSucc else
    coefC h i.castSucc) ≠ 0 := by decide
  have h1 := ae_comb_ne_zero (v := fun i => ((if i = 2 then -coefC h i.castSucc else
    coefC h i.castSucc : ℤ) : ℝ)) fun h0 => by
      obtain ⟨i, hi⟩ := key h
      exact hi (Int.cast_eq_zero.1 (congrFun h0 i))
  filter_upwards [h1] with k hk
  refine fun h0 => hk (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0)
  by_cases hi : i = 2
  · subst hi
    simp
  · simp [hi]

/-- **The mean of each product is continuous** at `d = 4`, at `M` and at `t = 0`. -/
theorem tendsto_mean (hM : 1 / 2 < M) (h : IsTerm τ) : ∀ᵐ k : Fin 4 → Fin 4 → ℝ,
    Tendsto (fun z : (ℝ × ℝ) × ℝ => mean z.1.1 z.1.2 τ (k, z.2)) ((toFour ×ˢ 𝓝 M) ×ˢ 𝓝[>] 0)
      (𝓝 (mean 4 M τ (k, 0))) := by
  filter_upwards [ae_all_iff.2 ae_momOf_ne_zero, ae_all_iff.2 ae_reflect_ne_zero] with k h1 h2
  exact ((tendsto_frac hM h h1).add (tendsto_frac hM h h2)).div_const 2

end QED.FourLoop.LoopC

end
