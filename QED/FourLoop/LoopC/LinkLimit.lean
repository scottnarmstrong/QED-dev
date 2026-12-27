/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimValue
public import QED.FourLoop.LoopC.LinkTerms
public import QED.FourLoop.LoopC.Mirror
public import QED.FourLoop.LoopC.Subtract

/-!
# Group IV(c): the limit of the combination of values

* `valueU_eq_integral`: the value of a product is the integral of its mean, for `d` near `4`;
* `tendsto_valueU`: the value of each product tends to its integral at `d = 4`, jointly in the
  dimension and in the loop mass;
* `tendsto_subAt_of`, `combine_four`: the limit of the subtracted combination is one integral;
* `tendsto_bareAt_of`: **the combination of the values of the diagrams tends to this integral**.

The bounds `MeanBound` and `PathConv` of all products are hypotheses here.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims irr_of_dims)

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB

variable {τ : List (Factor Mom) × Term} {M : ℝ}

theorem valuedU {d : ℝ} (hd : Irr d) (hM : 0 < M) : (formU M).Valued linesU d (-1) := by
  have h := (Unions.valued hd (sq_pos_of_pos hM) 1).2
  rwa [Unions.shell1.sq] at h

/-- **The value of a product is the integral of its mean** over the reflection. -/
theorem valueU_eq_integral (hM : 1 / 2 < M) (h : IsTerm τ) {d : ℝ} (hd : d ∈ Dims)
    (h1 : Integrable (fun x => frac d M (gramAt path 2 x) τ) (dimMeasure d 2))
    (h2 : Integrable (fun x => ‖numer (d : ℂ) (M : ℂ) (gramAt path 2 x) τ‖ /
        ∏ h, ((formU M).lineAt (gramAt path 2 x) h).re ^ powers τ h) (dimMeasure d 2)) :
    valueU d M τ = ∫ x, mean d M τ x ∂dimMeasure d 2 := by
  have e (x : Point) := aeval_numer d M (gramAt_symm path 2 x) (gramAt_ext path 2 x) τ
  have hs := Unions.shell1.shell
  have h0 := path_pos_powers (d := d) hM h
  have hσ : ∃ C, ∀ x i, |path x i| ≤ C := ⟨1 / 2, abs_pathShiftOn_le _⟩
  have h3 := integral_eq_polyVal (E := formU M) (g := linesU)
    (u := fun i => ((Unions.prob.sec 1).var i).vec 4) hd.1 (hs.onShell (sq_nonneg M))
    (fun i => hs.form_eq i) ((Unions.prob.sec 1).form_symm 4 (M ^ 2))
    (valuedU (irr_of_dims hd) (by linarith)) 2 (powers_off h) (exists_base h)
    (numer (.C d) (.C M) (gramU M MvPolynomial.X) τ)
    (σ₀ := path) (σ := path) (measurable_pathShiftOn _) hσ (measurable_pathShiftOn _) hσ
  simp only [e] at h3
  have h4 := h3 (h0.mono fun x hx a ha => (hx a ha).le) h1 h0 h2
  have hr : MeasurePreserving (reflect 2) (dimMeasure d 2) (dimMeasure d 2) :=
    measurePreserving_reflect hd.1 2 2
  have h5 : ∫ x, frac d M (gramAt path 2 (reflect 2 x)) τ ∂dimMeasure d 2 =
      ∫ x, frac d M (gramAt path 2 x) τ ∂dimMeasure d 2 := by
    conv_rhs => rw [← hr.map_eq]
    exact (integral_map hr.aemeasurable (by rw [hr.map_eq]; exact h1.1)).symm
  have h6 : Integrable (fun x => frac d M (gramAt path 2 (reflect 2 x)) τ) (dimMeasure d 2) :=
    (hr.integrable_comp h1.1).2 h1
  simp only [mean]
  rw [integral_div, integral_add h1 h6, h5]
  refine Eq.trans h4 ?_
  change ∫ x, frac d M (gramAt path 2 x) τ ∂dimMeasure d 2 = _
  ring

/-- The integral of a mean at `d = 4`. -/
noncomputable def four (M : ℝ) (τ : List (Factor Mom) × Term) : ℂ :=
  (((Real.pi ^ 8)⁻¹ : ℝ) : ℂ) * ∫ k : Fin 4 → Fin 4 → ℝ, mean 4 M τ (k, 0)

/-- One product. -/
theorem tendsto_valueU (hM : 1 / 2 < M) (h : IsTerm τ) (hb : MeanBound M τ) (hp : PathConv M τ) :
    Tendsto (fun z : ℝ × ℝ => valueU z.1 z.2 τ) (toFour ×ˢ 𝓝 M) (𝓝 (four M τ)) := by
  obtain ⟨G, δ, hG⟩ := hb.majorant
  have hd : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (toFour ×ˢ 𝓝 M) toFour := tendsto_fst
  refine (hG.tendsto hd 2 (tendsto_mean hM h)).congr' ?_
  filter_upwards [hp.integrable_frac hM h, hp, hd.eventually toFour_dims,
    tendsto_snd.eventually (lt_mem_nhds hM)] with z h1 h2 h3 h4
  exact (valueU_eq_integral h4 h h3 h1 h2).symm

/-- The subtracted combination tends to the combination of the integrals. -/
theorem tendsto_subAt_of (hM : 1 / 2 < M) (hb : ∀ τ, IsTerm τ → MeanBound M τ)
    (hp : ∀ τ, IsTerm τ → PathConv M τ) :
    Tendsto (fun z : ℝ × ℝ => subAt z.1 z.2) (toFour ×ˢ 𝓝 M) (𝓝 (combine 4 (four M))) := by
  have hc {f : ℝ → ℝ} (hf : ContinuousAt f 4) :
      Tendsto (fun z : ℝ × ℝ => (f z.1 : ℂ)) (toFour ×ˢ 𝓝 M) (𝓝 (f 4 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((hf.tendsto.mono_left nhdsWithin_le_nhds).comp
      tendsto_fst)
  have h1 : ContinuousAt treeCoef 4 := by
    unfold treeCoef
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).neg
  have h2 : ContinuousAt slashCoef 4 := by
    unfold slashCoef
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have ht (L : List (List (Factor Mom) × Term)) (hL : ∀ τ ∈ L, IsTerm τ) :=
    tendsto_sum_list L fun τ hτ => tendsto_valueU hM (hL τ hτ) (hb τ (hL τ hτ)) (hp τ (hL τ hτ))
  unfold subAt combine
  exact (((ht _ fun τ h => by simp [IsTerm, h]).add
    ((hc h1).mul (ht _ fun τ h => by simp [IsTerm, h]))).add
      ((hc h2).mul (ht _ fun τ h => by simp [IsTerm, h]))).const_mul _

/-- The combination of the integrals is the integral of the combination. -/
theorem combine_four (hb : ∀ τ, IsTerm τ → MeanBound M τ) :
    combine 4 (four M) = (((Real.pi ^ 8)⁻¹ : ℝ) : ℂ) *
      ∫ k : Fin 4 → Fin 4 → ℝ, combine 4 fun τ => mean 4 M τ (k, 0) := by
  have h (L : List (List (Factor Mom) × Term)) (hL : ∀ τ ∈ L, IsTerm τ) := integral_sum_list
    (μ := (volume : Measure (Fin 4 → Fin 4 → ℝ))) L (f := fun τ k => mean 4 M τ (k, 0))
    fun τ hτ => (hb τ (hL τ hτ)).integrable_four
  have a1 := h subTerms fun τ h => by simp [IsTerm, h]
  have a2 := h treeTerms fun τ h => by simp [IsTerm, h]
  have a3 := h slashTerms fun τ h => by simp [IsTerm, h]
  have e (L : List (List (Factor Mom) × Term)) : (L.map (four M)).sum =
      (((Real.pi ^ 8)⁻¹ : ℝ) : ℂ) *
        (L.map fun τ => ∫ k : Fin 4 → Fin 4 → ℝ, mean 4 M τ (k, 0)).sum := by
    rw [← List.sum_map_mul_left]
    rfl
  have b2 : Integrable fun k : Fin 4 → Fin 4 → ℝ =>
      (treeCoef 4 : ℂ) * (treeTerms.map fun τ => mean 4 M τ (k, 0)).sum := a2.1.const_mul _
  have b3 : Integrable fun k : Fin 4 → Fin 4 → ℝ =>
      (slashCoef 4 : ℂ) * (slashTerms.map fun τ => mean 4 M τ (k, 0)).sum := a3.1.const_mul _
  have b1 : Integrable fun k : Fin 4 → Fin 4 → ℝ =>
      (subTerms.map fun τ => mean 4 M τ (k, 0)).sum +
        (treeCoef 4 : ℂ) * (treeTerms.map fun τ => mean 4 M τ (k, 0)).sum := a1.1.add b2
  simp only [combine]
  rw [integral_const_mul, integral_add b1 b3, integral_add a1.1 b2, integral_const_mul,
    integral_const_mul, a1.2, a2.2, a3.2, e, e, e]
  ring

/-- **The combination of the values of the diagrams tends to one integral**, jointly in the
dimension and in the loop mass, if the products have the two bounds. -/
theorem tendsto_bareAt_of (hM : 1 / 2 < M) (hb : ∀ τ, IsTerm τ → MeanBound M τ)
    (hp : ∀ τ, IsTerm τ → PathConv M τ) :
    Tendsto (fun z : ℝ × ℝ => bareAt z.1 z.2) (toFour ×ˢ 𝓝 M)
      (𝓝 ((((Real.pi ^ 8)⁻¹ : ℝ) : ℂ) *
        ∫ k : Fin 4 → Fin 4 → ℝ, combine 4 fun τ => mean 4 M τ (k, 0))) := by
  rw [← combine_four hb]
  refine (tendsto_subAt_of hM hb hp).congr' ?_
  filter_upwards [(tendsto_fst (f := toFour) (g := 𝓝 M)).eventually toFour_dims,
    tendsto_snd.eventually (lt_mem_nhds hM)] with z h1 h2
  have h3 : 0 < z.2 := by linarith
  rw [subAt_eq_bareU h3 h1, bareU_eq_bareAt h3 h1]

end QED.FourLoop.LoopC

end
