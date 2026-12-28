/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimLimit
public import QED.DimReg.DimValue
public import QED.DimReg.PathGram
public import QED.FourLoop.LoopC.LinkTerms
public import QED.FourLoop.LoopD.ProductBound

/-!
# Group IV(d): the limit of the combination of values

* `fracD`: a product in `d` dimensions on the path;
* `productValues`: **the value of each product is its integral** over the momenta in `d`
  dimensions, for `d` near `4`;
* `integrable_fracV`: each product is integrable in four dimensions;
* `tendsto_valueU`: the value of each product tends to its integral in four dimensions;
* `integrable_integrand`, `tendsto_subAt`: **the combination of the values tends to one integral**
  in four dimensions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims irr_of_dims)
open QED.FourLoop.LoopB.Link (ae_halfSpace)
open QED.FourLoop.LoopC (Mom Term numer map_numer gramC)

namespace QED.FourLoop.LoopD

variable {F : Fin 3} {τ : List (Factor Mom) × Term}

/-- A product in `d` dimensions on the path. -/
def fracD (F : Fin 3) (d : ℝ) (τ : List (Factor Mom) × Term) (x : Point) : ℂ :=
  numer (d : ℂ) 1 (gramD x) τ / ∏ h, (formU F).lineAt (gramD x) h ^ powersU τ h

/-! ### The path -/

theorem measurable_pathD : Measurable pathD := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold pathD shiftS lengthS
  by_cases h : i = 3
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

theorem abs_pathD_le (q : Fin 4 → Fin 3 → ℝ) (i : Fin 4) : |pathD q i| ≤ 1 := by
  unfold pathD
  split_ifs
  · simp
  · rw [abs_neg, abs_of_nonneg (shiftS_nonneg _)]
    exact (shiftS_le _).trans (by norm_num)

/-! ### The numerator in the variables -/

/-- The variables of the union at the scalar products `G`. -/
theorem lineAt_union (F : Fin 3) {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a)
    (h : Fin 14) : (formU F).lineAt G (toUnion h) = valuesF F G h := sum_values F hG h

/-- **The numerator polynomial** at the values of the variables. -/
theorem aeval_numerU (F : Fin 3) (d : ℝ) {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) (τ : List (Factor Mom) × Term) :
    (numer (.C d) 1 (gramU F MvPolynomial.X) τ).aeval ((formU F).lineAt G) =
      numer (d : ℂ) 1 G τ := by
  let f : MvPolynomial (Fin 17) ℝ →ₐ[ℝ] ℂ := aeval ((formU F).lineAt G)
  refine (map_numer f.toRingHom (C d) 1 (gramU F X) τ).trans ?_
  have h1 : (fun a b => f (gramU F X a b)) = G := by
    funext a b
    rw [gramU, map_gramF]
    simp only [f, aeval_X, lineAt_union F hG]
    exact congrFun (congrFun (gramF_values F hG h4) a) b
  change numer (f (C d)) (f 1) (fun a b => f (gramU F X a b)) τ = _
  rw [h1, map_one]
  congr 1
  simp [f]

theorem measurable_lineD (F : Fin 3) (h : Fin 17) :
    Measurable fun x => (formU F).lineAt (gramD x) h :=
  measurable_lineAt (formU F) 3 measurable_pathD h

theorem measurable_numerD (F : Fin 3) (d : ℝ) (τ : List (Factor Mom) × Term) :
    Measurable fun x => numer (d : ℂ) 1 (gramD x) τ := by
  have e (x : Point) := aeval_numerU F d (gramAt_symm pathD 3 x) (gramAt_ext pathD 3 x) τ
  have e' : (fun x => numer (d : ℂ) 1 (gramD x) τ) = fun x =>
      (numer (.C d) 1 (gramU F MvPolynomial.X) τ).aeval ((formU F).lineAt (gramD x)) :=
    funext fun x => (e x).symm
  rw [e']
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact Finset.measurable_fun_sum _ fun m _ => (Finset.measurable_fun_prod _ fun h _ =>
    (measurable_lineD F h).pow_const _).const_mul _

theorem measurable_fracD (F : Fin 3) (d : ℝ) (τ : List (Factor Mom) × Term) :
    Measurable (fracD F d τ) :=
  (measurable_numerD F d τ).div (Finset.measurable_fun_prod _ fun h _ =>
    (measurable_lineD F h).pow_const _)

/-! ### Integrability -/

/-- The size of a product, with the real parts of the lines. -/
def realD (F : Fin 3) (d : ℝ) (τ : List (Factor Mom) × Term) (x : Point) : ℝ :=
  ‖numer (d : ℂ) 1 (gramD x) τ‖ / ∏ h, ((formU F).lineAt (gramD x) h).re ^ powersU τ h

theorem measurable_realD (F : Fin 3) (d : ℝ) (τ : List (Factor Mom) × Term) :
    Measurable (realD F d τ) :=
  (measurable_numerD F d τ).norm.div (Finset.measurable_fun_prod _ fun h _ =>
    (Complex.measurable_re.comp (measurable_lineD F h)).pow_const _)

/-- The other variables are not lines. -/
theorem powers_off (h : ProductFacts F τ) : ∀ a ∉ range linesU, powersU τ a = 0 :=
  fun a ha => List.count_eq_zero.2 fun h1 => ha ⟨⟨a.val, h.den _ h1⟩, rfl⟩

/-- The real parts of the lines are positive. -/
theorem re_pos {q : Fin 4 → Fin 4 → ℝ} (hq : Good F q) {t : ℝ} (n : Fin 14) :
    0 < ((formU F).lineAt (gramD (q, t)) (linesU n)).re := by
  refine lt_of_lt_of_le ?_ (lineBound F n (q, t))
  have hS := norm_sq_le_sizeSq F n (q, t)
  have h0 (i : Fin 4) : 0 ≤ lengthS (QED.DimReg.spatial q i) := Real.sqrt_nonneg _
  have key (v : Fin 4 → ℝ) (hv : v ≠ 0) (h1 : LoopC.momOf (rowU F n) q = v)
      (hr : 0 ≤ lineRest n (q, t)) : 0 < 1 / 2 * (sizeSq F n (q, t) + lineRest n (q, t)) := by
    have := norm_pos_iff.2 hv
    simp only [h1] at hS
    nlinarith [pow_pos this 2]
  have low (hr : lineRest n (q, t) = 1) :
      0 < 1 / 2 * (sizeSq F n (q, t) + lineRest n (q, t)) := by
    rw [hr]
    linarith [(sq_nonneg _).trans hS]
  have elec (r : ℝ) (hr : 0 ≤ r) : 0 ≤ r / (1 + r) := by positivity
  have ek (j : Fin 3) : LoopC.momOf (k j) q = q j.castSucc := momOf_k j q
  have ee (j : Fin 3) : LoopC.momOf (LoopC.ext + k j) q = q j.castSucc := momOf_el j q
  fin_cases n
  · exact key _ (hq.outer 0) (ek 0) le_rfl
  · exact key _ (hq 3) (momQ_eq F 3 q).symm le_rfl
  · exact key _ (hq 4) (momQ_eq F 4 q).symm le_rfl
  · exact key _ (hq.outer 2) (ek 2) le_rfl
  · exact key _ (hq.outer 0) (ee 0) (elec _ (h0 0))
  · exact key _ (hq.outer 1) (ee 1) (elec _ (h0 1))
  · exact key _ (hq.outer 2) (ee 2) (elec _ (h0 2))
  all_goals exact low rfl

theorem re_pos_powers (h : ProductFacts F τ) {q : Fin 4 → Fin 4 → ℝ} (hq : Good F q) {t : ℝ}
    (a : Fin 17) (ha : 0 < powersU τ a) : 0 < ((formU F).lineAt (gramD (q, t)) a).re := by
  by_cases h5 : a ∈ range linesU
  · obtain ⟨i, rfl⟩ := h5
    exact re_pos hq i
  · exact absurd (powers_off h a h5) ha.ne'

theorem prod_re_pos (h : ProductFacts F τ) {q : Fin 4 → Fin 4 → ℝ} (hq : Good F q) (t : ℝ)
    (a : Fin 17) : 0 < ((formU F).lineAt (gramD (q, t)) a).re ^ powersU τ a := by
  rcases Nat.eq_zero_or_pos (powersU τ a) with h0 | h0
  · rw [h0, pow_zero]
    exact one_pos
  · exact pow_pos (re_pos_powers h hq a h0) _

/-- A product is at most its size with the real parts of the lines. -/
theorem norm_fracD_le (h : ProductFacts F τ) (d : ℝ) {q : Fin 4 → Fin 4 → ℝ} (hq : Good F q)
    (t : ℝ) : ‖fracD F d τ (q, t)‖ ≤ realD F d τ (q, t) := by
  rw [fracD, realD, norm_div, norm_prod]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (Finset.prod_pos fun a _ =>
    prod_re_pos h hq t a) (Finset.prod_le_prod₀ (fun a _ => (prod_re_pos h hq t a).le)
      fun a _ => ?_)
  rw [norm_pow]
  rcases Nat.eq_zero_or_pos (powersU τ a) with h0 | h0
  · rw [h0, pow_zero, pow_zero]
  · exact pow_le_pow_left₀ (re_pos_powers h hq a h0).le (Complex.re_le_norm _) _

theorem realD_nonneg (h : ProductFacts F τ) (d : ℝ) {q : Fin 4 → Fin 4 → ℝ} (hq : Good F q)
    (t : ℝ) : 0 ≤ realD F d τ (q, t) :=
  div_nonneg (norm_nonneg _) (Finset.prod_nonneg fun a _ => (prod_re_pos h hq t a).le)

theorem toFour_norm : ∀ᶠ d : ℝ in toFour, ‖(d : ℂ)‖ ≤ 5 := by
  have h : ∀ᶠ d : ℝ in 𝓝 4, d < 5 := gt_mem_nhds (by norm_num)
  filter_upwards [toFour_dims, nhdsWithin_le_nhds h] with d h1 h2
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [h1.1])]
  exact h2.le

/-- **Each product has a majorant**, with and without the real parts of the lines. -/
theorem majorant (h : IsProduct F τ) : ∃ G δ, Majorant toFour (fun d x => fracD F d τ x) G δ ∧
    Majorant toFour (fun d x => (realD F d τ x : ℂ)) G δ := by
  obtain ⟨G, δ, hδ, hG, hb⟩ := productBound F τ h
  refine ⟨G, δ, ⟨hδ, .of_forall fun d => (measurable_fracD F d τ).aestronglyMeasurable, hG, ?_⟩,
    ⟨hδ, .of_forall fun d => (Complex.measurable_ofReal.comp
      (measurable_realD F d τ)).aestronglyMeasurable, hG, ?_⟩⟩
  · filter_upwards [toFour_norm] with d hd
    filter_upwards [ae_halfSpace ((hb d hd).and (ae_good F))] with x hx
    exact (norm_fracD_le h.facts d hx.1.2 x.2).trans (hx.1.1 x.2 hx.2.le)
  · filter_upwards [toFour_norm] with d hd
    filter_upwards [ae_halfSpace ((hb d hd).and (ae_good F))] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (realD_nonneg h.facts d hx.1.2 x.2)]
    exact hx.1.1 x.2 hx.2.le

/-! ### The values -/

theorem valuedU (F : Fin 3) {d : ℝ} (hd : Irr d) :
    (formU F).Valued linesU d (-1) := by
  have e : (fun i => (formU F).m (linesU i)) = massU := funext fun i => mass_eq F i
  exact OnShell.valued hd (u := lineU F) (by rw [e]; exact (shell_union F).on)
    (by rw [e]; exact (shell_union F).signs) ((secU F).form_symm 4 1) (form_line F)
    (shell_union F).base

/-- The lines `k₀, k₁ - k₀, k₂, l` of a product span the loop momenta. -/
theorem exists_base (h : IsProduct F τ) : ∃ b : Fin 4 → Fin 14,
    IsBase (loopPart (lineU F)) b ∧ ∀ a, 0 < powersU τ (linesU (b a)) := by
  refine ⟨![0, 1, 3, 7], ?_, fun a => List.count_pos_iff.2 ?_⟩
  · have h1 : ∀ (F : Fin 3) (a b : Fin 4), rowU F (![0, 1, 3, 7] a : Fin 14) b.castSucc =
        (![![1, 0, 0, 0], ![-1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] : Fin 4 → Fin 4 → ℤ)
          a b := by decide
    have h2 : (of fun k => loopPart (L := 4) (lineU F) (![0, 1, 3, 7] k)) =
        !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
      ext a b
      change ((rowU F (![0, 1, 3, 7] a : Fin 14) b.castSucc : ℤ) : ℝ) = _
      rw [h1]
      fin_cases a <;> fin_cases b <;> simp
    rw [IsBase, h2]
    simp [det_succ_row_zero, Fin.sum_univ_succ]
  · have h7 : 7 ∈ τ.2.den := List.count_pos_iff.1 h.facts.one_le
    obtain ⟨a', -, b, -, rfl⟩ := h.exists
    have h3 (n : ℕ) (hn : n ∈ [0, 1, 2, 3]) : n ∈ [0, 1, 2, 3] ++ a'.den ++ b.den :=
      List.mem_append_left _ (List.mem_append_left _ hn)
    fin_cases a
    · exact h3 0 (by decide)
    · exact h3 1 (by decide)
    · exact h3 3 (by decide)
    · exact h7

/-- **The value of a product is its integral.** -/
theorem valueU_eq_integral (h : IsProduct F τ) {d : ℝ} (hd : d ∈ Dims)
    (h1 : Integrable (fracD F d τ) (dimMeasure d 3))
    (h2 : Integrable (realD F d τ) (dimMeasure d 3)) :
    valueU F d τ = ∫ x, fracD F d τ x ∂dimMeasure d 3 := by
  have e (x : Point) := aeval_numerU F d (gramAt_symm pathD 3 x) (gramAt_ext pathD 3 x) τ
  have h0 : ∀ᵐ x ∂dimMeasure d 3, ∀ a : Fin 17, 0 < powersU τ a →
      0 < ((formU F).lineAt (gramAt pathD 3 x) a).re := by
    refine (withDensity_absolutelyContinuous halfSpace _).ae_le ?_
    filter_upwards [ae_halfSpace (ae_good F)] with x hx a ha
    exact re_pos_powers h.facts hx.1 a ha
  have hσ : ∃ C, ∀ x i, |pathD x i| ≤ C := ⟨1, abs_pathD_le⟩
  have hs : OnShell (lineU F) fun i => (formU F).m (linesU i) := by
    simp only [mass_eq]
    exact (shell_union F).on
  have h3 := integral_eq_polyVal (E := formU F) (g := linesU) (u := lineU F) hd.1 hs
    (form_line F) ((secU F).form_symm 4 1) (valuedU F (irr_of_dims hd)) 3
    (powers_off h.facts) (exists_base h) (numer (.C d) 1 (gramU F MvPolynomial.X) τ)
    (σ₀ := pathD) (σ := pathD) measurable_pathD hσ measurable_pathD hσ
  simp only [e] at h3
  exact h3 (h0.mono fun x hx a ha => (hx a ha).le) h1 h0 h2

/-- **The values as integrals.** -/
theorem productValues : ∀ᶠ d in toFour, ∀ F τ, IsProduct F τ →
    Integrable (fracD F d τ) (dimMeasure d 3) ∧
      valueU F d τ = ∫ x, fracD F d τ x ∂dimMeasure d 3 := by
  have key (F : Fin 3) (τ : List (Factor Mom) × Term) (h : IsProduct F τ) :
      ∀ᶠ d in toFour, Integrable (fracD F d τ) (dimMeasure d 3) ∧
        valueU F d τ = ∫ x, fracD F d τ x ∂dimMeasure d 3 := by
    obtain ⟨G, δ, h1, h2⟩ := majorant h
    filter_upwards [h1.integrable tendsto_id 3, h2.integrable tendsto_id 3, toFour_dims]
      with d h3 h4 hd
    exact ⟨h3, valueU_eq_integral h hd h3 (by simpa using h4.re)⟩
  refine eventually_all.2 fun F => ?_
  have hf : {τ | IsProduct F τ}.Finite := List.finite_toSet _
  exact (hf.eventually_all).2 fun τ h => key F τ h

/-! ### Four dimensions -/

/-- Without the additional component the scalar products are those of the four-dimensional
momenta. -/
theorem gramD_zero (q : Fin 4 → Fin 4 → ℝ) : gramD (q, 0) = gramC (momD q) := by
  have h1 (a : Fin 5) (μ : Fin 4) : momAt pathD 3 (q, 0) a μ.castSucc = momD q a μ := by
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [momAt_ext, momD, Fin.snoc_last]
      fin_cases μ <;> simp [QED.TotalProof.Lbl.restE]
    · rw [momD, Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun b => ?_) μ
      · rw [show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, momAt_zero]
        rfl
      · rw [momAt_succ]
        rfl
  have h2 (a : Fin 5) : momAt pathD 3 (q, 0) a (Fin.last 4) = 0 := by
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [momAt_ext]
      rfl
    · rw [momAt_last]
      simp
  funext a b
  simp only [gramD, gramAt, gramC, LoopC.dotC, Fin.sum_univ_castSucc (n := 4), h1, h2, mul_zero,
    add_zero]

theorem fracD_zero (F : Fin 3) (d : ℝ) (τ : List (Factor Mom) × Term) (q : Fin 4 → Fin 4 → ℝ) :
    fracD F d τ (q, 0) = fracV F d (momD q) τ := by
  rw [fracD, fracV, gramD_zero]

/-- **Each product is integrable in four dimensions.** -/
theorem integrable_fracV (h : IsProduct F τ) : Integrable fun q => fracV F 4 (momD q) τ := by
  obtain ⟨G, δ, hδ, hG, hb⟩ := productBound F τ h
  have hm := (measurable_fracD F 4 τ).comp
    (measurable_id.prodMk (measurable_const (a := (0 : ℝ))) :
      Measurable fun q : Fin 4 → Fin 4 → ℝ => (q, (0 : ℝ)))
  have h4 := hb ((4 : ℝ) : ℂ) (by rw [Complex.norm_real]; norm_num)
  simp only [← fracD_zero]
  refine hG.mono' hm.aestronglyMeasurable ?_
  filter_upwards [h4, ae_good F] with q hq hq'
  have h1 : ‖fracD F 4 τ (q, 0)‖ ≤ G q := by
    have h3 := hq 0 le_rfl
    rw [add_zero, Real.one_rpow, mul_one] at h3
    exact (norm_fracD_le h.facts 4 hq' 0).trans h3
  have h2 : 1 ≤ ∏ i, (1 + ‖q i‖) ^ δ := Finset.prod_induction _ (1 ≤ ·)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ =>
      Real.one_le_rpow (by linarith [norm_nonneg (q i)]) hδ.le
  exact h1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h1) h2)

/-- **Continuity of a product** at `d = 4` and at `t = 0`. -/
theorem tendsto_fracD (h : IsProduct F τ) {q : Fin 4 → Fin 4 → ℝ} (hq : Good F q) :
    Tendsto (fun z : ℝ × ℝ => fracD F z.1 τ (q, z.2)) (toFour ×ˢ 𝓝[>] 0)
      (𝓝 (fracV F 4 (momD q) τ)) := by
  have hl : toFour ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (4, 0) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  have h1 : Continuous fun z : ℝ × ℝ => numer (z.1 : ℂ) 1 (gramD (q, z.2)) τ := by
    refine (LoopC.continuous_numer τ).comp
      (f := fun z : ℝ × ℝ => ((z.1 : ℂ), (1 : ℂ), gramD (q, z.2))) ?_
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
    exact continuous_pi fun a => continuous_pi fun b =>
      (continuous_gramAt pathD 3 q a b).comp continuous_snd
  have h2 : Continuous fun z : ℝ × ℝ =>
      ∏ h, (formU F).lineAt (gramD (q, z.2)) h ^ powersU τ h :=
    continuous_finsetProd _ fun h _ => (continuous_lineAt (E := fun _ => formU F) pathD 3 q h
      (fun _ => rfl) continuous_const).pow _
  have h3 : ∏ a, (formU F).lineAt (gramD (q, 0)) a ^ powersU τ a ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
    rcases Nat.eq_zero_or_pos (powersU τ a) with h0 | h0
    · rw [h0, pow_zero]
      exact one_ne_zero
    · refine pow_ne_zero _ fun h4 => (re_pos_powers h.facts hq (t := 0) a h0).ne' ?_
      rw [h4, Complex.zero_re]
  rw [← fracD_zero]
  exact ((h1.tendsto (4, 0)).div (h2.tendsto (4, 0)) h3).mono_left hl

/-- The integral of a product in four dimensions. -/
def four (F : Fin 3) (τ : List (Factor Mom) × Term) : ℂ :=
  ((Real.pi : ℂ) ^ 8)⁻¹ * ∫ q, fracV F 4 (momD q) τ

/-- **The value of each product tends to its integral.** -/
theorem tendsto_valueU (h : IsProduct F τ) :
    Tendsto (fun d => valueU F d τ) toFour (𝓝 (four F τ)) := by
  obtain ⟨G, δ, h1, -⟩ := majorant h
  have h2 := h1.tendsto tendsto_id 3 ((ae_good F).mono fun q hq => tendsto_fracD h hq)
  have e : four F τ = (((Real.pi ^ 8)⁻¹ : ℝ) : ℂ) * ∫ q, fracV F 4 (momD q) τ := by
    rw [four, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [e]
  refine h2.congr' ?_
  filter_upwards [productValues] with d hd
  exact (hd F τ h).2.symm

/-! ### The combination -/

theorem isProduct_one {τ : List (Factor Mom) × Term} (h : τ ∈ full F oneTerms) :
    IsProduct F τ := List.mem_append_left _ h

theorem isProduct_two {τ : List (Factor Mom) × Term} (h : τ ∈ full F twoTerms) :
    IsProduct F τ := List.mem_append_right _ h

/-- The integral of the combination. -/
theorem integral_integrand : Integrable integrand ∧
    ((Real.pi : ℂ) ^ 8)⁻¹ * ∫ q, integrand q = combine 4 four := by
  have a1 (F : Fin 3) := integral_sum_list (μ := (volume : Measure (Fin 4 → Fin 4 → ℝ)))
    (full F oneTerms) (f := fun τ q => fracV F 4 (momD q) τ) fun τ h =>
      integrable_fracV (isProduct_one h)
  have a2 (F : Fin 3) := integral_sum_list (μ := (volume : Measure (Fin 4 → Fin 4 → ℝ)))
    (full F twoTerms) (f := fun τ q => fracV F 4 (momD q) τ) fun τ h =>
      integrable_fracV (isProduct_two h)
  have b1 (F : Fin 3) := (a1 F).1.const_mul (1 / 4 : ℂ)
  have b2 (F : Fin 3) := (a2 F).1.const_mul (pairWeight 4 : ℂ)
  have c (F : Fin 3) := ((b1 F).add (b2 F)).const_mul (2 : ℂ)
  have e (L : List (List (Factor Mom) × Term)) (F : Fin 3) : (L.map (four F)).sum =
      ((Real.pi : ℂ) ^ 8)⁻¹ * (L.map fun τ => ∫ q, fracV F 4 (momD q) τ).sum := by
    rw [← List.sum_map_mul_left]
    rfl
  refine ⟨(integrable_finsetSum Finset.univ fun F _ => c F).const_mul _, ?_⟩
  have h : ∫ q, integrand q = -(1 / 256) * ∑ F : Fin 3, 2 * ((1 / 4) *
      ((full F oneTerms).map fun τ => ∫ q, fracV F 4 (momD q) τ).sum +
        pairWeight 4 * ((full F twoTerms).map fun τ => ∫ q, fracV F 4 (momD q) τ).sum) := by
    refine (integral_const_mul _ _).trans (congrArg _ ?_)
    refine (integral_finsetSum Finset.univ fun F _ => c F).trans ?_
    refine Finset.sum_congr rfl fun F _ => ?_
    refine (integral_const_mul _ _).trans (congrArg _ ?_)
    refine (integral_add (b1 F) (b2 F)).trans ?_
    rw [integral_const_mul, integral_const_mul, (a1 F).2, (a2 F).2]
  rw [h, combine]
  simp only [e, Fin.sum_univ_three]
  ring

/-- The integrand of the coefficient is integrable. -/
theorem integrable_integrand : Integrable integrand := integral_integrand.1

/-- **The combination of the values tends to one integral** in four dimensions. -/
theorem tendsto_subAt :
    Tendsto subAt toFour (𝓝 (((Real.pi : ℂ) ^ 8)⁻¹ * ∫ q, integrand q)) := by
  rw [integral_integrand.2]
  have h1 : ContinuousAt pairWeight 4 := by
    unfold pairWeight
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).neg
  have h2 : Tendsto (fun d : ℝ => (pairWeight d : ℂ)) toFour (𝓝 (pairWeight 4 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (h1.tendsto.mono_left nhdsWithin_le_nhds)
  have h3 (F : Fin 3) := tendsto_sum_list (full F oneTerms) (l := toFour)
    (f := fun τ d => valueU F d τ) fun τ h => tendsto_valueU (isProduct_one h)
  have h4 (F : Fin 3) := tendsto_sum_list (full F twoTerms) (l := toFour)
    (f := fun τ d => valueU F d τ) fun τ h => tendsto_valueU (isProduct_two h)
  unfold subAt combine
  exact (tendsto_finsetSum _ fun F _ =>
    (((h3 F).const_mul _).add (h2.mul (h4 F))).const_mul _).const_mul _

end QED.FourLoop.LoopD

end

end
