/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkCounter
public import QED.DimReg.PathGram

/-!
# Group IV(c): the products on the path

* `momP`: the momenta on the path, `frac_path`: the products at the scalar products of the path
  are the products at these momenta;
* `quadE`: four momenta from the spatial parts and the energies of the first two, and the other two;
  `integral_quadE`, `integral_twoE`: the integrals in these variables;
* `path_inner`: **at fixed outer momenta and loop momentum** the integral of the whole integrand
  over the inner photon is that of the products on the path.
-/

@[expose] public section

open Matrix MeasureTheory Complex Set
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton

namespace QED.FourLoop.LoopC

/-! ### The momenta on the path -/

/-- The momenta on the path. -/
noncomputable def momP (k : Fin 4 → E4) : Fin 5 → Fin 4 → ℂ :=
  moms (up (etaP (tl (k 0))) (k 0)) (up (etaP (tl (k 1))) (k 1)) (castE (k 2))
    (up (etaP (tl (k 3))) (k 3))

theorem path_apply (q : Fin 4 → Fin 3 → ℝ) (i : Fin 4) :
    path q i = if i = 2 then 0 else -etaP (q i) := by
  fin_cases i <;> simp [path, pathShiftOn, etaP, nS]

theorem gram_path (k : Fin 4 → E4) : gramAt path 2 (k, 0) = gramC (momP k) := by
  have h0 (i : Fin 4) (μ : Fin 4) :
      momAt path 2 (k, 0) i.castSucc μ.castSucc = momP k i.castSucc μ := by
    refine Fin.cases ?_ (fun b => ?_) μ
    · rw [show (Fin.castSucc (0 : Fin 4)) = 0 from rfl, momAt_zero, DimReg.energy, path_apply]
      fin_cases i <;> simp [momP, moms, up, castE] <;> ring_nf <;> rfl
    · rw [momAt_succ]
      fin_cases i <;> simp [momP, moms, up, castE]
  have h1 (i : Fin 4) : momAt path 2 (k, 0) i.castSucc (Fin.last 4) = 0 := by
    rw [momAt_last]; simp
  have h2 (μ : Fin 4) : momAt path 2 (k, 0) (Fin.last 4) μ.castSucc = momP k (Fin.last 4) μ := by
    rw [momAt_ext]
    fin_cases μ <;> simp [momP, moms, restE]
  have h3 : momAt path 2 (k, 0) (Fin.last 4) (Fin.last 4) = 0 := by
    rw [momAt_ext]; rfl
  have h (a : Fin 5) : (∀ μ : Fin 4, momAt path 2 (k, 0) a μ.castSucc = momP k a μ) ∧
      momAt path 2 (k, 0) a (Fin.last 4) = 0 := by
    refine Fin.lastCases ⟨h2, h3⟩ (fun i => ⟨h0 i, h1 i⟩) a
  funext a b
  rw [gramAt, Fin.sum_univ_castSucc, (h a).2, zero_mul, add_zero, gramC, dotC]
  exact Finset.sum_congr rfl fun μ _ => by rw [(h a).1, (h b).1]

/-- The product of powers is the product over the list. -/
theorem prod_count {f : Fin 15 → ℂ} {g : ℕ → ℂ} (h : ∀ i : Fin 15, i.val < 13 → f i = g i)
    (d : List ℕ) (hd : ∀ n ∈ d, n < 13) : ∏ i, f i ^ d.count i.val = (d.map g).prod := by
  induction d with
  | nil => simp
  | cons n d ih =>
    have hn := hd n (by simp)
    have h1 : ∏ i : Fin 15, f i ^ (if n = i.val then 1 else 0) = g n := by
      rw [Finset.prod_eq_single (⟨n, by omega⟩ : Fin 15)]
      · simp [h ⟨n, by omega⟩ hn]
      · intro i _ hi
        have : n ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [this]
      · simp
    rw [List.map_cons, List.prod_cons, ← ih fun m hm => hd m (List.mem_cons_of_mem _ hm), ← h1,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [List.count_cons, pow_add, mul_comm]
    simp

/-- **The products on the path.** -/
theorem frac_path (M : ℝ) {τ : List (Factor Mom) × Term} (hτ : IsTerm τ) (k : Fin 4 → E4) :
    frac 4 M (gramAt path 2 (k, 0)) τ = fracV M (momP k) τ := by
  have h1 := prod_count (f := fun h => (formU M).lineAt (gramC (momP k)) h)
    (g := lineVal M (momP k)) (fun i hi => lineAt_gram M (momP k) i hi) τ.2.den (lines_of_mem hτ).1
  have h2 : (τ.2.den.map fun n => (lineVal M (momP k) n)⁻¹).prod =
      ((τ.2.den.map (lineVal M (momP k))).prod)⁻¹ := by
    generalize τ.2.den = d
    induction d with
    | nil => simp
    | cons n d ih => simp only [List.map_cons, List.prod_cons, ih, mul_inv]
  rw [frac, gram_path, fracV, h2, ← h1, numer, dotOf_gram, div_eq_mul_inv]
  norm_num
  exact Or.inl rfl

/-- The reflection of the loop momentum. -/
def negL (k : Fin 4 → E4) : Fin 4 → E4 := Function.update k 2 (-k 2)

/-- **The sum of the means** of some products. -/
theorem sum_mean (M : ℝ) {L : List Term} (hL : ∀ τ ∈ full lU L, IsTerm τ) (k : Fin 4 → E4) :
    ((full lU L).map fun τ => mean 4 M τ (k, 0)).sum =
      (sumV M (momP k) L + sumV M (momP (negL k)) L) / 2 := by
  rw [sumV, sumV, ← List.sum_map_add, div_eq_mul_inv, ← List.sum_map_mul_right]
  refine congrArg _ (List.map_congr_left fun τ hτ => ?_)
  rw [mean, frac_path M (hL τ hτ), show reflect 2 (k, 0) = (negL k, 0) from rfl,
    frac_path M (hL τ hτ), div_eq_mul_inv]

/-! ### Variables -/

/-- Two spatial parts and two energies. -/
def twoE (P : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (x : ℝ × ℝ) : E4 × E4 := (consE x.1 P.1, consE x.2 P.2)

theorem measurable_twoE : Measurable fun y : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℝ × ℝ) =>
    twoE y.1 y.2 :=
  (measurable_consE.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp measurable_fst))).prodMk
      (measurable_consE.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)))

/-- Four variables in another order. -/
theorem shuffle_preserving (A B C D : Type*) [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]
    [MeasureSpace D] [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] [SigmaFinite (volume : Measure D)] :
    MeasurePreserving fun y : (A × B) × (C × D) => ((y.2.1, y.1.1), (y.2.2, y.1.2)) := by
  have ia := MeasurePreserving.id (volume : Measure A)
  have id' := MeasurePreserving.id (volume : Measure D)
  have h1 := volume_preserving_prodAssoc (α₁ := A) (β₁ := B) (γ₁ := C × D)
  have h2 := ia.prod (volume_preserving_prodAssoc (α₁ := B) (β₁ := C) (γ₁ := D)).symm
  have h3 := ia.prod ((Measure.measurePreserving_swap (μ := (volume : Measure B))
    (ν := (volume : Measure C))).prod id')
  have h4 := ia.prod (volume_preserving_prodAssoc (α₁ := C) (β₁ := B) (γ₁ := D))
  have h5 := (volume_preserving_prodAssoc (α₁ := A) (β₁ := C) (γ₁ := B × D)).symm
  have h6 := (Measure.measurePreserving_swap (μ := (volume : Measure A))
    (ν := (volume : Measure C))).prod (Measure.measurePreserving_swap (μ := (volume : Measure B))
      (ν := (volume : Measure D)))
  exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))

theorem twoE_preserving : MeasurePreserving fun y : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℝ × ℝ) =>
    twoE y.1 y.2 :=
  (consE_preserving.prod consE_preserving).comp (shuffle_preserving _ _ _ _)

/-- Four momenta from the spatial parts and the energies of the first two, and the other two. -/
def quadE (P : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (y : (ℝ × ℝ) × (E4 × E4)) : Fin 4 → E4 :=
  ![consE y.1.1 P.1, consE y.1.2 P.2, y.2.1, y.2.2]

theorem vec_preserving : MeasurePreserving fun y : (E4 × E4) × (E4 × E4) =>
    (![y.1.1, y.1.2, y.2.1, y.2.2] : Fin 4 → E4) := by
  have c3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => E4) 0).symm
  have c2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => E4) 0).symm
  have c1 := (volume_preserving_finTwoArrow E4).symm
  have i := MeasurePreserving.id (volume : Measure E4)
  have h := (c3.comp (i.prod (c2.comp (i.prod c1)))).comp
    (volume_preserving_prodAssoc (α₁ := E4) (β₁ := E4) (γ₁ := E4 × E4))
  convert h using 1
  funext y a
  fin_cases a <;> rfl

theorem quadE_preserving : MeasurePreserving
    fun y : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ((ℝ × ℝ) × (E4 × E4)) => quadE y.1 y.2 :=
  vec_preserving.comp ((twoE_preserving.prod (MeasurePreserving.id (volume : Measure (E4 × E4)))
    ).comp (volume_preserving_prodAssoc (α₁ := (Fin 3 → ℝ) × (Fin 3 → ℝ)) (β₁ := ℝ × ℝ)
      (γ₁ := E4 × E4)).symm)

/-- An integral in new variables, without an inverse. -/
theorem integral_preserving {X Y : Type*} [MeasureSpace X] [MeasureSpace Y] {T : X → Y}
    (hT : MeasurePreserving T) {f : Y → ℂ} (hf : Integrable f) : ∫ x, f (T x) = ∫ y, f y := by
  have h : AEStronglyMeasurable f (Measure.map T volume) := hT.map_eq.symm ▸ hf.1
  rw [← integral_map hT.measurable.aemeasurable h, hT.map_eq]

/-- **Integrals over four momenta**, with the spatial parts of the first two outside. -/
theorem integral_quadE {f : (Fin 4 → E4) → ℂ} (hf : Integrable f) :
    (∀ᵐ P, Integrable fun y => f (quadE P y)) ∧ (Integrable fun P => ∫ y, f (quadE P y)) ∧
      ∫ k, f k = ∫ P, ∫ y, f (quadE P y) := by
  have h := quadE_preserving.integrable_comp_of_integrable hf
  exact ⟨h.prod_right_ae, h.integral_prod_left,
    (integral_preserving quadE_preserving hf).symm.trans (integral_prod _ h)⟩

/-- **Integrals over two momenta**, with the spatial parts outside. -/
theorem integral_twoE {f : E4 × E4 → ℂ} (hf : Integrable f) :
    (∀ᵐ P, Integrable fun x => f (twoE P x)) ∧ ∫ k, f k = ∫ P, ∫ x, f (twoE P x) := by
  have h := twoE_preserving.integrable_comp_of_integrable hf
  exact ⟨h.prod_right_ae,
    (integral_preserving twoE_preserving hf).symm.trans (integral_prod _ h)⟩

/-! ### The shifts of the path -/

theorem sqrt_nS_sub (p q : Fin 3 → ℝ) : (√(nS p) - √(nS q)) ^ 2 ≤ nS (p - q) := by
  have h : ∑ j, p j * q j ≤ √(nS p) * √(nS q) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h1 := Real.sq_sqrt (nS_nonneg p)
  have h2 := Real.sq_sqrt (nS_nonneg q)
  have h3 : nS (p - q) = nS p + nS q - 2 * ∑ j, p j * q j := by
    simp only [nS, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3]
  nlinarith

theorem etaP_sub (p q : Fin 3 → ℝ) : 4 * (etaP p - etaP q) ^ 2 ≤ nS (p - q) := by
  have hp := Real.sqrt_nonneg (nS p)
  have hq := Real.sqrt_nonneg (nS q)
  have e : etaP p - etaP q =
      (√(nS p) - √(nS q)) * (2 * ((1 + √(nS p)) * (1 + √(nS q))))⁻¹ := by
    unfold etaP; field_simp; ring
  have h1 : 1 ≤ (1 + √(nS p)) * (1 + √(nS q)) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h2 : (2 * ((1 + √(nS p)) * (1 + √(nS q))))⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 0 ≤ (2 * ((1 + √(nS p)) * (1 + √(nS q))))⁻¹ := by positivity
  have h4 := sqrt_nS_sub p q
  have h5 : (2 * ((1 + √(nS p)) * (1 + √(nS q))))⁻¹ ^ 2 ≤ 1 / 4 := by nlinarith
  rw [e, mul_pow]
  nlinarith [sq_nonneg (√(nS p) - √(nS q))]

/-- **The shifts of the path are allowed.** -/
theorem shifts_path {p₁ p₃ : Fin 3 → ℝ} (h₁ : 0 < nS p₁) (h₃ : 0 < nS p₃)
    (h₂ : 0 < nS (p₃ - p₁)) : ∃ a, Shifts a p₁ p₃ (etaP p₁) (etaP p₃) := by
  obtain ⟨a1, a2, a3⟩ := etaP_spec p₁
  obtain ⟨b1, b2, b3⟩ := etaP_spec p₃
  have c := etaP_sub p₃ p₁
  set m := min (nS p₁) (min (nS p₃) (nS (p₃ - p₁)))
  have m0 : 0 < m := lt_min h₁ (lt_min h₃ h₂)
  have m1 : m ≤ nS p₁ := min_le_left _ _
  have m2 : m ≤ nS p₃ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ nS (p₃ - p₁) := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨3 / 4 * m, by linarith, a1, b1, a2.le, b2.le, by linarith, by linarith, by linarith⟩

/-! ### The tadpole on the path -/

theorem tadpole_path : Integrable (fun r : E4 =>
      (dotC (up (etaP (tl r)) r) (up (etaP (tl r)) r) + 1)⁻¹ ^ 3) ∧
    ∫ r : E4, (dotC (up (etaP (tl r)) r) (up (etaP (tl r)) r) + 1)⁻¹ ^ 3 =
      (Real.pi : ℂ) ^ 2 / 2 := by
  obtain ⟨t1, t2⟩ := tadpole
  let Φ : (Fin 4 → ℂ) → ℂ := fun v => (dotC v v + 1)⁻¹ ^ 3
  have low (h : ℝ) (r : E4) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) :
      3 / 4 * (sqE r + 1) ≤ ‖dotC (up h r) (up h r) + 1‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, dotC_up_re, one_re]
    nlinarith [sqE_nonneg r]
  have bd (h : ℝ) (r : E4) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) :
      ‖Φ (up h r)‖ ≤ 3 * (sqE r + 1)⁻¹ ^ 3 := by
    have hs := sqE_nonneg r
    have h2 := inv_anti₀ (by positivity) (low h r h0 h1)
    have h3 := pow_le_pow_left₀ (by positivity) h2 3
    simp only [Φ, norm_pow, norm_inv]
    refine h3.trans ?_
    rw [mul_inv, mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have m : Measurable fun r : E4 => Φ (up (etaP (tl r)) r) := by
    have h := measurable_up (h := fun r : E4 => etaP (tl r)) (k := fun r => r) (by fun_prop)
      measurable_id
    have h1 : Measurable Φ := by unfold Φ dotC; fun_prop
    exact h1.comp h
  have i0 : Integrable fun r : E4 => Φ (castE r) := by
    refine t1.ofReal.congr (.of_forall fun r => ?_)
    simp only [Φ, dotC_castE]
    push_cast
    rfl
  have i1 : Integrable fun r : E4 => Φ (up (etaP (tl r)) r) :=
    (t1.const_mul 3).mono' m.aestronglyMeasurable
      (.of_forall fun r => bd _ r (etaP_spec _).1 (etaP_spec _).2.1.le)
  have e0 : ∫ r : E4, Φ (castE r) = (Real.pi : ℂ) ^ 2 / 2 := by
    have h : ∫ r : E4, (((sqE r + 1)⁻¹ ^ 3 : ℝ) : ℂ) = ((Real.pi ^ 2 / 2 : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, t2]
    push_cast at h
    simp only [Φ, dotC_castE]
    exact h
  refine ⟨i1, (integral_upper_energy i0 i1 (.of_forall fun p => ?_)).trans e0⟩
  refine ⟨(etaP_spec p).1, fun x y y0 y1 => ?_, fun t => 3 * (t ^ 2 + 1)⁻¹ ^ 3, ?_,
    fun x y y0 y1 => ?_⟩
  · have d : Differentiable ℂ fun z => energy z p := differentiable_energy differentiable_id p
    have dd : Differentiable ℂ fun z => dotC (energy z p) (energy z p) + 1 := by
      unfold dotC; fun_prop
    have n : dotC (energy (x + y * I) p) (energy (x + y * I) p) + 1 ≠ 0 := by
      rw [energy_eq_up]
      have h := low y (consE x p) y0 (y1.trans (etaP_spec p).2.1.le)
      exact norm_pos_iff.1 (lt_of_lt_of_le (by linarith [sqE_nonneg (consE x p)]) h)
    exact ((dd _).fun_inv n).fun_pow 3
  · have h1 : Filter.Tendsto (fun t : ℝ => t ^ 2 + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ (Filter.tendsto_pow_atTop two_ne_zero)
    have := (h1.inv_tendsto_atTop.pow 3).const_mul 3
    simpa using this
  · refine (bd y (consE x p) y0 (y1.trans (etaP_spec p).2.1.le)).trans ?_
    simp only [sq_abs, sqE_eq, consE_zero, tl_consE]
    have := nS_nonneg p
    gcongr
    linarith

/-! ### The inner photon -/

theorem photV_inner (M : ℂ) (q₁ q₃ l r : Fin 4 → ℂ) :
    photV M (moms q₁ q₃ l r) = photV M (moms q₁ q₃ l 0) := by
  simp only [photV, lineVal, List.getD_cons_succ, List.getD_cons_zero, sqAt, vecAt_moms, k₁, k₃]
  simp

/-- Additional lines of the products without inner photon. -/
theorem tree_extra (M : ℂ) (q₁ q₃ l r : Fin 4 → ℂ) :
    sumV M (moms q₁ q₃ l r) [treeTerm [12, 12, 12]] =
      sumV M (moms q₁ q₃ l 0) [treeTerm []] * (dotC r r + 1)⁻¹ ^ 3 := by
  rw [sumV_plain rfl (plain_tree _), sumV_plain rfl (plain_tree _), photV_inner, mul_assoc,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h : openVal M (moms q₁ q₃ l r) [treeTerm [12, 12, 12]] (idxAt a u ρ) =
      openVal M (moms q₁ q₃ l r) [treeTerm []] (idxAt a u ρ) * (dotC r r + 1)⁻¹ ^ 3 := by
    simp only [openVal, treeTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, lineVal_twelve]
    ring
  rw [loopVal_inner M _ _ _ r 0, h, tree_form, tree_form]
  ring

theorem ins_extra (M : ℂ) (q₁ q₃ l r : Fin 4 → ℂ) :
    sumV M (moms q₁ q₃ l r) (insTerms [12, 12, 12]) =
      sumV M (moms q₁ q₃ l 0) (insTerms []) * (dotC r r + 1)⁻¹ ^ 3 := by
  rw [sumV_plain rfl (plain_ins _), sumV_plain rfl (plain_ins _), photV_inner, mul_assoc,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h : openVal M (moms q₁ q₃ l r) (insTerms [12, 12, 12]) (idxAt a u ρ) =
      openVal M (moms q₁ q₃ l r) (insTerms []) (idxAt a u ρ) * (dotC r r + 1)⁻¹ ^ 3 := by
    simp only [openVal, insTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, lineVal_twelve]
    ring
  rw [loopVal_inner M _ _ _ r 0, h, ins_form, ins_form]
  ring

/-- The inner photon on the path, squared. -/
noncomputable def rSq (r : E4) : ℂ := dotC (up (etaP (tl r)) r) (up (etaP (tl r)) r)

/-- **The integrand on the path** at the parameter `s`. -/
noncomputable def pathTotal (s M : ℝ) (k : Fin 4 → E4) : ℂ :=
  cexp (-(s * rSq (k 3))) * (rSq (k 3) * sumV M (momP k) (lineTerms rU)) +
    8 * (kappaOne s * sumV M (momP k) [treeTerm [12, 12, 12]] -
      kappaTwo s * sumV M (momP k) (insTerms [12, 12, 12]))

/-- **The integral over the inner photon** at fixed outer momenta and loop momentum. -/
theorem path_inner {s M : ℝ} (hM : 1 / 2 < M) (hs : 0 < s) {P : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (h₁ : 0 < nS P.1) (h₃ : 0 < nS P.2) (h₂ : 0 < nS (P.2 - P.1)) (x : ℝ × ℝ) (l : E4) :
    HasInt (fun r => pathTotal s M (quadE P (x, (l, r))))
      (∫ r, fibF s M P.1 P.2 (etaP P.1) (etaP P.2) (x, (l, r))) := by
  obtain ⟨a, H⟩ := shifts_path h₁ h₃ h₂
  obtain ⟨i0, i1, e1⟩ := move_inner hM hs H (etaP_spec _).2.1 (etaP_spec _).2.1 x.1 x.2 l
  set q₁ := up (etaP P.1) (consE x.1 P.1) with hq₁
  set q₃ := up (etaP P.2) (consE x.2 P.2) with hq₃
  set T := sumV M (moms q₁ q₃ (castE l) 0) [treeTerm []] with hT
  set K := sumV M (moms q₁ q₃ (castE l) 0) (insTerms []) with hK
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have sh (p : Fin 3 → ℝ) (hp : 0 < nS p) (t : ℝ) : shellAt (up (etaP p) (consE t p)) ≠ 0 := by
    have h := sqE_le_shell (etaP_spec p).1 (by linarith [(etaP_spec p).2.1]) (consE t p)
    rw [sqE_eq, tl_consE] at h
    exact norm_pos_iff.1 (by nlinarith [sq_nonneg (consE t p 0)])
  have cnt := counter_sum hs (M : ℂ) (castE l) (sh _ h₁ x.1) (sh _ h₃ x.2)
  -- the whole integrand at real energies of the inner photon
  have whole : ∫ r, fibF s M P.1 P.2 (etaP P.1) (etaP P.2) (x, (l, r)) =
      (∫ r : E4, innerF s M q₁ q₃ (castE l) (castE r)) +
        4 * (Real.pi : ℂ) ^ 2 * (kappaOne s * T - kappaTwo s * K) := by
    rw [← cnt.2, ← integral_add i0 cnt.1]
    refine integral_congr_ae ?_
    filter_upwards [ae_inner P.1 P.2] with r hr
    have ne := lines_ne hM H.pos (by norm_num) (H.apart x.1 x.2 hr.1 hr.2.1 hr.2.2) H.le₁ H.le₃ l
    rw [up_zero] at ne
    have h := sumAll_split s (M := M) (m := moms q₁ q₃ (castE l) (castE r)) rfl ne
    have e : fibF s M P.1 P.2 (etaP P.1) (etaP P.2) (x, (l, r)) = (Real.exp (-(s * sqE r)) : ℂ) *
        sumAll s M (moms q₁ q₃ (castE l) (castE r)) := rfl
    rw [e, h, innerF, lineVal_three, dotC_castE]
    push_cast
    ring
  -- the products on the path
  have tad := tadpole_path
  have t1 : HasInt (fun r : E4 => (rSq r + 1)⁻¹ ^ 3) ((Real.pi : ℂ) ^ 2 / 2) := tad
  have tot := (show HasInt _ _ from ⟨i1, rfl⟩).add
    (t1.const_mul (8 * (kappaOne s * T - kappaTwo s * K)))
  refine tot.congr (.of_forall fun r => ?_) ?_
  · have e : momP (quadE P (x, (l, r))) = moms q₁ q₃ (castE l) (up (etaP (tl r)) r) := rfl
    have e3 : quadE P (x, (l, r)) 3 = r := rfl
    rw [pathTotal, e, e3, tree_extra, ins_extra]
    simp only [innerF, rSq, ← hT, ← hK]
    ring
  · rw [e1, whole]
    ring

end QED.FourLoop.LoopC

end
