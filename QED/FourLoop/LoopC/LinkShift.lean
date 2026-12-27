/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkBound
public import QED.FourLoop.LoopC.Numerator
public import QED.FourLoop.LoopC.Union

/-!
# Group IV(c): moving the energies, and the products as functions of the momenta

* `integral_upper`, `integral_upper_energy`: an integral over an energy moved up; the shift may
  depend on the spatial part;
* `lines_ne`: no line vanishes at the moved momenta;
* `fracV_eq`, `lineAt_gram`: the products as polynomials divided by the lines;
* `differentiableAt_sumV`, `measurable_sumV`.
-/

@[expose] public section

open Matrix MeasureTheory Complex Filter Topology Set
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton

namespace QED.FourLoop.LoopC

/-! ### One energy -/

/-- **An integral over a line** is the same on the line above it. -/
theorem integral_upper {f : ℂ → ℂ} {η : ℝ} (hη : 0 ≤ η)
    (hd : ∀ x y : ℝ, 0 ≤ y → y ≤ η → DifferentiableAt ℂ f (x + y * I))
    (h0 : Integrable fun x : ℝ => f x) (h1 : Integrable fun x : ℝ => f (x + η * I))
    {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hv : ∀ x y : ℝ, 0 ≤ y → y ≤ η → ‖f (x + y * I)‖ ≤ g |x|) :
    ∫ x : ℝ, f (x + η * I) = ∫ x : ℝ, f x := by
  have e (x y : ℝ) : -((x : ℂ) - y * I) = ((-x : ℝ) : ℂ) + y * I := by push_cast; ring
  have h := integral_lower (f := fun z => f (-z)) hη (fun z hz => by
      have hz' : -z = ((-z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      have hd' := hd (-z.re) (-z.im) (by linarith [hz.2]) (by linarith [hz.1])
      rw [← hz'] at hd'
      exact (hd'.comp z differentiableAt_id.neg).differentiableWithinAt)
    (by simpa using h0.comp_neg) (by simpa only [e] using h1.comp_neg) hg (fun x y a b => by
      rw [e]; simpa using hv (-x) y a b)
  simp only [e] at h
  rw [integral_neg_eq_self (fun x : ℝ => f (x + η * I))] at h
  rw [h, ← integral_neg_eq_self (fun x : ℝ => f x)]
  simp

/-- The momentum with the energy `x` and the spatial part `p`. -/
def consE (x : ℝ) (p : Fin 3 → ℝ) : E4 := Fin.cons x p

@[simp] theorem consE_zero (x : ℝ) (p : Fin 3 → ℝ) : consE x p 0 = x := rfl

@[simp] theorem tl_consE (x : ℝ) (p : Fin 3 → ℝ) : tl (consE x p) = p := rfl

@[fun_prop] theorem measurable_consE : Measurable fun y : ℝ × (Fin 3 → ℝ) => consE y.1 y.2 :=
  measurable_pi_iff.2 fun μ => by
    refine Fin.cases ?_ (fun j => ?_) μ
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd

/-- The energy and the spatial part. -/
theorem consE_preserving : MeasurePreserving fun y : ℝ × (Fin 3 → ℝ) => consE y.1 y.2 := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have e : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm =
      fun y : ℝ × (Fin 3 → ℝ) => consE y.1 y.2 := by
    funext y μ
    refine Fin.cases ?_ (fun j => ?_) μ <;> simp [consE, MeasurableEquiv.piFinSuccAbove]
  rw [e] at h
  exact h

theorem consE_embedding : MeasurableEmbedding fun y : ℝ × (Fin 3 → ℝ) => consE y.1 y.2 := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm.measurableEmbedding
  convert h using 1
  funext y μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [consE, MeasurableEquiv.piFinSuccAbove]

theorem integral_consE {f : E4 → ℂ} (hf : Integrable f) :
    (∀ᵐ p : Fin 3 → ℝ, Integrable fun x : ℝ => f (consE x p)) ∧
      ∫ l, f l = ∫ p : Fin 3 → ℝ, ∫ x : ℝ, f (consE x p) := by
  have hi : Integrable fun y : ℝ × (Fin 3 → ℝ) => f (consE y.1 y.2) :=
    consE_preserving.integrable_comp_of_integrable hf
  refine ⟨hi.prod_left_ae, ?_⟩
  rw [← integral_prod_symm _ hi]
  exact (consE_preserving.integral_comp consE_embedding f).symm

theorem energy_eq_up (x y : ℝ) (p : Fin 3 → ℝ) : energy (x + y * I) p = up y (consE x p) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [energy, up, consE]

/-- **An integral over a momentum** with the energy moved by a function of the spatial part. -/
theorem integral_upper_energy {Φ : (Fin 4 → ℂ) → ℂ} {η : (Fin 3 → ℝ) → ℝ}
    (h0 : Integrable fun l : E4 => Φ (castE l))
    (h1 : Integrable fun l : E4 => Φ (up (η (tl l)) l))
    (h : ∀ᵐ p : Fin 3 → ℝ, 0 ≤ η p ∧
      (∀ x y : ℝ, 0 ≤ y → y ≤ η p → DifferentiableAt ℂ (fun z => Φ (energy z p)) (x + y * I)) ∧
      ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
        ∀ x y : ℝ, 0 ≤ y → y ≤ η p → ‖Φ (up y (consE x p))‖ ≤ g |x|) :
    ∫ l : E4, Φ (up (η (tl l)) l) = ∫ l : E4, Φ (castE l) := by
  obtain ⟨i0, e0⟩ := integral_consE h0
  obtain ⟨i1, e1⟩ := integral_consE h1
  rw [e0, e1]
  refine integral_congr_ae ?_
  filter_upwards [i0, i1, h] with p j0 j1 ⟨hη, hd, g, hg, hv⟩
  have e (x : ℝ) : castE (consE x p) = energy x p := castE_cons x p
  simp only [tl_consE, ← energy_eq_up, e] at j0 j1 hv ⊢
  exact integral_upper (f := fun z => Φ (energy z p)) hη hd j0 j1 hg hv

/-! ### No line vanishes -/

/-- Almost every momentum has a spatial part different from a given one. -/
theorem ae_spatial (q : E4) : ∀ᵐ r : E4, 0 < nS (tl (q + r)) := by
  have h : ∀ᵐ r : E4, r 1 ≠ -q 1 := by
    rw [ae_iff, volume_pi]
    simpa using Measure.pi_hyperplane (fun _ : Fin 4 => (volume : Measure ℝ)) 1 (-q 1)
  filter_upwards [h] with r hr
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _,
    sq_pos_of_ne_zero fun h0 => hr (by simp [tl] at h0; linarith)⟩

/-- **No line vanishes** at the moved momenta. -/
theorem lines_ne {M a c h₁ h₃ hr : ℝ} {q₁ q₃ r : E4} (hM : 1 / 2 < M) (ha : 0 < a) (hc : 0 ≤ c)
    (H : Apart a c h₁ h₃ hr q₁ q₃ r) (i1 : h₁ ≤ 1 / 2) (i3 : h₃ ≤ 1 / 2) (l : E4) (n : ℕ) :
    lineVal M (moms (up h₁ q₁) (up h₃ q₃) (castE l) (up hr r)) n ≠ 0 := by
  obtain ⟨C, -, hp⟩ := loopProp_le hM
  obtain ⟨p1, p3, pr, l1, l3, o1, o3, o2, nr, n1, n3⟩ := H
  set m := moms (up h₁ q₁) (up h₃ q₃) (castE l) (up hr r) with hm
  have ph (h : ℝ) (k : E4) (hk : h ^ 2 < nS (tl k)) : dotC (up h k) (up h k) ≠ 0 := by
    intro h0
    have := congrArg re h0
    rw [dotC_up_re, sqE_eq, zero_re] at this
    nlinarith [sq_nonneg (k 0)]
  have sh (h : ℝ) (k : E4) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hk : 0 < nS (tl k)) :
      shellAt (up h k) ≠ 0 := by
    have := sqE_le_shell h0 h1 k
    rw [sqE_eq] at this
    exact norm_pos_iff.1 (by nlinarith [sq_nonneg (k 0)])
  have v1 : vecAt m k₁ = up h₁ q₁ := by rw [hm, vecAt_moms]; funext μ; simp [k₁]
  have v3 : vecAt m k₃ = up h₃ q₃ := by rw [hm, vecAt_moms]; funext μ; simp [k₃]
  have v2 : vecAt m (k₃ - k₁) = up (h₃ - h₁) (q₃ - q₁) := by
    rw [hm, vecAt_moms]; funext μ
    simp only [k₁, k₃, up, Pi.sub_apply]
    split_ifs <;> simp <;> ring
  have vl : vecAt m lU = up 0 l := by
    rw [up_zero, hm, vecAt_moms]; funext μ; simp [lU]
  have vl1 : vecAt m (lU + k₁) = up h₁ (l + q₁) := by
    rw [← zero_add h₁, ← up_add, up_zero, hm, vecAt_moms]; funext μ; simp [lU, k₁]; ring
  have vl3 : vecAt m (lU + k₃) = up h₃ (l + q₃) := by
    rw [← zero_add h₃, ← up_add, up_zero, hm, vecAt_moms]; funext μ; simp [lU, k₃]; ring
  match n with
  | 0 => change sqAt m k₁ ≠ 0; rw [sqAt, v1]; exact ph _ _ (by linarith)
  | 1 => change sqAt m (k₃ - k₁) ≠ 0; rw [sqAt, v2]; exact ph _ _ (by linarith)
  | 2 => change sqAt m k₃ ≠ 0; rw [sqAt, v3]; exact ph _ _ (by linarith)
  | 3 => rw [hm, lineVal_three]; exact ph _ _ nr
  | 4 => rw [hm, lineVal_four]; exact sh _ _ p1 (by linarith) (by nlinarith [sq_nonneg h₁])
  | 5 => rw [hm, lineVal_five]; exact sh _ _ p3 (by linarith) (by nlinarith [sq_nonneg h₃])
  | 6 => rw [hm, lineVal_six]; exact sh _ _ pr (by linarith) (by nlinarith [sq_nonneg hr])
  | 7 => rw [hm, lineVal_seven, up_add]; exact sh _ _ (by linarith) (by linarith) n1
  | 8 => rw [hm, lineVal_eight, up_add]; exact sh _ _ (by linarith) (by linarith) n3
  | 9 => change sqAt m lU + (M : ℂ) ^ 2 ≠ 0; rw [sqAt, vl]; exact (hp 0 l le_rfl (by norm_num)).2
  | 10 => change sqAt m (lU + k₁) + (M : ℂ) ^ 2 ≠ 0; rw [sqAt, vl1]; exact (hp _ _ p1 i1).2
  | 11 => change sqAt m (lU + k₃) + (M : ℂ) ^ 2 ≠ 0; rw [sqAt, vl3]; exact (hp _ _ p3 i3).2
  | 12 =>
    have e : lineVal M m 12 = dotC (up hr r) (up hr r) + 1 := by
      rw [← lineVal_three (M : ℂ) (up h₁ q₁) (up h₃ q₃) (castE l) (up hr r)]; rfl
    rw [e]
    intro h0
    have := congrArg re h0
    rw [add_re, dotC_up_re, sqE_eq, zero_re, one_re] at this
    nlinarith [sq_nonneg (r 0)]
  | n + 13 => simp [lineVal]

/-! ### The products as polynomials divided by the lines -/

/-- The scalar products of the momenta. -/
def gramC (m : Fin 5 → Fin 4 → ℂ) (a b : Fin 5) : ℂ := dotC (m a) (m b)

theorem dotOf_gram (m : Fin 5 → Fin 4 → ℂ) :
    dotOf (gramC m) = fun v w => dotC (vecAt m v) (vecAt m w) := by
  funext v w
  simp only [dotOf, gramC, vecAt, dotC, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem gramC_symm (m : Fin 5 → Fin 4 → ℂ) (a b : Fin 5) : gramC m a b = gramC m b a :=
  dotC_comm _ _

/-- The variables of the union are the lines. -/
theorem lineAt_gram (M : ℝ) (m : Fin 5 → Fin 4 → ℂ) (h : Fin 15) (h13 : h.val < 13) :
    (formU M).lineAt (gramC m) h = lineVal M m h := by
  have e (v : Mom) : sqAt m v = dotOf (gramC m) v v := by rw [dotOf_gram]; rfl
  have s := gramC_symm m
  have h1 := sum_values M s h
  have h2 : (formU M).lineAt (gramC m) h = valuesU M (gramC m) h := h1
  rw [h2]
  have s0 := s 1 0
  have s1 := s 2 0
  have s2 := s 3 0
  have s3 := s 4 0
  have s4 := s 2 1
  have s5 := s 3 1
  have s6 := s 4 1
  have s7 := s 3 2
  have s8 := s 4 2
  have s9 := s 4 3
  fin_cases h
  all_goals first
    | exact absurd h13 (by decide)
    | (simp only [valuesU, lineVal, e, dotOf, Fin.sum_univ_five, k₁, k₃, rU, lU, ext, s0, s1, s2,
        s3, s4, s5, s6, s7, s8, s9]
       simp
       try ring)

/-- The polynomial of a product. -/
noncomputable def polyC (M : ℝ) (τ : List (Factor Mom) × Term) : MvPolynomial (Fin 15) ℝ :=
  numer (.C 4) (.C M) (gramU M MvPolynomial.X) τ

theorem fracV_eq (M : ℝ) {m : Fin 5 → Fin 4 → ℂ} (h4 : m 4 = restE 1)
    (τ : List (Factor Mom) × Term) : fracV M m τ =
      (polyC M τ).aeval ((formU M).lineAt (gramC m)) *
        (τ.2.den.map fun n => (lineVal M m n)⁻¹).prod := by
  have h : gramC m 4 4 = -1 := by
    simp [gramC, h4, dotC, restE, Fin.sum_univ_four]
  rw [polyC, aeval_numer 4 M (gramC_symm m) h, numer, dotOf_gram, fracV]
  norm_num

/-! ### Regularity -/

theorem differentiable_lineAt (M : ℝ) (h : Fin 15) :
    Differentiable ℂ fun m : Fin 5 → Fin 4 → ℂ => (formU M).lineAt (gramC m) h := by
  unfold GaussForm.lineAt gramC dotC; fun_prop

theorem differentiable_lineVal (M : ℂ) (n : ℕ) :
    Differentiable ℂ fun m : Fin 5 → Fin 4 → ℂ => lineVal M m n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    simp only [lineVal, List.getD_cons_succ, List.getD_cons_zero, sqAt, dotC, vecAt]
    fun_prop
  | n + 13 => simp [lineVal]

theorem differentiable_poly (M : ℝ) (P : MvPolynomial (Fin 15) ℝ) :
    Differentiable ℂ fun m : Fin 5 → Fin 4 → ℂ => P.aeval ((formU M).lineAt (gramC m)) := by
  have h := differentiable_lineAt M
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  fun_prop

private theorem prod_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℕ → E → ℂ}
    {x : E} (h : ∀ n, DifferentiableAt ℂ (f n) x) (d : List ℕ) :
    DifferentiableAt ℂ (fun y => (d.map fun n => f n y).prod) x := by
  induction d with
  | nil => simp
  | cons n d ih =>
    have h1 := h n
    simp only [List.map_cons, List.prod_cons]
    fun_prop

private theorem sum_diff {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : α → E → ℂ}
    {x : E} (h : ∀ n, DifferentiableAt ℂ (f n) x) (d : List α) :
    DifferentiableAt ℂ (fun y => (d.map fun n => f n y).sum) x := by
  induction d with
  | nil => simp
  | cons n d ih =>
    have h1 := h n
    simp only [List.map_cons, List.sum_cons]
    fun_prop

/-- **The products depend holomorphically** on one variable, if no line vanishes. -/
theorem differentiableAt_sumV (M : ℝ) {f : ℂ → Fin 5 → Fin 4 → ℂ} (hf : Differentiable ℂ f)
    (h4 : ∀ z, f z 4 = restE 1) {z : ℂ} (h : ∀ n, lineVal M (f z) n ≠ 0) (L : List Term) :
    DifferentiableAt ℂ (fun z => sumV M (f z) L) z := by
  refine sum_diff (f := fun τ z => fracV M (f z) τ) (fun τ => ?_) _
  simp only [fracV_eq M (h4 _)]
  exact (((differentiable_poly M _).comp hf) z).fun_mul (prod_diff
    (fun n => (((differentiable_lineVal M n).comp hf) z).fun_inv (h n)) _)

private theorem prod_meas {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℂ}
    (h : ∀ n, Measurable (f n)) (d : List ℕ) : Measurable fun y => (d.map fun n => f n y).prod := by
  induction d with
  | nil => simp
  | cons n d ih =>
    have h1 := h n
    simp only [List.map_cons, List.prod_cons]
    fun_prop

private theorem sum_meas {α β : Type*} [MeasurableSpace α] {f : β → α → ℂ}
    (h : ∀ n, Measurable (f n)) (d : List β) : Measurable fun y => (d.map fun n => f n y).sum := by
  induction d with
  | nil => simp
  | cons n d ih =>
    have h1 := h n
    simp only [List.map_cons, List.sum_cons]
    fun_prop

theorem measurable_lineVal {α : Type*} [MeasurableSpace α] (M : ℂ) {f : α → Fin 5 → Fin 4 → ℂ}
    (hf : Measurable f) (n : ℕ) : Measurable fun x => lineVal M (f x) n :=
  (differentiable_lineVal M n).continuous.measurable.comp hf

theorem measurable_fracV {α : Type*} [MeasurableSpace α] (M : ℝ) {f : α → Fin 5 → Fin 4 → ℂ}
    (hf : Measurable f) (h4 : ∀ x, f x 4 = restE 1) (τ : List (Factor Mom) × Term) :
    Measurable fun x => fracV M (f x) τ := by
  simp only [fracV_eq M (h4 _)]
  exact ((differentiable_poly M _).continuous.measurable.comp hf).mul
    (prod_meas (fun n => (measurable_lineVal M hf n).inv) _)

theorem measurable_sumV {α : Type*} [MeasurableSpace α] (M : ℝ) {f : α → Fin 5 → Fin 4 → ℂ}
    (hf : Measurable f) (h4 : ∀ x, f x 4 = restE 1) (L : List Term) :
    Measurable fun x => sumV M (f x) L := sum_meas (fun τ => measurable_fracV M hf h4 τ) _

/-- The momenta as functions of one variable. -/
theorem differentiable_moms {q₁ q₃ l r : ℂ → Fin 4 → ℂ} (h₁ : Differentiable ℂ q₁)
    (h₃ : Differentiable ℂ q₃) (hl : Differentiable ℂ l) (hr : Differentiable ℂ r) :
    Differentiable ℂ fun z => moms (q₁ z) (q₃ z) (l z) (r z) := by
  refine differentiable_pi.2 fun a => ?_
  fin_cases a
  · exact h₁
  · exact h₃
  · exact hl
  · exact hr
  · exact differentiable_const _

theorem measurable_moms {α : Type*} [MeasurableSpace α] {q₁ q₃ l r : α → Fin 4 → ℂ}
    (h₁ : Measurable q₁) (h₃ : Measurable q₃) (hl : Measurable l) (hr : Measurable r) :
    Measurable fun z => moms (q₁ z) (q₃ z) (l z) (r z) := by
  refine measurable_pi_iff.2 fun a => ?_
  fin_cases a
  · exact h₁
  · exact h₃
  · exact hl
  · exact hr
  · exact measurable_const

theorem differentiable_energy {f : ℂ → ℂ} (hf : Differentiable ℂ f) (p : Fin 3 → ℝ) :
    Differentiable ℂ fun z => energy (f z) p := by
  refine differentiable_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ
  · exact hf
  · exact differentiable_const _

theorem measurable_up {α : Type*} [MeasurableSpace α] {h : α → ℝ} {k : α → E4} (hh : Measurable h)
    (hk : Measurable k) : Measurable fun x => up (h x) (k x) := by
  refine measurable_pi_iff.2 fun μ => ?_
  have := (measurable_pi_apply μ).comp hk
  simp only [Function.comp_def] at this
  unfold up
  split_ifs <;> fun_prop

theorem measurable_castE' {α : Type*} [MeasurableSpace α] {k : α → E4} (hk : Measurable k) :
    Measurable fun x => castE (k x) := by
  simpa only [up_zero] using measurable_up (measurable_const (a := (0 : ℝ))) hk

end QED.FourLoop.LoopC

end
