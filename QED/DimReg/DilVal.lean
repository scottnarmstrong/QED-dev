/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Values of divergent integrals from finite dilations

On the orthant `(0, ∞) ^ ι` let `(T_{μ,t} g) x = t ^ |μ| g (t ^ μ x)`. These operators commute and
preserve integrals. If `∏ⱼ (T_{μⱼ,tⱼ} - cⱼ) g` is integrable for finitely many `(μⱼ, tⱼ, cⱼ)` with
`cⱼ ≠ 1`, then its integral divided by `∏ⱼ (1 - cⱼ)` depends only on `g`. The relation `HasVal g v`
says that this number is `v`.

* `HasVal.unique`: the value is unique; `HasVal.of_integrableOn`: it extends the integral.
* `sum_val_eq_integral`: if a linear combination of functions with values is integrable, its
  integral is the same combination of the values.
* `HasVal.comp_equiv`, `HasVal.prod`, `HasVal.proj`: renaming, products and partial integration.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.DimReg.DilVal

variable {ι κ : Type*}

/-- The open orthant. For `ι = Fin N` this is `posOrthant N`. -/
def orth (ι : Type*) : Set (ι → ℝ) := univ.pi fun _ => Ioi 0

theorem mem_orth {x : ι → ℝ} : x ∈ orth ι ↔ ∀ i, 0 < x i := by simp [orth]

variable [Fintype ι] [Fintype κ]

theorem measurableSet_orth : MeasurableSet (orth ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- The dilation `(T_{μ,t} g) x = t ^ |μ| g (t ^ μ x)`. -/
noncomputable def dil (μ : ι → ℤ) (t : ℝ) (g : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun x => (t : ℂ) ^ (∑ i, μ i) * g fun i => t ^ μ i * x i

/-- The data `(μ, t, c)` of the operator `T_{μ,t} - c`, with `0 < t` and `c ≠ 1`. -/
structure Dil (ι : Type*) where
  /-- The weights. -/
  μ : ι → ℤ
  /-- The scale. -/
  t : ℝ
  /-- The number to subtract. -/
  c : ℂ
  pos : 0 < t
  ne_one : c ≠ 1

/-- The product of the operators `T_{μ,t} - c` of a list, applied to `g`. -/
noncomputable def app : List (Dil ι) → ((ι → ℝ) → ℂ) → (ι → ℝ) → ℂ
  | [], g => g
  | p :: A, g => fun x => dil p.μ p.t (app A g) x - p.c * app A g x

/-- The product of the numbers `1 - c` of a list. -/
noncomputable def fac (A : List (Dil ι)) : ℂ := (A.map fun p => 1 - p.c).prod

/-- **`v` is the value of `g`**: some finite product of operators `T_{μ,t} - c` with `c ≠ 1` makes
`g` integrable, with integral `v ∏ (1 - c)`. -/
def HasVal (g : (ι → ℝ) → ℂ) (v : ℂ) : Prop :=
  ∃ A : List (Dil ι), IntegrableOn (app A g) (orth ι) ∧ ∫ x in orth ι, app A g x = fac A * v

/-! ### Dilations and integrals -/

omit [Fintype ι] in
theorem scale_mem_orth (μ : ι → ℤ) {t : ℝ} (ht : 0 < t) {x : ι → ℝ} :
    (fun i => t ^ μ i * x i) ∈ orth ι ↔ x ∈ orth ι := by
  simp only [mem_orth, mul_pos_iff_of_pos_left (zpow_pos ht _)]

/-- The coordinatewise dilation, as a measurable equivalence. -/
noncomputable def scaleEquiv (μ : ι → ℤ) {t : ℝ} (ht : 0 < t) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrRight fun i =>
    (Homeomorph.mulLeft₀ (t ^ μ i) (zpow_pos ht _).ne').toMeasurableEquiv

omit [Fintype ι] in
theorem scaleEquiv_apply (μ : ι → ℤ) {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    scaleEquiv μ ht x = fun i => t ^ μ i * x i := rfl

theorem prod_zpow_eq {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (μ : ι → ℤ) :
    ∏ i, t ^ μ i = t ^ ∑ i, μ i := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ ht, ih]

theorem smul_map_scale (μ : ι → ℤ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ ∑ i, μ i) • (volume.restrict (orth ι)).map (scaleEquiv μ ht) =
      volume.restrict (orth ι) := by
  classical
  have hdet : (Matrix.diagonal fun i => t ^ μ i).det = t ^ ∑ i, μ i := by
    rw [Matrix.det_diagonal, prod_zpow_eq ht.ne']
  have h := Real.smul_map_diagonal_volume_pi (D := fun i => t ^ μ i)
    (by rw [hdet]; exact (zpow_pos ht _).ne')
  rw [hdet, abs_of_pos (zpow_pos ht _)] at h
  have he : (Matrix.toLin' (Matrix.diagonal fun i => t ^ μ i) : (ι → ℝ) → ι → ℝ) =
      scaleEquiv μ ht := by
    funext x i
    simp [Matrix.mulVec_diagonal, scaleEquiv_apply]
  rw [he] at h
  have hpre : scaleEquiv μ ht ⁻¹' orth ι = orth ι := by
    ext x
    rw [mem_preimage, scaleEquiv_apply, scale_mem_orth μ ht]
  conv_rhs => rw [← h]
  rw [Measure.restrict_smul, Measure.restrict_map (scaleEquiv μ ht).measurable measurableSet_orth,
    hpre]

theorem lintegral_dil (μ : ι → ℤ) {t : ℝ} (ht : 0 < t) (f : (ι → ℝ) → ENNReal) :
    ENNReal.ofReal (t ^ ∑ i, μ i) * ∫⁻ x in orth ι, f (fun i => t ^ μ i * x i) =
      ∫⁻ x in orth ι, f x := by
  conv_rhs => rw [← smul_map_scale μ ht]
  rw [lintegral_smul_measure, lintegral_map_equiv]
  rfl

theorem integrableOn_dil (μ : ι → ℤ) {t : ℝ} (ht : 0 < t) {g : (ι → ℝ) → ℂ}
    (h : IntegrableOn g (orth ι)) : IntegrableOn (dil μ t g) (orth ι) := by
  rw [IntegrableOn, ← smul_map_scale μ ht, integrable_smul_measure
    (ENNReal.ofReal_pos.2 (zpow_pos ht _)).ne' ENNReal.ofReal_ne_top, integrable_map_equiv] at h
  exact Integrable.const_mul h _

theorem integral_dil (μ : ι → ℤ) {t : ℝ} (ht : 0 < t) (g : (ι → ℝ) → ℂ) :
    ∫ x in orth ι, dil μ t g x = ∫ x in orth ι, g x := by
  conv_rhs => rw [← smul_map_scale μ ht]
  rw [integral_smul_measure, integral_map_equiv, ENNReal.toReal_ofReal (zpow_pos ht _).le]
  simp only [dil, integral_const_mul, scaleEquiv_apply, Complex.real_smul]
  push_cast
  rfl

/-! ### The algebra of the operators -/

theorem dil_comm (μ ν : ι → ℤ) (t s : ℝ) (g : (ι → ℝ) → ℂ) :
    dil μ t (dil ν s g) = dil ν s (dil μ t g) := by
  funext x
  simp only [dil, mul_left_comm]

theorem dil_app (μ : ι → ℤ) (t : ℝ) (A : List (Dil ι)) (g : (ι → ℝ) → ℂ) :
    dil μ t (app A g) = app A (dil μ t g) := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    funext x
    have h := congrFun (dil_comm μ p.μ t p.t (app A g)) x
    simp only [app, ← ih]
    rw [← h]
    simp only [dil]
    ring

theorem app_append (A B : List (Dil ι)) (g : (ι → ℝ) → ℂ) :
    app (A ++ B) g = app A (app B g) := by
  induction A with
  | nil => rfl
  | cons p A ih => simp only [List.cons_append, app, ih]

theorem app_add (A : List (Dil ι)) (g h : (ι → ℝ) → ℂ) :
    app A (fun x => g x + h x) = fun x => app A g x + app A h x := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    funext x
    simp only [app, ih, dil]
    ring

theorem app_const_mul (A : List (Dil ι)) (c : ℂ) (g : (ι → ℝ) → ℂ) :
    app A (fun x => c * g x) = fun x => c * app A g x := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    funext x
    simp only [app, ih, dil]
    ring

theorem app_comm (A B : List (Dil ι)) (g : (ι → ℝ) → ℂ) : app A (app B g) = app B (app A g) := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    have h : app B (fun x => dil p.μ p.t (app A g) x + -p.c * app A g x) = _ := app_add B _ _
    rw [app_const_mul] at h
    simp only [app, ih, dil_app, sub_eq_add_neg, ← neg_mul]
    rw [← dil_app, h, dil_app]

theorem app_congr (A : List (Dil ι)) {g g' : (ι → ℝ) → ℂ} (h : ∀ x ∈ orth ι, g x = g' x) :
    ∀ x ∈ orth ι, app A g x = app A g' x := by
  induction A with
  | nil => exact h
  | cons p A ih =>
    intro x hx
    simp only [app, dil, ih x hx, ih _ ((scale_mem_orth p.μ p.pos).2 hx)]

theorem continuousOn_dil (μ : ι → ℤ) {t : ℝ} (ht : 0 < t) {g : (ι → ℝ) → ℂ}
    (h : ContinuousOn g (orth ι)) : ContinuousOn (dil μ t g) (orth ι) :=
  continuousOn_const.mul (h.comp (by fun_prop) fun _ hx => (scale_mem_orth μ ht).2 hx)

theorem continuousOn_app (A : List (Dil ι)) {g : (ι → ℝ) → ℂ} (h : ContinuousOn g (orth ι)) :
    ContinuousOn (app A g) (orth ι) := by
  induction A with
  | nil => exact h
  | cons p A ih => exact (continuousOn_dil p.μ p.pos ih).sub (continuousOn_const.mul ih)

omit [Fintype ι] in
theorem fac_ne_zero (A : List (Dil ι)) : fac A ≠ 0 := by
  simp only [fac, ne_eq, List.prod_eq_zero_iff, List.mem_map, not_exists, not_and, sub_eq_zero]
  exact fun p _ h => p.ne_one h.symm

omit [Fintype ι] in
theorem fac_append (A B : List (Dil ι)) : fac (A ++ B) = fac A * fac B := by simp [fac]

/-- The operators preserve integrability and multiply the integral by `fac A`. -/
theorem integrableOn_app (A : List (Dil ι)) {g : (ι → ℝ) → ℂ} (h : IntegrableOn g (orth ι)) :
    IntegrableOn (app A g) (orth ι) ∧ ∫ x in orth ι, app A g x = fac A * ∫ x in orth ι, g x := by
  induction A with
  | nil => exact ⟨h, by simp [app, fac]⟩
  | cons p A ih =>
    have h1 := integrableOn_dil p.μ p.pos ih.1
    refine ⟨Integrable.sub h1 (Integrable.const_mul ih.1 _), ?_⟩
    simp only [app]
    rw [integral_sub h1 (Integrable.const_mul ih.1 _), integral_dil _ p.pos, integral_const_mul,
      ih.2]
    simp only [fac, List.map_cons, List.prod_cons]
    ring

/-! ### The value -/

namespace HasVal

variable {g g' : (ι → ℝ) → ℂ} {v v' : ℂ}

/-- **The value is unique.** -/
theorem unique (h : HasVal g v) (h' : HasVal g v') : v = v' := by
  obtain ⟨A, hA, hv⟩ := h
  obtain ⟨B, hB, hv'⟩ := h'
  have h1 := (integrableOn_app B hA).2
  have h2 := (integrableOn_app A hB).2
  rw [app_comm, h2, hv, hv'] at h1
  refine mul_left_cancel₀ (mul_ne_zero (fac_ne_zero A) (fac_ne_zero B)) ?_
  linear_combination -h1

theorem of_integrableOn (h : IntegrableOn g (orth ι)) : HasVal g (∫ x in orth ι, g x) :=
  ⟨[], h, by simp [app, fac]⟩

theorem congr (h : HasVal g v) (e : ∀ x ∈ orth ι, g x = g' x) : HasVal g' v := by
  obtain ⟨A, hA, hv⟩ := h
  exact ⟨A, hA.congr_fun (app_congr A e) measurableSet_orth,
    (setIntegral_congr_fun measurableSet_orth (app_congr A e)).symm.trans hv⟩

/-- The operator list of a value may be enlarged. -/
theorem append_left {A : List (Dil ι)} (B : List (Dil ι)) (hA : IntegrableOn (app A g) (orth ι))
    (hv : ∫ x in orth ι, app A g x = fac A * v) :
    IntegrableOn (app (B ++ A) g) (orth ι) ∧
      ∫ x in orth ι, app (B ++ A) g x = fac (B ++ A) * v := by
  have h := integrableOn_app B hA
  rw [app_append, fac_append]
  exact ⟨h.1, by rw [h.2, hv, mul_assoc]⟩

theorem add (h : HasVal g v) (h' : HasVal g' v') :
    HasVal (fun x => g x + g' x) (v + v') := by
  obtain ⟨A, hA, hv⟩ := h
  obtain ⟨B, hB, hv'⟩ := h'
  have h1 := append_left B hA hv
  have h2 := append_left A hB hv'
  rw [app_append, app_comm, ← app_append, fac_append, mul_comm (fac B), ← fac_append] at h1
  refine ⟨A ++ B, ?_, ?_⟩
  · rw [app_add]
    exact Integrable.add h1.1 h2.1
  · rw [app_add, integral_add h1.1 h2.1, h1.2, h2.2, mul_add]

theorem const_mul (c : ℂ) (h : HasVal g v) : HasVal (fun x => c * g x) (c * v) := by
  obtain ⟨A, hA, hv⟩ := h
  refine ⟨A, ?_, ?_⟩
  · rw [app_const_mul]
    exact Integrable.const_mul hA c
  · rw [app_const_mul, integral_const_mul, hv, mul_left_comm]

theorem zero : HasVal (fun _ : ι → ℝ => 0) 0 := by
  simpa using of_integrableOn (ι := ι) (g := fun _ => 0) integrableOn_zero

/-- One operator can be moved from the function to the list. -/
theorem of_sub_dil (p : Dil ι) (h : HasVal (app [p] g) v) : HasVal g (v / (1 - p.c)) := by
  obtain ⟨A, hA, hv⟩ := h
  have hp : 1 - p.c ≠ 0 := sub_ne_zero.2 p.ne_one.symm
  refine ⟨A ++ [p], by rwa [app_append], ?_⟩
  rw [app_append, hv, fac_append, mul_assoc]
  simp [fac, mul_div_cancel₀ _ hp]

theorem finset_sum {β : Type*} (s : Finset β) {ρ : β → (ι → ℝ) → ℂ} {w : β → ℂ}
    (h : ∀ k ∈ s, HasVal (ρ k) (w k)) :
    HasVal (fun x => ∑ k ∈ s, ρ k x) (∑ k ∈ s, w k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem list_sum {β : Type*} (l : List β) {ρ : β → (ι → ℝ) → ℂ} {w : β → ℂ}
    (h : ∀ k ∈ l, HasVal (ρ k) (w k)) :
    HasVal (fun x => (l.map fun k => ρ k x).sum) (l.map w).sum := by
  induction l with
  | nil => simpa using zero
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun k hk => h k (List.mem_cons_of_mem a hk))

end HasVal

/-- **The lemma for bare densities.** If a linear combination of functions with values is
integrable, its integral is the combination of the values. -/
theorem sum_val_eq_integral {β : Type*} {s : Finset β} {ρ : β → (ι → ℝ) → ℂ} {v c : β → ℂ}
    (h : ∀ k ∈ s, HasVal (ρ k) (v k))
    (hL : IntegrableOn (fun a => ∑ k ∈ s, c k * ρ k a) (orth ι)) :
    ∑ k ∈ s, c k * v k = ∫ a in orth ι, ∑ k ∈ s, c k * ρ k a :=
  (HasVal.finset_sum s fun k hk => (h k hk).const_mul (c k)).unique (.of_integrableOn hL)

/-! ### Renaming, products and partial integration -/

section Sum

variable {P Q E : Type*} [Fintype P] [Fintype Q] [Fintype E]

namespace HasVal

theorem comp_equiv (e : ι ≃ κ) {g : (ι → ℝ) → ℂ} {v : ℂ} (h : HasVal g v) :
    HasVal (fun y : κ → ℝ => g (y ∘ e)) v := by
  obtain ⟨A, hA, hv⟩ := h
  let f : Dil ι → Dil κ := fun p => ⟨p.μ ∘ e.symm, p.t, p.c, p.pos, p.ne_one⟩
  have happ : ∀ A : List (Dil ι),
      app (A.map f) (fun y : κ → ℝ => g (y ∘ e)) = fun y => app A g (y ∘ e) := fun A => by
    induction A with
    | nil => rfl
    | cons p A ih =>
      funext y
      simp only [List.map_cons, app, ih, dil]
      simp only [f, Function.comp_def, Equiv.symm_apply_apply, Equiv.sum_comp e.symm p.μ]
  have hm := (volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e).symm
  have hs : (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e).symm ⁻¹' orth ι = orth κ := by
    ext y
    rw [mem_preimage, mem_orth, mem_orth]
    exact e.forall_congr_right (q := fun j => 0 < y j)
  have hm' := hm.restrict_preimage_emb (MeasurableEquiv.measurableEmbedding _) (orth ι)
  rw [hs] at hm'
  refine ⟨A.map f, ?_, ?_⟩
  · rw [happ]
    exact (hm'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hA
  · rw [happ, show fac (A.map f) = fac A by simp [fac, f, Function.comp_def], ← hv]
    exact hm'.integral_comp (MeasurableEquiv.measurableEmbedding _) (app A g)

end HasVal

theorem measurePreserving_sum : MeasurePreserving
    (MeasurableEquiv.sumPiEquivProdPi fun _ : P ⊕ E => ℝ).symm
    ((volume.restrict (orth P)).prod (volume.restrict (orth E)))
    (volume.restrict (orth (P ⊕ E))) := by
  have h := (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : P ⊕ E => ℝ
    ).restrict_preimage_emb (MeasurableEquiv.measurableEmbedding _) (orth (P ⊕ E))
  have hs : (MeasurableEquiv.sumPiEquivProdPi fun _ : P ⊕ E => ℝ).symm ⁻¹' orth (P ⊕ E) =
      orth P ×ˢ orth E := by
    ext p
    simp only [mem_preimage, mem_orth, mem_prod, Sum.forall]
    rfl
  rwa [hs, Measure.volume_eq_prod, ← Measure.prod_restrict] at h

omit [Fintype P] [Fintype E] in
theorem sumPiEquivProdPi_symm_apply (p : (P → ℝ) × (E → ℝ)) :
    (MeasurableEquiv.sumPiEquivProdPi fun _ : P ⊕ E => ℝ).symm p = Sum.elim p.1 p.2 := by
  funext i
  cases i <;> rfl

theorem integrableOn_sum {f : (P ⊕ E → ℝ) → ℂ} : IntegrableOn f (orth (P ⊕ E)) ↔
    Integrable (fun p : (P → ℝ) × (E → ℝ) => f (Sum.elim p.1 p.2))
      ((volume.restrict (orth P)).prod (volume.restrict (orth E))) := by
  simp only [← sumPiEquivProdPi_symm_apply]
  exact (measurePreserving_sum.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).symm

theorem integral_sum (f : (P ⊕ E → ℝ) → ℂ) : ∫ x in orth (P ⊕ E), f x =
    ∫ p, f (Sum.elim p.1 p.2) ∂(volume.restrict (orth P)).prod (volume.restrict (orth E)) := by
  simp only [← sumPiEquivProdPi_symm_apply]
  exact (measurePreserving_sum.integral_comp (MeasurableEquiv.measurableEmbedding _) f).symm

/-- The operators on the partial integral. -/
theorem app_proj {g : (P ⊕ E → ℝ) → ℂ}
    (hi : ∀ a ∈ orth P, IntegrableOn (fun y => g (Sum.elim a y)) (orth E))
    (A : List (Dil (P ⊕ E))) : ∀ a ∈ orth P,
      IntegrableOn (fun y => app A g (Sum.elim a y)) (orth E) ∧
        app (A.map fun p => ⟨p.μ ∘ Sum.inl, p.t, p.c, p.pos, p.ne_one⟩)
          (fun a => ∫ y in orth E, g (Sum.elim a y)) a =
            ∫ y in orth E, app A g (Sum.elim a y) := by
  induction A with
  | nil => exact fun a ha => ⟨hi a ha, rfl⟩
  | cons p A ih =>
    intro a ha
    obtain ⟨h1, h1'⟩ := ih a ha
    obtain ⟨h2, h2'⟩ := ih _ ((scale_mem_orth (p.μ ∘ Sum.inl) p.pos).2 ha)
    have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.pos.ne'
    have he : ∀ y : E → ℝ, dil p.μ p.t (app A g) (Sum.elim a y) =
        (p.t : ℂ) ^ (∑ i, p.μ (Sum.inl i)) * dil (p.μ ∘ Sum.inr) p.t (fun y => app A g
          (Sum.elim (fun i => p.t ^ (p.μ ∘ Sum.inl) i * a i) y)) y := fun y => by
      simp only [dil, Fintype.sum_sum_type, zpow_add₀ ht, mul_assoc, Function.comp_apply]
      congr 3
      funext i
      cases i <;> rfl
    have h3 := Integrable.const_mul (integrableOn_dil (p.μ ∘ Sum.inr) p.pos h2)
      ((p.t : ℂ) ^ (∑ i, p.μ (Sum.inl i)))
    have h4 := Integrable.const_mul h1 p.c
    simp only [app, he, List.map_cons]
    refine ⟨Integrable.sub h3 h4, ?_⟩
    rw [integral_sub h3 h4, integral_const_mul, integral_const_mul, integral_dil _ p.pos, ← h1',
      ← h2']
    simp only [dil, Function.comp_apply]

namespace HasVal

/-- **Partial integration** keeps the value. -/
theorem proj {g : (P ⊕ E → ℝ) → ℂ} {v : ℂ} (h : HasVal g v)
    (hi : ∀ a ∈ orth P, IntegrableOn (fun y => g (Sum.elim a y)) (orth E)) :
    HasVal (fun a => ∫ y in orth E, g (Sum.elim a y)) v := by
  obtain ⟨A, hA, hv⟩ := h
  rw [integrableOn_sum] at hA
  rw [integral_sum, integral_prod _ hA] at hv
  refine ⟨A.map fun p => ⟨p.μ ∘ Sum.inl, p.t, p.c, p.pos, p.ne_one⟩, ?_, ?_⟩
  · exact IntegrableOn.congr_fun hA.integral_prod_left
      (fun a ha => (app_proj hi A a ha).2.symm) measurableSet_orth
  · rw [setIntegral_congr_fun measurableSet_orth fun a ha => (app_proj hi A a ha).2, hv]
    simp [fac, Function.comp_def]

/-- **The value of a product** in separate variables. -/
theorem prod {f : (P → ℝ) → ℂ} {g : (Q → ℝ) → ℂ} {v w : ℂ} (h : HasVal f v) (h' : HasVal g w) :
    HasVal (fun x : P ⊕ Q → ℝ => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) (v * w) := by
  obtain ⟨A, hA, hv⟩ := h
  obtain ⟨B, hB, hw⟩ := h'
  let l : Dil P → Dil (P ⊕ Q) := fun p => ⟨Sum.elim p.μ 0, p.t, p.c, p.pos, p.ne_one⟩
  let r : Dil Q → Dil (P ⊕ Q) := fun p => ⟨Sum.elim 0 p.μ, p.t, p.c, p.pos, p.ne_one⟩
  have hr : ∀ B : List (Dil Q), app (B.map r)
      (fun x : P ⊕ Q → ℝ => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) =
        fun x => f (x ∘ Sum.inl) * app B g (x ∘ Sum.inr) := fun B => by
    induction B with
    | nil => rfl
    | cons p B ih =>
      funext x
      simp only [List.map_cons, app, ih, dil]
      simp only [r, Function.comp_def, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero, zpow_zero, one_mul,
        zero_add]
      ring
  have hl : ∀ (h : (Q → ℝ) → ℂ) (A : List (Dil P)), app (A.map l)
      (fun x : P ⊕ Q → ℝ => f (x ∘ Sum.inl) * h (x ∘ Sum.inr)) =
        fun x => app A f (x ∘ Sum.inl) * h (x ∘ Sum.inr) := fun h A => by
    induction A with
    | nil => rfl
    | cons p A ih =>
      funext x
      simp only [List.map_cons, app, ih, dil]
      simp only [l, Function.comp_def, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero, zpow_zero, one_mul,
        add_zero]
      ring
  have hfac : fac (A.map l ++ B.map r) = fac A * fac B := by
    rw [fac_append]
    simp [fac, l, r, Function.comp_def]
  refine ⟨A.map l ++ B.map r, ?_, ?_⟩ <;> rw [app_append, hr, hl]
  · exact integrableOn_sum.2 (Integrable.mul_prod hA hB)
  · rw [integral_sum, hfac]
    exact (integral_prod_mul (app A f) (app B g)).trans (by rw [hv, hw]; ring)

end HasVal

end Sum

end QED.DimReg.DilVal
