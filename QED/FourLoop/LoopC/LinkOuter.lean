/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkShift
public import QED.FourLoop.LoopC.InnerMean

/-!
# Group IV(c): the outer energies on the path

At fixed spatial parts of `q₁`, `q₃` the integrand is a function of the two energies, of the loop
momentum and of the inner photon.

* `integrable_fibre`: it is integrable, also at moved energies;
* `move_outer`: **both outer energies can be moved together**.
-/

@[expose] public section

open Matrix MeasureTheory Complex Filter Topology Set
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.LoopC

/-! ### Integrable majorants -/

@[fun_prop] theorem measurable_sqE' : Measurable (sqE : E4 → ℝ) := by unfold sqE; fun_prop

@[fun_prop] theorem measurable_pole : Measurable pole := by
  have h : Measurable fun k : E4 => shellAt (castE k) := by
    unfold shellAt dotC castE; fun_prop
  unfold pole; fun_prop

@[fun_prop] theorem measurable_fall : Measurable fall := by unfold fall; fun_prop

theorem integrable_fall : Integrable fall := by
  have h := integrable_one_add_norm (E := E4) (μ := volume) (r := 5) (by norm_num)
  refine h.congr (.of_forall fun k => ?_)
  have h0 : (0 : ℝ) ≤ 1 + ‖k‖ := by positivity
  simp only [fall]
  rw [Real.rpow_neg h0, inv_pow]
  norm_cast

/-- The square of the inverse line under a Gaussian function. -/
noncomputable def poleG (k : E4) : ℝ := Real.exp (-sqE k) * pole k

theorem integrable_poleG : Integrable poleG := by
  refine (square_mean one_pos).1.norm.congr (.of_forall fun k => ?_)
  have e : shellLine k = shellAt (castE k) := by
    rw [shellLine, shellAt, dotC_castE]; rfl
  simp only [e, one_mul, poleG, pole, norm_mul, norm_pow, norm_inv, norm_real, Real.norm_eq_abs,
    Real.abs_exp]

theorem pole_le (k : E4) : pole k ≤ 1 + Real.exp 1 * poleG k := by
  have h0 := pole_nonneg k
  have h1 := sqE_le_shell le_rfl zero_le_one k
  rw [up_zero] at h1
  rcases le_total 1 (sqE k) with h | h
  · have : pole k ≤ 1 := by
      rw [pole]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (h.trans h1))
    have : 0 ≤ Real.exp 1 * poleG k := by unfold poleG; positivity
    linarith
  · have : 1 * pole k ≤ Real.exp 1 * poleG k := by
      rw [poleG, ← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.one_le_exp (by linarith)) h0
    linarith

theorem integrable_lorentz {a : ℝ} (ha : 0 < a) : Integrable fun x : ℝ => (x ^ 2 + a)⁻¹ := by
  refine (integrable_inv_one_add_sq.const_mul (1 + 1 / a)).mono' (by fun_prop)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + 1 / a) * (x ^ 2 + a) = x ^ 2 + a + x ^ 2 / a + 1 := by field_simp; ring
  rw [this]
  have : 0 ≤ x ^ 2 / a := by positivity
  linarith

/-- A product with moved arguments. -/
theorem integrable_moved {X : Type*} [MeasureSpace X] [SFinite (volume : Measure X)] {f : X → ℝ}
    (hf : Integrable f) {g₁ g₂ : E4 → ℝ} (h₁ : Integrable g₁) (h₂ : Integrable g₂) {u v : X → E4}
    (hu : Measurable u) (hv : Measurable v) : Integrable fun y : X × (E4 × E4) =>
      f y.1 * (g₁ (y.2.1 + u y.1) * g₂ (y.2.2 + v y.1)) := by
  have hT : MeasurePreserving fun y : X × (E4 × E4) => (y.1, y.2 + (u y.1, v y.1)) :=
    (MeasurePreserving.id (volume : Measure X)).skew_product (g := fun x y => y + (u x, v x))
      (by fun_prop) (.of_forall fun x => ((measurePreserving_add_right (volume : Measure E4)
        (u x)).prod (measurePreserving_add_right (volume : Measure E4) (v x))).map_eq)
  exact hT.integrable_comp_of_integrable (hf.mul_prod (h₁.mul_prod h₂))

/-- **The majorant** of the integrand on a fibre. -/
theorem integrable_majorant {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (p₁ p₃ : Fin 3 → ℝ) :
    Integrable fun y : (ℝ × ℝ) × (E4 × E4) =>
      ((y.1.1 ^ 2 + a)⁻¹ * (y.1.2 ^ 2 + a)⁻¹) *
        ((fall y.2.1 + fall (y.2.1 + consE y.1.1 p₁) + fall (y.2.1 + consE y.1.2 p₃)) *
          (Real.exp (-(s * sqE y.2.2)) * (1 + pole y.2.2 + pole (consE y.1.1 p₁ + y.2.2) +
            pole (consE y.1.2 p₃ + y.2.2)))) := by
  have hf : Integrable fun x : ℝ × ℝ => (x.1 ^ 2 + a)⁻¹ * (x.2 ^ 2 + a)⁻¹ :=
    (integrable_lorentz ha).mul_prod (integrable_lorentz ha)
  have hg : Integrable fun r : E4 => Real.exp (-(s * sqE r)) := by
    have := (integral_gauss hs).1.norm
    simpa only [norm_real, Real.norm_eq_abs, Real.abs_exp] using this
  have m0 : Measurable fun _ : ℝ × ℝ => (0 : E4) := measurable_const
  have m1 : Measurable fun x : ℝ × ℝ => consE x.1 p₁ :=
    measurable_consE.comp (measurable_fst.prodMk measurable_const)
  have m3 : Measurable fun x : ℝ × ℝ => consE x.2 p₃ :=
    measurable_consE.comp (measurable_snd.prodMk measurable_const)
  have key {u : ℝ × ℝ → E4} (hu : Measurable u) :
      Integrable fun y : (ℝ × ℝ) × (E4 × E4) => ((y.1.1 ^ 2 + a)⁻¹ * (y.1.2 ^ 2 + a)⁻¹) *
        (fall (y.2.1 + u y.1) * (4 * Real.exp (-(s * sqE y.2.2)) + Real.exp 1 *
          (poleG y.2.2 + poleG (y.2.2 + consE y.1.1 p₁) + poleG (y.2.2 + consE y.1.2 p₃)))) := by
    have i0 := (integrable_moved hf integrable_fall hg hu m0).const_mul 4
    have i1 := (integrable_moved hf integrable_fall integrable_poleG hu m0).const_mul (Real.exp 1)
    have i2 := (integrable_moved hf integrable_fall integrable_poleG hu m1).const_mul (Real.exp 1)
    have i3 := (integrable_moved hf integrable_fall integrable_poleG hu m3).const_mul (Real.exp 1)
    refine (((i0.add i1).add i2).add i3).congr (.of_forall fun y => ?_)
    simp only [Pi.add_apply, add_zero]
    ring
  refine (((key m0).add (key m1)).add (key m3)).mono' ?_ (.of_forall fun y => ?_)
  · have n1 : Measurable fun y : (ℝ × ℝ) × (E4 × E4) => consE y.1.1 p₁ :=
      measurable_consE.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)
    have n3 : Measurable fun y : (ℝ × ℝ) × (E4 × E4) => consE y.1.2 p₃ :=
      measurable_consE.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · have f0 := fall_nonneg y.2.1
    have f1 := fall_nonneg (y.2.1 + consE y.1.1 p₁)
    have f3 := fall_nonneg (y.2.1 + consE y.1.2 p₃)
    have z0 := pole_nonneg y.2.2
    have z1 := pole_nonneg (consE y.1.1 p₁ + y.2.2)
    have z3 := pole_nonneg (consE y.1.2 p₃ + y.2.2)
    have b0 := pole_le y.2.2
    have b1 := pole_le (consE y.1.1 p₁ + y.2.2)
    have b3 := pole_le (consE y.1.2 p₃ + y.2.2)
    rw [add_comm (consE y.1.1 p₁)] at b1 z1 ⊢
    rw [add_comm (consE y.1.2 p₃)] at b3 z3 ⊢
    have g0 (k : E4) : 0 ≤ poleG k := by
      have := pole_nonneg k
      unfold poleG; positivity
    have e1 : Real.exp (-(s * sqE y.2.2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sqE_nonneg y.2.2
      nlinarith)
    have h : Real.exp (-(s * sqE y.2.2)) * (1 + pole y.2.2 + pole (y.2.2 + consE y.1.1 p₁) +
        pole (y.2.2 + consE y.1.2 p₃)) ≤ 4 * Real.exp (-(s * sqE y.2.2)) + Real.exp 1 *
          (poleG y.2.2 + poleG (y.2.2 + consE y.1.1 p₁) + poleG (y.2.2 + consE y.1.2 p₃)) := by
      set P := Real.exp 1 * (poleG y.2.2 + poleG (y.2.2 + consE y.1.1 p₁) +
        poleG (y.2.2 + consE y.1.2 p₃)) with hP
      have P0 : 0 ≤ P := by
        have := g0 y.2.2
        have := g0 (y.2.2 + consE y.1.1 p₁)
        have := g0 (y.2.2 + consE y.1.2 p₃)
        positivity
      calc _ ≤ Real.exp (-(s * sqE y.2.2)) * (4 + P) :=
            mul_le_mul_of_nonneg_left (by rw [hP]; linarith) (Real.exp_pos _).le
        _ = 4 * Real.exp (-(s * sqE y.2.2)) + Real.exp (-(s * sqE y.2.2)) * P := by ring
        _ ≤ _ := by nlinarith
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply, add_zero]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
      (by positivity)).trans (le_of_eq (by ring))

/-! ### The fibre -/

/-- The momenta of a fibre, with the outer energies moved by `h₁`, `h₃`. -/
noncomputable def fibM (p₁ p₃ : Fin 3 → ℝ) (h₁ h₃ : ℝ) (y : (ℝ × ℝ) × (E4 × E4)) :
    Fin 5 → Fin 4 → ℂ := moms (up h₁ (consE y.1.1 p₁)) (up h₃ (consE y.1.2 p₃)) (castE y.2.1)
      (castE y.2.2)

/-- The integrand on a fibre. -/
noncomputable def fibF (s M : ℝ) (p₁ p₃ : Fin 3 → ℝ) (h₁ h₃ : ℝ) (y : (ℝ × ℝ) × (E4 × E4)) : ℂ :=
  (Real.exp (-(s * sqE y.2.2)) : ℂ) * sumAll s M (fibM p₁ p₃ h₁ h₃ y)

/-- **The conditions on the shifts** of the outer energies. -/
structure Shifts (a : ℝ) (p₁ p₃ : Fin 3 → ℝ) (h₁ h₃ : ℝ) : Prop where
  pos : 0 < a
  pos₁ : 0 ≤ h₁
  pos₃ : 0 ≤ h₃
  le₁ : h₁ ≤ 1 / 2
  le₃ : h₃ ≤ 1 / 2
  one : a + h₁ ^ 2 ≤ nS p₁
  three : a + h₃ ^ 2 ≤ nS p₃
  two : a + (h₃ - h₁) ^ 2 ≤ nS (p₃ - p₁)

variable {s M a h₁ h₃ : ℝ} {p₁ p₃ : Fin 3 → ℝ}

theorem Shifts.apart (H : Shifts a p₁ p₃ h₁ h₃) (x₁ x₃ : ℝ) {r : E4} (n0 : 0 < nS (tl r))
    (n1 : 0 < nS (p₁ + tl r)) (n3 : 0 < nS (p₃ + tl r)) :
    Apart a (1 / 2) h₁ h₃ 0 (consE x₁ p₁) (consE x₃ p₃) r where
  pos₁ := H.pos₁
  pos₃ := H.pos₃
  posr := le_rfl
  le₁ := by linarith [H.le₁]
  le₃ := by linarith [H.le₃]
  one := H.one
  three := H.three
  two := H.two
  ner := by simpa using n0
  ne₁ := n1
  ne₃ := n3

/-- Almost every inner photon avoids the poles. -/
theorem ae_inner (p₁ p₃ : Fin 3 → ℝ) :
    ∀ᵐ r : E4, 0 < nS (tl r) ∧ 0 < nS (p₁ + tl r) ∧ 0 < nS (p₃ + tl r) := by
  filter_upwards [ae_spatial 0, ae_spatial (consE 0 p₁), ae_spatial (consE 0 p₃)] with r a b c
  rw [zero_add] at a
  exact ⟨a, b, c⟩

theorem measurable_fibM : Measurable (fibM p₁ p₃ h₁ h₃) := by
  have m1 : Measurable fun y : (ℝ × ℝ) × (E4 × E4) => consE y.1.1 p₁ :=
    measurable_consE.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)
  have m3 : Measurable fun y : (ℝ × ℝ) × (E4 × E4) => consE y.1.2 p₃ :=
    measurable_consE.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
  exact measurable_moms (measurable_up measurable_const m1) (measurable_up measurable_const m3)
    (measurable_castE' (measurable_fst.comp measurable_snd))
    (measurable_castE' (measurable_snd.comp measurable_snd))

private theorem comb_meas {α : Type*} [MeasurableSpace α] {e a b c d : α → ℂ} (he : Measurable e)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (t u v : ℂ) : Measurable fun x => e x * (a x * b x + t * (u * c x - v * d x)) := by fun_prop

private theorem comb_diff {a b c d : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℂ a z)
    (hb : DifferentiableAt ℂ b z) (hc : DifferentiableAt ℂ c z) (hd : DifferentiableAt ℂ d z)
    (t u v : ℂ) : DifferentiableAt ℂ (fun x => a x * b x + t * (u * c x - v * d x)) z := by
  fun_prop

theorem measurable_fibF : Measurable (fibF s M p₁ p₃ h₁ h₃) := by
  have m : Measurable (fibM p₁ p₃ h₁ h₃) := measurable_fibM
  have h2 (L) := measurable_sumV M m (fun _ => rfl) L
  have e : Measurable fun y : (ℝ × ℝ) × (E4 × E4) => (Real.exp (-(s * sqE y.2.2)) : ℂ) := by
    fun_prop
  exact comb_meas e (measurable_lineVal M m 3) (h2 (List.ofFn (chord rU))) (h2 [treeTerm []])
    (h2 (massTerms [])) _ _ _

/-- The bound on a fibre. -/
theorem fibF_le (hM : 1 / 2 < M) (s : ℝ) (ha : 0 < a) (p₁ p₃ : Fin 3 → ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (h₁ h₃ : ℝ) (y : (ℝ × ℝ) × (E4 × E4)), Shifts a p₁ p₃ h₁ h₃ →
      (0 < nS (tl y.2.2) ∧ 0 < nS (p₁ + tl y.2.2) ∧ 0 < nS (p₃ + tl y.2.2)) →
        ‖fibF s M p₁ p₃ h₁ h₃ y‖ ≤ C * (((y.1.1 ^ 2 + a)⁻¹ * (y.1.2 ^ 2 + a)⁻¹) *
          ((fall y.2.1 + fall (y.2.1 + consE y.1.1 p₁) + fall (y.2.1 + consE y.1.2 p₃)) *
            (Real.exp (-(s * sqE y.2.2)) * (1 + pole y.2.2 + pole (consE y.1.1 p₁ + y.2.2) +
              pole (consE y.1.2 p₃ + y.2.2))))) := by
  obtain ⟨C, hC, h⟩ := sumAll_le (a := a) (c := 1 / 2) hM s ha (by norm_num) (by norm_num)
  refine ⟨C, hC, fun h₁ h₃ y H n => ?_⟩
  have h1 := h h₁ h₃ 0 (consE y.1.1 p₁) (consE y.1.2 p₃) y.2.1 y.2.2
    (H.apart _ _ n.1 n.2.1 n.2.2) H.le₁ H.le₃
  rw [up_zero] at h1
  rw [fibF, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
  simp only [consE_zero]
  ring

/-- **The integrand is integrable** on a fibre. -/
theorem integrable_fibre (hM : 1 / 2 < M) (hs : 0 < s) (H : Shifts a p₁ p₃ h₁ h₃) :
    Integrable (fibF s M p₁ p₃ h₁ h₃) := by
  obtain ⟨C, -, h⟩ := fibF_le hM s H.pos p₁ p₃
  refine ((integrable_majorant hs H.pos p₁ p₃).const_mul C).mono'
    measurable_fibF.aestronglyMeasurable ?_
  have e : ∀ᵐ y : (ℝ × ℝ) × (E4 × E4), 0 < nS (tl y.2.2) ∧ 0 < nS (p₁ + tl y.2.2) ∧
      0 < nS (p₃ + tl y.2.2) :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (ae_inner p₁ p₃))
  filter_upwards [e] with y hy
  exact h h₁ h₃ y H hy

/-! ### The shift -/

/-- An integral over two variables, with the second one sheared. -/
theorem integral_shear {g : ℝ × ℝ → ℂ} (hg : Integrable g) (κ : ℝ) :
    (∀ᵐ w : ℝ, Integrable fun x : ℝ => g (x, w + κ * x)) ∧
      ∫ y, g y = ∫ w : ℝ, ∫ x : ℝ, g (x, w + κ * x) := by
  have hT : MeasurePreserving fun y : ℝ × ℝ => (y.1, y.2 + κ * y.1) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun x y => y + κ * x)
      (by fun_prop) (.of_forall fun x => (measurePreserving_add_right volume (κ * x)).map_eq)
  have hi : Integrable fun y : ℝ × ℝ => g (y.1, y.2 + κ * y.1) :=
    hT.integrable_comp_of_integrable hg
  refine ⟨hi.prod_left_ae, ?_⟩
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  refine (integral_prod _ hg).trans (integral_congr_ae (.of_forall fun x => ?_))
  exact (integral_add_right_eq_self (fun w => g (x, w)) (κ * x)).symm

theorem sumAll_differentiableAt (s M : ℝ) {f : ℂ → Fin 5 → Fin 4 → ℂ} (hf : Differentiable ℂ f)
    (h4 : ∀ z, f z 4 = restE 1) {z : ℂ} (h : ∀ n, lineVal M (f z) n ≠ 0) :
    DifferentiableAt ℂ (fun z => sumAll s M (f z)) z := by
  have h2 (L) := differentiableAt_sumV M hf h4 h L
  exact comb_diff (((differentiable_lineVal M 3).comp hf) z) (h2 (List.ofFn (chord rU)))
    (h2 [treeTerm []]) (h2 (massTerms [])) _ _ _

/-- **The outer energies move together** by `h₁` and `h₃`. -/
theorem move_outer (hM : 1 / 2 < M) (hs : 0 < s) (H : Shifts a p₁ p₃ h₁ h₃) (h0 : 0 < h₁) :
    ∫ y, fibF s M p₁ p₃ h₁ h₃ y = ∫ y, fibF s M p₁ p₃ 0 0 y := by
  set κ := h₃ / h₁ with hκ
  have κ0 : 0 ≤ κ := div_nonneg H.pos₃ h0.le
  have κ1 : κ * h₁ = h₃ := by rw [hκ]; field_simp
  have mid (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ h₁) : Shifts a p₁ p₃ y (κ * y) := by
    have i1 : κ * y ≤ h₃ := κ1 ▸ mul_le_mul_of_nonneg_left y1 κ0
    have i0 : 0 ≤ κ * y := by positivity
    refine ⟨H.pos, y0, i0, y1.trans H.le₁, i1.trans H.le₃, ?_, ?_, ?_⟩
    · nlinarith [H.one]
    · nlinarith [H.three]
    · have e1 : (κ * y - y) ^ 2 = (κ - 1) ^ 2 * y ^ 2 := by ring
      have e2 : (h₃ - h₁) ^ 2 = (κ - 1) ^ 2 * h₁ ^ 2 := by rw [← κ1]; ring
      have := H.two
      rw [e2] at this
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 y1 2) (sq_nonneg (κ - 1))]
  have H0 : Shifts a p₁ p₃ 0 0 := by simpa using mid 0 le_rfl h0.le
  have i1 := integrable_fibre hM hs H
  have i0 := integrable_fibre hM hs H0
  obtain ⟨C, hC, hb⟩ := fibF_le hM s H.pos p₁ p₃
  rw [Measure.volume_eq_prod, integral_prod_symm _ i1, integral_prod_symm _ i0]
  refine integral_congr_ae ?_
  filter_upwards [i1.prod_left_ae, i0.prod_left_ae,
    Measure.quasiMeasurePreserving_snd.ae (ae_inner p₁ p₃)] with q j1 j0 hq
  obtain ⟨k1, e1⟩ := integral_shear j1 κ
  obtain ⟨k0, e0⟩ := integral_shear j0 κ
  rw [e1, e0]
  refine integral_congr_ae ?_
  filter_upwards [k1, k0] with w l1 l0
  let f : ℂ → ℂ := fun z => (Real.exp (-(s * sqE q.2)) : ℂ) * sumAll s M
    (moms (energy z p₁) (energy (w + κ * z) p₃) (castE q.1) (castE q.2))
  have ef (x y : ℝ) : f (x + y * I) = fibF s M p₁ p₃ y (κ * y) ((x, w + κ * x), q) := by
    have : (w : ℂ) + κ * (x + y * I) = ((w + κ * x : ℝ) : ℂ) + ((κ * y : ℝ) : ℂ) * I := by
      push_cast; ring
    simp only [f, fibF, fibM, this, energy_eq_up]
  have ef0 (x : ℝ) : f x = fibF s M p₁ p₃ 0 0 ((x, w + κ * x), q) := by
    have := ef x 0
    simpa using this
  have ef1 (x : ℝ) : f (x + h₁ * I) = fibF s M p₁ p₃ h₁ h₃ ((x, w + κ * x), q) := by
    rw [ef, κ1]
  have big (k : E4) (hk : 0 < nS (tl k)) (x : ℝ) (p : Fin 3 → ℝ) (hp : tl k = p) :
      pole (consE x p) ≤ (nS p)⁻¹ ^ 2 := by
    have h := sqE_le_shell le_rfl zero_le_one (consE x p)
    rw [up_zero, sqE_eq, tl_consE] at h
    rw [hp] at hk
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hk (by nlinarith [sq_nonneg (consE x p 0)])) 2
  have fone (k : E4) : fall k ≤ 1 := by
    unfold fall
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [norm_nonneg k]))
  set B := 1 + pole q.2 + (nS (p₁ + tl q.2))⁻¹ ^ 2 + (nS (p₃ + tl q.2))⁻¹ ^ 2 with hB
  have hbig (x : ℝ) (p : Fin 3 → ℝ) (hp : 0 < nS (p + tl q.2)) :
      pole (consE x p + q.2) ≤ (nS (p + tl q.2))⁻¹ ^ 2 := by
    have h := sqE_le_shell le_rfl zero_le_one (consE x p + q.2)
    rw [up_zero, sqE_eq] at h
    change ((consE x p + q.2) 0) ^ 2 + nS (p + tl q.2) ≤ _ at h
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hp (by nlinarith [sq_nonneg ((consE x p + q.2) 0)])) 2
  have hlim : Tendsto (fun t : ℝ => C * ((t ^ 2 + a)⁻¹ * a⁻¹ * (3 * B))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ 2 + a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    have := ((h1.inv_tendsto_atTop.mul_const a⁻¹).mul_const (3 * B)).const_mul C
    simpa using this
  have res := integral_upper (f := f) h0.le (fun x y y0 y1 => ?_) (by simpa only [ef0] using l0)
    (by simpa only [ef1] using l1) hlim (fun x y y0 y1 => ?_)
  · simpa only [ef0, ef1] using res
  · have d : Differentiable ℂ fun z => moms (energy z p₁) (energy (w + κ * z) p₃) (castE q.1)
        (castE q.2) := differentiable_moms (differentiable_energy differentiable_id p₁)
      (differentiable_energy (by fun_prop) p₃) (differentiable_const _) (differentiable_const _)
    refine (sumAll_differentiableAt s M d (fun _ => rfl) fun n => ?_).const_mul _
    have := lines_ne hM H.pos (by norm_num) ((mid y y0 y1).apart x (w + κ * x) hq.1 hq.2.1 hq.2.2)
      (mid y y0 y1).le₁ (mid y y0 y1).le₃ q.1 n
    have e : (w : ℂ) + κ * (x + y * I) = ((w + κ * x : ℝ) : ℂ) + ((κ * y : ℝ) : ℂ) * I := by
      push_cast; ring
    simpa only [e, energy_eq_up, up_zero] using this
  · rw [ef, sq_abs]
    refine (hb y (κ * y) _ (mid y y0 y1) hq).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have z0 := pole_nonneg q.2
    have z1 := pole_nonneg (consE x p₁ + q.2)
    have z3 := pole_nonneg (consE (w + κ * x) p₃ + q.2)
    have e1 : Real.exp (-(s * sqE q.2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sqE_nonneg q.2
      nlinarith)
    have b1 := hbig x p₁ hq.2.1
    have b3 := hbig (w + κ * x) p₃ hq.2.2
    have ha := H.pos
    have f0 := fone q.1
    have f1 := fone (q.1 + consE x p₁)
    have f3 := fone (q.1 + consE (w + κ * x) p₃)
    have g0 := fall_nonneg q.1
    have g1 := fall_nonneg (q.1 + consE x p₁)
    have g3 := fall_nonneg (q.1 + consE (w + κ * x) p₃)
    have i3 : ((w + κ * x) ^ 2 + a)⁻¹ ≤ a⁻¹ :=
      inv_anti₀ ha (le_add_of_nonneg_left (sq_nonneg _))
    have b : 1 + pole q.2 + pole (consE x p₁ + q.2) + pole (consE (w + κ * x) p₃ + q.2) ≤ B := by
      rw [hB]; linarith
    have B0 : 0 ≤ B := by rw [hB]; positivity
    calc _ ≤ (x ^ 2 + a)⁻¹ * a⁻¹ * ((1 + 1 + 1) * (1 * B)) := by gcongr
      _ = _ := by ring

end QED.FourLoop.LoopC

end
