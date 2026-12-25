/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblMaster
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolutely convergent majorants for the light-by-light integral

The basic integrable functions on `domain ×ˢ feynTri` (three momentum variables, two Feynman
variables): with `V = Q₂` or `V = Q₁ - Q₂`,

  `(1 - t²)^(-1/2) n(x,y) / ((1 + a(x,y) Q₁²) (1 + b(x,y) V²))`

is integrable if `n ≤ C √(a b) triWeight`, where
`triWeight = (x y)^(-1/2) + (x z)^(-1/2) + (y z)^(-1/2)`, `z = 1 - x - y` (`integrableOn_core`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.TotalProof.Lbl

/-- The open triangle of the Feynman variables. -/
def feynTri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- The integrable weight on the triangle. -/
noncomputable def triWeight (p : ℝ × ℝ) : ℝ :=
  (√p.1)⁻¹ * (√p.2)⁻¹ + (√p.1)⁻¹ * (√(1 - p.1 - p.2))⁻¹ + (√p.2)⁻¹ * (√(1 - p.1 - p.2))⁻¹

theorem measurableSet_feynTri : MeasurableSet feynTri :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))

theorem measurableSet_domain : MeasurableSet domain :=
  measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioo)

/-! ### One-dimensional integrals -/

theorem lintegral_inv_sqrt_lt_top : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (√x)⁻¹ < ⊤ := by
  have h : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioc 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2))
      (by norm_num)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
  have h' : IntegrableOn (fun x : ℝ => (√x)⁻¹) (Ioo 0 1) := by
    refine (h.mono_set Ioo_subset_Ioc_self).congr_fun (fun x hx => ?_) measurableSet_Ioo
    simp only
    rw [Real.rpow_neg hx.1.le, Real.sqrt_eq_rpow]
  exact h'.lintegral_lt_top

theorem lintegral_inv_sqrt_one_sub_sq_lt_top :
    ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (√(1 - t ^ 2))⁻¹ < ⊤ := by
  have h := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h
  simpa only [Real.sqrt_inv] using (h.mono_set Ioo_subset_Ioc_self).lintegral_lt_top

theorem lintegral_inv_one_add_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal (1 + a * x ^ 2)⁻¹ = ENNReal.ofReal (Real.pi / √a) := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have e : ∀ x : ℝ, (1 + a * x ^ 2)⁻¹ = (1 + (√a * x) ^ 2)⁻¹ := fun x => by
    rw [mul_pow, Real.sq_sqrt ha.le]
  have hi : Integrable fun x : ℝ => (1 + (√a * x) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' hs.ne'
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity),
    Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq,
    abs_of_pos (inv_pos.2 hs), smul_eq_mul]
  congr 1
  ring

/-! ### The weight on the triangle -/

theorem lintegral_triWeight_lt_top :
    ∫⁻ p in feynTri, ENNReal.ofReal (triWeight p) < ⊤ := by
  set J := ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (√x)⁻¹ with hJ
  have hJt : J < ⊤ := lintegral_inv_sqrt_lt_top
  set F : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator fun x => ENNReal.ofReal (√x)⁻¹ with hF
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    fun_prop
  have hFi : ∫⁻ x, F x = J := lintegral_indicator measurableSet_Ioo _
  have hb : ∀ p : ℝ × ℝ, feynTri.indicator (fun p => ENNReal.ofReal (triWeight p)) p ≤
      F p.1 * F p.2 + F p.1 * F (1 - p.1 - p.2) + F p.2 * F (1 - p.1 - p.2) := by
    intro p
    by_cases hp : p ∈ feynTri
    · obtain ⟨h1, h2, h3⟩ := hp
      have m1 : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨h1, by linarith⟩
      have m2 : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨h2, by linarith⟩
      have m3 : 1 - p.1 - p.2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [indicator_of_mem (show p ∈ feynTri from ⟨h1, h2, h3⟩)]
      simp only [hF, indicator_of_mem m1, indicator_of_mem m2, indicator_of_mem m3, triWeight]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · rw [indicator_of_notMem hp]
      exact zero_le
  have hsub : ∀ d c : ℝ, ∫⁻ y, F d * F (c - y) = F d * J := fun d c => by
    rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_left_eq_self F c, hFi]
  calc ∫⁻ p in feynTri, ENNReal.ofReal (triWeight p)
      = ∫⁻ p, feynTri.indicator (fun p => ENNReal.ofReal (triWeight p)) p :=
        (lintegral_indicator measurableSet_feynTri _).symm
    _ ≤ ∫⁻ p : ℝ × ℝ, (F p.1 * F p.2 + F p.1 * F (1 - p.1 - p.2) + F p.2 * F (1 - p.1 - p.2)) :=
        lintegral_mono hb
    _ = J * J + J * J + J * J := by
        rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
        congr 1
        · congr 1
          · rw [Measure.volume_eq_prod, lintegral_prod_mul hFm.aemeasurable hFm.aemeasurable, hFi]
          · rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
            simp only [hsub]
            rw [lintegral_mul_const _ hFm, hFi]
        · rw [Measure.volume_eq_prod, lintegral_prod_symm _ (by fun_prop)]
          have : ∀ y x : ℝ, F y * F (1 - x - y) = F y * F (1 - y - x) := fun y x => by
            congr 2; ring
          simp only [this, hsub]
          rw [lintegral_mul_const _ hFm, hFi]
    _ < ⊤ := by
        have := ENNReal.mul_lt_top hJt hJt
        exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨this, this⟩, this⟩

/-! ### The basic majorant -/

/-- The basic majorant with the second linear form `V`. -/
noncomputable def coreMaj (V : ℝ → ℝ → ℝ) (n a b : ℝ × ℝ → ℝ) (q : (ℝ × ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  (√(1 - q.1.2.2 ^ 2))⁻¹ * (n q.2 * ((1 + a q.2 * q.1.1 ^ 2)⁻¹ *
    (1 + b q.2 * V q.1.1 q.1.2.1 ^ 2)⁻¹))

/-- The two linear forms that are used: `Q₂` and `Q₁ - Q₂`. -/
def IsForm (V : ℝ → ℝ → ℝ) : Prop := (V = fun _ Q₂ => Q₂) ∨ V = fun Q₁ Q₂ => Q₁ - Q₂

theorem IsForm.lintegral_le {V : ℝ → ℝ → ℝ} (hV : IsForm V) {b : ℝ} (hb : 0 < b) (Q₁ : ℝ) :
    ∫⁻ Q₂ in Ioi (0 : ℝ), ENNReal.ofReal (1 + b * V Q₁ Q₂ ^ 2)⁻¹ ≤
      ENNReal.ofReal (Real.pi / √b) := by
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rcases hV with rfl | rfl
  · exact (lintegral_inv_one_add_mul_sq hb).le
  · rw [← lintegral_inv_one_add_mul_sq hb]
    exact (lintegral_sub_left_eq_self (fun x => ENNReal.ofReal (1 + b * x ^ 2)⁻¹) Q₁).le

theorem IsForm.measurable {V : ℝ → ℝ → ℝ} (hV : IsForm V) :
    Measurable fun p : ℝ × ℝ => V p.1 p.2 := by
  rcases hV with rfl | rfl <;> fun_prop

/-- The factor of the angle. -/
noncomputable def angleInt : ℝ≥0∞ := ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (√(1 - t ^ 2))⁻¹

/-- The integral of a product of a function of `Q₁`, one of `(Q₁, Q₂)` and one of `t`. -/
theorem lintegral_domain_mul {f : ℝ → ℝ≥0∞} {g : ℝ × ℝ → ℝ≥0∞} {h : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) {K : ℝ≥0∞}
    (hK : ∀ Q₁, ∫⁻ Q₂ in Ioi (0 : ℝ), g (Q₁, Q₂) ≤ K) :
    ∫⁻ q in domain, f q.1 * (g (q.1, q.2.1) * h q.2.2) ≤
      (∫⁻ Q₁ in Ioi (0 : ℝ), f Q₁) * (K * ∫⁻ t in Ioo (-1 : ℝ) 1, h t) := by
  have hg' : Measurable fun q : ℝ × ℝ × ℝ => g (q.1, q.2.1) := hg.comp (by fun_prop)
  have hm : Measurable fun q : ℝ × ℝ × ℝ => f q.1 * (g (q.1, q.2.1) * h q.2.2) :=
    (hf.comp measurable_fst).mul (hg'.mul (hh.comp (measurable_snd.comp measurable_snd)))
  rw [domain, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  have h2 : ∀ Q₁ : ℝ, ∫⁻ r in Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1, f Q₁ * (g (Q₁, r.1) * h r.2) ≤
      f Q₁ * (K * ∫⁻ t in Ioo (-1 : ℝ) 1, h t) := by
    intro Q₁
    have hmQ : Measurable fun x : ℝ => g (Q₁, x) := hg.comp (by fun_prop)
    have hmr : Measurable fun r : ℝ × ℝ => g (Q₁, r.1) * h r.2 :=
      (hmQ.comp measurable_fst).mul (hh.comp measurable_snd)
    rw [lintegral_const_mul _ hmr, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul (f := fun x => g (Q₁, x)) (g := h) hmQ.aemeasurable hh.aemeasurable]
    gcongr
    exact hK Q₁
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_mul_const _ hf]

/-- The integral over the momenta at a fixed point of the triangle. -/
theorem coreMaj_inner {V : ℝ → ℝ → ℝ} (hV : IsForm V) {n a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (n0 : 0 ≤ n p) (a0 : 0 < a p) (b0 : 0 < b p) {C : ℝ}
    (hC : n p ≤ C * (√(a p) * √(b p) * triWeight p)) :
    ∫⁻ q in domain, ENNReal.ofReal (coreMaj V n a b (q, p)) ≤
      ENNReal.ofReal (C * Real.pi ^ 2) * ENNReal.ofReal (triWeight p) * angleInt := by
  have hmV : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (1 + b p * V q.1 q.2 ^ 2)⁻¹ := by
    have := hV.measurable
    fun_prop
  have e : ∀ q : ℝ × ℝ × ℝ, ENNReal.ofReal (coreMaj V n a b (q, p)) =
      (ENNReal.ofReal (n p) * ENNReal.ofReal (1 + a p * q.1 ^ 2)⁻¹) *
        (ENNReal.ofReal (1 + b p * V q.1 q.2.1 ^ 2)⁻¹ *
          ENNReal.ofReal (√(1 - q.2.2 ^ 2))⁻¹) := by
    intro q
    rw [← ENNReal.ofReal_mul n0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold coreMaj
    ring
  simp only [e]
  refine (lintegral_domain_mul (f := fun x => ENNReal.ofReal (n p) *
      ENNReal.ofReal (1 + a p * x ^ 2)⁻¹) (h := fun t => ENNReal.ofReal (√(1 - t ^ 2))⁻¹)
    (by fun_prop) hmV (by fun_prop) (hV.lintegral_le b0)).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  have h3 : ∫⁻ Q₁ in Ioi (0 : ℝ), ENNReal.ofReal (1 + a p * Q₁ ^ 2)⁻¹ ≤
      ENNReal.ofReal (Real.pi / √(a p)) :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_inv_one_add_mul_sq a0).le
  have sa := Real.sqrt_pos.2 a0
  have sb := Real.sqrt_pos.2 b0
  have w0 : 0 ≤ triWeight p := by unfold triWeight; positivity
  calc _ ≤ ENNReal.ofReal (n p) * ENNReal.ofReal (Real.pi / √(a p)) *
        (ENNReal.ofReal (Real.pi / √(b p)) * angleInt) := by gcongr; exact le_rfl
    _ = ENNReal.ofReal (n p * (Real.pi / √(a p)) * (Real.pi / √(b p))) * angleInt := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul n0, mul_assoc, mul_assoc,
          mul_assoc]
    _ ≤ ENNReal.ofReal (C * Real.pi ^ 2 * triWeight p) * angleInt := by
        gcongr ENNReal.ofReal ?_ * _
        calc _ = n p * (Real.pi ^ 2 / (√(a p) * √(b p))) := by field_simp
          _ ≤ C * (√(a p) * √(b p) * triWeight p) * (Real.pi ^ 2 / (√(a p) * √(b p))) := by gcongr
          _ = _ := by field_simp
    _ = _ := by rw [ENNReal.ofReal_mul' w0]

theorem measurable_coreMaj {V : ℝ → ℝ → ℝ} (hV : IsForm V) {n a b : ℝ × ℝ → ℝ}
    (hn : Measurable n) (ha : Measurable a) (hb : Measurable b) :
    Measurable (coreMaj V n a b) := by
  have h1 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => V q.1.1 q.1.2.1 :=
    hV.measurable.comp (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => (q.1.1, q.1.2.1))
  exact Measurable.mul (by fun_prop) ((hn.comp measurable_snd).mul (Measurable.mul (by fun_prop)
    (((hb.comp measurable_snd).mul (h1.pow_const 2)).const_add 1).inv))

/-- Integrability of the basic majorant. -/
theorem integrableOn_core {V : ℝ → ℝ → ℝ} (hV : IsForm V) {n a b : ℝ × ℝ → ℝ} (hn : Measurable n)
    (ha : Measurable a) (hb : Measurable b) (hn0 : ∀ p ∈ feynTri, 0 ≤ n p)
    (ha0 : ∀ p ∈ feynTri, 0 < a p) (hb0 : ∀ p ∈ feynTri, 0 < b p) {C : ℝ}
    (hC : ∀ p ∈ feynTri, n p ≤ C * (√(a p) * √(b p) * triWeight p)) :
    IntegrableOn (coreMaj V n a b) (domain ×ˢ feynTri) := by
  have hm := measurable_coreMaj hV hn ha hb
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hnn : ∀ᵐ q ∂(volume.restrict (domain ×ˢ feynTri)), 0 ≤ coreMaj V n a b q := by
    refine ae_restrict_of_forall_mem
      (measurableSet_domain.prod measurableSet_feynTri) fun q hq => ?_
    have a0 := ha0 q.2 hq.2
    have b0 := hb0 q.2 hq.2
    have n0 := hn0 q.2 hq.2
    unfold coreMaj
    positivity
  rw [hasFiniteIntegral_iff_ofReal hnn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  refine (setLIntegral_mono' measurableSet_feynTri fun p hp =>
    coreMaj_inner hV (hn0 p hp) (ha0 p hp) (hb0 p hp) (hC p hp)).trans_lt ?_
  have hwm : Measurable fun p => ENNReal.ofReal (triWeight p) := by unfold triWeight; fun_prop
  rw [lintegral_mul_const _ (hwm.const_mul _), lintegral_const_mul _ hwm]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_triWeight_lt_top)
    lintegral_inv_sqrt_one_sub_sq_lt_top

end QED.TotalProof.Lbl

end
