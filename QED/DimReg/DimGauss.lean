/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimMove
public import QED.DimReg.LaplaceComplex
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Gaussian integral over four loop momenta in `d` dimensions

The external momentum has the square `-1`. The energies of the loop momenta are moved to complex
values by a bounded function `σ` of the spatial parts.

* `map_ofParts`: the measure `dimMeasure d j` is a product of the Lebesgue measure of the energies
  and a measure of the other components;
* `integral_shifted`: the Gaussian integral does not depend on the shift of the energies;
* `sum_lineAt_eq`: the exponent after a linear change of the momenta;
* `integrable_clap_lineAt`: the exponential function of the variables decays, if the form of the
  loop momenta is positive definite;
* `integral_clap_lineAt`: **its integral is `GaussForm.gauss`**.
-/

@[expose] public section

open MeasureTheory Matrix Set

namespace QED.DimReg

variable {d : ℝ} {j : Fin 4}

/-! ### The energies and the other components -/

/-- The point with the energies `z.1` and the other components `z.2`. -/
def ofParts (z : (Fin 4 → ℝ) × ((Fin 4 → Fin 3 → ℝ) × ℝ)) : Point :=
  (fun i => Fin.cons (z.1 i) (z.2.1 i), z.2.2)

theorem ofParts_zero (z : (Fin 4 → ℝ) × ((Fin 4 → Fin 3 → ℝ) × ℝ)) (i : Fin 4) :
    (ofParts z).1 i 0 = z.1 i := rfl

theorem ofParts_succ (z : (Fin 4 → ℝ) × ((Fin 4 → Fin 3 → ℝ) × ℝ)) (i : Fin 4) (b : Fin 3) :
    (ofParts z).1 i b.succ = z.2.1 i b := rfl

theorem spatial_ofParts (z : (Fin 4 → ℝ) × ((Fin 4 → Fin 3 → ℝ) × ℝ)) :
    spatial (ofParts z).1 = z.2.1 := rfl

theorem measurePreserving_ofParts :
    MeasurePreserving ofParts (volume.prod (volume.prod (volume.restrict (Ioi 0)))) halfSpace := by
  let e : (Fin 4 → Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) × (Fin 4 → Fin 3 → ℝ) :=
    (MeasurableEquiv.piCongrRight fun _ : Fin 4 =>
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin 4))
  have h1 : MeasurePreserving e := (volume_measurePreserving_arrowProdEquivProdArrow _ _ _).comp
    (volume_preserving_pi fun _ => volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  have h2 := (h1.symm.prod (MeasurePreserving.id (volume.restrict (Ioi (0 : ℝ))))).comp
    (measurePreserving_prodAssoc (volume : Measure (Fin 4 → ℝ))
      (volume : Measure (Fin 4 → Fin 3 → ℝ)) (volume.restrict (Ioi (0 : ℝ)))).symm
  have h3 : (Prod.map e.symm id ∘ MeasurableEquiv.prodAssoc.symm : _ → Point) = ofParts := by
    funext z
    refine Prod.ext (funext fun i => ?_) rfl
    exact Fin.insertNth_zero' (β := ℝ) (z.1 i) (z.2.1 i)
  exact h3 ▸ h2

/-- The measure of the components other than the energies. -/
noncomputable def restMeasure (d : ℝ) (j : Fin 4) : Measure ((Fin 4 → Fin 3 → ℝ) × ℝ) :=
  (volume.prod (volume.restrict (Ioi 0))).withDensity fun q =>
    ENNReal.ofReal (norming d j * density d j (ofParts (0, q)))

/-- **The energies split off** from the measure of the momenta. -/
theorem map_ofParts (d : ℝ) (j : Fin 4) :
    MeasurePreserving ofParts (volume.prod (restMeasure d j)) (dimMeasure d j) := by
  have hm : Measurable fun x => ENNReal.ofReal (norming d j * density d j x) :=
    ((measurable_density d j).const_mul _).ennreal_ofReal
  have hp := measurePreserving_ofParts
  have hc : Measurable fun q : (Fin 4 → Fin 3 → ℝ) × ℝ =>
      ENNReal.ofReal (norming d j * density d j (ofParts (0, q))) :=
    hm.comp (hp.measurable.comp measurable_prodMk_left)
  refine ⟨hp.measurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hp.measurable, restMeasure, prod_withDensity_right hc, dimMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hm hf, ← hp.map_eq,
    lintegral_map (hm.mul hf) hp.measurable]
  exact lintegral_withDensity_eq_lintegral_mul _ (hc.comp measurable_snd) (hf.comp hp.measurable)

/-! ### The shift of the energies -/

/-- The energy of the momentum `i`, moved by `-i τ`. -/
noncomputable def energy (τ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (x : Point) (i : Fin 4) : ℂ :=
  (x.1 i 0 : ℂ) - Complex.I * τ (spatial x.1) i

/-- The sum of the squares of the momenta with moved energies, and a linear term in the energies. -/
noncomputable def shifted (τ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (w : Fin 4 → ℝ) (x : Point) : ℂ :=
  ∑ i, (energy τ x i ^ 2 - 2 * Complex.I * w i * energy τ x i) +
    ((∑ i, ∑ b : Fin 3, x.1 i b.succ ^ 2 + x.2 ^ 2 : ℝ) : ℂ)

variable {τ σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ}

theorem measurable_spatial : Measurable spatial := by
  unfold spatial
  fun_prop

theorem measurable_energy (hτ : Measurable τ) (i : Fin 4) : Measurable fun x => energy τ x i := by
  have h : Measurable fun x : Point => τ (spatial x.1) i :=
    (measurable_pi_apply i).comp (hτ.comp (measurable_spatial.comp measurable_fst))
  have h1 : Measurable fun x : Point => x.1 i 0 := by fun_prop
  exact (Complex.measurable_ofReal.comp h1).sub
    ((Complex.measurable_ofReal.comp h).const_mul Complex.I)

theorem measurable_shifted (hτ : Measurable τ) (w : Fin 4 → ℝ) : Measurable (shifted τ w) := by
  have h : Measurable fun x : Point => ∑ i, ∑ b : Fin 3, x.1 i b.succ ^ 2 + x.2 ^ 2 := by
    fun_prop
  exact (Finset.measurable_sum _ fun i _ => ((measurable_energy hτ i).pow_const 2).sub
    ((measurable_energy hτ i).const_mul _)).add (Complex.measurable_ofReal.comp h)

theorem sizeSq_eq (x : Point) : sizeSq x =
    ∑ i, x.1 i 0 ^ 2 + (∑ i, ∑ b : Fin 3, x.1 i b.succ ^ 2 + x.2 ^ 2) := by
  simp only [sizeSq, Fin.sum_univ_succ (n := 3), Finset.sum_add_distrib]
  ring

theorem re_shifted (w : Fin 4 → ℝ) (x : Point) : (shifted τ w x).re =
    sizeSq x - ∑ i, (τ (spatial x.1) i ^ 2 + 2 * w i * τ (spatial x.1) i) := by
  rw [shifted, Complex.add_re, Complex.ofReal_re, sizeSq_eq, Complex.re_sum]
  have h (i : Fin 4) : (energy τ x i ^ 2 - 2 * Complex.I * w i * energy τ x i).re =
      x.1 i 0 ^ 2 - (τ (spatial x.1) i ^ 2 + 2 * w i * τ (spatial x.1) i) := by
    simp [energy, sq]
    ring
  simp only [h, Finset.sum_sub_distrib]
  ring

/-- The exponential function decays, if the shift is bounded. -/
theorem exists_norm_cexp_shifted_le (hτ : ∃ C, ∀ q i, |τ q i| ≤ C) (w : Fin 4 → ℝ) :
    ∃ C, 0 < C ∧ ∀ x, ‖Complex.exp (-shifted τ w x)‖ ≤ C * Real.exp (-sizeSq x) := by
  obtain ⟨C, hC⟩ := hτ
  refine ⟨Real.exp (∑ i, (C ^ 2 + 2 * |w i| * C)), Real.exp_pos _, fun x => ?_⟩
  rw [Complex.norm_exp, Complex.neg_re, re_shifted, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h : ∑ i, (τ (spatial x.1) i ^ 2 + 2 * w i * τ (spatial x.1) i) ≤
      ∑ i, (C ^ 2 + 2 * |w i| * C) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hC (spatial x.1) i
    have h2 := abs_nonneg (τ (spatial x.1) i)
    refine add_le_add (sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2) ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) two_pos.le
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  linarith

theorem integrable_shifted (hd : 4 < d) (j : Fin 4) (hτ : Measurable τ)
    (hτ' : ∃ C, ∀ q i, |τ q i| ≤ C) (w : Fin 4 → ℝ) :
    Integrable (fun x => Complex.exp (-shifted τ w x)) (dimMeasure d j) := by
  obtain ⟨C, hC, h⟩ := exists_norm_cexp_shifted_le hτ' w
  refine ((integrable_decay hd j one_pos 0).const_mul C).mono'
    (measurable_shifted hτ w).neg.cexp.aestronglyMeasurable (.of_forall fun x => ?_)
  simpa using h x

/-- The integral over the energies. -/
theorem integral_energies (q : (Fin 4 → Fin 3 → ℝ) × ℝ) (w : Fin 4 → ℝ) :
    ∫ e : Fin 4 → ℝ, Complex.exp (-shifted τ w (ofParts (e, q))) =
      Complex.exp (-∑ i, (w i : ℂ) ^ 2) * ((∏ _i : Fin 4, (Real.pi / 1 : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (-((∑ i, ∑ b : Fin 3, q.1 i b ^ 2 + q.2 ^ 2 : ℝ) : ℂ))) := by
  have h (e : Fin 4 → ℝ) : Complex.exp (-shifted τ w (ofParts (e, q))) =
      Complex.exp (∑ i, ((τ q.1 i : ℂ) ^ 2 + 2 * w i * τ q.1 i) -
        ((∑ i, ∑ b : Fin 3, q.1 i b ^ 2 + q.2 ^ 2 : ℝ) : ℂ)) *
      Complex.exp (-∑ i, 1 * (e i : ℂ) ^ 2 + ∑ i, (2 * Complex.I * (τ q.1 i + w i)) * e i) := by
    rw [← Complex.exp_add]
    congr 1
    rw [shifted, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    have h1 : ((∑ i, ∑ b : Fin 3, (ofParts (e, q)).1 i b.succ ^ 2 + (ofParts (e, q)).2 ^ 2 : ℝ) : ℂ)
        = ((∑ i, ∑ b : Fin 3, q.1 i b ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := rfl
    rw [h1, sub_add_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [energy, spatial_ofParts, ofParts_zero]
    linear_combination (- (τ q.1 i : ℂ) ^ 2 - 2 * (w i : ℂ) * τ q.1 i) * Complex.I_sq
  simp only [h]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun _ => 1)
    (by simp), Finset.prod_mul_distrib, ← Complex.exp_sum, mul_left_comm,
    mul_left_comm (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination ((τ q.1 i : ℂ) + w i) ^ 2 * Complex.I_sq

/-- **The Gaussian integral does not depend on the shift of the energies.** -/
theorem integral_shifted (hd : 4 < d) (j : Fin 4) (hτ : Measurable τ)
    (hτ' : ∃ C, ∀ q i, |τ q i| ≤ C) (w : Fin 4 → ℝ) :
    ∫ x, Complex.exp (-shifted τ w x) ∂dimMeasure d j = Complex.exp (-∑ i, (w i : ℂ) ^ 2) := by
  have key {τ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ} (hτ : Measurable τ)
      (hτ' : ∃ C, ∀ q i, |τ q i| ≤ C) (w : Fin 4 → ℝ) :
      ∫ x, Complex.exp (-shifted τ w x) ∂dimMeasure d j = Complex.exp (-∑ i, (w i : ℂ) ^ 2) *
        ∫ q, (∏ _i : Fin 4, (Real.pi / 1 : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (-((∑ i, ∑ b : Fin 3, q.1 i b ^ 2 + q.2 ^ 2 : ℝ) : ℂ))
            ∂restMeasure d j := by
    have hi := integrable_shifted hd j hτ hτ' w
    have hp := map_ofParts d j
    have hi' := (hp.integrable_comp hi.aestronglyMeasurable).2 hi
    have : SFinite (restMeasure d j) := by unfold restMeasure; infer_instance
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (hp.map_eq ▸ hi.aestronglyMeasurable),
      ← integral_const_mul]
    refine (integral_prod_symm _ hi').trans (integral_congr_ae (.of_forall fun q => ?_))
    exact integral_energies q w
  have h0 := key (τ := 0) measurable_const ⟨0, by simp⟩ 0
  have h1 : ∫ x, Complex.exp (-shifted 0 0 x) ∂dimMeasure d j = 1 := by
    have h2 (x : Point) : Complex.exp (-shifted 0 0 x) = ((Real.exp (-sizeSq x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, sizeSq_eq]
      simp [shifted, energy]
    simp only [h2]
    rw [integral_complex_ofReal, integral_gauss_one hd, Complex.ofReal_one]
  rw [h1] at h0
  simp only [Pi.zero_apply, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, neg_zero, Complex.exp_zero, one_mul] at h0
  rw [key hτ hτ' w, ← h0, mul_one]

/-! ### The exponent of a form -/

theorem sum_rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- A symmetric form at a vector with the last entry `e`. -/
theorem sum_form_snoc {Q : Matrix (Fin 5) (Fin 5) ℝ} (hQ : Q.IsSymm)
    {T : Matrix (Fin 4) (Fin 4) ℝ} (hT : loopBlock Q = Tᵀ * T) {w : Fin 4 → ℝ}
    (hw : ∀ a, Q (Fin.castSucc a) (Fin.last 4) = ∑ i, T i a * w i) (z : Fin 4 → ℂ) (e : ℂ)
    {p : Fin 5 → ℂ} (h1 : ∀ a, p (Fin.castSucc a) = z a) (h2 : p (Fin.last 4) = e) :
    ∑ a, ∑ b, (Q a b : ℂ) * (p a * p b) =
      ∑ i, ((∑ a, (T i a : ℂ) * z a) ^ 2 + 2 * e * w i * ∑ a, (T i a : ℂ) * z a) +
        Q (Fin.last 4) (Fin.last 4) * e ^ 2 := by
  have h3 (a b : Fin 4) : (Q (Fin.castSucc a) (Fin.castSucc b) : ℂ) =
      ∑ i, (T i a : ℂ) * T i b := by
    have := congrFun (congrFun hT a) b
    simp only [loopBlock, submatrix_apply, mul_apply, transpose_apply] at this
    rw [this]
    push_cast
    rfl
  have h4 (a : Fin 4) : (Q (Fin.last 4) (Fin.castSucc a) : ℂ) = ∑ i, (T i a : ℂ) * w i := by
    rw [hQ.apply (Fin.castSucc a) (Fin.last 4), hw]
    push_cast
    rfl
  have h5 (a : Fin 4) : (Q (Fin.castSucc a) (Fin.last 4) : ℂ) = ∑ i, (T i a : ℂ) * w i := by
    rw [hw]
    push_cast
    rfl
  have s1 : ∑ a, ∑ b, (∑ i, (T i a : ℂ) * T i b) * (z a * z b) =
      ∑ i, (∑ a, (T i a : ℂ) * z a) ^ 2 := by
    simp only [Finset.sum_mul]
    rw [sum_rotate]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have s2 : ∑ a, (∑ i, (T i a : ℂ) * w i) * z a = ∑ i, w i * ∑ a, (T i a : ℂ) * z a := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [Fin.sum_univ_castSucc (n := 4), h1, h2, h3, h4, h5, Finset.sum_add_distrib, s1]
  have s3 : ∑ a, (∑ i, (T i a : ℂ) * w i) * (z a * e) =
      e * ∑ i, w i * ∑ a, (T i a : ℂ) * z a := by
    rw [← s2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have s4 : ∑ a, (∑ i, (T i a : ℂ) * w i) * (e * z a) =
      e * ∑ i, w i * ∑ a, (T i a : ℂ) * z a := by
    rw [← s3]
    exact Finset.sum_congr rfl fun a _ => by ring
  have s5 : ∑ i, 2 * e * w i * ∑ a, (T i a : ℂ) * z a =
      2 * (e * ∑ i, w i * ∑ a, (T i a : ℂ) * z a) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [s3, s4, s5]
  ring

section Components

variable (σ) (j) (x : Point) (i : Fin 4)

theorem momAt_zero : momAt σ j x i.castSucc 0 = energy σ x i := by
  rw [momAt, Fin.snoc_castSucc]
  exact Fin.snoc_castSucc (α := fun _ => ℂ) _ _ (0 : Fin 4)

theorem momAt_succ (b : Fin 3) : momAt σ j x i.castSucc b.succ.castSucc = x.1 i b.succ := by
  rw [momAt, Fin.snoc_castSucc]
  exact Fin.snoc_castSucc (α := fun _ => ℂ) _ _ b.succ

theorem momAt_last : momAt σ j x i.castSucc (Fin.last 4) = if i = j then (x.2 : ℂ) else 0 := by
  rw [momAt, Fin.snoc_castSucc]
  exact Fin.snoc_last (α := fun _ => ℂ) _ _

theorem momAt_ext : momAt σ j x (Fin.last 4) = ![-Complex.I, 0, 0, 0, 0] := by
  rw [momAt]
  exact Fin.snoc_last (α := fun _ => Fin 5 → ℂ) _ _

end Components

variable {K : ℕ} {E : GaussForm 4 K} {y : Fin K → ℝ} {T : Matrix (Fin 4) (Fin 4) ℝ}

/-- The combination of the values of the variables is a quadratic form in the momenta. -/
theorem sum_lineAt (E : GaussForm 4 K) (y : Fin K → ℝ) (G : Fin 5 → Fin 5 → ℂ) :
    ∑ h, (y h : ℂ) * E.lineAt G h =
      ∑ a, ∑ b, (E.Q y a b : ℂ) * G a b + ((∑ h, y h * E.m h : ℝ) : ℂ) := by
  simp only [GaussForm.lineAt, mul_add, Finset.sum_add_distrib, GaussForm.Q, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun h _ => by ring

/-- The shift of the energies after the change of the momenta by `T`. -/
noncomputable def movedShift (T : Matrix (Fin 4) (Fin 4) ℝ)
    (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (q : Fin 4 → Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  ∑ a, T i a * σ (fun c b => ∑ c', T⁻¹ c c' * q c' b) a

theorem energy_move (hT : T.det ≠ 0) (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (x : Point)
    (i : Fin 4) : energy (movedShift T σ) (move T j x) i =
      ∑ a, (T i a : ℂ) * energy σ x a := by
  have h : (fun c b => ∑ c', T⁻¹ c c' * spatial (move T j x).1 c' b) = spatial x.1 := by
    funext c b
    have h1 : ∑ c', T⁻¹ c c' * ∑ a, T c' a * x.1 a b.succ =
        ((T⁻¹ * T) *ᵥ fun a => x.1 a b.succ) c := by
      rw [← mulVec_mulVec]
      rfl
    refine Eq.trans h1 ?_
    rw [nonsing_inv_mul T (isUnit_iff_ne_zero.2 hT), one_mulVec]
    rfl
  have h2 : (move T j x).1 i 0 = ∑ a, T i a * x.1 a 0 := rfl
  rw [energy, movedShift, h, h2]
  simp only [energy, mul_sub, Finset.sum_sub_distrib]
  push_cast
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

theorem measurable_movedShift (hσ : Measurable σ) : Measurable (movedShift T σ) := by
  refine measurable_pi_iff.2 fun i => Finset.measurable_sum _ fun a _ =>
    ((measurable_pi_apply a).comp (hσ.comp ?_)).const_mul _
  fun_prop

theorem exists_abs_movedShift_le (hσ : ∃ C, ∀ q i, |σ q i| ≤ C) :
    ∃ C, ∀ q i, |movedShift T σ q i| ≤ C := by
  obtain ⟨C, hC⟩ := hσ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  refine ⟨∑ i, ∑ a, |T i a| * C, fun q i => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => ?_).trans
    (Finset.single_le_sum (f := fun i => ∑ a, |T i a| * C) (fun i _ => Finset.sum_nonneg
      fun a _ => mul_nonneg (abs_nonneg _) hC0) (Finset.mem_univ i)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)

/-- **The exponent after the change of the momenta.** The matrix of the loop momenta is `Tᵀ * T`. -/
theorem sum_lineAt_eq (hQ : (E.Q y).IsSymm) (hT : loopBlock (E.Q y) = Tᵀ * T)
    (hj : ∀ a, a ≠ j → T a j = 0) (hT0 : T.det ≠ 0) {w : Fin 4 → ℝ}
    (hw : ∀ a, E.Q y (Fin.castSucc a) (Fin.last 4) = ∑ i, T i a * w i) (x : Point) :
    ∑ h, (y h : ℂ) * E.lineAt (gramAt σ j x) h =
      shifted (movedShift T σ) w (move T j x) +
        ((∑ h, y h * E.m h - E.Q y (Fin.last 4) (Fin.last 4) : ℝ) : ℂ) := by
  have h0 : ∑ a, ∑ b, (E.Q y a b : ℂ) * gramAt σ j x a b =
      ∑ μ, ∑ a, ∑ b, (E.Q y a b : ℂ) * (momAt σ j x a μ * momAt σ j x b μ) := by
    simp only [gramAt, Finset.mul_sum]
    exact sum_rotate _
  have f (μ : Fin 5) (z : Fin 4 → ℂ) (e : ℂ) (h1 : ∀ a, momAt σ j x (Fin.castSucc a) μ = z a)
      (h2 : momAt σ j x (Fin.last 4) μ = e) :=
    sum_form_snoc hQ hT hw z e (p := fun a => momAt σ j x a μ) h1 h2
  have g0 := f (Fin.castSucc 0) (fun a => energy σ x a) (-Complex.I) (momAt_zero j σ x)
    (by rw [momAt_ext]; rfl)
  have gL := f (Fin.last 4) (fun a => if a = j then (x.2 : ℂ) else 0) 0 (momAt_last j σ x)
    (by rw [momAt_ext]; rfl)
  have h3 (b : Fin 3) := f b.succ.castSucc (fun a => (x.1 a b.succ : ℂ)) 0
    (fun a => momAt_succ j σ x a b) (by rw [momAt_ext]; fin_cases b <;> rfl)
  rw [sum_lineAt, h0, Fin.sum_univ_castSucc, Fin.sum_univ_succ, gL, g0]
  simp only [h3]
  have h4 (i : Fin 4) : ∑ a, (T i a : ℂ) * (if a = j then (x.2 : ℂ) else 0) =
      if i = j then ((move T j x).2 : ℂ) else 0 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs with h
    · rw [h]
      simp [move]
    · rw [hj i h]
      simp
  have h5 (i : Fin 4) (b : Fin 3) : ∑ a, (T i a : ℂ) * (x.1 a b.succ : ℂ) =
      ((move T j x).1 i b.succ : ℂ) := by
    simp [move, moveLin_apply]
  simp only [h4, h5, ← energy_move (j := j) hT0 σ x, shifted]
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_add_distrib, ite_pow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  simp only [show (4 : Fin 5) = Fin.last 4 from rfl]
  have h7 : ∑ b : Fin 3, ∑ i, ((move T j x).1 i b.succ : ℂ) ^ 2 =
      ∑ i, ∑ b : Fin 3, ((move T j x).1 i b.succ : ℂ) ^ 2 := Finset.sum_comm
  rw [h7, Finset.sum_sub_distrib]
  have h6 : ∑ i, 2 * -Complex.I * w i * energy (movedShift T σ) (move T j x) i =
      -∑ i, 2 * Complex.I * w i * energy (movedShift T σ) (move T j x) i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h6]
  linear_combination (E.Q y (Fin.last 4) (Fin.last 4) : ℂ) * Complex.I_sq

/-! ### The Gaussian integral of a form -/

theorem exists_sizeSq_le_move (hT0 : T.det ≠ 0) (hj : 0 < T j j) :
    ∃ C, 0 < C ∧ ∀ x, sizeSq x ≤ C * sizeSq (move T j x) := by
  have h (x : Point) (a μ : Fin 4) : x.1 a μ = ∑ c, T⁻¹ a c * (move T j x).1 c μ := by
    have h1 : ∑ c, T⁻¹ a c * ∑ b, T c b * x.1 b μ = ((T⁻¹ * T) *ᵥ fun b => x.1 b μ) a := by
      rw [← mulVec_mulVec]
      rfl
    refine Eq.trans ?_ h1.symm
    rw [nonsing_inv_mul T (isUnit_iff_ne_zero.2 hT0), one_mulVec]
  refine ⟨∑ a, ∑ c, T⁻¹ a c ^ 2 + (T j j)⁻¹ ^ 2, by positivity, fun x => ?_⟩
  have h2 : ∑ a, ∑ μ, x.1 a μ ^ 2 ≤
      (∑ a, ∑ c, T⁻¹ a c ^ 2) * ∑ c, ∑ μ, (move T j x).1 c μ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_comm (f := fun c μ => (move T j x).1 c μ ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [h x a μ]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : x.2 ^ 2 = (T j j)⁻¹ ^ 2 * (move T j x).2 ^ 2 := by
    change _ = _ * (T j j * x.2) ^ 2
    field_simp
  have h4 : 0 ≤ (∑ a, ∑ c, T⁻¹ a c ^ 2) * (move T j x).2 ^ 2 := by positivity
  have h5 : 0 ≤ (T j j)⁻¹ ^ 2 * ∑ c, ∑ μ, (move T j x).1 c μ ^ 2 := by positivity
  rw [sizeSq, sizeSq, h3, add_mul, mul_add, mul_add]
  linarith

/-- The matrix `T` and the vector `w` for a form that is positive definite in the loop momenta. -/
theorem exists_move (hA : (loopBlock (E.Q y)).PosDef) (j : Fin 4) :
    ∃ (T : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ), loopBlock (E.Q y) = Tᵀ * T ∧
      (∀ a, a ≠ j → T a j = 0) ∧ 0 < T j j ∧ T.det ≠ 0 ∧
      (∀ a, E.Q y (Fin.castSucc a) (Fin.last 4) = ∑ i, T i a * w i) ∧
      schur (E.Q y) = E.Q y (Fin.last 4) (Fin.last 4) - ∑ i, w i ^ 2 := by
  obtain ⟨T, hT, h1, h2, h3⟩ := exists_factor hA j
  have hu := isUnit_iff_ne_zero.2 h3
  let v : Fin 4 → ℝ := fun a => E.Q y (Fin.castSucc a) (Fin.last 4)
  refine ⟨T, T⁻¹ᵀ *ᵥ v, hT, h1, h2, h3, fun a => ?_, ?_⟩
  · have h4 : v = Tᵀ *ᵥ (T⁻¹ᵀ *ᵥ v) := by
      rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul T hu, transpose_one, one_mulVec]
    exact congrFun h4 a
  · have h4 : (loopBlock (E.Q y))⁻¹ = T⁻¹ * T⁻¹ᵀ := by
      rw [hT, Matrix.mul_inv_rev, transpose_nonsing_inv]
    rw [schur, h4, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    exact (sq _).symm

theorem clap_lineAt_eq (hQ : (E.Q y).IsSymm) (hT : loopBlock (E.Q y) = Tᵀ * T)
    (hj : ∀ a, a ≠ j → T a j = 0) (hT0 : T.det ≠ 0) {w : Fin 4 → ℝ}
    (hw : ∀ a, E.Q y (Fin.castSucc a) (Fin.last 4) = ∑ i, T i a * w i) (x : Point) :
    clap (fun h x => E.lineAt (gramAt σ j x) h) y x =
      ((Real.exp (E.Q y (Fin.last 4) (Fin.last 4) - ∑ h, y h * E.m h) : ℝ) : ℂ) *
        Complex.exp (-shifted (movedShift T σ) w (move T j x)) := by
  rw [clap, sum_lineAt_eq hQ hT hj hT0 hw, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The exponential function of the variables decays**, with any power of the momenta. -/
theorem integrable_clap_lineAt (hd : 4 < d) (j : Fin 4) (hσ : Measurable σ)
    (hσ' : ∃ C, ∀ q i, |σ q i| ≤ C) (hQ : (E.Q y).IsSymm) (hA : (loopBlock (E.Q y)).PosDef)
    (C : ℝ) (m : ℕ) : Integrable (fun x => (C * (1 + sizeSq x)) ^ m *
      ‖clap (fun h x => E.lineAt (gramAt σ j x) h) y x‖) (dimMeasure d j) := by
  obtain ⟨T, w, hT, h1, h2, h3, h4, -⟩ := exists_move hA j
  obtain ⟨C₁, hC₁, h5⟩ := exists_norm_cexp_shifted_le (exists_abs_movedShift_le (T := T) hσ') w
  obtain ⟨C₂, hC₂, h6⟩ := exists_sizeSq_le_move (j := j) h3 h2
  set r := Real.exp (E.Q y (Fin.last 4) (Fin.last 4) - ∑ h, y h * E.m h)
  have hr : 0 < r := Real.exp_pos _
  simp only [clap_lineAt_eq hQ hT h1 h3 h4]
  refine ((integrable_decay hd j (inv_pos.2 hC₂) m).const_mul (|C| ^ m * (r * C₁))).mono'
    (Measurable.aestronglyMeasurable ?_) (.of_forall fun x => ?_)
  · exact (((measurable_const.add measurable_sizeSq).const_mul C).pow_const m).mul
      ((measurable_const.mul (((measurable_shifted (measurable_movedShift hσ) w).comp
        (measurable_move T j)).neg.cexp)).norm)
  · have h7 := sizeSq_nonneg x
    have h8 : Real.exp (-sizeSq (move T j x)) ≤ Real.exp (-C₂⁻¹ * sizeSq x) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_mul, neg_le_neg_iff, inv_mul_le_iff₀ hC₂]
      exact h6 x
    rw [norm_mul, norm_norm, norm_mul, norm_pow, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + sizeSq x),
      Real.norm_eq_abs]
    calc _ ≤ |C| ^ m * (1 + sizeSq x) ^ m * (r * (C₁ * Real.exp (-C₂⁻¹ * sizeSq x))) := by
          gcongr
          exact (h5 _).trans (mul_le_mul_of_nonneg_left h8 hC₁.le)
      _ = _ := by ring

/-- **The Gaussian integral over four loop momenta in `d` dimensions**, on the shifted energies. -/
theorem integral_clap_lineAt (hd : 4 < d) (j : Fin 4) (hσ : Measurable σ)
    (hσ' : ∃ C, ∀ q i, |σ q i| ≤ C) (hQ : (E.Q y).IsSymm) (hA : (loopBlock (E.Q y)).PosDef) :
    ∫ x, clap (fun h x => E.lineAt (gramAt σ j x) h) y x ∂dimMeasure d j =
      ((E.gauss d (-1) y : ℝ) : ℂ) := by
  obtain ⟨T, w, hT, h1, h2, h3, h4, h5⟩ := exists_move hA j
  simp only [clap_lineAt_eq hQ hT h1 h3 h4]
  have hτ := measurable_movedShift (T := T) hσ
  have hτ' := exists_abs_movedShift_le (T := T) hσ'
  have h0 : 0 < |T.det| := abs_pos.2 h3
  rw [integral_const_mul, ← integral_map (measurable_move T j).aemeasurable
    (f := fun x => Complex.exp (-shifted (movedShift T σ) w x))
      (measurable_shifted hτ w).neg.cexp.aestronglyMeasurable, map_move h1 h2 h3,
    integral_smul_measure, integral_shifted hd j hτ hτ' w,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have h6 : (loopBlock (E.Q y)).det ^ (-d / 2) = |T.det| ^ (-d) := by
    rw [hT, det_mul, det_transpose, ← abs_mul_abs_self, ← sq, ← Real.rpow_natCast,
      ← Real.rpow_mul h0.le]
    congr 1
    push_cast
    ring
  have h7 : Complex.exp (-∑ i, (w i : ℂ) ^ 2) = ((Real.exp (-∑ i, w i ^ 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h7, GaussForm.gauss, h6, h5, mul_left_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 3
  ring

/-! ### The size of the variables -/

theorem exists_norm_lineAt_le (E : GaussForm 4 K) (j : Fin 4)
    (hσ' : ∃ C, ∀ q i, |σ q i| ≤ C) :
    ∃ C, 0 < C ∧ ∀ h x, ‖E.lineAt (gramAt σ j x) h‖ ≤ C * (1 + sizeSq x) := by
  obtain ⟨C, hC⟩ := hσ'
  have hp (x : Point) (a μ : Fin 5) : ‖momAt σ j x a μ‖ ^ 2 ≤ (1 + C ^ 2) * (1 + sizeSq x) := by
    have h0 := sizeSq_nonneg x
    have hk (i μ : Fin 4) : x.1 i μ ^ 2 ≤ sizeSq x :=
      ((Finset.single_le_sum (f := fun μ => x.1 i μ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ μ)).trans (Finset.single_le_sum (f := fun i => ∑ μ, x.1 i μ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans
            (le_add_of_nonneg_right (sq_nonneg _))
    have ht : x.2 ^ 2 ≤ sizeSq x := le_add_of_nonneg_left (by positivity)
    have hr {s : ℝ} (hs : s ≤ sizeSq x + C ^ 2 + 1) : s ≤ (1 + C ^ 2) * (1 + sizeSq x) := by
      nlinarith [mul_nonneg (sq_nonneg C) h0]
    refine hr ?_
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [momAt_ext]
      fin_cases μ <;> simp <;> positivity
    · refine Fin.lastCases ?_ (fun μ => Fin.cases ?_ (fun b => ?_) μ) μ
      · rw [momAt_last]
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg C]
        · simp
          positivity
      · have h1 : ‖energy σ x i‖ ^ 2 = x.1 i 0 ^ 2 + σ (spatial x.1) i ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [energy]
          ring
        have h2 := sq_le_sq' (abs_le.1 (hC (spatial x.1) i)).1 (abs_le.1 (hC (spatial x.1) i)).2
        rw [show Fin.castSucc (0 : Fin 4) = 0 from rfl, momAt_zero, h1]
        have := hk i 0
        linarith
      · rw [momAt_succ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have := hk i b.succ
        nlinarith [sq_nonneg C]
  have hG (x : Point) (a b : Fin 5) :
      ‖gramAt σ j x a b‖ ≤ 5 * ((1 + C ^ 2) * (1 + sizeSq x)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      ((1 + C ^ 2) * (1 + sizeSq x)) fun μ _ => ?_).trans_eq
      (by simp))
    rw [norm_mul]
    have h1 := hp x a μ
    have h2 := hp x b μ
    nlinarith [sq_nonneg (‖momAt σ j x a μ‖ - ‖momAt σ j x b μ‖)]
  refine ⟨1 + ∑ h, ((∑ a, ∑ b, |E.B h a b|) * (5 * (1 + C ^ 2)) + |E.m h|), by positivity,
    fun h x => ?_⟩
  have h0 := sizeSq_nonneg x
  have h1 : ‖E.lineAt (gramAt σ j x) h‖ ≤
      ((∑ a, ∑ b, |E.B h a b|) * (5 * (1 + C ^ 2)) + |E.m h|) * (1 + sizeSq x) := by
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, Complex.norm_real, Real.norm_eq_abs]
    refine add_le_add ?_ (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
    rw [mul_assoc, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hG x a b) (abs_nonneg _)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  refine (Finset.single_le_sum (f := fun h => (∑ a, ∑ b, |E.B h a b|) * (5 * (1 + C ^ 2)) +
    |E.m h|) (fun h _ => by positivity) (Finset.mem_univ h)).trans ?_
  linarith

theorem measurable_lineAt (E : GaussForm 4 K) (j : Fin 4) (hσ : Measurable σ) (h : Fin K) :
    Measurable fun x => E.lineAt (gramAt σ j x) h := by
  have hp (a μ : Fin 5) : Measurable fun x => momAt σ j x a μ := by
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [momAt_ext]
      exact measurable_const
    · refine Fin.lastCases ?_ (fun μ => Fin.cases ?_ (fun b => ?_) μ) μ
      · simp only [momAt_last]
        split_ifs
        · fun_prop
        · fun_prop
      · simp only [show Fin.castSucc (0 : Fin 4) = 0 from rfl, momAt_zero]
        exact measurable_energy hσ i
      · simp only [momAt_succ]
        fun_prop
  unfold GaussForm.lineAt gramAt
  exact (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    (Finset.measurable_sum _ fun μ _ => (hp a μ).mul (hp b μ)).const_mul _).add_const _

end QED.DimReg

end
