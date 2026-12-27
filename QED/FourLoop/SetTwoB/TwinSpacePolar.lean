/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceMean
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Squares and angles as coordinates on pairs of momenta

Spherical coordinates for both momenta, those of the second one relative to a frame which contains
the fixed direction and the first momentum, give a measure preserving map from eight parameters.
The five letters depend on five of them only, and the other three integrate to a constant.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace PolarMean

/-! ### Measures with a density on a set -/

/-- The measure on `s` with density `f`. -/
def dens {X : Type*} [MeasureSpace X] (s : Set X) (f : X → ℝ) : Measure X :=
  (volume.restrict s).withDensity fun x => ENNReal.ofReal (f x)

instance {X : Type*} [MeasureSpace X] [SFinite (volume : Measure X)] (s : Set X) (f : X → ℝ) :
    SFinite (dens s f) := by unfold dens; infer_instance

theorem dens_prod {X Y : Type*} [MeasureSpace X] [MeasureSpace Y] [SFinite (volume : Measure X)]
    [SFinite (volume : Measure Y)] {s : Set X} {t : Set Y} {f : X → ℝ} {g : Y → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hf : Measurable f) (hg : Measurable g)
    (h₀ : ∀ x ∈ s, 0 ≤ f x) :
    (dens s f).prod (dens t g) = dens (s ×ˢ t) fun z => f z.1 * g z.2 := by
  simp only [dens]
  rw [prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal, Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem (hs.prod ht) fun z hz => ?_)
  exact (ENNReal.ofReal_mul (h₀ _ hz.1)).symm

theorem lintegral_dens {X : Type*} [MeasureSpace X] (s : Set X) {f : X → ℝ} (hf : Measurable f)
    {g : X → ENNReal} (hg : Measurable g) :
    ∫⁻ x, g x ∂dens s f = ∫⁻ x in s, ENNReal.ofReal (f x) * g x := by
  rw [dens, lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hg]
  rfl

theorem integrable_dens {X : Type*} [MeasureSpace X] {s : Set X} (hs : MeasurableSet s) {f : X → ℝ}
    (hf : Measurable f) (h₀ : ∀ x ∈ s, 0 ≤ f x) (g : X → ℂ) :
    (Integrable g (dens s f) ↔ IntegrableOn (fun x => (f x : ℂ) * g x) s) ∧
      ∫ x, g x ∂dens s f = ∫ x in s, (f x : ℂ) * g x := by
  have hl : ∀ᵐ x ∂volume.restrict s, ENNReal.ofReal (f x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (ENNReal.ofReal (f x)).toReal • g x) =ᵐ[volume.restrict s]
      fun x => (f x : ℂ) * g x := ae_restrict_of_forall_mem hs fun x hx => by
    simp only [ENNReal.toReal_ofReal (h₀ x hx), Complex.real_smul]
  refine ⟨?_, ?_⟩
  · rw [dens, integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal hl]
    exact integrable_congr he
  · rw [dens, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal hl]
    exact integral_congr_ae he

/-! ### Polar coordinates in planes -/

/-- The radial measure `rⁿ dr`. -/
def radial (n : ℕ) : Measure ℝ := dens (Ioi 0) fun r => r ^ n
/-- The polar measure `sinⁿ`. -/
def polar (n : ℕ) : Measure ℝ := dens (Icc 0 π) fun a => sin a ^ n
/-- The measure of the full circle. -/
def circle : Measure ℝ := volume.restrict (Ioo (-π) π)
/-- The measure of the squares. -/
def squares : Measure ℝ := dens (Ioi 0) fun s => s / 2

instance (n : ℕ) : SFinite (radial n) := by unfold radial; infer_instance
instance (n : ℕ) : SFinite (polar n) := by unfold polar; infer_instance
instance : SFinite circle := by unfold circle; infer_instance
instance : SFinite squares := by unfold squares; infer_instance

/-- Polar coordinates. -/
def plane (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * cos p.2, p.1 * sin p.2)

theorem plane_cont : Continuous plane := by unfold plane; fun_prop

theorem target_eq : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl

theorem polar_open (n : ℕ) : polar n = dens (Ioo 0 π) fun a => sin a ^ n := by
  rw [polar, dens, dens, Measure.restrict_congr_set Ioo_ae_eq_Icc]

theorem half_plane (n : ℕ) : MeasurePreserving plane ((radial (n + 1)).prod (polar n))
    ((volume : Measure ℝ).prod (radial n)) := by
  have mT : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) := measurableSet_Ioi.prod measurableSet_Ioo
  have mH : MeasurableSet ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have h₁ : (radial (n + 1)).prod (polar n) =
      dens (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) fun z => z.1 ^ (n + 1) * sin z.2 ^ n := by
    rw [polar_open]
    exact dens_prod measurableSet_Ioi measurableSet_Ioo (by fun_prop) (by fun_prop)
      fun x hx => pow_nonneg (le_of_lt hx) _
  have h₂ : (volume : Measure ℝ).prod (radial n) =
      dens ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) fun z => 1 * z.2 ^ n := by
    have : (volume : Measure ℝ) = dens univ fun _ => 1 := by simp [dens]
    conv_lhs => rw [this]
    exact dens_prod MeasurableSet.univ measurableSet_Ioi measurable_const (by fun_prop)
      fun _ _ => zero_le_one
  refine ⟨plane_cont.measurable, ?_⟩
  rw [h₁, h₂]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf plane_cont.measurable, lintegral_dens _ (by fun_prop)
    (g := fun a => f (plane a)) (hf.comp plane_cont.measurable),
    lintegral_dens _ (by fun_prop) hf, ← lintegral_indicator mH,
    ← lintegral_comp_polarCoord_symm, ← lintegral_indicator mT,
    ← lintegral_indicator polarCoord.open_target.measurableSet]
  refine lintegral_congr fun p => ?_
  have hp (p : ℝ × ℝ) : polarCoord.symm p = plane p := rfl
  simp only [hp, target_eq]
  obtain ⟨r, a⟩ := p
  by_cases hr : 0 < r
  · by_cases ha : a ∈ Ioo 0 π
    · have hs := sin_pos_of_mem_Ioo ha
      rw [indicator_of_mem (show (r, a) ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 π from ⟨hr, ha⟩), indicator_of_mem
        (show (r, a) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π from ⟨hr, by linarith [ha.1, pi_pos], ha.2⟩),
        indicator_of_mem (show plane (r, a) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) from
          ⟨trivial, mul_pos hr hs⟩), smul_eq_mul,
        ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
      congr 2
      simp only [plane]
      ring
    · rw [indicator_of_notMem (fun h => ha h.2)]
      by_cases hb : a ∈ Ioo (-π) π
      · have hs : sin a ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le
          (not_lt.mp fun h => ha ⟨h, hb.2⟩) hb.1.le
        rw [indicator_of_mem (show (r, a) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π from ⟨hr, hb⟩),
          indicator_of_notMem, smul_zero]
        exact fun h => (mul_nonpos_of_nonneg_of_nonpos hr.le hs).not_gt h.2
      · rw [indicator_of_notMem fun h => hb h.2]
  · rw [indicator_of_notMem fun h => hr h.1, indicator_of_notMem fun h => hr h.1]

theorem full_plane : MeasurePreserving plane ((radial 1).prod circle)
    ((volume : Measure ℝ).prod volume) := by
  have hc : circle = dens (Ioo (-π) π) fun _ => 1 := by simp [dens, circle]
  have h₁ : (radial 1).prod circle = dens (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) fun z => z.1 ^ 1 * 1 := by
    rw [hc]
    exact dens_prod measurableSet_Ioi measurableSet_Ioo (by fun_prop) measurable_const
      fun x hx => pow_nonneg (le_of_lt hx) _
  refine ⟨plane_cont.measurable, ?_⟩
  rw [h₁, ← Measure.volume_eq_prod]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf plane_cont.measurable, lintegral_dens _ (by fun_prop)
    (g := fun a => f (plane a)) (hf.comp plane_cont.measurable),
    ← lintegral_comp_polarCoord_symm, target_eq]
  refine lintegral_congr fun p => ?_
  rw [pow_one, mul_one, smul_eq_mul]
  rfl

theorem root_map : MeasurePreserving (fun s => √s) squares (radial 3) := by
  have hm : Measurable fun s : ℝ => √s := by fun_prop
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hi : (fun s : ℝ => √s) '' Ioi 0 = Ioi 0 := by
    ext r
    refine ⟨?_, fun hr => ⟨r ^ 2, pow_pos hr 2, sqrt_sq (le_of_lt hr)⟩⟩
    rintro ⟨s, hs, rfl⟩
    exact sqrt_pos.mpr hs
  have hj : InjOn (fun s : ℝ => √s) (Ioi 0) := fun a ha b _ h =>
    (sqrt_inj (le_of_lt ha) (le_of_lt ‹b ∈ Ioi (0 : ℝ)›)).mp h
  rw [lintegral_map hf hm, squares, radial, lintegral_dens _ (by fun_prop)
    (g := fun a => f √a) (hf.comp hm),
    lintegral_dens _ (by fun_prop) hf]
  conv_rhs => rw [← hi]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun s hs => (hasDerivAt_sqrt (ne_of_gt hs)).hasDerivWithinAt) hj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hp := sqrt_pos.mpr hs
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
  congr 2
  have := sq_sqrt (le_of_lt hs)
  field_simp
  linear_combination -this

/-! ### Spherical coordinates -/

/-- One more dimension: the new component and the old radius in polar coordinates. -/
theorem climb {K Z : Type*} [MeasurableSpace K] [MeasurableSpace Z] {κ : Measure K} [SFinite κ]
    {ν : Measure Z} [SFinite ν] {n : ℕ} {D : ℝ × K → Z}
    (hD : MeasurePreserving D ((radial n).prod κ) ν) :
    MeasurePreserving (fun p : ℝ × ℝ × K => (p.1 * cos p.2.1, D (p.1 * sin p.2.1, p.2.2)))
      ((radial (n + 1)).prod ((polar n).prod κ)) ((volume : Measure ℝ).prod ν) :=
  ((MeasurePreserving.id volume).prod hD).comp
    ((measurePreserving_prodAssoc volume (radial n) κ).comp
      (((half_plane n).prod (MeasurePreserving.id κ)).comp
        (measurePreserving_prodAssoc (radial (n + 1)) (polar n) κ).symm))

/-- The parameters of one momentum: its square and three angles. -/
abbrev Param := ℝ × ℝ × ℝ × ℝ

/-- The measure of the parameters. -/
def weight : Measure Param := squares.prod ((polar 2).prod ((polar 1).prod circle))

instance : SFinite weight := by unfold weight; infer_instance

/-- A vector from its components. -/
def vec (x : ℝ × ℝ × ℝ × ℝ) : Vec4 := WithLp.toLp 2 ![x.1, x.2.1, x.2.2.1, x.2.2.2]

theorem vec_map : MeasurePreserving vec := by
  have h : MeasurePreserving (fun x : ℝ × ℝ × ℝ × ℝ => (![x.1, x.2.1, x.2.2.1, x.2.2.2] :
      Fin 4 → ℝ)) := by
    have hm : Measurable (fun x : ℝ × ℝ × ℝ × ℝ => (![x.1, x.2.1, x.2.2.1, x.2.2.2] :
        Fin 4 → ℝ)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have he : (fun x : ℝ × ℝ × ℝ × ℝ => (![x.1, x.2.1, x.2.2.1, x.2.2.2] : Fin 4 → ℝ)) ⁻¹'
        univ.pi s = s 0 ×ˢ s 1 ×ˢ s 2 ×ˢ s 3 := by
      ext x
      simp [Fin.forall_fin_succ]
    rw [he, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp [Fin.prod_univ_succ]
  exact (PiLp.volume_preserving_toLp (Fin 4)).comp h

/-- The components in spherical coordinates. -/
def sphere (p : Param) : Vec4 := vec (√p.1 * cos p.2.1, √p.1 * sin p.2.1 * cos p.2.2.1,
  √p.1 * sin p.2.1 * sin p.2.2.1 * cos p.2.2.2, √p.1 * sin p.2.1 * sin p.2.2.1 * sin p.2.2.2)

theorem sphere_map : MeasurePreserving sphere weight volume :=
  vec_map.comp ((climb (climb full_plane)).comp (root_map.prod (MeasurePreserving.id _)))

/-! ### The frame of the first momentum -/

/-- The first momentum turned into the plane of the first two basis vectors. -/
def axis (p : Param) : Vec4 := vec (√p.1 * cos p.2.1, √p.1 * sin p.2.1, 0, 0)

theorem inner_vec (x y : ℝ × ℝ × ℝ × ℝ) : inner ℝ (vec x) (vec y) =
    x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2 := by
  simp only [vec, PiLp.inner_apply, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sphere (p : Param) : ‖sphere p‖ ^ 2 = √p.1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sphere, inner_vec]
  linear_combination (√p.1 ^ 2) * sin_sq_add_cos_sq p.2.1 +
    (√p.1 ^ 2 * sin p.2.1 ^ 2) * sin_sq_add_cos_sq p.2.2.1 +
    (√p.1 ^ 2 * sin p.2.1 ^ 2 * sin p.2.2.1 ^ 2) * sin_sq_add_cos_sq p.2.2.2

theorem norm_axis (p : Param) : ‖axis p‖ = ‖sphere p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sphere, ← real_inner_self_eq_norm_sq, axis, inner_vec]
  linear_combination (√p.1 ^ 2) * sin_sq_add_cos_sq p.2.1

/-- A reflection which exchanges the first momentum and its image in the plane. -/
def turn (p : Param) : Vec4 ≃ₗᵢ[ℝ] Vec4 := (ℝ ∙ (axis p - sphere p))ᗮ.reflection

theorem turn_axis (p : Param) : turn p (axis p) = sphere p :=
  Submodule.reflection_sub (norm_axis p)

theorem turn_apply (p : Param) (l : Vec4) : turn p l = l - (2 * (inner ℝ (axis p - sphere p) l /
    ‖axis p - sphere p‖ ^ 2)) • (axis p - sphere p) := by
  rw [turn, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, neg_sub, mul_smul]
  congr 1
  rw [two_smul, two_smul]

theorem turn_zero (p : Param) (l : Vec4) : turn p l 0 = l 0 := by
  have h : (axis p - sphere p) 0 = 0 := by simp [axis, sphere, vec]
  rw [turn_apply, PiLp.sub_apply, PiLp.smul_apply, h, smul_zero, sub_zero]

theorem vec_cont : Continuous vec := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem sphere_cont : Continuous sphere := vec_cont.comp (by fun_prop)
theorem axis_cont : Continuous axis := vec_cont.comp (by fun_prop)

theorem turn_measurable : Measurable fun z : Param × Param => turn z.1 (sphere z.2) := by
  have h₁ : Measurable fun z : Param × Param => axis z.1 - sphere z.1 :=
    ((axis_cont.sub sphere_cont).comp continuous_fst).measurable
  have h₂ : Measurable fun z : Param × Param => sphere z.2 :=
    (sphere_cont.comp continuous_snd).measurable
  simp only [turn_apply]
  exact h₂.sub ((((continuous_inner.measurable.comp (h₁.prodMk h₂)).div
    (h₁.norm.pow_const 2)).const_mul 2).smul h₁)

/-- Eight parameters for the two momenta. -/
def pair (z : Param × Param) : Vec4 × Vec4 := (sphere z.1, turn z.1 (sphere z.2))

theorem pair_map : MeasurePreserving pair (weight.prod weight) volume := by
  rw [Measure.volume_eq_prod]
  refine sphere_map.skew_product (g := fun p q => turn p (sphere q)) turn_measurable
    (Eventually.of_forall fun p => ?_)
  exact ((turn p).measurePreserving.comp sphere_map).map_eq

/-- The letters depend on five parameters only. -/
theorem letters_pair (z : Param × Param) : letters (pair z) =
    point (√z.1.1 ^ 2) (√z.2.1 ^ 2) (z.1.2.1, z.2.2.1, z.2.2.2.1) := by
  obtain ⟨p, q⟩ := z
  have h₁ : ‖turn p (sphere q)‖ ^ 2 = √q.1 ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, norm_sphere]
  have h₂ : inner ℝ (sphere p) (turn p (sphere q)) =
      √p.1 * √q.1 * (cos p.2.1 * cos q.2.1 + sin p.2.1 * sin q.2.1 * cos q.2.2.1) := by
    rw [← turn_axis p, LinearIsometryEquiv.inner_map_map, axis, sphere, inner_vec]
    ring
  have h₃ : sphere p 0 = √p.1 * cos p.2.1 := rfl
  have h₄ : turn p (sphere q) 0 = √q.1 * cos q.2.1 := by rw [turn_zero]; rfl
  simp only [letters, pair, point, h₁, h₂, h₃, h₄, norm_sphere, sqrt_sq (sqrt_nonneg _), mul_assoc]

/-! ### Reordering the parameters -/

theorem exchange {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) [SFinite a]
    [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun z : (A × B) × C × D => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) :=
  (measurePreserving_prodAssoc a c (b.prod d)).symm.comp
    (((MeasurePreserving.id a).prod ((measurePreserving_prodAssoc c b d).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id d)).comp
        (measurePreserving_prodAssoc b c d).symm))).comp
          (measurePreserving_prodAssoc a b (c.prod d)))

/-- The measure of the five parameters. -/
def five : Measure ((ℝ × ℝ) × ℝ × ℝ × ℝ) :=
  (squares.prod squares).prod ((polar 2).prod ((polar 2).prod (polar 1)))

/-- The measure of the three superfluous angles. -/
def rest : Measure ((ℝ × ℝ) × ℝ) := ((polar 1).prod circle).prod circle

instance : SFinite five := by unfold five; infer_instance
instance : SFinite rest := by unfold rest; infer_instance

/-- The eight parameters in the order five plus three. -/
def order (z : ((ℝ × ℝ) × ℝ × ℝ × ℝ) × (ℝ × ℝ) × ℝ) : Param × Param :=
  ((z.1.1.1, z.1.2.1, z.2.1), (z.1.1.2, z.1.2.2.1, z.1.2.2.2, z.2.2))

theorem order_map : MeasurePreserving order (five.prod rest) (weight.prod weight) :=
  (exchange squares squares ((polar 2).prod ((polar 1).prod circle))
    ((polar 2).prod ((polar 1).prod circle))).comp
    (((MeasurePreserving.id (squares.prod squares)).prod
      (((MeasurePreserving.id ((polar 2).prod ((polar 1).prod circle))).prod
        (measurePreserving_prodAssoc (polar 2) (polar 1) circle)).comp
          (exchange (polar 2) ((polar 2).prod (polar 1)) ((polar 1).prod circle) circle))).comp
      (measurePreserving_prodAssoc (squares.prod squares)
        ((polar 2).prod ((polar 2).prod (polar 1))) (((polar 1).prod circle).prod circle)))

/-! ### The constant and the density -/

theorem polar_mass : polar 1 univ = 2 := by
  have h := lintegral_dens (Icc (0 : ℝ) π) (f := fun a => sin a ^ 1) (by fun_prop)
    (measurable_const (a := (1 : ENNReal)))
  rw [lintegral_one] at h
  rw [polar, h]
  simp only [mul_one, pow_one]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (continuous_sin.continuousOn.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun a ha => sin_nonneg_of_mem_Icc ha),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le, integral_sin]
  norm_num

theorem rest_mass : rest univ = ENNReal.ofReal (8 * π ^ 2) := by
  have h : circle univ = ENNReal.ofReal (2 * π) := by
    rw [circle, Measure.restrict_apply_univ, Real.volume_Ioo]
    congr 1
    ring
  rw [rest, ← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod, polar_mass, h,
    show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

instance : IsFiniteMeasure rest := ⟨by rw [rest_mass]; exact ENNReal.ofReal_lt_top⟩

theorem rest_ne : rest ≠ 0 := fun h => by
  have := rest_mass
  rw [h, Measure.coe_zero, Pi.zero_apply, eq_comm, ENNReal.ofReal_eq_zero] at this
  exact this.not_gt (by positivity)

theorem five_eq : five = dens (quadrant ×ˢ angles) fun z =>
    z.1.1 / 2 * (z.1.2 / 2) * (sin z.2.1 ^ 2 * (sin z.2.2.1 ^ 2 * sin z.2.2.2 ^ 1)) := by
  have m := measurableSet_Icc (a := (0 : ℝ)) (b := π)
  have q := measurableSet_Ioi (a := (0 : ℝ))
  rw [five, squares, polar, polar, dens_prod q q (by fun_prop) (by fun_prop)
      fun x hx => (half_pos hx).le,
    dens_prod m m (by fun_prop) (by fun_prop) fun _ _ => sq_nonneg _,
    dens_prod m (m.prod m) (by fun_prop) (by fun_prop) fun _ _ => sq_nonneg _,
    dens_prod (q.prod q) (m.prod (m.prod m)) (by fun_prop) (by fun_prop)
      fun x hx => mul_nonneg (half_pos hx.1).le (half_pos hx.2).le]
  rfl

end PolarMean

open PolarMean in
/-- Squares and angles as coordinates on pairs of momenta. -/
theorem polar : Polar := by
  intro F hF
  let H : (ℝ × ℝ) × ℝ × ℝ × ℝ → ℂ := fun z => F (point (√z.1.1 ^ 2) (√z.1.2 ^ 2) z.2)
  have hg := pair_map.comp order_map
  have he : (fun k : Vec4 × Vec4 => F (letters k)) ∘ (pair ∘ order) =
      fun z : ((ℝ × ℝ) × ℝ × ℝ × ℝ) × (ℝ × ℝ) × ℝ => H z.1 := by
    funext z
    simp only [Function.comp_apply, letters_pair]
    rfl
  have i₁ : Integrable (fun z : ((ℝ × ℝ) × ℝ × ℝ × ℝ) × (ℝ × ℝ) × ℝ => H z.1) (five.prod rest) := by
    rw [← he]
    exact hg.integrable_comp_of_integrable hF
  have i₂ : Integrable H five := i₁.of_comp_fst rest_ne
  have e₁ : ∫ k : Vec4 × Vec4, F (letters k) = ((8 * π ^ 2 : ℝ) : ℂ) * ∫ z, H z ∂five := by
    have hm := integral_map (μ := five.prod rest) hg.measurable.aemeasurable
      (by rw [hg.map_eq]; exact hF.aestronglyMeasurable)
    rw [hg.map_eq] at hm
    rw [hm]
    have := integral_fun_fst (μ := five) (ν := rest) H
    rw [Measure.real, rest_mass, ENNReal.toReal_ofReal (by positivity), Complex.real_smul] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun z => congrFun he z)
  have mq : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have ma : MeasurableSet angles :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hd := integrable_dens (mq.prod ma) (f := fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
    z.1.1 / 2 * (z.1.2 / 2) * (sin z.2.1 ^ 2 * (sin z.2.2.1 ^ 2 * sin z.2.2.2 ^ 1)))
    (by fun_prop) (fun z hz => by
      have h₁ : 0 < z.1.1 := hz.1.1
      have h₂ : 0 < z.1.2 := hz.1.2
      have h₃ : 0 ≤ sin z.2.2.2 := sin_nonneg_of_mem_Icc hz.2.2.2
      positivity) H
  rw [← five_eq] at hd
  have i₃ := hd.1.mp i₂
  have key (z : ℝ × ℝ) (hz : z ∈ quadrant) :
      ∫ w in angles, ((z.1 / 2 * (z.2 / 2) * (sin w.1 ^ 2 * (sin w.2.1 ^ 2 * sin w.2.2 ^ 1)) : ℝ) :
        ℂ) * H (z, w) = ((π ^ 2 / 8 : ℝ) : ℂ) * (((z.1 * z.2 : ℝ) : ℂ) * mean F z.1 z.2) := by
    have h (w : ℝ × ℝ × ℝ) : ((z.1 / 2 * (z.2 / 2) *
        (sin w.1 ^ 2 * (sin w.2.1 ^ 2 * sin w.2.2 ^ 1)) : ℝ) : ℂ) * H (z, w) =
          ((z.1 * z.2 / 4 : ℝ) : ℂ) * ((jacobian w : ℂ) * F (point z.1 z.2 w)) := by
      simp only [H, sq_sqrt (le_of_lt hz.1), sq_sqrt (le_of_lt hz.2), jacobian]
      push_cast
      ring
    simp only [h]
    rw [integral_const_mul, mean]
    have := Complex.ofReal_ne_zero.mpr pi_ne_zero
    push_cast
    field_simp
    ring
  have i₄ := i₃
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at i₄
  have i₅ : IntegrableOn (fun z : ℝ × ℝ => ((π ^ 2 / 8 : ℝ) : ℂ) *
      (((z.1 * z.2 : ℝ) : ℂ) * mean F z.1 z.2)) quadrant :=
    i₄.integral_prod_left.congr (ae_restrict_of_forall_mem mq key)
  have hc : ((π ^ 2 / 8 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp i₅, ?_⟩
  rw [Measure.volume_eq_prod] at i₃
  rw [e₁, hd.2, Measure.volume_eq_prod, setIntegral_prod _ i₃, setIntegral_congr_fun mq key,
    integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  ring
end
end QED.ChainPilot.Twin.Space
end
