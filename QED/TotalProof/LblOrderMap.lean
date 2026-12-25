/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblOrderForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp

/-!
# The six orderings of the three momenta: changes of variables

The shapes of triangles are described by the squares `(a, 1, c)` of the sides, in the open set
`shapePlane`. A function `H` of the three squares that is homogeneous of degree `-3` has the same
integral over the shapes for each of the six orderings of its arguments:

* `shape_swap`: exchange of the first and third side, `(a, c) ↦ (c, a)`;
* `shape_inv`: exchange of the first and second side, `(a, c) ↦ (1 / a, c / a)`.

The variables `(q, t)` of `shapeDomain` are related to `(a, c)` by `a = q²`, `c = q² + 2 q t + 1`
(`integral_shapePlane`). The result is `integral_shapeClosed`.
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### Shapes -/

theorem Shape.swap₂₃ {a b c : ℝ} (h : Shape a b c) : Shape a c b := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  exact ⟨⟨h1, h3, h2⟩, by rwa [triDisc_swap₂₃], by rwa [add_comm], h7, h6⟩

theorem Shape.swap₁₂ {a b c : ℝ} (h : Shape a b c) : Shape b a c := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  exact ⟨⟨h2, h1, h3⟩, by rwa [triDisc_swap₁₂], h6, h5, by rwa [add_comm]⟩

theorem Shape.swap₁₃ {a b c : ℝ} (h : Shape a b c) : Shape c b a :=
  h.swap₁₂.swap₂₃.swap₁₂

theorem Shape.smul {a b c l : ℝ} (hl : 0 < l) (h : Shape a b c) :
    Shape (l * a) (l * b) (l * c) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨⟨by positivity, by positivity, by positivity⟩, ?_, ?_, ?_, ?_⟩
  · rw [triDisc_smul]; exact mul_neg_of_pos_of_neg (by positivity) h4
  all_goals rw [← mul_add]; intro h; have := mul_left_cancel₀ hl.ne' h; contradiction

/-- The shapes `(a, 1, c)`. -/
def shapePlane : Set (ℝ × ℝ) := {p | Shape p.1 1 p.2}

private theorem measurableSet_shape {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {p | Shape (f p) 1 (g p)} := by
  have hL : Measurable fun p => triDisc (f p) 1 (g p) := by unfold triDisc; fun_prop
  have m1 : MeasurableSet {p | 0 < f p} := measurableSet_lt measurable_const hf
  have m2 : MeasurableSet {_p : ℝ × ℝ | (0 : ℝ) < 1} := MeasurableSet.const _
  have m3 : MeasurableSet {p | 0 < g p} := measurableSet_lt measurable_const hg
  have m4 : MeasurableSet {p | triDisc (f p) 1 (g p) < 0} := measurableSet_lt hL measurable_const
  have m5 : MeasurableSet {p | f p = 1 + g p} := measurableSet_eq_fun hf (hg.const_add 1)
  have m6 : MeasurableSet {p | 1 = f p + g p} := measurableSet_eq_fun measurable_const (hf.add hg)
  have m7 : MeasurableSet {p | g p = f p + 1} := measurableSet_eq_fun hg (hf.add_const 1)
  exact (m1.inter (m2.inter m3)).inter (m4.inter (m5.compl.inter (m6.compl.inter m7.compl)))

theorem measurableSet_shapePlane : MeasurableSet shapePlane :=
  measurableSet_shape measurable_fst measurable_snd

/-- Homogeneity of degree `-3` on the shapes. -/
def ShapeHom (H : ℝ → ℝ → ℝ → ℝ) : Prop := ∀ l a b c : ℝ, 0 < l → Shape a b c →
  H (l * a) (l * b) (l * c) = H a b c / l ^ 3

/-- `H` is integrable over the shapes with integral `I`. -/
def ShapeInt (H : ℝ → ℝ → ℝ → ℝ) (I : ℝ) : Prop :=
  IntegrableOn (fun p : ℝ × ℝ => H p.1 1 p.2) shapePlane ∧
    ∫ p in shapePlane, H p.1 1 p.2 = I

theorem ShapeInt.congr {H K : ℝ → ℝ → ℝ → ℝ} {I : ℝ} (h : ShapeInt H I)
    (e : ∀ᵐ p : ℝ × ℝ, Shape p.1 1 p.2 → H p.1 1 p.2 = K p.1 1 p.2) : ShapeInt K I := by
  have e' := (ae_restrict_iff' measurableSet_shapePlane (μ := volume)).2 e
  exact ⟨h.1.congr e', (integral_congr_ae e').symm.trans h.2⟩

theorem ShapeInt.add {H K : ℝ → ℝ → ℝ → ℝ} {I J : ℝ} (h : ShapeInt H I) (k : ShapeInt K J) :
    ShapeInt (fun a b c => H a b c + K a b c) (I + J) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩

theorem ShapeHom.swap {H : ℝ → ℝ → ℝ → ℝ} (h : ShapeHom H) : ShapeHom fun a b c => H c b a :=
  fun l a b c hl hs => h l c b a hl hs.swap₁₃

theorem ShapeHom.inv {H : ℝ → ℝ → ℝ → ℝ} (h : ShapeHom H) : ShapeHom fun a b c => H b a c :=
  fun l a b c hl hs => h l b a c hl hs.swap₁₂

/-- Exchange of the first and third side. -/
theorem shape_swap {H : ℝ → ℝ → ℝ → ℝ} {I : ℝ} (h : ShapeInt H I) :
    ShapeInt (fun a b c => H c b a) I := by
  have mp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have me : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hp : Prod.swap ⁻¹' shapePlane = shapePlane :=
    Set.ext fun p => ⟨fun h => Shape.swap₁₃ h, fun h => Shape.swap₁₃ h⟩
  have h1 := (mp.integrableOn_comp_preimage me (s := shapePlane)).2 h.1
  have h2 := mp.setIntegral_preimage_emb me (fun p : ℝ × ℝ => H p.1 1 p.2) shapePlane
  rw [hp] at h1 h2
  exact ⟨h1, h2.trans h.2⟩

private theorem haar_volume : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The linear map with the matrix `!![a, b; c, d]`. -/
private noncomputable def matMap (a b c d : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![a, b; c, d]).toContinuousLinearMap

private theorem det_matMap (a b c d : ℝ) : (matMap a b c d).det = a * d - b * c := by
  unfold matMap
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]

private theorem hasFDerivAt_matMap {f g : ℝ × ℝ → ℝ} {a b c d : ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hg : HasFDerivAt g (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p) : HasFDerivAt (fun p => (f p, g p)) (matMap a b c d) p := by
  unfold matMap
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  exact hf.prodMk hg

/-- The map `(a, c) ↦ (1 / a, c / a)`. -/
private noncomputable def invMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1⁻¹, p.2 * p.1⁻¹)

private theorem shape_invMap {p : ℝ × ℝ} (hp : p ∈ shapePlane) : invMap p ∈ shapePlane := by
  have h0 : 0 < p.1 := hp.1.1
  have h := (Shape.swap₁₂ hp).smul (inv_pos.2 h0)
  rw [mul_one, inv_mul_cancel₀ h0.ne', mul_comm] at h
  exact h

private theorem invMap_invMap {p : ℝ × ℝ} (hp : p ∈ shapePlane) : invMap (invMap p) = p := by
  have h0 : p.1 ≠ 0 := hp.1.1.ne'
  ext <;> simp [invMap, h0]

private theorem invMap_image : invMap '' shapePlane = shapePlane := by
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩; exact shape_invMap hr
  · exact fun hp => ⟨invMap p, shape_invMap hp, invMap_invMap hp⟩

private theorem hasFDerivAt_invMap {p : ℝ × ℝ} (h : p.1 ≠ 0) :
    HasFDerivAt invMap (matMap (-(p.1 ^ 2)⁻¹) 0 (-(p.2 * (p.1 ^ 2)⁻¹)) p.1⁻¹) p := by
  have h0 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h1 := (hasDerivAt_inv h).comp_hasFDerivAt p h0
  refine hasFDerivAt_matMap (h1.congr_fderiv ?_) ((hasFDerivAt_snd.mul h1).congr_fderiv ?_)
  · rw [zero_smul, add_zero]
  · ext <;> simp

/-- Exchange of the first and second side. -/
theorem shape_inv {H : ℝ → ℝ → ℝ → ℝ} {I : ℝ} (hH : ShapeHom H) (h : ShapeInt H I) :
    ShapeInt (fun a b c => H b a c) I := by
  have hd : ∀ p ∈ shapePlane, HasFDerivWithinAt invMap
      (matMap (-(p.1 ^ 2)⁻¹) 0 (-(p.2 * (p.1 ^ 2)⁻¹)) p.1⁻¹) shapePlane p := fun p hp =>
    (hasFDerivAt_invMap hp.1.1.ne').hasFDerivWithinAt
  have hi : InjOn invMap shapePlane := fun p hp r hr e => by
    rw [← invMap_invMap hp, e, invMap_invMap hr]
  have key : EqOn (fun p : ℝ × ℝ => |(matMap (-(p.1 ^ 2)⁻¹) 0 (-(p.2 * (p.1 ^ 2)⁻¹)) p.1⁻¹).det| •
      H (invMap p).1 1 (invMap p).2) (fun p => H 1 p.1 p.2) shapePlane := by
    intro p hp
    have h0 : 0 < p.1 := hp.1.1
    have e := hH p.1⁻¹ 1 p.1 p.2 (inv_pos.2 h0) (Shape.swap₁₂ hp)
    rw [mul_one, inv_mul_cancel₀ h0.ne', mul_comm p.1⁻¹ p.2] at e
    have ed : |(-(p.1 ^ 2)⁻¹) * p.1⁻¹ - 0 * (-(p.2 * (p.1 ^ 2)⁻¹))| = p.1⁻¹ ^ 3 := by
      rw [show (-(p.1 ^ 2)⁻¹) * p.1⁻¹ - 0 * (-(p.2 * (p.1 ^ 2)⁻¹)) = -(p.1⁻¹ ^ 3) by ring,
        abs_neg, abs_of_pos (by positivity)]
    simp only [det_matMap, ed, invMap, e, smul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity)
  have := haar_volume
  have a1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_shapePlane hd hi (fun p : ℝ × ℝ => H p.1 1 p.2)).1 (by
      rw [invMap_image]; exact h.1)
  have a2 := integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_shapePlane hd hi (fun p : ℝ × ℝ => H p.1 1 p.2)
  rw [invMap_image, h.2, setIntegral_congr_fun measurableSet_shapePlane key] at a2
  exact ⟨a1.congr_fun key measurableSet_shapePlane, a2.symm⟩

/-! ### The variables `(q, t)` -/

/-- The shapes in the variables `(q, t)`. -/
private def shapeQT : Set (ℝ × ℝ) :=
  shapeDomain ∩ {p | Shape (p.1 ^ 2) 1 (thirdSq p.1 1 p.2)}

private theorem measurableSet_shapeDomain : MeasurableSet shapeDomain :=
  measurableSet_Ioi.prod measurableSet_Ioo

private theorem measurableSet_shapeQT : MeasurableSet shapeQT :=
  measurableSet_shapeDomain.inter
    (measurableSet_shape (by fun_prop) (by unfold thirdSq; fun_prop))

/-- Almost every `(q, t)` gives a shape without a right angle. -/
private theorem shape_ae : ∀ᵐ p : ℝ × ℝ, p ∈ shapeDomain → p ∈ shapeQT := by
  have key : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 ∧ p.2 ≠ -p.1 ∧ p.1 * p.2 ≠ -1 := by
    have hms : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0 ∧ p.2 ≠ -p.1 ∧ p.1 * p.2 ≠ -1} := by
      refine (measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        ((measurableSet_eq_fun measurable_snd measurable_fst.neg).compl.inter
          (measurableSet_eq_fun (measurable_fst.mul measurable_snd) measurable_const).compl)
    rw [Measure.ae_prod_iff_ae_ae hms]
    refine Filter.Eventually.of_forall fun q => ?_
    have h1 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    have h2 : ∀ᵐ t : ℝ, t ≠ -q := by simp [ae_iff]
    have h3 : ∀ᵐ t : ℝ, t ≠ -1 / q := by simp [ae_iff]
    filter_upwards [h1, h2, h3] with t a b c
    refine ⟨a, b, fun h => ?_⟩
    have hq : q ≠ 0 := by rintro rfl; simp at h
    exact c (by field_simp; linarith)
  filter_upwards [key] with p hp hd
  refine ⟨hd, ?_⟩
  obtain ⟨h1, h2, h3⟩ := hp
  have hq : 0 < p.1 := hd.1
  have ht : -1 < p.2 ∧ p.2 < 1 := hd.2
  have hd : 0 < 1 - p.2 ^ 2 := by nlinarith
  refine ⟨⟨by positivity, one_pos, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold thirdSq
    nlinarith [sq_nonneg (p.1 * p.2 + 1), mul_pos (pow_pos hq 2) hd, sq_nonneg (p.1 + p.2)]
  · unfold triDisc thirdSq; nlinarith [mul_pos (pow_pos hq 2) hd]
  · intro h; unfold thirdSq at h; exact h3 (by nlinarith)
  · intro h; unfold thirdSq at h
    have : p.1 * (p.1 + p.2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact hq.ne' h
    · exact h2 (by linarith)
  · intro h; unfold thirdSq at h
    have : p.1 * p.2 = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact hq.ne' h
    · exact h1 h

private theorem shapeQT_ae_eq : (shapeQT : Set (ℝ × ℝ)) =ᵐ[volume] shapeDomain := by
  filter_upwards [shape_ae] with p hp
  exact propext ⟨fun h => h.1, hp⟩

private noncomputable def sqMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1 ^ 2, thirdSq p.1 1 p.2)

private theorem hasFDerivAt_sqMap (p : ℝ × ℝ) :
    HasFDerivAt sqMap (matMap (2 * p.1) 0 (2 * p.1 + 2 * p.2) (2 * p.1)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h3 := h1.mul h1
  have h4 := ((h1.mul h2).const_mul 2).add h3
  have h5 := h4.add_const (1 : ℝ)
  refine hasFDerivAt_matMap ((h3.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_fderiv ?_)
    ((h5.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_fderiv ?_)
  · simp only [Pi.mul_apply]; ring
  · ext <;> simp; ring
  · simp only [thirdSq, Pi.add_apply, Pi.mul_apply]; ring
  · ext
    · simp; ring
    · simp

private theorem injOn_sqMap : InjOn sqMap shapeQT := by
  intro p hp r hr e
  have hp0 : 0 < p.1 := hp.1.1
  have hr0 : 0 < r.1 := hr.1.1
  have e1 : p.1 ^ 2 = r.1 ^ 2 := congrArg Prod.fst e
  have e2 : thirdSq p.1 1 p.2 = thirdSq r.1 1 r.2 := congrArg Prod.snd e
  have e3 : p.1 = r.1 := by nlinarith [sq_nonneg (p.1 - r.1)]
  unfold thirdSq at e2
  rw [e3] at e2
  exact Prod.ext e3 (mul_left_cancel₀ hr0.ne' (by linarith))

private theorem sqMap_image : sqMap '' shapeQT = shapePlane := by
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩; exact hr.2
  · intro hp
    have h0 : 0 < p.1 := hp.1.1
    have hL : triDisc p.1 1 p.2 < 0 := hp.2.1
    have hq := Real.sqrt_pos.2 h0
    have hs := Real.sq_sqrt h0.le
    set q := √p.1 with hqd
    have e2 : thirdSq q 1 ((p.2 - p.1 - 1) / (2 * q)) = p.2 := by
      unfold thirdSq; field_simp; rw [hs]; ring
    have e : sqMap (q, (p.2 - p.1 - 1) / (2 * q)) = p := Prod.ext hs e2
    refine ⟨(q, (p.2 - p.1 - 1) / (2 * q)), ⟨⟨hq, ?_⟩, ?_⟩, e⟩
    · unfold triDisc at hL
      have h1 : (p.2 - p.1 - 1) ^ 2 < (2 * q) ^ 2 := by rw [mul_pow, hs]; linarith
      have h2 := abs_lt.1 (abs_lt_of_sq_lt_sq h1 (by positivity))
      exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith,
        by rw [div_lt_iff₀ (by positivity)]; linarith⟩
    · change Shape (q ^ 2) 1 (thirdSq q 1 ((p.2 - p.1 - 1) / (2 * q)))
      rw [e2, hs]; exact hp

/-- The change of variables from `(q, t)` to the shapes. -/
private theorem shape_qt (g : ℝ × ℝ → ℝ) :
    (IntegrableOn g shapePlane ↔
      IntegrableOn (fun p => 4 * p.1 ^ 2 * g (p.1 ^ 2, thirdSq p.1 1 p.2)) shapeDomain) ∧
    ∫ p in shapePlane, g p =
      ∫ p in shapeDomain, 4 * p.1 ^ 2 * g (p.1 ^ 2, thirdSq p.1 1 p.2) := by
  have hd : ∀ p ∈ shapeQT, HasFDerivWithinAt sqMap
      (matMap (2 * p.1) 0 (2 * p.1 + 2 * p.2) (2 * p.1)) shapeQT p := fun p _ =>
    (hasFDerivAt_sqMap p).hasFDerivWithinAt
  have key : ∀ p : ℝ × ℝ, |(matMap (2 * p.1) 0 (2 * p.1 + 2 * p.2) (2 * p.1)).det| • g (sqMap p) =
      4 * p.1 ^ 2 * g (p.1 ^ 2, thirdSq p.1 1 p.2) := by
    intro p
    rw [det_matMap, show 2 * p.1 * (2 * p.1) - 0 * (2 * p.1 + 2 * p.2) = 4 * p.1 ^ 2 by ring,
      abs_of_nonneg (by positivity)]
    rfl
  have := haar_volume
  have a1 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_shapeQT hd injOn_sqMap g
  have a2 := integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_shapeQT hd injOn_sqMap g
  simp only [key, sqMap_image] at a1 a2
  rw [a1, a2, setIntegral_congr_set shapeQT_ae_eq]
  exact ⟨integrableOn_congr_set_ae shapeQT_ae_eq, rfl⟩

/-! ### The integrand of one ordering -/

/-- `√(-triDisc) / 8` times `F`: the density on the shapes. -/
private noncomputable def dens (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ :=
  √(-triDisc a b c) * F a b c / 8

private theorem dens_hom {F : ℝ → ℝ → ℝ → ℝ} (hF : ∀ l a b c : ℝ, 0 < l → Shape a b c →
    F (l * a) (l * b) (l * c) = F a b c / l ^ 4) : ShapeHom (dens F) := by
  intro l a b c hl hs
  unfold dens
  rw [hF l a b c hl hs, triDisc_smul, ← mul_neg, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hl.le]
  field_simp

private theorem four_mul_dens (F : ℝ → ℝ → ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ shapeDomain) :
    4 * p.1 ^ 2 * dens F (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) =
      √(1 - p.2 ^ 2) * p.1 ^ 3 * F (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) := by
  have hq : 0 < p.1 := hp.1
  unfold dens
  rw [show -triDisc (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) = (2 * p.1) ^ 2 * (1 - p.2 ^ 2) by
    unfold triDisc thirdSq; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- The integral of the closed forms as an integral over the shapes. -/
private theorem shapeInt_ordF (h : IntegrableOn shapeClosed shapeDomain) :
    ShapeInt (dens ordF) (∫ p in shapeDomain, shapeClosed p) := by
  have e : ∀ᵐ p : ℝ × ℝ ∂volume.restrict shapeDomain, shapeClosed p =
      4 * p.1 ^ 2 * dens ordF (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) := by
    rw [ae_restrict_iff' measurableSet_shapeDomain]
    filter_upwards [shape_ae] with p hp hd
    have hs := (hp hd).2
    rw [four_mul_dens _ hd, shapeClosed, sum_leadKernel_closedFun hd.1 hs.1.2.2 hs.2.1.ne]
  have k := shape_qt fun p => dens ordF p.1 1 p.2
  exact ⟨k.1.2 (h.congr e), k.2.trans (integral_congr_ae e).symm⟩

/-- The six orderings together. -/
private theorem shapeInt_tot (h : IntegrableOn shapeClosed shapeDomain) :
    ShapeInt (dens tot) (6 * ∫ p in shapeDomain, shapeClosed p) := by
  have h1 := shapeInt_ordF h
  have m1 : ShapeHom (dens ordF) := dens_hom fun l a b c hl hs =>
    ordF_smul hl hs.1.1 hs.1.2.1 hs.1.2.2
  have h2 := shape_inv m1 h1
  have h3 := shape_swap h1
  have h4 := shape_swap h2
  have h5 := shape_inv m1.swap h3
  have h6 := shape_swap h5
  have s := ((((h1.add h6).add h2).add h4).add h5).add h3
  rw [show ∀ I : ℝ, I + I + I + I + I + I = 6 * I by intro I; ring] at s
  refine s.congr (.of_forall fun p hp => ?_)
  obtain ⟨⟨a1, a2, a3⟩, hL, -⟩ := hp
  simp only [dens]
  have e : ∀ x y z : ℝ, triDisc x y z = triDisc y x z ∧ triDisc x y z = triDisc x z y :=
    fun x y z => ⟨(triDisc_swap₁₂ x y z).symm, (triDisc_swap₂₃ x y z).symm⟩
  rw [tot_eq_sum a1 a2 a3 hL.ne, ← (e p.1 1 p.2).2, ← (e p.1 1 p.2).1, (e 1 p.2 p.1).2,
    ← (e p.1 1 p.2).1, (e p.2 p.1 1).1, ← (e p.1 1 p.2).2, (e p.2 1 p.1).1, (e 1 p.2 p.1).2,
    ← (e p.1 1 p.2).1]
  ring

/-- The part `a < b` of `dens tot`. -/
private noncomputable def half (a b c : ℝ) : ℝ := if a < b then dens tot a b c else 0

private theorem half_hom : ShapeHom half := by
  intro l a b c hl hs
  have h := dens_hom (F := tot)
    (fun l a b c hl hs => tot_smul hl hs.1.1 hs.1.2.1 hs.1.2.2 hs.2.1.ne) l a b c hl hs
  unfold half
  rw [h]
  simp only [mul_lt_mul_iff_right₀ hl]
  split_ifs <;> simp

/-- Folding to `a < b`. -/
private theorem shapeInt_half (h : IntegrableOn shapeClosed shapeDomain) :
    ShapeInt half (3 * ∫ p in shapeDomain, shapeClosed p) := by
  have h1 := shapeInt_tot h
  have hi : IntegrableOn (fun p : ℝ × ℝ => half p.1 1 p.2) shapePlane := by
    have := Integrable.indicator h1.1 (s := {p : ℝ × ℝ | p.1 < 1})
      (measurableSet_lt measurable_fst measurable_const)
    refine this.congr (.of_forall fun p => ?_)
    simp only [half, indicator, mem_ofPred_eq]
  have h2 : ShapeInt half (∫ p in shapePlane, half p.1 1 p.2) := ⟨hi, rfl⟩
  have h3 := h2.add (shape_inv half_hom h2)
  have hne : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 1 := by
    have h0 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae h0
  have h4 := h3.congr (K := dens tot) (by
    filter_upwards [hne] with p hp hs
    have e : dens tot 1 p.1 p.2 = dens tot p.1 1 p.2 := by
      unfold dens
      rw [tot_swap₁₂ hs.1.1 hs.1.2.1 hs.1.2.2 hs.2.1.ne, triDisc_swap₁₂]
    simp only [half]
    rcases lt_or_gt_of_ne hp with h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
    · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add, e])
  have h5 := h4.2.symm.trans h1.2
  exact ⟨hi, by linarith⟩

/-! ### The angle -/

/-- `t = -cos θ`. -/
private theorem integral_angle (q : ℝ) :
    ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * q ^ 3 * tot (q ^ 2) 1 (thirdSq q 1 t) =
      q ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * tot (q ^ 2) 1 (sideSq q θ) := by
  have him : (fun θ : ℝ => -Real.cos θ) '' Ioo 0 Real.pi = Ioo (-1) 1 := by
    ext t
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hs := Real.sin_pos_of_mem_Ioo hθ
      have := Real.sin_sq_add_cos_sq θ
      constructor <;> dsimp only <;> nlinarith
    · intro ht
      refine ⟨Real.arccos (-t), ⟨Real.arccos_pos.2 (by linarith [ht.1]), ?_⟩, ?_⟩
      · refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
        have := Real.arccos_eq_pi.1 h
        linarith [ht.2]
      · dsimp only
        rw [Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1]), neg_neg]
  have hinj : InjOn (fun θ : ℝ => -Real.cos θ) (Ioo 0 Real.pi) := fun x hx y hy e =>
    Real.injOn_cos (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) (neg_injective e)
  have hd : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt (fun θ : ℝ => -Real.cos θ) (Real.sin θ) (Ioo 0 Real.pi) θ := fun θ _ => by
    simpa using (Real.hasDerivAt_cos θ).fun_neg.hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj
    fun t => √(1 - t ^ 2) * q ^ 3 * tot (q ^ 2) 1 (thirdSq q 1 t)
  rw [him] at h
  rw [h, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have e1 : √(1 - (-Real.cos θ) ^ 2) = Real.sin θ := by
    rw [neg_sq, ← Real.sin_sq, Real.sqrt_sq hs.le]
  have e2 : thirdSq q 1 (-Real.cos θ) = sideSq q θ := by unfold thirdSq sideSq; ring
  simp only [e1, e2, abs_of_pos hs, smul_eq_mul]
  ring

/-- The integral of the closed forms over all shapes is the integral of `tot` over `q < 1`. -/
theorem integral_shapeClosed (h : IntegrableOn shapeClosed shapeDomain) :
    1 / (48 * Real.pi) * ∫ p in shapeDomain, shapeClosed p =
      1 / (144 * Real.pi) * ∫ q in (0 : ℝ)..1, q ^ 3 *
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * tot (q ^ 2) 1 (sideSq q θ) := by
  have h1 := shapeInt_half h
  have k := shape_qt fun p => half p.1 1 p.2
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 < 1} := measurableSet_lt measurable_fst measurable_const
  have hs : shapeDomain ∩ {p : ℝ × ℝ | p.1 < 1} = Ioo 0 1 ×ˢ Ioo (-1) 1 := by
    ext p
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have e : EqOn (fun p : ℝ × ℝ => 4 * p.1 ^ 2 * half (p.1 ^ 2) 1 (thirdSq p.1 1 p.2))
      ({p : ℝ × ℝ | p.1 < 1}.indicator fun p =>
        √(1 - p.2 ^ 2) * p.1 ^ 3 * tot (p.1 ^ 2) 1 (thirdSq p.1 1 p.2)) shapeDomain := by
    intro p hp
    have hq : 0 < p.1 := hp.1
    have hi : p.1 ^ 2 < 1 ↔ p.1 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_of_pos hq]
    simp only [half, indicator, mem_ofPred_eq, hi]
    split_ifs
    · exact four_mul_dens tot hp
    · exact mul_zero _
  have i1 := (k.1.1 h1.1).congr_fun e measurableSet_shapeDomain
  have i2 := k.2.symm.trans h1.2
  have i3 := (integrable_indicator_iff hm).1 i1
  rw [IntegrableOn, Measure.restrict_restrict hm, inter_comm, hs] at i3
  have i4 := setIntegral_prod _ i3
  rw [← Measure.volume_eq_prod] at i4
  rw [setIntegral_congr_fun measurableSet_shapeDomain e, setIntegral_indicator hm, hs,
    i4] at i2
  simp only [integral_angle] at i2
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, i2]
  have := Real.pi_pos
  field_simp
  ring

end QED.TotalProof.Lbl
