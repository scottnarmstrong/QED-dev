/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Statement
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordered lengths: the two changes of variables and the six orders

* `integral_angle`: the angular variable `t` is replaced by the third length;
* `integral_orders`: the integral over all triangles is the integral over the ordered triangles of
  the sum over the six permutations of the lengths;
* `integral_ordered`: the ordered triangles in the coordinates `log M`, `r`, `w`.

Each statement contains the integrability of the new integrand.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.SetFourA.Num.Reduction

/-! ### Maps with a matrix as derivative -/

theorem hasFDerivAt_matrix {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {v : Fin 3 → ℝ} (h : ∀ i, HasFDerivAt (fun v => f v i)
      (∑ j, A i j • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) v) :
    HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) v := by
  refine hasFDerivAt_pi'.2 fun i => (h i).congr_fderiv ?_
  ext x
  simp [Matrix.mulVec, dotProduct]

theorem det_matrix (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (LinearMap.toContinuousLinearMap (Matrix.toLin' A)).det = A.det := by
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']

/-! ### Triples -/

/-- The triples as functions on three points. -/
noncomputable def splitThree : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

theorem splitThree_apply (v : Fin 3 → ℝ) : splitThree v = (v 0, v 1, v 2) := rfl

theorem splitThree_preserving : MeasurePreserving splitThree :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

/-! ### The third length instead of the angle -/

/-- The triples of positive lengths with the strict triangle inequalities. -/
def triangles : Set (Fin 3 → ℝ) :=
  {v | (0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2) ∧ v 0 < v 1 + v 2 ∧ v 1 < v 0 + v 2 ∧ v 2 < v 0 + v 1}

/-- The cosine instead of the third length. -/
noncomputable def toAngle (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, v 1, outerCos (v 0) (v 1) (v 2)]

theorem measurableSet_triangles : MeasurableSet triangles := by
  have h (i : Fin 3) : Measurable fun v : Fin 3 → ℝ => v i := measurable_pi_apply i
  exact ((measurableSet_lt measurable_const (h 0)).inter
    ((measurableSet_lt measurable_const (h 1)).inter
      (measurableSet_lt measurable_const (h 2)))).inter
    ((measurableSet_lt (h 0) ((h 1).add (h 2))).inter
      ((measurableSet_lt (h 1) ((h 0).add (h 2))).inter
        (measurableSet_lt (h 2) ((h 0).add (h 1)))))

theorem outerCos_mem {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h₀ : a < b + c) (h₁ : b < a + c)
    (h₂ : c < a + b) (hc : 0 < c) : outerCos a b c ∈ Ioo (-1) 1 := by
  have h : 0 < 2 * a * b := by positivity
  constructor
  · rw [outerCos, lt_div_iff₀ h]
    nlinarith [mul_pos (sub_pos.2 h₀) (sub_pos.2 h₁)]
  · rw [outerCos, div_lt_iff₀ h]
    nlinarith [mul_pos (sub_pos.2 h₂) (by positivity : 0 < a + b + c)]

theorem image_toAngle : toAngle '' triangles = splitThree ⁻¹' QED.TotalProof.Lbl.domain := by
  ext u
  simp only [mem_image, mem_preimage, splitThree_apply, QED.TotalProof.Lbl.domain, mem_prod,
    mem_Ioi]
  constructor
  · rintro ⟨v, ⟨⟨h0, h1, h2⟩, h3, h4, h5⟩, rfl⟩
    exact ⟨h0, h1, outerCos_mem h0 h1 h3 h4 h5 h2⟩
  · rintro ⟨h0, h1, h2, h3⟩
    have hS : 0 < u 0 ^ 2 + 2 * u 0 * u 1 * u 2 + u 1 ^ 2 := by
      nlinarith [mul_pos (mul_pos h0 h1) (by linarith : 0 < u 2 + 1), sq_nonneg (u 0 - u 1)]
    have hq := Real.sq_sqrt hS.le
    have hp := Real.sqrt_pos.2 hS
    have e01 := mul_pos (mul_pos h0 h1) (by linarith : 0 < u 2 + 1)
    have e02 := mul_pos (mul_pos h0 h1) (by linarith : 0 < 1 - u 2)
    refine ⟨![u 0, u 1, √(u 0 ^ 2 + 2 * u 0 * u 1 * u 2 + u 1 ^ 2)],
      ⟨⟨h0, h1, hp⟩, ?_, ?_, ?_⟩, ?_⟩
    · change u 0 < u 1 + √_
      by_contra h
      nlinarith
    · change u 1 < u 0 + √_
      by_contra h
      nlinarith
    · change √_ < u 0 + u 1
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    · funext i
      fin_cases i
      · rfl
      · rfl
      · change outerCos (u 0) (u 1) √_ = u 2
        rw [outerCos, hq]
        field_simp
        ring

theorem injOn_toAngle : InjOn toAngle triangles := by
  rintro v ⟨⟨h0, h1, h2⟩, -⟩ u ⟨⟨k0, k1, k2⟩, -⟩ h
  have e0 : v 0 = u 0 := congrFun h 0
  have e1 : v 1 = u 1 := congrFun h 1
  have e2 : outerCos (v 0) (v 1) (v 2) = outerCos (u 0) (u 1) (u 2) := congrFun h 2
  rw [outerCos, outerCos, e0, e1, div_left_inj' (by positivity)] at e2
  have e3 : v 2 = u 2 := by
    rw [← sq_eq_sq₀ h2.le k2.le]; linarith
  funext i
  fin_cases i
  exacts [e0, e1, e3]

theorem hasFDerivAt_toAngle {v : Fin 3 → ℝ} (h0 : 0 < v 0) (h1 : 0 < v 1) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, HasFDerivAt toAngle L v ∧ L.det = v 2 / (v 0 * v 1) := by
  set a := (-2 * v 0 * (2 * v 0 * v 1) - (v 2 ^ 2 - v 0 ^ 2 - v 1 ^ 2) * (2 * v 1)) /
    (2 * v 0 * v 1) ^ 2 with ha
  set b := (-2 * v 1 * (2 * v 0 * v 1) - (v 2 ^ 2 - v 0 ^ 2 - v 1 ^ 2) * (2 * v 0)) /
    (2 * v 0 * v 1) ^ 2 with hb
  refine ⟨_, hasFDerivAt_matrix (A := !![1, 0, 0; 0, 1, 0; a, b, v 2 / (v 0 * v 1)])
    fun i => ?_, ?_⟩
  · have p (i : Fin 3) : HasFDerivAt (fun v : Fin 3 → ℝ => v i)
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) v := hasFDerivAt_apply i v
    fin_cases i
    · exact (p 0).congr_fderiv (by ext x; simp [Fin.sum_univ_three])
    · exact (p 1).congr_fderiv (by ext x; simp [Fin.sum_univ_three])
    · have hn : 2 * v 0 * v 1 ≠ 0 := by positivity
      have n1 := (((p 2).pow 2).sub ((p 0).pow 2)).sub ((p 1).pow 2)
      have n2 := ((p 0).const_mul 2).mul (p 1)
      have n3 : HasFDerivAt (fun v : Fin 3 → ℝ => (2 * v 0 * v 1)⁻¹) _ v :=
        (hasDerivAt_inv hn).comp_hasFDerivAt v n2
      have ef : (fun u => toAngle u 2) = fun u : Fin 3 → ℝ =>
          (u 2 ^ 2 - u 0 ^ 2 - u 1 ^ 2) * (2 * u 0 * u 1)⁻¹ := by
        funext u; exact div_eq_mul_inv _ _
      change HasFDerivAt (fun u => toAngle u 2) _ v
      rw [ef]
      refine (n1.mul n3).congr_fderiv ?_
      ext x
      simp [Fin.sum_univ_three, ha, hb]
      field_simp
      ring
  · rw [det_matrix, Matrix.det_fin_three]
    simp

/-- **The third length instead of the angle.** -/
theorem integral_angle (f : ℝ × ℝ × ℝ → ℝ) :
    (IntegrableOn f QED.TotalProof.Lbl.domain ↔ IntegrableOn
      (fun v : Fin 3 → ℝ => v 2 / (v 0 * v 1) * f (v 0, v 1, outerCos (v 0) (v 1) (v 2)))
        triangles) ∧
    ∫ q in QED.TotalProof.Lbl.domain, f q = ∫ v in triangles,
      v 2 / (v 0 * v 1) * f (v 0, v 1, outerCos (v 0) (v 1) (v 2)) := by
  choose! L hL using fun (v : Fin 3 → ℝ) (hv : v ∈ triangles) =>
    hasFDerivAt_toAngle hv.1.1 hv.1.2.1
  have hd : ∀ v ∈ triangles, HasFDerivWithinAt toAngle (L v) triangles v := fun v hv =>
    (hL v hv).1.hasFDerivWithinAt
  have e : ∀ v ∈ triangles, |(L v).det| • (f ∘ splitThree) (toAngle v) =
      v 2 / (v 0 * v 1) * f (v 0, v 1, outerCos (v 0) (v 1) (v 2)) := fun v hv => by
    obtain ⟨h0, h1, h2⟩ := hv.1
    rw [(hL v hv).2, abs_of_pos (by positivity), smul_eq_mul]
    rfl
  have hm := splitThree.measurableEmbedding
  constructor
  · rw [← splitThree_preserving.integrableOn_comp_preimage hm, ← image_toAngle,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _ measurableSet_triangles hd
        injOn_toAngle]
    exact integrableOn_congr_fun e measurableSet_triangles
  · rw [← splitThree_preserving.setIntegral_preimage_emb hm, ← image_toAngle]
    refine (integral_image_eq_integral_abs_det_fderiv_smul _ measurableSet_triangles hd
      injOn_toAngle (f ∘ splitThree)).trans ?_
    exact setIntegral_congr_fun measurableSet_triangles e

/-! ### The six orders -/

/-- The ordered triangles. -/
def ordered : Set (Fin 3 → ℝ) := {v | (0 < v 0 ∧ v 0 < v 1) ∧ v 1 < v 2 ∧ v 2 < v 0 + v 1}

theorem measurableSet_ordered : MeasurableSet ordered := by
  have h (i : Fin 3) : Measurable fun v : Fin 3 → ℝ => v i := measurable_pi_apply i
  exact ((measurableSet_lt measurable_const (h 0)).inter (measurableSet_lt (h 0) (h 1))).inter
    ((measurableSet_lt (h 1) (h 2)).inter (measurableSet_lt (h 2) ((h 0).add (h 1))))

/-- The permutation of the three lengths. -/
noncomputable def permute (σ : Equiv.Perm (Fin 3)) : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm

theorem permute_apply (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) (i : Fin 3) :
    permute σ v i = v (σ i) := by
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => ℝ) σ.symm v (σ i)
  rwa [Equiv.symm_apply_apply] at this

theorem permute_preserving (σ : Equiv.Perm (Fin 3)) : MeasurePreserving (permute σ) :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm

theorem triangles_all {v : Fin 3 → ℝ} (h : v ∈ triangles) :
    (∀ i, 0 < v i) ∧ ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → v k < v i + v j := by
  obtain ⟨⟨h0, h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨fun i => by fin_cases i <;> assumption, fun i j k => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> linarith

theorem triangles_of_ordered {σ : Equiv.Perm (Fin 3)} {v : Fin 3 → ℝ}
    (h : permute σ v ∈ ordered) : v ∈ triangles := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  simp only [permute_apply] at h0 h1 h2 h3
  have a : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      0 < v (σ i) ∧ v (σ i) < v (σ j) + v (σ k) := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> constructor <;> linarith
  have b : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → 0 < v i ∧ v i < v j + v k :=
    fun i j k h h' h'' => by
      simpa using a (σ.symm i) (σ.symm j) (σ.symm k) (by simpa) (by simpa) (by simpa)
  exact ⟨⟨(b 0 1 2 (by decide) (by decide) (by decide)).1,
    (b 1 0 2 (by decide) (by decide) (by decide)).1,
    (b 2 0 1 (by decide) (by decide) (by decide)).1⟩,
    (b 0 1 2 (by decide) (by decide) (by decide)).2,
    (b 1 0 2 (by decide) (by decide) (by decide)).2,
    (b 2 0 1 (by decide) (by decide) (by decide)).2⟩

theorem strictMono_of_ordered {σ : Equiv.Perm (Fin 3)} {v : Fin 3 → ℝ}
    (h : permute σ v ∈ ordered) : StrictMono fun i => v (σ i) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  simp only [permute_apply] at h0 h1 h2 h3
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> assumption

theorem disjoint_orders : Pairwise (Function.onFun Disjoint fun σ => permute σ ⁻¹' ordered) := by
  intro σ τ hn
  refine disjoint_left.2 fun v hσ hτ => hn ?_
  have h1 := strictMono_of_ordered hσ
  have h2 := strictMono_of_ordered hτ
  have hv : Function.Injective v := fun a b h => by
    have := h1.injective (a₁ := σ.symm a) (a₂ := σ.symm b) (by simpa using h)
    exact σ.symm.injective this
  have hr : range (fun i => v (σ i)) = range fun i => v (τ i) := by
    rw [show (fun i => v (σ i)) = v ∘ σ from rfl, show (fun i => v (τ i)) = v ∘ τ from rfl,
      σ.surjective.range_comp, τ.surjective.range_comp]
  have := (StrictMono.range_inj_of_wellFoundedLT h1 h2).1 hr
  exact Equiv.ext fun i => hv (congrFun this i)

theorem null_equal {i j : Fin 3} (h : i ≠ j) : volume {v : Fin 3 → ℝ | v i = v j} = 0 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j
  have hs : LinearMap.ker L ≠ ⊤ := fun hk => by
    have : L (Pi.single i 1) = 0 := LinearMap.mem_ker.1 (hk ▸ Submodule.mem_top)
    simp [L, h.symm] at this
  have := Measure.addHaar_submodule volume _ hs
  convert this using 2
  ext v
  simp [L, sub_eq_zero]

theorem triangles_ae : triangles =ᵐ[volume] ⋃ σ, permute σ ⁻¹' ordered := by
  have hn : ∀ᵐ v : Fin 3 → ℝ, Function.Injective v := by
    have : ∀ i j : Fin 3, ∀ᵐ v : Fin 3 → ℝ, v i = v j → i = j := fun i j => by
      by_cases h : i = j
      · exact .of_forall fun _ _ => h
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_equal h)] with v hv e
        exact absurd e hv
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (this i)] with v hv i j e using hv i j e
  filter_upwards [hn] with v hv
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hp, ht⟩ := triangles_all h
    have hm := (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
    refine mem_iUnion.2 ⟨Tuple.sort v, ?_⟩
    have a := hm (show (0 : Fin 3) < 1 by decide)
    have b := hm (show (1 : Fin 3) < 2 by decide)
    have c := ht (Tuple.sort v 0) (Tuple.sort v 1) (Tuple.sort v 2) (by simp) (by simp) (by simp)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [permute_apply]
    exacts [hp _, a, b, c]
  · obtain ⟨σ, hσ⟩ := mem_iUnion.1 h
    exact triangles_of_ordered hσ

/-- **The six orders.** -/
theorem integral_orders {g : (Fin 3 → ℝ) → ℝ} (hg : IntegrableOn g triangles) :
    IntegrableOn (fun v => ∑ σ : Equiv.Perm (Fin 3), g fun i => v (σ i)) ordered ∧
      ∫ v in triangles, g v =
        ∫ v in ordered, ∑ σ : Equiv.Perm (Fin 3), g fun i => v (σ i) := by
  have hm (σ : Equiv.Perm (Fin 3)) : MeasurableSet (permute σ ⁻¹' ordered) :=
    (permute σ).measurable measurableSet_ordered
  rw [integrableOn_congr_set_ae triangles_ae] at hg
  have hσ (σ : Equiv.Perm (Fin 3)) : IntegrableOn g (permute σ ⁻¹' ordered) :=
    hg.mono_set (subset_iUnion (fun σ => permute σ ⁻¹' ordered) σ)
  have inv (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
      (fun i => permute σ v (σ.symm i)) = v := by
    funext i; rw [permute_apply, Equiv.apply_symm_apply]
  have h1 (σ : Equiv.Perm (Fin 3)) : IntegrableOn (fun v => g fun i => v (σ.symm i)) ordered := by
    rw [← (permute_preserving σ).integrableOn_comp_preimage (permute σ).measurableEmbedding]
    refine (hσ σ).congr_fun (fun v _ => ?_) (hm σ)
    simp only [Function.comp_apply, inv]
  have h2 (σ : Equiv.Perm (Fin 3)) : ∫ v in permute σ ⁻¹' ordered, g v =
      ∫ v in ordered, g fun i => v (σ.symm i) := by
    refine Eq.trans ?_ ((permute_preserving σ).setIntegral_preimage_emb
      (permute σ).measurableEmbedding (fun v => g fun i => v (σ.symm i)) ordered)
    simp only [inv]
  have h1' (σ : Equiv.Perm (Fin 3)) : IntegrableOn (fun v => g fun i => v (σ i)) ordered := by
    simpa using h1 σ.symm
  refine ⟨integrable_finsetSum _ fun σ _ => h1' σ, ?_⟩
  rw [setIntegral_congr_set triangles_ae, integral_iUnion_fintype hm disjoint_orders hσ,
    integral_finsetSum _ fun σ _ => h1' σ, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3)))]
  exact Finset.sum_congr rfl fun σ _ => by rw [h2]; rfl

/-! ### The coordinates of the ordered triangles -/

/-- The three lengths as a function of `log M`, `r`, `w`. -/
noncomputable def toLengths (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (v 0) * v 1, Real.exp (v 0), Real.exp (v 0) * (1 + v 1 * v 2)]

theorem image_toLengths : toLengths '' (splitThree ⁻¹' box) = ordered := by
  ext u
  simp only [mem_image, mem_preimage, splitThree_apply, box, mem_prod, mem_univ, true_and,
    mem_Ioo]
  constructor
  · rintro ⟨v, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
    have he := Real.exp_pos (v 0)
    change (0 < Real.exp (v 0) * v 1 ∧ Real.exp (v 0) * v 1 < Real.exp (v 0)) ∧
      Real.exp (v 0) < Real.exp (v 0) * (1 + v 1 * v 2) ∧
        Real.exp (v 0) * (1 + v 1 * v 2) < Real.exp (v 0) * v 1 + Real.exp (v 0)
    have k := mul_pos h0 h2
    refine ⟨⟨by positivity, by nlinarith⟩, by nlinarith, ?_⟩
    nlinarith [mul_pos he (mul_pos h0 (sub_pos.2 h3))]
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    have k : 0 < u 1 := h0.trans h1
    refine ⟨![Real.log (u 1), u 0 / u 1, (u 2 - u 1) / u 0], ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact div_pos h0 k
    · exact (div_lt_one k).2 h1
    · exact div_pos (sub_pos.2 h2) h0
    · exact (div_lt_one h0).2 (by linarith)
    · funext i
      fin_cases i <;> simp [toLengths, Real.exp_log k] <;> field_simp
      ring

theorem injOn_toLengths : InjOn toLengths (splitThree ⁻¹' box) := by
  rintro v ⟨-, ⟨h0, h1⟩, h2, h3⟩ u ⟨-, ⟨k0, k1⟩, k2, k3⟩ h
  simp only [splitThree_apply] at h0 h1 h2 h3 k0 k1 k2 k3
  have he := Real.exp_pos (u 0)
  have e0 : v 0 = u 0 := Real.exp_injective (congrFun h 1)
  have e1 : Real.exp (v 0) * v 1 = Real.exp (u 0) * u 1 := congrFun h 0
  have e2 : Real.exp (v 0) * (1 + v 1 * v 2) = Real.exp (u 0) * (1 + u 1 * u 2) := congrFun h 2
  rw [e0] at e1 e2
  have e1' := mul_left_cancel₀ he.ne' e1
  have e2' := mul_left_cancel₀ he.ne' e2
  rw [e1'] at e2'
  have e3 : v 2 = u 2 := mul_left_cancel₀ k0.ne' (add_left_cancel e2')
  funext i
  fin_cases i
  exacts [e0, e1', e3]

theorem hasFDerivAt_toLengths (v : Fin 3 → ℝ) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, HasFDerivAt toLengths L v ∧
      L.det = -(Real.exp (v 0) ^ 3 * v 1) := by
  refine ⟨_, hasFDerivAt_matrix (A := !![Real.exp (v 0) * v 1, Real.exp (v 0), 0;
    Real.exp (v 0), 0, 0; Real.exp (v 0) * (1 + v 1 * v 2), Real.exp (v 0) * v 2,
      Real.exp (v 0) * v 1]) fun i => ?_, ?_⟩
  · have p (i : Fin 3) : HasFDerivAt (fun v : Fin 3 → ℝ => v i)
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) v := hasFDerivAt_apply i v
    fin_cases i
    · refine ((p 0).exp.mul (p 1)).congr_fderiv ?_
      ext x; simp [Fin.sum_univ_three]; ring
    · refine ((p 0).exp).congr_fderiv ?_
      ext x; simp [Fin.sum_univ_three]
    · refine ((p 0).exp.mul (((p 1).mul (p 2)).const_add 1)).congr_fderiv ?_
      ext x; simp [Fin.sum_univ_three]; ring
  · rw [det_matrix, Matrix.det_fin_three]
    simp
    ring

/-- **The coordinates of the ordered triangles.** -/
theorem integral_ordered (g : (Fin 3 → ℝ) → ℝ) :
    (IntegrableOn g ordered ↔ IntegrableOn (fun p : ℝ × ℝ × ℝ =>
      Real.exp p.1 ^ 3 * p.2.1 * g (sideLen p.1 p.2.1 p.2.2)) box) ∧
    ∫ v in ordered, g v = ∫ p in box,
      Real.exp p.1 ^ 3 * p.2.1 * g (sideLen p.1 p.2.1 p.2.2) := by
  choose L hL using hasFDerivAt_toLengths
  have mb : MeasurableSet box :=
    MeasurableSet.univ.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have mb' : MeasurableSet (splitThree ⁻¹' box) := splitThree.measurable mb
  have hd : ∀ v ∈ splitThree ⁻¹' box, HasFDerivWithinAt toLengths (L v) (splitThree ⁻¹' box) v :=
    fun v _ => (hL v).1.hasFDerivWithinAt
  have hs (v : Fin 3 → ℝ) : toLengths v = sideLen (v 0) (v 1) (v 2) := by
    funext i
    fin_cases i <;> simp [toLengths, sideLen, ratioLen]
  have e : ∀ v ∈ splitThree ⁻¹' box, |(L v).det| • g (toLengths v) =
      ((fun p : ℝ × ℝ × ℝ => Real.exp p.1 ^ 3 * p.2.1 * g (sideLen p.1 p.2.1 p.2.2)) ∘
        splitThree) v := fun v hv => by
    have h1 : 0 < v 1 := hv.2.1.1
    rw [(hL v).2, abs_neg, abs_of_pos (by positivity), smul_eq_mul, hs]
    rfl
  have hm := splitThree.measurableEmbedding
  constructor
  · rw [← splitThree_preserving.integrableOn_comp_preimage hm, ← image_toLengths,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _ mb' hd injOn_toLengths]
    exact integrableOn_congr_fun e mb'
  · rw [← splitThree_preserving.setIntegral_preimage_emb hm, ← image_toLengths,
      integral_image_eq_integral_abs_det_fderiv_smul _ mb' hd injOn_toLengths]
    exact setIntegral_congr_fun mb' e

end QED.FourLoop.SetFourA.Num.Reduction

end
