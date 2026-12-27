/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopLabelRouteDeriv
public import QED.FourLoop.SetFour.LoopLabelBound
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Relations between the integrals of the places

`placeInt m q p` is the integral over both loop momenta of the place `p` in a loop with the sites
`m` and the momenta `L + q j`, with the propagator of the inner photon.

* `placeInt_shift`, `placeInt_rotate`: it does not change if all `q j` are moved by the same
  vector, or if the loop is numbered from another site;
* `integral_farPlace`: the photon around the other three sites gives the same integral, by the
  change of variables `(L, l) ↦ (L + l, -l)`;
* `selfSix_int`, `vertSix_int`, `pairSix_int`: the integral of a derivative in the loop momentum is
  `0`. This is a relation between six integrals.
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB.Labels

open QED.FourLoop.Ring

/-- The propagator of the inner photon. -/
noncomputable def photonE (l : E4) : ℂ := (((sqE l)⁻¹ : ℝ) : ℂ)

/-- **The integral of a place over both momenta.** -/
noncomputable def placeInt (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (p : Place) : ℂ :=
  ∫ x : E4 × E4, photonE x.2 * subPlace m (fun j => x.1 + q j) x.2 p

/-! ### Convergence -/

private theorem measurable_photon : Measurable fun x : E4 × E4 => photonE x.2 := by
  have hs : Continuous sqE := by unfold sqE; fun_prop
  exact Complex.measurable_ofReal.comp (hs.measurable.comp measurable_snd).inv

theorem integrable_place (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (p : Place) :
    Integrable fun x : E4 × E4 => photonE x.2 * subPlace m (fun j => x.1 + q j) x.2 p := by
  have hc : Continuous fun x : E4 × E4 => subPlace m (fun j => x.1 + q j) x.2 p :=
    (continuous_subPlace m p).comp (f := fun x : E4 × E4 => (fun j => x.1 + q j, x.2))
      (by fun_prop)
  refine (integrable_subPlace m q p).mono
    (measurable_photon.aestronglyMeasurable.mul hc.aestronglyMeasurable) (.of_forall fun x => ?_)
  have h1 : 1 ≤ Joint.room x := by
    unfold Joint.room
    exact Real.one_le_rpow (by linarith [norm_nonneg x.1, norm_nonneg x.2]) (by norm_num)
  have h0 := inv_nonneg.2 (sqE_nonneg x.2)
  rw [norm_mul, norm_mul, photonE, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h0, Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans h1) h0)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h0 h1) (norm_nonneg _)

/-! ### Changes of variables -/

/-- A common shift of the momenta does not change the integral. -/
theorem placeInt_shift (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (c : E4) (p : Place) :
    placeInt m (fun j => q j + c) p = placeInt m q p := by
  have h := (shear (ν := (volume : Measure E4)) (h := fun _ => c) measurable_const)
  have e : MeasurableEmbedding fun x : E4 × E4 => (x.1 + c, x.2) :=
    ((MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.refl E4)).measurableEmbedding
  refine Eq.trans ?_ (h.integral_comp e fun x : E4 × E4 =>
    photonE x.2 * subPlace m (fun j => x.1 + q j) x.2 p)
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h1 : (fun j => x.1 + (q j + c)) = fun j => x.1 + c + q j := by
    funext j
    abel
  simp only [h1]

/-- The change of variables `(L, l) ↦ (L + l, -l)`. -/
private theorem integral_turn (F : E4 × E4 → ℂ) :
    ∫ x : E4 × E4, F (x.1 + x.2, -x.2) = ∫ x, F x := by
  have h1 := shear (ν := (volume : Measure E4)) (h := fun l => l) measurable_id
  have h2 : MeasurePreserving (fun x : E4 × E4 => (x.1, -x.2)) (volume.prod volume)
      (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  let T : E4 × E4 ≃ᵐ E4 × E4 :=
    { toFun := fun x => (x.1 + x.2, -x.2)
      invFun := fun x => (x.1 + x.2, -x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      measurable_toFun := by
        change Measurable fun x : E4 × E4 => (x.1 + x.2, -x.2)
        fun_prop
      measurable_invFun := by
        change Measurable fun x : E4 × E4 => (x.1 + x.2, -x.2)
        fun_prop }
  exact (h2.comp h1).integral_comp T.measurableEmbedding F

private theorem photonE_neg (l : E4) : photonE (-l) = photonE l := by simp [photonE, sqE]

/-- The function whose integral `integral_farPlace` computes. -/
private theorem far_eq (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (x : E4 × E4) :
    photonE x.2 * farPlace m (fun j => x.1 + q j) x.2 =
      (fun y : E4 × E4 => photonE y.2 * subPlace m (fun j => y.1 + q j) y.2 (2, 4))
        (x.1 + x.2, -x.2) := by
  simp only [photonE_neg, farPlace, add_right_comm]

theorem integrable_farPlace (m : Fin 5 → Fin 4) (q : Fin 5 → E4) :
    Integrable fun x : E4 × E4 => photonE x.2 * farPlace m (fun j => x.1 + q j) x.2 := by
  have h1 := shear (ν := (volume : Measure E4)) (h := fun l => l) measurable_id
  have h2 : MeasurePreserving (fun x : E4 × E4 => (x.1, -x.2)) (volume.prod volume)
      (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  simp only [far_eq]
  exact (h2.comp h1).integrable_comp_of_integrable (integrable_place m q (2, 4))

/-- **The photon around the three other sites** gives the same integral. -/
theorem integral_farPlace (m : Fin 5 → Fin 4) (q : Fin 5 → E4) :
    ∫ x : E4 × E4, photonE x.2 * farPlace m (fun j => x.1 + q j) x.2 = placeInt m q (2, 4) := by
  rw [integral_congr_ae (.of_forall (far_eq m q))]
  exact integral_turn fun y : E4 × E4 => photonE y.2 * subPlace m (fun j => y.1 + q j) y.2 (2, 4)

/-! ### The integral of a derivative -/

/-- The integral over `E4` of the derivative of a function that tends to `0`. -/
private theorem integral_deriv_zero {F D : E4 → ℂ} (u : Fin 4)
    (hD : ∀ L (s : ℝ), HasDerivAt (fun s : ℝ => F (L + s • axis u)) (D (L + s • axis u)) s)
    (hb : ∀ L, Tendsto (fun s : ℝ => F (L + s • axis u)) atBot (𝓝 0))
    (ht : ∀ L, Tendsto (fun s : ℝ => F (L + s • axis u)) atTop (𝓝 0)) : ∫ L, D L = 0 := by
  by_cases hi : Integrable D
  swap
  · exact integral_undef hi
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) u).symm
  have e (s : ℝ) (v : Fin 3 → ℝ) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) u).symm (s, v) =
        (Fin.insertNth u 0 v : E4) + s • axis u := by
    funext j
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    induction j using Fin.succAboveCases u with
    | x => simp [axis]
    | p j => simp [axis, Fin.succAbove_ne]
  rw [← mp.integral_comp' D, Measure.volume_eq_prod, integral_prod_symm _
    (by
      rw [← Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi)]
  simp only [e]
  refine integral_eq_zero_of_ae (.of_forall fun v => ?_)
  by_cases h : Integrable fun s : ℝ => D ((Fin.insertNth u 0 v : E4) + s • axis u)
  · simpa using integral_of_hasDerivAt_of_tendsto (hD _) h (hb _) (ht _)
  · exact integral_undef h

/-- The same with the inner momentum as a parameter and the propagator of the photon. -/
private theorem integral_six_zero {F D : E4 → E4 → ℂ} (u : Fin 4)
    (hD : ∀ L l (s : ℝ), HasDerivAt (fun s : ℝ => F (L + s • axis u) l)
      (-D (L + s • axis u) l) s)
    (hF : ∀ L l (f : Filter ℝ), (∀ p : E4, Tendsto (fun s : ℝ => ‖p + s • axis u‖) f atTop) →
      Tendsto (fun s : ℝ => F (L + s • axis u) l) f (𝓝 0))
    (hi : Integrable fun x : E4 × E4 => photonE x.2 * D x.1 x.2) :
    ∫ x : E4 × E4, photonE x.2 * D x.1 x.2 = 0 := by
  have ha : ‖axis u‖ = 1 := by simp [axis, Pi.norm_single]
  have hb (f : Filter ℝ) (h : Tendsto (fun s : ℝ => ‖s‖) f atTop) (p : E4) :
      Tendsto (fun s : ℝ => ‖p + s • axis u‖) f atTop := by
    refine tendsto_atTop_mono (fun s => ?_) (tendsto_atTop_add_const_right f (-‖p‖) h)
    have h1 := norm_sub_norm_le (s • axis u) (-p)
    rw [norm_smul, ha, mul_one, norm_neg, sub_neg_eq_add, add_comm (s • axis u)] at h1
    exact h1
  have h0 (l : E4) : ∫ L, D L l = 0 := by
    have h1 := integral_deriv_zero (F := fun L => F L l) (D := fun L => -D L l) u
      (fun L s => hD L l s) (fun L => hF L l _ (hb _ tendsto_abs_atBot_atTop))
      (fun L => hF L l _ (hb _ tendsto_abs_atTop_atTop))
    rwa [integral_neg, neg_eq_zero] at h1
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  simp only [integral_const_mul, h0, mul_zero, integral_zero]

private theorem momAt_add (q : Fin 4 → E4) (L : E4) (t : Fin 4) :
    momAt (fun j => L + q j) t = fun j => L + momAt q t j := rfl

variable (m : Fin 4 → Fin 4) (q : Fin 4 → E4) (u : Fin 4)

private theorem int_add {F G : E4 × E4 → ℂ} (hF : Integrable fun x => photonE x.2 * F x)
    (hG : Integrable fun x => photonE x.2 * G x) :
    (Integrable fun x => photonE x.2 * (F x + G x)) ∧
      ∫ x, photonE x.2 * (F x + G x) = (∫ x, photonE x.2 * F x) + ∫ x, photonE x.2 * G x := by
  simp only [mul_add]
  exact ⟨hF.add hG, integral_add hF hG⟩

private theorem int_six {A B C D E F : E4 × E4 → ℂ} (hA : Integrable fun x => photonE x.2 * A x)
    (hB : Integrable fun x => photonE x.2 * B x) (hC : Integrable fun x => photonE x.2 * C x)
    (hD : Integrable fun x => photonE x.2 * D x) (hE : Integrable fun x => photonE x.2 * E x)
    (hF : Integrable fun x => photonE x.2 * F x) :
    (Integrable fun x => photonE x.2 * (A x + B x + C x + D x + E x + F x)) ∧
      ∫ x, photonE x.2 * (A x + B x + C x + D x + E x + F x) =
        (∫ x, photonE x.2 * A x) + (∫ x, photonE x.2 * B x) + (∫ x, photonE x.2 * C x) +
          (∫ x, photonE x.2 * D x) + (∫ x, photonE x.2 * E x) + ∫ x, photonE x.2 * F x := by
  have h1 := int_add hA hB
  have h2 := int_add h1.1 hC
  have h3 := int_add h2.1 hD
  have h4 := int_add h3.1 hE
  have h5 := int_add h4.1 hF
  exact ⟨h5.1, by rw [h5.2, h4.2, h3.2, h2.2, h1.2]⟩

/-- **The relation of a self-energy.** -/
theorem selfSix_int : placeInt (siteAt m u 0) (momAt q 0) (0, 4) +
    placeInt (siteAt m u 1) (momAt q 1) (0, 4) + placeInt (siteAt m u 2) (momAt q 2) (0, 4) +
    placeInt (siteAt m u 3) (momAt q 3) (0, 3) + placeInt (siteAt m u 3) (momAt q 3) (0, 4) +
    placeInt (siteAt m u 3) (momAt q 3) (1, 4) = 0 := by
  have h := int_six (integrable_place (siteAt m u 0) (momAt q 0) (0, 4))
    (integrable_place (siteAt m u 1) (momAt q 1) (0, 4))
    (integrable_place (siteAt m u 2) (momAt q 2) (0, 4))
    (integrable_place (siteAt m u 3) (momAt q 3) (0, 3))
    (integrable_place (siteAt m u 3) (momAt q 3) (0, 4))
    (integrable_place (siteAt m u 3) (momAt q 3) (1, 4))
  refine h.2.symm.trans (integral_six_zero (F := fun L l => selfFour m (fun j => L + q j) l)
    (D := fun L l => selfSix m l u fun j => L + q j) u (fun L l s => ?_) (fun L l f hf => ?_) h.1)
  · simpa only [add_right_comm] using hasDerivAt_selfFour m (fun j => L + q j) l u s
  · simpa only [add_right_comm] using tendsto_selfFour m (fun j => L + q j) l hf

/-- **The relation of a vertex.** -/
theorem vertSix_int : placeInt (siteAt m u 2) (momAt q 2) (1, 1) +
    placeInt (siteAt m u 3) (momAt q 3) (1, 1) + placeInt (siteAt m u 0) (momAt q 0) (1, 2) +
    placeInt (siteAt m u 0) (momAt q 0) (2, 1) + placeInt (siteAt m u 1) (momAt q 1) (1, 1) +
    placeInt (siteAt m u 1) (momAt q 1) (2, 1) = 0 := by
  have h := int_six (integrable_place (siteAt m u 2) (momAt q 2) (1, 1))
    (integrable_place (siteAt m u 3) (momAt q 3) (1, 1))
    (integrable_place (siteAt m u 0) (momAt q 0) (1, 2))
    (integrable_place (siteAt m u 0) (momAt q 0) (2, 1))
    (integrable_place (siteAt m u 1) (momAt q 1) (1, 1))
    (integrable_place (siteAt m u 1) (momAt q 1) (2, 1))
  refine h.2.symm.trans (integral_six_zero (F := fun L l => vertFour m (fun j => L + q j) l)
    (D := fun L l => vertSix m l u fun j => L + q j) u (fun L l s => ?_) (fun L l f hf => ?_) h.1)
  · simpa only [add_right_comm] using hasDerivAt_vertFour m (fun j => L + q j) l u s
  · simpa only [add_right_comm] using tendsto_vertFour m (fun j => L + q j) l hf

/-- **The relation of a photon between opposite lines.** -/
theorem pairSix_int : placeInt (siteAt m u 3) (momAt q 3) (2, 1) +
    placeInt (siteAt m u 0) (momAt q 0) (2, 2) + placeInt (siteAt m u 0) (momAt q 0) (2, 4) +
    placeInt (siteAt m u 1) (momAt q 1) (2, 4) + placeInt (siteAt m u 2) (momAt q 2) (2, 1) +
    placeInt (siteAt m u 2) (momAt q 2) (2, 4) = 0 := by
  have h := int_six (integrable_place (siteAt m u 3) (momAt q 3) (2, 1))
    (integrable_place (siteAt m u 0) (momAt q 0) (2, 2))
    (integrable_farPlace (siteAt m u 0) (momAt q 0))
    (integrable_farPlace (siteAt m u 1) (momAt q 1))
    (integrable_place (siteAt m u 2) (momAt q 2) (2, 1))
    (integrable_farPlace (siteAt m u 2) (momAt q 2))
  have h1 := h.2
  simp only [integral_farPlace] at h1
  refine h1.symm.trans (integral_six_zero (F := fun L l => pairFour m (fun j => L + q j) l)
    (D := fun L l => pairSix m l u fun j => L + q j) u (fun L l s => ?_) (fun L l f hf => ?_) h.1)
  · simpa only [add_right_comm] using hasDerivAt_pairFour m (fun j => L + q j) l u s
  · simpa only [add_right_comm] using tendsto_pairFour m (fun j => L + q j) l hf

/-! ### Rotations of the loop -/

private theorem five_rotate (N S : Fin 5 → Mat) :
    five (fun j => N (j + 1)) (fun j => S (j + 1)) = five N S := by
  rw [five_eq, five_eq]
  simp only [show (0 : Fin 5) + 1 = 1 from rfl, show (1 : Fin 5) + 1 = 2 from rfl,
    show (2 : Fin 5) + 1 = 3 from rfl, show (3 : Fin 5) + 1 = 4 from rfl,
    show (4 : Fin 5) + 1 = 0 from rfl]
  conv_rhs => rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem update_rotate {α : Type*} (N : Fin 5 → α) (j : Fin 5) (x : α) :
    Function.update (fun i => N (i + 1)) j x = fun i => Function.update N (j + 1) x (i + 1) := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne (by simpa using h)]

private theorem pred_succ (j : Fin 5) : j - 1 + 1 = j + 1 - 1 := by abel

private theorem pairFive_rotate (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    pairFive (fun i => N (i + 1)) (fun i => P (i + 1)) l j = pairFive N P l (j + 1) := by
  have hS : props (fun i => P (i + 1)) = fun i => props P (i + 1) := rfl
  rw [pairFive, pairFive]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hS, update_rotate, update_rotate, update_rotate, pred_succ]
  exact five_rotate _ _

private theorem self_rotate (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    subPlace (fun i => m (i + 1)) (fun i => P (i + 1)) l (0, j) = subPlace m P l (0, j + 1) := by
  have h := five_rotate (fun i => gammaE (m i)) (Function.update (props P) (j + 1)
    (propE (P (j + 1)) * Joint.selfSub (P (j + 1)) l * propE (P (j + 1))))
  rw [← update_rotate (props P)] at h
  exact h

private theorem vert_rotate (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    subPlace (fun i => m (i + 1)) (fun i => P (i + 1)) l (1, j) = subPlace m P l (1, j + 1) := by
  have h := five_rotate (Function.update (fun i => gammaE (m i)) (j + 1)
    (Joint.vertSub (gammaE (m (j + 1))) (P (j + 1 - 1)) (P (j + 1)) l)) (props P)
  rw [← update_rotate (fun i => gammaE (m i)), ← pred_succ] at h
  refine Eq.trans h ?_
  rw [pred_succ]
  rfl

/-- The loop numbered from the next site. -/
theorem subPlace_rotate (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (k : Fin 3) (j : Fin 5) :
    subPlace (fun i => m (i + 1)) (fun i => P (i + 1)) l (k, j) = subPlace m P l (k, j + 1) := by
  revert k
  exact Fin.forall_fin_succ.2 ⟨self_rotate m P l j, Fin.forall_fin_two.2 ⟨vert_rotate m P l j,
    pairFive_rotate (fun i => gammaE (m i)) P l j⟩⟩

theorem placeInt_rotate (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (k : Fin 3) (j : Fin 5) :
    placeInt (fun i => m (i + 1)) (fun i => q (i + 1)) (k, j) = placeInt m q (k, j + 1) :=
  integral_congr_ae (.of_forall fun x => congrArg (photonE x.2 * ·)
    (subPlace_rotate m (fun i => x.1 + q i) x.2 k j))

end QED.FourLoop.LoopB.Labels

end
