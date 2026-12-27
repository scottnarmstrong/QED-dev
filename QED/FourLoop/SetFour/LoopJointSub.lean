/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopJointWeight

/-!
# The loop with five sites, subtracted under both integrals

The corrections by the inner photon are subtracted at zero momentum at each momentum `l` of the
photon, before any integration.

* `selfSub`, `vertSub`, `subFive`, `subRing`: the subtracted self-energy and vertex, the loop with
  five sites, and the sum over the orders of the photons;
* `selfE_sub`: `selfSub` is the self-energy without its two lowest orders in the external momentum;
* `norm_subFive_le`: the bound by the weights of the lines;
* `integrable_subFive`: absolute convergence in both momenta together, with the propagator of the
  photon and a small extra power of the momenta.
-/

@[expose] public section

open MeasureTheory Matrix
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB.Joint

open QED.FourLoop.Ring

/-! ### Definitions -/

/-- The self-energy without its two lowest orders in `p`, at the inner momentum `l`. -/
noncomputable def selfSub (p l : E4) : Mat := ∑ ν, gammaE ν *
  (propE l * slashE (castE p) * propE l * slashE (castE p) * propE (p + l)) * gammaE ν

/-- The vertex correction without its value at zero momenta, at the inner momentum `l`. -/
noncomputable def vertSub (N : Mat) (p p' l : E4) : Mat := vertE N p p' l - vertE N 0 0 l

/-- The fifteen places of the inner photon, subtracted under both integrals. -/
noncomputable def subFive (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) : ℂ :=
  ∑ j, (five (fun i => gammaE (m i))
      (Function.update (props P) j (propE (P j) * selfSub (P j) l * propE (P j))) +
    five (Function.update (fun i => gammaE (m i)) j (vertSub (gammaE (m j)) (P (j - 1)) (P j) l))
      (props P) +
    pairFive (fun i => gammaE (m i)) P l j)

/-- The integrand of both loop momenta, without the propagator of the inner photon. -/
noncomputable def subRing (k₁ k₃ L l : E4) : SoftTensor := fun a u ρ =>
  ∑ i : Fin 6, ∑ t : Fin 4, wordCoeff i t *
    subFive (wordSite i t a u ρ) (fun j => L + wordMom i t k₁ k₃ j) l

/-! ### The self-energy -/

/-- One step of the expansion of a propagator in the external momentum. -/
theorem propE_step (p l : E4) :
    propE (p + l) = propE l - propE l * slashE (castE p) * propE (p + l) := by
  have h := propE_sub l (p + l)
  rw [add_sub_cancel_right] at h
  rw [← h]
  abel

/-- **The self-energy and its two lowest orders in the external momentum.** -/
theorem selfE_sub (p l : E4) : selfE p l = selfE 0 l -
    ∑ ν, gammaE ν * (propE l * slashE (castE p) * propE l) * gammaE ν + selfSub p l := by
  rw [selfE, selfE, selfSub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h : propE (p + l) = propE l - propE l * slashE (castE p) * propE l +
      propE l * slashE (castE p) * propE l * slashE (castE p) * propE (p + l) := by
    conv_lhs => rw [propE_step, propE_step]
    noncomm_ring
  rw [zero_add]
  conv_lhs => rw [h]
  noncomm_ring

/-! ### Continuity -/

theorem continuous_slash : Continuous fun p : E4 => slashE (castE p) := by
  simp only [slashE, castE]
  fun_prop

theorem continuous_selfSub : Continuous fun x : E4 × E4 => selfSub x.1 x.2 := by
  unfold selfSub
  refine continuous_finsetSum _ fun ν _ => ?_
  have h1 := continuous_propE.comp (continuous_snd (X := E4) (Y := E4))
  have h2 := continuous_slash.comp (continuous_fst (X := E4) (Y := E4))
  have h3 := continuous_propE.comp (f := fun x : E4 × E4 => x.1 + x.2) (by fun_prop)
  exact (continuous_const.matrix_mul ((((h1.matrix_mul h2).matrix_mul h1).matrix_mul
    h2).matrix_mul h3)).matrix_mul continuous_const

theorem continuous_vertSub (N : Mat) : Continuous fun x : (E4 × E4) × E4 =>
    vertSub N x.1.1 x.1.2 x.2 :=
  (continuous_vertE N).sub
    ((continuous_vertE N).comp (f := fun x : (E4 × E4) × E4 => ((0, 0), x.2)) (by fun_prop))

theorem continuous_five {X : Type*} [TopologicalSpace X] {N S : X → Fin 5 → Mat}
    (hN : Continuous N) (hS : Continuous S) : Continuous fun x => five (N x) (S x) := by
  have f (i : Fin 5) := ((continuous_apply i).comp hN).matrix_mul ((continuous_apply i).comp hS)
  simp only [five_eq]
  exact ((f 0).matrix_mul ((f 1).matrix_mul ((f 2).matrix_mul
    ((f 3).matrix_mul (f 4))))).matrix_trace

/-- The subtracted loop is continuous in all momenta. -/
theorem continuous_subFive (m : Fin 5 → Fin 4) :
    Continuous fun x : (Fin 5 → E4) × E4 => subFive m x.1 x.2 := by
  have hP (i : Fin 5) : Continuous fun x : (Fin 5 → E4) × E4 => x.1 i := by fun_prop
  have hS : Continuous fun x : (Fin 5 → E4) × E4 => props x.1 :=
    continuous_pi fun i => continuous_propE.comp (hP i)
  have hl (i : Fin 5) : Continuous fun x : (Fin 5 → E4) × E4 => propE (x.1 i + x.2) :=
    continuous_propE.comp ((hP i).add continuous_snd)
  have h1 (j : Fin 5) : Continuous fun x : (Fin 5 → E4) × E4 =>
      propE (x.1 j) * selfSub (x.1 j) x.2 * propE (x.1 j) := by
    have e := continuous_selfSub.comp (f := fun x : (Fin 5 → E4) × E4 => (x.1 j, x.2))
      ((hP j).prodMk continuous_snd)
    have e' := continuous_propE.comp (hP j)
    exact (e'.matrix_mul e).matrix_mul e'
  have h2 (j : Fin 5) : Continuous fun x : (Fin 5 → E4) × E4 =>
      vertSub (gammaE (m j)) (x.1 (j - 1)) (x.1 j) x.2 :=
    (continuous_vertSub (gammaE (m j))).comp
      (f := fun x : (Fin 5 → E4) × E4 => ((x.1 (j - 1), x.1 j), x.2))
        (((hP (j - 1)).prodMk (hP j)).prodMk continuous_snd)
  have h3 (j : Fin 5) (ν : Fin 4) : Continuous fun x : (Fin 5 → E4) × E4 =>
      gammaE ν * propE (x.1 (j - 1) + x.2) * gammaE (m j) :=
    (continuous_const.matrix_mul (hl (j - 1))).matrix_mul continuous_const
  have h4 (j : Fin 5) (ν : Fin 4) : Continuous fun x : (Fin 5 → E4) × E4 =>
      gammaE (m (j + 1)) * propE (x.1 (j + 1) + x.2) * gammaE ν :=
    (continuous_const.matrix_mul (hl (j + 1))).matrix_mul continuous_const
  have s1 (j : Fin 5) := continuous_five (N := fun _ i => gammaE (m i)) continuous_const
    (hS.update j (h1 j))
  have s2 (j : Fin 5) := continuous_five
    ((continuous_const (y := fun i => gammaE (m i))).update j (h2 j)) hS
  have s3 (j : Fin 5) : Continuous fun x : (Fin 5 → E4) × E4 =>
      pairFive (fun i => gammaE (m i)) x.1 x.2 j :=
    continuous_finsetSum _ fun ν _ => continuous_five
      (((continuous_const (y := fun i => gammaE (m i))).update j (h3 j ν)).update (j + 1) (h4 j ν))
        (hS.update j (hl j))
  exact continuous_finsetSum _ fun j _ => ((s1 j).add (s2 j)).add (s3 j)

/-! ### Bounds -/

open scoped Matrix.Norms.Operator

/-- The bounds of the lines at one point: `a` for a line of the loop, `b` for a line of the
subtraction and `c` for a line inside the photon. -/
structure LineBounds (D a b c : ℝ) (P : Fin 5 → E4) (l : E4) : Prop where
  one_le : 1 ≤ D
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  outer : ∀ i, ‖propE (P i)‖ ≤ D * a
  inner : ∀ i, ‖propE (P i + l)‖ ≤ D * c
  photon : ‖propE l‖ ≤ D * b
  slash : ∀ i, ‖slashE (castE (P i))‖ ≤ D * a⁻¹

private theorem gamma_mul_le (μ : Fin 4) (A : Mat) : ‖gammaE μ * A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (gammaE_norm_le μ))

private theorem mul_gamma_le (μ : Fin 4) (A : Mat) : ‖A * gammaE μ‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (gammaE_norm_le μ))

private theorem sum_le {X : Fin 4 → Mat} {c : ℝ} (h : ∀ ν, ‖X ν‖ ≤ c) : ‖∑ ν, X ν‖ ≤ 4 * c := by
  calc _ ≤ ∑ _ν : Fin 4, c := norm_sum_le_of_le _ fun ν _ => h ν
    _ = _ := by simp

private theorem five_le {N S : Fin 5 → Mat} {f : Fin 5 → ℝ} (h : ∀ i, ‖N i * S i‖ ≤ f i) :
    ‖five N S‖ ≤ 64 * ∏ i, f i :=
  (near_five (e := 0) (N' := N) (S' := S) fun i => Near.const le_rfl (h i)).1

private theorem prod_one (j : Fin 5) (x y : ℝ) :
    ∏ i, (if i = j then x else y) = x * y ^ 4 := by
  fin_cases j <;> simp [Fin.prod_univ_five] <;> ring

private theorem prod_two (j : Fin 5) (x y z : ℝ) :
    ∏ i, (if i = j then x else if i = j + 1 then y else z) = x * y * z ^ 3 := by
  fin_cases j <;> simp [Fin.prod_univ_five] <;> ring

namespace LineBounds

variable {D a b c : ℝ} {P : Fin 5 → E4} {l : E4} (h : LineBounds D a b c P l)
  (m : Fin 5 → Fin 4) (j : Fin 5)

include h

private theorem plain (i : Fin 5) : ‖gammaE (m i) * propE (P i)‖ ≤ D * a :=
  (gamma_mul_le _ _).trans (h.outer i)

private theorem self_le : ‖selfSub (P j) l‖ ≤ 4 * (D ^ 5 * (a⁻¹ ^ 2 * (b ^ 2 * c))) := by
  have h0 := h.one_le
  have h1 := h.ha
  have h2 := h.hb
  have h3 := h.hc
  refine sum_le fun ν => (mul_gamma_le ν _).trans ((gamma_mul_le ν _).trans ?_)
  refine (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le h.photon
    (h.slash j)) h.photon) (h.slash j)) (h.inner j)).trans (le_of_eq ?_)
  ring

private theorem diff_le (i : Fin 5) :
    ‖propE (P i + l) - propE l‖ ≤ D ^ 3 * (a⁻¹ * (b * c)) := by
  have e : propE (P i + l) - propE l = -(propE l * slashE (castE (P i)) * propE (P i + l)) := by
    conv_lhs => rw [propE_step]
    abel
  rw [e, norm_neg]
  exact (norm_mul_le_of_le (norm_mul_le_of_le h.photon (h.slash i)) (h.inner i)).trans_eq (by ring)

private theorem vert_le (i : Fin 5) : ‖vertSub (gammaE (m j)) (P i) (P j) l‖ ≤
    4 * (D ^ 4 * (a⁻¹ * (b * c ^ 2 + b ^ 2 * c))) := by
  have h0 := h.one_le
  have h1 := h.ha
  have h2 := h.hb
  have h3 := h.hc
  have e : vertSub (gammaE (m j)) (P i) (P j) l = ∑ ν, gammaE ν *
      ((propE (P i + l) - propE l) * (gammaE (m j) * propE (P j + l)) +
        propE l * (gammaE (m j) * (propE (P j + l) - propE l))) * gammaE ν := by
    rw [vertSub, vertE, vertE, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [zero_add]
    noncomm_ring
  rw [e]
  refine sum_le fun ν => (mul_gamma_le ν _).trans ((gamma_mul_le ν _).trans ?_)
  refine (norm_add_le_of_le (norm_mul_le_of_le (h.diff_le i) ((gamma_mul_le _ _).trans
    (h.inner j))) (norm_mul_le_of_le h.photon ((gamma_mul_le _ _).trans (h.diff_le j)))).trans
      (le_of_eq ?_)
  ring

/-- The common bound of the three kinds of corrections. -/
private theorem common {n : ℕ} (hn : n ≤ 11) {x : ℝ} (hx : 0 ≤ x)
    (h1 : x ≤ b ^ 2 * c + b * c ^ 2 + c ^ 3) : 64 * (4 * (D ^ n * (a ^ 4 * x))) ≤
      256 * D ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  have h2 := h.ha
  have h0 := zero_le_one.trans h.one_le
  calc _ = 256 * D ^ n * (a ^ 4 * x) := by ring
    _ ≤ _ := by
      gcongr
      exact h.one_le

private theorem selfFive_le : ‖five (fun i => gammaE (m i))
    (Function.update (props P) j (propE (P j) * selfSub (P j) l * propE (P j)))‖ ≤
      256 * D ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  have h1 := h.ha
  have h2 := h.hb
  have h3 := h.hc
  refine (five_le (f := fun i => if i = j then
    D * a * (4 * (D ^ 5 * (a⁻¹ ^ 2 * (b ^ 2 * c)))) * (D * a) else D * a) fun i => ?_).trans ?_
  · by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Function.update_self]
      exact (gamma_mul_le _ _).trans
        (norm_mul_le_of_le (norm_mul_le_of_le (h.outer i) (h.self_le i)) (h.outer i))
    · rw [ite_eq_right hij, Function.update_of_ne hij]
      exact h.plain m i
  · rw [prod_one]
    refine (le_of_eq ?_).trans (h.common le_rfl (x := b ^ 2 * c) (by positivity) ?_)
    · field_simp
    · rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)

private theorem vertFive_le : ‖five (Function.update (fun i => gammaE (m i)) j
    (vertSub (gammaE (m j)) (P (j - 1)) (P j) l)) (props P)‖ ≤
      256 * D ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  have h1 := h.ha
  have h2 := h.hb
  have h3 := h.hc
  refine (five_le (f := fun i => if i = j then
    4 * (D ^ 4 * (a⁻¹ * (b * c ^ 2 + b ^ 2 * c))) * (D * a) else D * a) fun i => ?_).trans ?_
  · by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Function.update_self]
      exact norm_mul_le_of_le (h.vert_le m i (i - 1)) (h.outer i)
    · rw [ite_eq_right hij, Function.update_of_ne hij]
      exact h.plain m i
  · rw [prod_one]
    refine (le_of_eq ?_).trans (h.common (n := 9) (by norm_num) (x := b ^ 2 * c + b * c ^ 2)
      (by positivity) (le_add_of_nonneg_right (by positivity)))
    field_simp
    ring

private theorem pairFive_le : ‖pairFive (fun i => gammaE (m i)) P l j‖ ≤
    4 * (256 * D ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3))) := by
  have h1 := h.ha
  have h2 := h.hb
  have h3 := h.hc
  have h0 := zero_le_one.trans h.one_le
  have hj : j ≠ j + 1 := (by decide : ∀ j : Fin 5, j ≠ j + 1) j
  refine (norm_sum_le_of_le (f := fun ν => five _ _) Finset.univ
    (n := fun _ => 256 * D ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)))
      fun ν _ => ?_).trans_eq (by simp)
  refine (five_le (f := fun i => if i = j then D * c * (D * c) else
    if i = j + 1 then D * c * (D * a) else D * a) fun i => ?_).trans ?_
  · by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Function.update_of_ne hj, Function.update_self, Function.update_self]
      exact norm_mul_le_of_le ((mul_gamma_le _ _).trans ((gamma_mul_le _ _).trans (h.inner _)))
        (h.inner i)
    · rw [ite_eq_right hij, Function.update_of_ne hij]
      by_cases hi : i = j + 1
      · subst hi
        rw [ite_eq_left rfl, Function.update_self]
        exact norm_mul_le_of_le ((mul_gamma_le _ _).trans ((gamma_mul_le _ _).trans (h.inner _)))
          (h.outer _)
      · rw [ite_eq_right hi, Function.update_of_ne hi, Function.update_of_ne hij]
        exact h.plain m i
  · rw [prod_two]
    refine le_trans ?_ (h.common (n := 7) (by norm_num) (x := c ^ 3) (by positivity)
      (le_add_of_nonneg_left (by positivity)))
    have : 0 ≤ D ^ 7 * (a ^ 4 * c ^ 3) := by positivity
    calc _ = 64 * (D ^ 7 * (a ^ 4 * c ^ 3)) := by ring
      _ ≤ _ := by linarith

/-- **The bound of the subtracted loop** by the weights of its lines. -/
theorem norm_subFive_le : ‖subFive m P l‖ ≤
    7680 * D ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  refine (norm_sum_le_of_le Finset.univ fun j _ => (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h.selfFive_le m j) (h.vertFive_le m j)))
      (h.pairFive_le m j))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end LineBounds

/-! ### Integrability -/

private theorem wt_move (p q : E4) : wt (p + q) ≤ (wt q)⁻¹ * wt p := by
  have h := wt_shift (p + q) (-q)
  rwa [add_neg_cancel_right, wt_neg, mul_comm] at h

/-- The bounds of the lines with the shifts `q`, uniform in both momenta. -/
theorem exists_lineBounds (q : Fin 5 → E4) : ∃ D : ℝ, 1 ≤ D ∧ ∀ x : E4 × E4,
    LineBounds D (wt x.1) (wt x.2) (wt (x.1 + x.2)) (fun j => x.1 + q j) x.2 := by
  set Q : ℝ := 1 + ∑ i, ‖q i‖ with hQ
  have hs : 0 ≤ ∑ i, ‖q i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hq (i : Fin 5) : 1 + ‖q i‖ ≤ Q := by
    have := Finset.single_le_sum (f := fun i => ‖q i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hw (p : E4) (i : Fin 5) : wt (p + q i) ≤ Q * wt p := by
    refine (wt_move p (q i)).trans (mul_le_mul_of_nonneg_right ?_ (wt_pos p).le)
    rw [wt, inv_inv]
    exact hq i
  refine ⟨7 * Q, by linarith, fun x => ⟨by linarith, wt_pos _, wt_pos _, wt_pos _, fun i => ?_,
    fun i => ?_, ?_, fun i => ?_⟩⟩
  · exact (propE_le _).trans ((mul_le_mul_of_nonneg_left (hw x.1 i) (by norm_num)).trans_eq
      (by ring))
  · rw [add_right_comm]
    exact (propE_le _).trans ((mul_le_mul_of_nonneg_left (hw (x.1 + x.2) i)
      (by norm_num)).trans_eq (by ring))
  · refine (propE_le _).trans (mul_le_mul_of_nonneg_right (by linarith) (wt_pos x.2).le)
  · refine (slashE_norm_le _).trans ?_
    rw [wt, inv_inv]
    have h1 := norm_add_le x.1 (q i)
    have h2 := hq i
    have h3 := norm_nonneg x.1
    have h4 := norm_nonneg (q i)
    nlinarith [mul_nonneg h3 (sub_nonneg.2 hQ1)]

/-- **Absolute convergence in both momenta together**, with a small extra power. -/
theorem integrable_subFive (m : Fin 5 → Fin 4) (q : Fin 5 → E4) :
    Integrable fun x : E4 × E4 => ((room x * (sqE x.2)⁻¹ : ℝ) : ℂ) *
      subFive m (fun j => x.1 + q j) x.2 := by
  obtain ⟨D, hD, h⟩ := exists_lineBounds q
  have hs : Continuous sqE := by unfold sqE; fun_prop
  have hr : Continuous room := by
    refine Continuous.rpow_const (by fun_prop) fun x => .inl ?_
    positivity
  have hm : Measurable fun x : E4 × E4 => ((room x * (sqE x.2)⁻¹ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hr.measurable.mul (hs.measurable.comp measurable_snd).inv)
  have hc : Continuous fun x : E4 × E4 => subFive m (fun j => x.1 + q j) x.2 :=
    (continuous_subFive m).comp (f := fun x : E4 × E4 => (fun j => x.1 + q j, x.2)) (by fun_prop)
  refine (integrable_peak.const_mul (7680 * D ^ 11 * 96)).mono'
    (hm.aestronglyMeasurable.mul hc.aestronglyMeasurable) (.of_forall fun x => ?_)
  have h0 := inv_nonneg.2 (sqE_nonneg x.2)
  have h1 : 0 ≤ room x := by unfold room; positivity
  have h2 : ‖subFive m (fun j => x.1 + q j) x.2‖ ≤ 7680 * D ^ 11 * reach x :=
    (h x).norm_subFive_le m
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h1 h0)]
  have h3 := zero_le_one.trans hD
  calc _ ≤ room x * (sqE x.2)⁻¹ * (7680 * D ^ 11 * reach x) := by gcongr
    _ = 7680 * D ^ 11 * (sqE x.2)⁻¹ * (room x * reach x) := by ring
    _ ≤ 7680 * D ^ 11 * (sqE x.2)⁻¹ * (96 * peak x) :=
        mul_le_mul_of_nonneg_left (room_mul_reach_le x) (by positivity)
    _ = _ := by ring

/-- The convergence with an unspecified small power. -/
theorem exists_integrable_subFive : ∃ η : ℝ, 0 < η ∧ ∀ (m : Fin 5 → Fin 4) (P : Fin 5 → E4),
    Integrable fun x : E4 × E4 => (((1 + ‖x.1‖ + ‖x.2‖) ^ η * (sqE x.2)⁻¹ : ℝ) : ℂ) *
      subFive m (fun j => x.1 + P j) x.2 :=
  ⟨1 / 8, by norm_num, integrable_subFive⟩

end QED.FourLoop.LoopB.Joint

end
