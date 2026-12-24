/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayLimitStart
public import QED.ThreeLoopE.SetEMastersI4OuterEscapingEndpoint
import QED.ThreeLoopE.SetEMastersI4OuterWordAlgebra

/-!
# Set (e), master I₄: the two-root model words at both endpoints

Logarithmic expansions pass through the deconcatenation product, the
reversal and the substitution. At the far endpoint the model words are
the product of a pure logarithm and the regularized endpoint constants.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

variable {α β : Type*}

section Expansion

variable {F G : ℝ → List α → ℝ} {P Q : List α → Polynomial ℝ}

theorem i4_lim_expansion_conv (hF : ∀ w, I4OuterLogExpansion (𝓝[>] 0) (fun z => F z w) (P w))
    (hG : ∀ w, I4OuterLogExpansion (𝓝[>] 0) (fun z => G z w) (Q w)) (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => i4LimConv (F z) (G z) w) (i4LimConv P Q w) := by
  induction w generalizing F P with
  | nil => exact i4_outer_log_expansion_mul (hF []) (hG [])
  | cons a w ih =>
    exact i4_outer_log_expansion_add (i4_outer_log_expansion_mul (hF []) (hG (a :: w)))
      (ih (F := fun z u => F z (a :: u)) (P := fun u => P (a :: u)) fun u => hF (a :: u))

theorem i4_lim_expansion_rev (hF : ∀ w, I4OuterLogExpansion (𝓝[>] 0) (fun z => F z w) (P w))
    (v w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => i4LimRev (F z) v w) (i4LimRev P v w) := by
  induction w generalizing v with
  | nil => exact hF v
  | cons a w ih =>
    simp only [i4LimRev]
    have h := i4_outer_log_expansion_mul_const (ih (a :: v)) (-1)
    simpa only [neg_one_mul, map_neg, map_one] using h

theorem i4_lim_expansion_pull (b₀ b₁ : α) (p q : β → ℝ)
    (hF : ∀ w, I4OuterLogExpansion (𝓝[>] 0) (fun z => F z w) (P w)) (w : List β) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => i4LimPull b₀ b₁ p q (F z) w)
      (i4LimPull b₀ b₁ (fun e => C (p e)) (fun e => C (q e)) P w) := by
  induction w generalizing F P with
  | nil => exact hF []
  | cons a w ih =>
    exact i4_outer_log_expansion_add
      (i4_outer_log_expansion_mul_const
        (ih (F := fun z u => F z (b₀ :: u)) (P := fun u => P (b₀ :: u)) fun u => hF _) (p a))
      (i4_outer_log_expansion_mul_const
        (ih (F := fun z u => F z (b₁ :: u)) (P := fun u => P (b₁ :: u)) fun u => hF _) (q a))

end Expansion

section Deriv

theorem i4_lim_conv_hasDerivAt {f : List α → ℝ → ℝ} {f' g : List α → ℝ} {t : ℝ}
    (h : ∀ u, HasDerivAt (f u) (f' u) t) (w : List α) :
    HasDerivAt (fun t => i4LimConv (fun u => f u t) g w) (i4LimConv f' g w) t := by
  induction w generalizing f f' with
  | nil => exact (h []).mul_const _
  | cons a w ih => exact ((h []).mul_const _).add (ih fun u => h (a :: u))

theorem i4_lim_pull_hasDerivAt (b₀ b₁ : α) (p q : β → ℝ) {f : List α → ℝ → ℝ}
    {f' : List α → ℝ} {t : ℝ} (h : ∀ u, HasDerivAt (f u) (f' u) t) (w : List β) :
    HasDerivAt (fun t => i4LimPull b₀ b₁ p q (fun u => f u t) w)
      (i4LimPull b₀ b₁ p q f' w) t := by
  induction w generalizing f f' with
  | nil => exact h []
  | cons a w ih =>
    exact ((ih fun u => h (b₀ :: u)).const_mul _).add ((ih fun u => h (b₁ :: u)).const_mul _)

/-- The substituted model words satisfy the word equation with the substituted kernels. -/
theorem i4_lim_approx_hasDerivAt (b₀ b₁ : α) (p q : β → ℝ) {f : List α → ℝ → ℝ}
    {k₀ k₁ t : ℝ} (hn : HasDerivAt (f []) 0 t)
    (h₀ : ∀ u, HasDerivAt (f (b₀ :: u)) (k₀ * f u t) t)
    (h₁ : ∀ u, HasDerivAt (f (b₁ :: u)) (k₁ * f u t) t) (g : List β → ℝ) (e : β) (w : List β) :
    HasDerivAt (fun t => i4LimConv (i4LimPull b₀ b₁ p q fun u => f u t) g (e :: w))
      ((p e * k₀ + q e * k₁) * i4LimConv (i4LimPull b₀ b₁ p q fun u => f u t) g w) t := by
  have H (u : List β) : HasDerivAt (fun t => i4LimPull b₀ b₁ p q (fun u => f u t) (e :: u))
      ((p e * k₀ + q e * k₁) * i4LimPull b₀ b₁ p q (fun u => f u t) u) t := by
    refine (((i4_lim_pull_hasDerivAt b₀ b₁ p q h₀ u).const_mul (p e)).add
      ((i4_lim_pull_hasDerivAt b₀ b₁ p q h₁ u).const_mul (q e))).congr_deriv ?_
    rw [i4_lim_pull_mul, i4_lim_pull_mul]
    ring
  refine ((hn.mul_const (g (e :: w))).add (i4_lim_conv_hasDerivAt H w)).congr_deriv ?_
  rw [zero_mul, zero_add, i4_lim_conv_mul_left]

end Deriv

theorem i4_lim_transport_eq (F G : List α → ℝ → ℝ) (v w : List α) (x : ℝ) :
    i4OuterWordTransport F G v w x =
      i4LimConv (i4LimRev (fun u => G u x) v) (fun u => F u x) w := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    simp only [i4OuterWordTransport, i4LimConv, ih, i4LimRev]
    have h := i4_lim_conv_mul_left (-1 : ℝ) (i4LimRev (fun u => G u x) (a :: v))
      (fun u => F u x) w
    simp only [neg_one_mul] at h
    rw [h, sub_eq_add_neg]

theorem i4_lim_log_nil (S : α → Bool) (κ : ℝ) : i4LimLog S κ [] = 1 := i4_lim_exp_nil _

theorem i4_lim_log_rev (S : α → Bool) (κ : ℝ) (w : List α) :
    i4LimRev (i4LimLog S κ) [] w = i4LimLog S (-κ) w := by
  rw [i4LimLog, i4_lim_exp_rev]
  simp only [i4LimLog, map_neg, neg_mul]

theorem i4_lim_log_zero_cons (S : α → Bool) (a : α) (w : List α) :
    i4LimLog S 0 (a :: w) = 0 := by
  simp [i4LimLog, i4LimExp]

theorem i4_lim_conv_log_zero (S : α → Bool) (P : List α → Polynomial ℝ) (w : List α) :
    i4LimConv (i4LimLog S 0) P w = P w := by
  cases w with
  | nil => rw [i4LimConv, i4_lim_log_nil, one_mul]
  | cons a w =>
    simp only [i4LimConv, i4_lim_log_nil, one_mul, i4_lim_log_zero_cons]
    have h := i4_lim_conv_mul_left (0 : Polynomial ℝ) (fun _ => 0) P w
    simp only [zero_mul] at h
    rw [h, add_zero]

variable [DecidableEq α]

/-- The anchored words of the two-root kernels. -/
noncomputable def i4LimModel (a b : α) (w : List α) (x : ℝ) : ℝ :=
  i4OuterWord (i4OuterTwoRootKernel a b) a w x

theorem i4_lim_two_root_start (a b : α) (t : ℝ) : i4OuterTwoRootKernel a b a t = t⁻¹ := by
  simp [i4OuterTwoRootKernel]

theorem i4_lim_two_root_finish {a b : α} (hab : a ≠ b) (t : ℝ) :
    i4OuterTwoRootKernel a b b t = (t - 1)⁻¹ := by
  simp [i4OuterTwoRootKernel, hab.symm]

private theorem i4_two_root_cont (a b e : α) :
    ContinuousOn (i4OuterTwoRootKernel a b e) (Ioo 0 1) := by
  unfold i4OuterTwoRootKernel
  split_ifs
  · exact continuousOn_id.inv₀ fun t ht => ht.1.ne'
  · exact (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => (sub_neg.mpr ht.2).ne
  · exact continuousOn_const

private theorem i4_two_root_bounded (a b e : α) (he : e ≠ a) (c : ℝ) (hc : c < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) c, |i4OuterTwoRootKernel a b e t| ≤ M := by
  refine ⟨(1 - c)⁻¹, (inv_pos.mpr (sub_pos.mpr hc)).le, fun t ht => ?_⟩
  simp only [i4OuterTwoRootKernel, ite_eq_right he]
  split_ifs
  · rw [abs_inv, abs_sub_comm, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
    exact inv_anti₀ (sub_pos.mpr hc) (by linarith [ht.2])
  · rw [abs_zero]
    exact (inv_pos.mpr (sub_pos.mpr hc)).le

theorem i4_lim_model_nil (a b : α) (x : ℝ) : i4LimModel a b [] x = 1 := rfl

theorem i4_lim_model_hasDerivAt (a b e : α) (w : List α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (i4LimModel a b (e :: w)) (i4OuterTwoRootKernel a b e x * i4LimModel a b w x) x :=
  i4_hasDerivAt_outer_word_cons (i4_lim_two_root_start a b) (i4_two_root_cont a b)
    (i4_two_root_bounded a b) e w hx

theorem i4_lim_model_zero (a b : α) (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (i4LimModel a b w) (i4LimLog (fun e => decide (e = a)) 1 w) := by
  have h := i4_outer_word_expansion_zero (i4_lim_two_root_start a b) (i4_two_root_cont a b)
    (i4_two_root_bounded a b) w
  suffices hP : i4LimLog (fun e => decide (e = a)) 1 w =
      if I4OuterWordZeros a w then C ((w.length.factorial : ℝ)⁻¹) * X ^ w.length else 0 by
    rw [hP]
    exact h
  by_cases hw : I4OuterWordZeros a w
  · rw [ite_eq_left hw, i4_lim_log_of_all fun e he => decide_eq_true (hw e he), map_one, one_mul]
  · obtain ⟨e, he, hne⟩ : ∃ e ∈ w, e ≠ a := by simpa [I4OuterWordZeros] using hw
    rw [ite_eq_right hw, i4_lim_log_of_mem he (decide_eq_false hne)]

private theorem i4_two_root_reverse {a b : α} (hab : a ≠ b) (e : α) (x : ℝ) :
    i4OuterTwoRootKernel b a e (1 - x) = -i4OuterTwoRootKernel a b e x := by
  unfold i4OuterTwoRootKernel
  by_cases ha : e = a
  · subst ha
    rw [ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl, ← inv_neg]
    congr 1
    ring
  · by_cases hb : e = b
    · subst hb
      rw [ite_eq_left rfl, ite_eq_right ha, ite_eq_left rfl, ← inv_neg, neg_sub]
    · simp [ha, hb]

theorem i4_lim_model_transport {a b : α} (hab : a ≠ b) (w : List α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4LimConv (i4LimRev (fun u => i4LimModel b a u (1 - x)) []) (fun u => i4LimModel a b u x) w =
      i4OuterTwoRootEndpoint a b w := by
  have hn (x : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  rw [← i4_lim_transport_eq (i4LimModel a b) (fun u x => i4LimModel b a u (1 - x))]
  exact i4_outer_word_transport_eq (K := i4OuterTwoRootKernel a b) hx
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) (fun x _ => hn x) (fun x _ => hn x)
    (fun x hx e v => i4_lim_model_hasDerivAt a b e v hx)
    (fun x hx e v => ((i4_lim_model_hasDerivAt b a e v (x := 1 - x)
      ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩).comp x
        ((hasDerivAt_id' x).const_sub 1)).congr_deriv (by
          rw [i4_two_root_reverse hab]; ring)) w

theorem i4_lim_model_one {a b : α} (hab : a ≠ b) (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4LimModel a b w (1 - u))
      (i4LimConv (i4LimLog (fun e => decide (e = b)) 1)
        (fun u => C (i4OuterTwoRootEndpoint a b u)) w) := by
  let S : α → Bool := fun e => decide (e = b)
  have hT (w : List α) : I4OuterLogExpansion (𝓝[>] 0)
      (fun u => i4LimConv (i4LimRev (fun v => i4LimModel b a v u) [])
        (fun v => i4LimModel a b v (1 - u)) w) (C (i4OuterTwoRootEndpoint a b w)) := by
    refine i4_outer_log_expansion_congr (i4_outer_log_expansion_const _ _) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have h := i4_lim_model_transport hab w (x := 1 - u) ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩
    rw [sub_sub_cancel] at h
    exact h.symm
  have hE (w : List α) : ∃ P : Polynomial ℝ, P.coeff 0 = i4OuterTwoRootEndpoint a b w ∧
      I4OuterLogExpansion (𝓝[>] 0) (fun u => i4LimModel a b w (1 - u)) P := by
    refine i4_outer_transport_right_expansion (F := fun w u => i4LimModel a b w (1 - u))
      (G := i4LimModel b a) (i4_lim_model_nil b a) (fun u hu => ?_) _ (fun w => ?_) w
    · refine ⟨_, ?_, i4_lim_model_zero b a u⟩
      obtain ⟨e, u, rfl⟩ := List.exists_cons_of_ne_nil hu
      simp only [i4LimLog, i4LimExp, List.map_cons, List.prod_cons]
      split_ifs <;> simp [mul_coeff_zero]
    · refine i4_outer_log_expansion_congr (hT w) (Eventually.of_forall fun u => ?_)
      exact (i4_lim_transport_eq (fun w u => i4LimModel a b w (1 - u)) (i4LimModel b a) [] w u).symm
  choose P _ hP using hE
  have hc (w : List α) : i4LimConv (i4LimLog S (-1)) P w = C (i4OuterTwoRootEndpoint a b w) := by
    have h := i4_lim_expansion_unique (i4_lim_expansion_conv
      (F := fun u => i4LimRev (fun v => i4LimModel b a v u) [])
      (G := fun u v => i4LimModel a b v (1 - u))
      (i4_lim_expansion_rev (F := fun u v => i4LimModel b a v u) (i4_lim_model_zero b a) [])
      hP w) (hT w)
    rw [← h]
    congr 1
    funext v
    exact (i4_lim_log_rev S 1 v).symm
  have hw : i4LimConv (i4LimLog S 1) (fun u => C (i4OuterTwoRootEndpoint a b u)) w = P w := by
    rw [← funext hc, ← i4_lim_conv_assoc, funext (i4_lim_log_add S 1 (-1)), add_neg_cancel,
      i4_lim_conv_log_zero]
  exact hw ▸ hP w

end QED.ThreeLoopE

end
