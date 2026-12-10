/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.TwoLoop.UnitXCloseDilog
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Iterated logarithms on pole-free radial intervals

After factorization in the electron scale, the radial density contains
rational coefficients times logarithms and dilogarithms. The local
integration recurrence handles rational derivatives by integration by
parts and adds one letter for each simple fraction.
-/

public section

open MeasureTheory Set Real Filter Topology
open QED.TwoLoop.UnitXClose (dilogI hasDerivAt_dilogI_of_ne)
open scoped BigOperators

namespace QED.ThreeLoopE

/-- The iterated integral with real letters, normalized at a nonsingular base point. -/
@[expose] noncomputable def i1RadialHyperlog (base : ℝ) : List ℝ → ℝ → ℝ
  | [] => fun _ => 1
  | a :: w => fun x => ∫ t in base..x, (t-a)⁻¹ * i1RadialHyperlog base w t

/-- A nonempty word vanishes at its base point. -/
theorem i1RadialHyperlog_at_base (base a : ℝ) (w : List ℝ) :
    i1RadialHyperlog base (a :: w) base = 0 := by
  simp [i1RadialHyperlog]

private theorem hasDerivAt_i1RadialIntegral {l u b x : ℝ} {f : ℝ → ℝ}
    (hb : b ∈ Ioo l u) (hx : x ∈ Ioo l u) (hf : ContinuousOn f (Ioo l u)) :
    HasDerivAt (fun y => ∫ t in b..y, f t) (f x) x := by
  have hc := hf.continuousAt (isOpen_Ioo.mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (ordConnected_Ioo.uIcc_subset hb hx)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter isOpen_Ioo x hx) hc

private theorem i1RadialInv_continuous {l u a : ℝ} (ha : a ∉ Ioo l u) :
    ContinuousOn (fun x => (x-a)⁻¹) (Ioo l u) :=
  (continuous_id.sub continuous_const).continuousOn.inv₀ fun _ hx =>
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hx ha)

private theorem continuousOn_i1RadialHyperlog {l u b : ℝ} (hb : b ∈ Ioo l u)
    (w : List ℝ) (hw : ∀ a ∈ w, a ∉ Ioo l u) :
    ContinuousOn (i1RadialHyperlog b w) (Ioo l u) := by
  induction w with
  | nil => exact continuousOn_const
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have htail : ∀ x ∈ w, x ∉ Ioo l u := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hc := (i1RadialInv_continuous ha).mul (ih htail)
    exact continuousOn_of_forall_continuousAt fun _ hx =>
      (hasDerivAt_i1RadialIntegral hb hx hc).continuousAt

/-- Differentiation removes the first letter. -/
theorem hasDerivAt_i1RadialHyperlog {l u b x a : ℝ} (hb : b ∈ Ioo l u) (hx : x ∈ Ioo l u)
    (w : List ℝ) (hw : ∀ t ∈ a :: w, t ∉ Ioo l u) :
    HasDerivAt (i1RadialHyperlog b (a :: w)) ((x-a)⁻¹*i1RadialHyperlog b w x) x :=
  hasDerivAt_i1RadialIntegral hb hx
    ((i1RadialInv_continuous (hw a (List.mem_cons_self ..))).mul
      (continuousOn_i1RadialHyperlog hb w (fun t ht => hw t (List.mem_cons_of_mem _ ht))))

private theorem hasDerivAt_i1RadialHyperlog_single {l u b x a : ℝ}
    (hb : b ∈ Ioo l u) (hx : x ∈ Ioo l u) (ha : a ∉ Ioo l u) :
    HasDerivAt (i1RadialHyperlog b [a]) ((x-a)⁻¹) x := by
  simpa only [i1RadialHyperlog, mul_one] using hasDerivAt_i1RadialHyperlog hb hx []
    (a := a) (by intro t ht; rw [List.mem_singleton.mp ht]; exact ha)

/-- The single-letter integral is the difference of real logarithms. -/
theorem i1RadialHyperlog_single_eq_log {l u b a : ℝ} (hb : b ∈ Ioo l u)
    (ha : a ∉ Ioo l u) :
    (Ioo l u).EqOn (i1RadialHyperlog b [a]) (fun x => log (x-a)-log (b-a)) := by
  have h1 (x : ℝ) (hx : x ∈ Ioo l u) := hasDerivAt_i1RadialHyperlog_single hb hx ha
  have h2 (x : ℝ) (hx : x ∈ Ioo l u) :
      HasDerivAt (fun x => log (x-a)-log (b-a)) ((x-a)⁻¹) x := by
    simpa only [one_div] using (((hasDerivAt_id' x).sub_const a).log
      (sub_ne_zero.mpr (ne_of_mem_of_not_mem hx ha))).sub_const (log (b-a))
  refine isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo l u).isPreconnected
    (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h1 x hx).deriv.trans (h2 x hx).deriv.symm) hb ?_
  simp [i1RadialHyperlog_at_base]

/-- Shuffle the two one-letter logarithms into two-letter words. -/
theorem i1RadialHyperlog_shuffle {l u b a c : ℝ} (hb : b ∈ Ioo l u)
    (ha : a ∉ Ioo l u) (hc : c ∉ Ioo l u) :
    (Ioo l u).EqOn (fun x => i1RadialHyperlog b [a] x * i1RadialHyperlog b [c] x)
      (fun x => i1RadialHyperlog b [a,c] x + i1RadialHyperlog b [c,a] x) := by
  have h1 (x : ℝ) (hx : x ∈ Ioo l u) :=
    (hasDerivAt_i1RadialHyperlog_single hb hx ha).mul (hasDerivAt_i1RadialHyperlog_single hb hx hc)
  have h_ac : ∀ t ∈ [a,c], t ∉ Ioo l u := by
    intro t ht
    rcases List.mem_cons.mp ht with h | h
    · exact h.symm ▸ ha
    · exact (List.mem_singleton.mp h).symm ▸ hc
  have h_ca : ∀ t ∈ [c,a], t ∉ Ioo l u := by
    intro t ht
    rcases List.mem_cons.mp ht with h | h
    · exact h.symm ▸ hc
    · exact (List.mem_singleton.mp h).symm ▸ ha
  have h2 (x : ℝ) (hx : x ∈ Ioo l u) :=
    (hasDerivAt_i1RadialHyperlog hb hx [c] h_ac).add
      (hasDerivAt_i1RadialHyperlog hb hx [a] h_ca)
  refine isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo l u).isPreconnected
    (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) hb ?_
  · change deriv (i1RadialHyperlog b [a] * i1RadialHyperlog b [c]) x =
      deriv (i1RadialHyperlog b [a,c] + i1RadialHyperlog b [c,a]) x
    rw [(h1 x hx).deriv, (h2 x hx).deriv]
    ring
  · simp [i1RadialHyperlog_at_base]

/-- Local recurrence for integrating a rational coefficient times an iterated logarithm. -/
theorem intervalIntegral_i1RadialStep {ι : Type*} [Fintype ι]
    {l u b x y a : ℝ} {g g' : ℝ → ℝ} (j c : ι → ℝ) (w : List ℝ)
    (hb : b ∈ Ioo l u) (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u)
    (hg : ∀ t ∈ Ioo l u, HasDerivAt g (g' t) t) (hgc : ContinuousOn g' (Ioo l u))
    (hw : ∀ r ∈ a :: w, r ∉ Ioo l u) (hj : ∀ i, j i ∉ Ioo l u) :
    (∫ t in x..y, (g' t + ∑ i, c i*(t-j i)⁻¹) * i1RadialHyperlog b (a :: w) t) =
      (g y * i1RadialHyperlog b (a :: w) y - g x * i1RadialHyperlog b (a :: w) x) +
        (∑ i, c i*(i1RadialHyperlog b (j i :: a :: w) y -
          i1RadialHyperlog b (j i :: a :: w) x)) -
        ∫ t in x..y, g t * ((t-a)⁻¹*i1RadialHyperlog b w t) := by
  have hp (i : ι) : ∀ r ∈ j i :: a :: w, r ∉ Ioo l u := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hm
    · exact hj i
    · exact hw _ hm
  let f (t : ℝ) := g t * i1RadialHyperlog b (a :: w) t +
    ∑ i, c i*i1RadialHyperlog b (j i :: a :: w) t
  let g₁ (t : ℝ) := (g' t + ∑ i, c i*(t-j i)⁻¹) * i1RadialHyperlog b (a :: w) t
  let g₂ (t : ℝ) := g t * ((t-a)⁻¹*i1RadialHyperlog b w t)
  have hder (t : ℝ) (ht : t ∈ Ioo l u) : HasDerivAt f (g₁ t + g₂ t) t := by
    refine ((hg t ht).mul (hasDerivAt_i1RadialHyperlog hb ht w hw) |>.add
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hasDerivAt_i1RadialHyperlog hb ht (a::w) (hp i)).const_mul (c i))).congr_deriv ?_
    unfold g₁ g₂
    simp only [add_mul, Finset.sum_mul, mul_assoc]
    ring
  have hc1 : ContinuousOn g₁ (Ioo l u) :=
    (hgc.add (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (i1RadialInv_continuous (hj i)))).mul (continuousOn_i1RadialHyperlog hb _ hw)
  have hc2 : ContinuousOn g₂ (Ioo l u) :=
    (continuousOn_of_forall_continuousAt fun t ht => (hg t ht).continuousAt).mul
      ((i1RadialInv_continuous (hw a (List.mem_cons_self ..))).mul
        (continuousOn_i1RadialHyperlog hb _ (fun t ht => hw t (List.mem_cons_of_mem _ ht))))
  have hsub := ordConnected_Ioo.uIcc_subset hx hy
  have hI₁ : IntervalIntegrable g₁ volume x y := (hc1.mono hsub).intervalIntegrable
  have hI₂ : IntervalIntegrable g₂ volume x y := (hc2.mono hsub).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hder t (hsub ht)) (hI₁.add hI₂)
  rw [intervalIntegral.integral_add hI₁ hI₂] at h
  change _ = _ - ∫ t in x..y, g₂ t
  rw [show (∫ t in x..y, g₁ t) = f y - f x - ∫ t in x..y, g₂ t by linarith]
  unfold f
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- A factored rational logarithm is a sum of single-letter integrals and a constant. -/
theorem i1RadialHyperlog_log_prod {ι : Type*} [Fintype ι]
    {l u b : ℝ} (hb : b ∈ Ioo l u) (r : ι → ℝ) (e : ι → ℤ) {c : ℝ} (hc : c ≠ 0)
    (hr : ∀ i, r i ∉ Ioo l u) :
    (Ioo l u).EqOn (fun x => log (c * ∏ i, (x-r i) ^ e i))
      (fun x => log (c * ∏ i, (b-r i) ^ e i) +
        ∑ i, (e i : ℝ)*i1RadialHyperlog b [r i] x) := by
  intro x hx
  have H (y : ℝ) (hy : y ∈ Ioo l u) :
      log (c * ∏ i, (y-r i)^e i) = log c + ∑ i, (e i : ℝ)*log (y-r i) := by
    have hn (i : ι) : (y-r i)^e i ≠ 0 := zpow_ne_zero _ (sub_ne_zero.mpr
      (ne_of_mem_of_not_mem hy (hr i)))
    rw [log_mul hc (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)),
      log_prod (fun i _ => hn i)]
    simp only [log_zpow]
  dsimp only
  rw [H x hx, H b hb]
  have h (i : ι) := i1RadialHyperlog_single_eq_log hb (hr i) hx
  simp_rw [h, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Turn the dilogarithm of a factored rational argument into words of length at most two. -/
theorem i1RadialHyperlog_dilog {ι κ : Type*} [Fintype ι] [Fintype κ]
    {l u b : ℝ} (hb : b ∈ Ioo l u) {g g' : ℝ → ℝ} (r c : ι → ℝ) (s d : κ → ℝ)
    (hg : ∀ x ∈ Ioo l u, HasDerivAt g (g' x) x) (h1 : ∀ x ∈ Ioo l u, g x < 1)
    (h0 : ∀ x ∈ Ioo l u, g x ≠ 0)
    (hr : ∀ i, r i ∉ Ioo l u) (hs : ∀ i, s i ∉ Ioo l u)
    (hlog : (Ioo l u).EqOn (fun x => log (g x))
      (fun x => log (g b) + ∑ i, c i*i1RadialHyperlog b [r i] x))
    (hlog1 : (Ioo l u).EqOn (fun x => log (1-g x))
      (fun x => log (1-g b) + ∑ j, d j*i1RadialHyperlog b [s j] x)) :
    (Ioo l u).EqOn (fun x => dilogI (g x)) (fun x => dilogI (g b) -
      ∑ i, c i*(log (1-g b)*i1RadialHyperlog b [r i] x +
        ∑ j, d j*i1RadialHyperlog b [r i,s j] x)) := by
  have hdo (x : ℝ) (hx : x ∈ Ioo l u) :
      HasDerivAt (fun t => dilogI (g t)) (-(log (1-g x)/g x)*g' x) x := by
    change HasDerivAt (dilogI ∘ g) _ x
    simpa only [neg_div] using
      (hasDerivAt_dilogI_of_ne (h1 x hx) (h0 x hx)).comp x (hg x hx)
  have he (x : ℝ) (hx : x ∈ Ioo l u) : g' x/g x = ∑ i, c i*(x-r i)⁻¹ := by
    have heq : (fun t => log (g t)) =ᶠ[𝓝 x]
        fun t => log (g b) + ∑ i, c i*i1RadialHyperlog b [r i] t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact hlog ht
    have der := ((hg x hx).log (h0 x hx)).congr_of_eventuallyEq heq.symm
    have rhs := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_i1RadialHyperlog_single hb hx (hr i)).const_mul (c i)).const_add (log (g b))
    exact der.unique rhs
  have hdp (x : ℝ) (hx : x ∈ Ioo l u) :
      HasDerivAt (fun t => dilogI (g b) -
        ∑ i, c i*(log (1-g b)*i1RadialHyperlog b [r i] t +
          ∑ j, d j*i1RadialHyperlog b [r i,s j] t))
        (-∑ i, c i*(log (1-g b)*(x-r i)⁻¹ + ∑ j, d j*((x-r i)⁻¹ *
          i1RadialHyperlog b [s j] x))) x := by
    simpa only [Pi.add_apply] using (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (((hasDerivAt_i1RadialHyperlog_single hb hx (hr i)).const_mul (log (1-g b))).add
        (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (hasDerivAt_i1RadialHyperlog hb hx [s j] (a := r i) (by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hr i
            · rw [List.mem_singleton.mp ha]
              exact hs j)).const_mul (d j))).const_mul (c i)).const_sub (dilogI (g b))
  refine isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo l u).isPreconnected
    (fun x hx => (hdo x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hdp x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) hb ?_
  · rw [(hdo x hx).deriv, (hdp x hx).deriv]
    have hdisp : -(log (1-g x)/g x)*g' x = -log (1-g x)*(g' x/g x) := by ring
    have H := hlog1 hx
    dsimp only at H
    rw [hdisp, he x hx, H]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum : (∑ j, d j * ((x-r i)⁻¹*i1RadialHyperlog b [s j] x)) =
        (x-r i)⁻¹ * ∑ j, d j*i1RadialHyperlog b [s j] x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]
    ring
  · simp [i1RadialHyperlog_at_base]

end QED.ThreeLoopE
