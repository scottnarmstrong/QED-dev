/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilAvg
public import QED.DimReg.SchwingerDil

/-!
# The average over the dilations with the weight of the Gamma function

Let `g` have the value `v`, and let the dilations of `g` be sums of terms
`C x * t ^ (z - σ + j) * exp (-t r x)`. Then the average of these dilations with the weight
`t ^ (σ - 1) exp (-t)`, written out as a sum `gammaSum`, has the value `Γ(σ) v`
(`hasVal_gammaSum`). For `σ > 0` this is `hasVal_avg`. For the other `σ` the integral of the weight
diverges, and the statement follows by steps from `σ + 1` to `σ`, as long as `σ` is no pole of
`Γ`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.LineCont.FacetFamily.Split (wt integrable_wt)

namespace QED.DimReg.DilVal

variable {ι : Type*} [Fintype ι] {g : (ι → ℝ) → ℂ} {v : ℂ}

/-- The average of the terms `C x * t ^ (z + j - 1) * exp (-t (1 + r x))` over `t`. -/
noncomputable def gammaSum (z : ℝ) (l : List (((ι → ℝ) → ℂ) × ℕ)) (r : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : ℂ :=
  (l.map fun p => p.1 x * ((Real.Gamma (z + p.2) * (1 + r x) ^ (-(z + p.2)) : ℝ) : ℂ)).sum

/-- The dilations of `g` are sums of powers times one exponential. -/
def Rays (g : (ι → ℝ) → ℂ) (a : ℝ) (l : List (((ι → ℝ) → ℂ) × ℕ)) (r : (ι → ℝ) → ℝ) : Prop :=
  ∀ x ∈ orth ι, ∀ t : ℝ, 0 < t → dil (fun _ => 1) t g x =
    ((t ^ a * Real.exp (-(t * r x)) : ℝ) : ℂ) * (l.map fun p => p.1 x * (t : ℂ) ^ p.2).sum

variable {l : List (((ι → ℝ) → ℂ) × ℕ)} {r : (ι → ℝ) → ℝ} {σ z : ℝ}

/-- The integral over the dilations at the point `u x`. -/
theorem integral_rays (hz : 0 < z) (h : Rays g (z - σ) l r) {x : ι → ℝ} (hx : x ∈ orth ι)
    (hr : 0 ≤ r x) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t => (wt σ t : ℂ) * dil (fun _ => 1) (t * u) g x) (Ioi 0) ∧
      ∫ t in Ioi 0, (wt σ t : ℂ) * dil (fun _ => 1) (t * u) g x =
        ((u ^ (-σ) : ℝ) : ℂ) * (l.map fun p => p.1 x *
          ((Real.Gamma (z + p.2) * (u ^ (z + p.2) * (1 + u * r x) ^ (-(z + p.2))) : ℝ) : ℂ)).sum
    := by
  have hb : 0 < 1 + u * r x := by positivity
  have h1 : ∀ t ∈ Ioi (0 : ℝ), (l.map fun p => p.1 x * ((u ^ (-σ) * u ^ (z + p.2) *
      (t ^ (z + p.2 - 1) * Real.exp (-((1 + u * r x) * t))) : ℝ) : ℂ)).sum =
      (wt σ t : ℂ) * dil (fun _ => 1) (t * u) g x := fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    rw [h x hx _ (mul_pos ht0 hu), ← mul_assoc, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    have h2 : u ^ (-σ) * u ^ (z + p.2) * (t ^ (z + p.2 - 1) *
        Real.exp (-((1 + u * r x) * t))) =
        wt σ t * ((t * u) ^ (z - σ) * Real.exp (-(t * u * r x))) * (t * u) ^ p.2 := by
      rw [wt, show -((1 + u * r x) * t) = -t + -(t * u * r x) by ring, Real.exp_add,
        ← Real.rpow_natCast (t * u), Real.mul_rpow ht0.le hu.le, Real.mul_rpow ht0.le hu.le,
        ← Real.rpow_add hu, show -σ + (z + p.2) = z - σ + p.2 by ring, Real.rpow_add hu,
        show z + p.2 - 1 = σ - 1 + (z - σ) + p.2 by ring, Real.rpow_add ht0, Real.rpow_add ht0]
      ring
    rw [h2]
    push_cast
    ring
  have h3 : IntegrableOn (fun t : ℝ => (l.map fun p => p.1 x * ((u ^ (-σ) * u ^ (z + p.2) *
      (t ^ (z + p.2 - 1) * Real.exp (-((1 + u * r x) * t))) : ℝ) : ℂ)).sum) (Ioi 0) ∧
      ∫ t in Ioi 0, (l.map fun p => p.1 x * ((u ^ (-σ) * u ^ (z + p.2) *
        (t ^ (z + p.2 - 1) * Real.exp (-((1 + u * r x) * t))) : ℝ) : ℂ)).sum =
      ((u ^ (-σ) : ℝ) : ℂ) * (l.map fun p => p.1 x *
        ((Real.Gamma (z + p.2) * (u ^ (z + p.2) * (1 + u * r x) ^ (-(z + p.2))) : ℝ) : ℂ)).sum
      := by
    clear h h1
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : 0 < z + p.2 := by positivity
      have h4 : IntegrableOn (fun t : ℝ => p.1 x * ((u ^ (-σ) * u ^ (z + p.2) *
          (t ^ (z + p.2 - 1) * Real.exp (-((1 + u * r x) * t))) : ℝ) : ℂ)) (Ioi 0) :=
        ((integrable_wt hp hb).const_mul _).ofReal.const_mul _
      simp only [List.map_cons, List.sum_cons]
      refine ⟨h4.add ih.1, ?_⟩
      rw [integral_add h4 ih.1, ih.2, integral_const_mul, integral_complex_ofReal,
        integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hp hb, one_div,
        Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
      push_cast
      ring
  exact ⟨h3.1.congr_fun h1 measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi h1).symm.trans h3.2⟩

theorem dil_dil (t u : ℝ) (g : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    dil (fun _ => 1) u (dil (fun _ => 1) t g) x = dil (fun _ => 1) (t * u) g x := by
  simp only [dil, zpow_one, Finset.sum_const, Complex.ofReal_mul, mul_zpow]
  rw [← mul_assoc, mul_comm ((u : ℂ) ^ _)]
  congr 2
  funext i
  ring

/-- The sum is the average. -/
theorem integral_eq_gammaSum (hz : 0 < z) (h : Rays g (z - σ) l r) {x : ι → ℝ} (hx : x ∈ orth ι)
    (hr : 0 ≤ r x) :
    IntegrableOn (fun t => (wt σ t : ℂ) * dil (fun _ => 1) t g x) (Ioi 0) ∧
      ∫ t in Ioi 0, (wt σ t : ℂ) * dil (fun _ => 1) t g x = gammaSum z l r x := by
  simpa [gammaSum] using integral_rays hz h hx hr one_pos

/-- The dilations of the average. -/
theorem dil_gammaSum (hz : 0 < z) (h : Rays g (z - σ) l r) (hr : ∀ x ∈ orth ι, 0 ≤ r x)
    {x : ι → ℝ} (hx : x ∈ orth ι) {u : ℝ} (hu : 0 < u) :
    dil (fun _ => 1) u (gammaSum z l r) x = ((u ^ (-σ) : ℝ) : ℂ) * (l.map fun p => p.1 x *
      ((Real.Gamma (z + p.2) * (u ^ (z + p.2) * (1 + u * r x) ^ (-(z + p.2))) : ℝ) : ℂ)).sum := by
  have hy : (fun i => u ^ (1 : ℤ) * x i) ∈ orth ι := (scale_mem_orth (fun _ => 1) hu).2 hx
  rw [← (integral_rays hz h hx (hr x hx) hu).2, dil,
    ← (integral_eq_gammaSum hz h hy (hr _ hy)).2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← dil_dil]
  simp only [dil]
  ring

omit [Fintype ι] in
theorem continuousOn_gammaSum (hl : ∀ p ∈ l, ContinuousOn p.1 (orth ι))
    (hc : ContinuousOn r (orth ι)) (hr : ∀ x ∈ orth ι, 0 ≤ r x) :
    ContinuousOn (gammaSum z l r) (orth ι) := by
  induction l with
  | nil => exact (continuousOn_const (c := (0 : ℂ))).congr fun x _ => by simp [gammaSum]
  | cons p l ih =>
    change ContinuousOn (fun x => p.1 x * ((Real.Gamma (z + p.2) *
      (1 + r x) ^ (-(z + p.2)) : ℝ) : ℂ) + gammaSum z l r x) (orth ι)
    refine ((hl p List.mem_cons_self).mul ?_).add
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
    refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      ((continuousOn_const.add hc).rpow_const fun x hx => .inl ?_))
    have := hr x hx
    simp only [Pi.add_apply]
    positivity

/-- **The average over the dilations** with the weight of the Gamma function, for each `σ` that is
no pole of `Γ`. -/
theorem hasVal_gammaSum (hz : 0 < z) (hσ : ∀ m : ℕ, σ ≠ -m) (h : Rays g (z - σ) l r)
    (hl : ∀ p ∈ l, ContinuousOn p.1 (orth ι)) (hc : ContinuousOn r (orth ι))
    (hr : ∀ x ∈ orth ι, 0 ≤ r x) (hg : ContinuousOn g (orth ι)) (hv : HasVal g v) :
    HasVal (gammaSum z l r) (Real.Gamma σ * v) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-σ)
  induction m generalizing σ z with
  | zero =>
    have h0 : 0 < σ := by push_cast at hm; linarith
    have h1 : IntegrableOn (wt σ) (Ioi 0) :=
      (integrable_wt h0 one_pos).congr_fun (fun t _ => by simp only [wt, one_mul])
        measurableSet_Ioi
    have h2 : ∫ u in Ioi 0, wt σ u = Real.Gamma σ := by
      rw [Real.Gamma_eq_integral h0]
      simp only [wt, mul_comm]
    have h3 := hasVal_avg _ h1 hg (fun x hx => (integral_eq_gammaSum hz h hx (hr x hx)).1) hv
    rw [h2] at h3
    exact h3.congr fun x hx => (integral_eq_gammaSum hz h hx (hr x hx)).2
  | succ m ih =>
    have h0 : σ ≠ 0 := by simpa using hσ 0
    have h1 := ih (σ := σ + 1) (z := z + 1) (by linarith)
      (fun k hk => hσ (k + 1) (by push_cast; linarith)) (by rwa [add_sub_add_right_eq_sub])
      (by push_cast at hm; linarith)
    have h' : Rays g (z + 1 - (σ + 1)) l r := by rwa [add_sub_add_right_eq_sub]
    have h2 := hasVal_of_hasDerivAt (g := gammaSum z l r) (fun _ => 1) (neg_ne_zero.2 h0)
      (continuousOn_gammaSum (z := z + 1) hl hc hr) (fun x hx u hu => ?_) h1
    · convert h2 using 1
      rw [Real.Gamma_add_one h0]
      have h3 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
      push_cast
      field_simp
    · have hu0 : 0 < u := one_pos.trans_le hu.1
      have hrx := hr x hx
      have key (p : ((ι → ℝ) → ℂ) × ℕ) : HasDerivAt (fun u : ℝ => p.1 x *
          ((Real.Gamma (z + p.2) * (u ^ (z + p.2) * (1 + u * r x) ^ (-(z + p.2))) : ℝ) : ℂ))
          (((u ^ (-2 : ℝ) : ℝ) : ℂ) * (p.1 x * ((Real.Gamma (z + 1 + p.2) *
            (u ^ (z + 1 + p.2) * (1 + u * r x) ^ (-(z + 1 + p.2))) : ℝ) : ℂ))) u := by
        have hb : 0 < 1 + u * r x := by positivity
        have hp : 0 < z + p.2 := by positivity
        have h4 := ((hasDerivAt_id u).mul_const (r x)).const_add 1
        have h5 := ((Real.hasDerivAt_rpow_const (p := z + p.2) (.inl hu0.ne')).mul
          (h4.rpow_const (p := -(z + p.2)) (.inl hb.ne'))).const_mul (Real.Gamma (z + p.2))
        refine (h5.ofReal_comp.const_mul (p.1 x)).congr_deriv ?_
        rw [mul_left_comm (_ : ℂ) (p.1 x), ← Complex.ofReal_mul]
        refine congrArg (fun w : ℝ => p.1 x * (w : ℂ)) ?_
        simp only [id, one_mul]
        rw [show z + 1 + p.2 = z + p.2 + 1 by ring, Real.Gamma_add_one hp.ne',
          show -(z + p.2 + 1) = -(z + p.2) - 1 by ring, Real.rpow_sub_one hu0.ne',
          Real.rpow_add_one hu0.ne', Real.rpow_sub_one hb.ne', Real.rpow_neg hu0.le 2,
          Real.rpow_two]
        field_simp
        ring
      have key2 : HasDerivAt (fun u : ℝ => (l.map fun p => p.1 x *
          ((Real.Gamma (z + p.2) * (u ^ (z + p.2) * (1 + u * r x) ^ (-(z + p.2))) : ℝ) : ℂ)).sum)
          (((u ^ (-2 : ℝ) : ℝ) : ℂ) * (l.map fun p => p.1 x * ((Real.Gamma (z + 1 + p.2) *
            (u ^ (z + 1 + p.2) * (1 + u * r x) ^ (-(z + 1 + p.2))) : ℝ) : ℂ)).sum) u := by
        clear h h' h1 ih hl
        induction l with
        | nil => simpa using hasDerivAt_const u (0 : ℂ)
        | cons p l ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          exact (key p).add ih
      refine (key2.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [lt_mem_nhds hu0] with w hw
        rw [dil_gammaSum hz h hr hx hw, ← mul_assoc, ← Complex.ofReal_mul, neg_neg,
          ← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
      · rw [dil_gammaSum (by linarith) h' hr hx hu0, ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.rpow_add hu0]
        congr 3
        ring

end QED.DimReg.DilVal
end
