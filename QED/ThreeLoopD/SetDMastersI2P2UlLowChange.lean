/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlBranches
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The reflected interval in the low branch

Rationalizing the roots of the quadratic gives the exact endpoints of
the low region. The reflection (u \mapsto q/u) interchanges the roots
and preserves the measure (du/u).
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

/-- Rationalized shifted photon momentum in the low branch. -/
@[expose] noncomputable def i2P2Ul_lowQ (t : ℝ) : ℝ := t/(1+t)^2

/-- Left root of the low-branch threshold. -/
@[expose] noncomputable def i2P2Ul_lowL (t : ℝ) : ℝ := t/(1+t)

/-- Right root of the low-branch threshold. -/
@[expose] noncomputable def i2P2Ul_lowR (t : ℝ) : ℝ := 1/(1+t)

theorem i2P2Ul_low_endpoints {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let l := i2P2Ul_lowL t
    let r := i2P2Ul_lowR t
    0 < l ∧ l < r ∧ r < 1 ∧ l+r = 1 ∧ l*r = i2P2Ul_lowQ t := by
  dsimp only [i2P2Ul_lowL, i2P2Ul_lowR, i2P2Ul_lowQ]
  have h1 : 0 < 1+t := by linarith [ht.1]
  refine ⟨div_pos ht.1 h1,(div_lt_div_iff_of_pos_right h1).2 ht.2,
    (div_lt_one h1).2 (by linarith [ht.1]),?_,?_⟩
  · rw [← add_div, add_comm, div_self h1.ne']
  · rw [div_mul_div_comm, mul_one, ← pow_two]

theorem i2P2Ul_lowSet_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_lowSet (i2P2Ul_lowQ t) = Ioo (i2P2Ul_lowL t) (i2P2Ul_lowR t) := by
  let l := i2P2Ul_lowL t
  let r := i2P2Ul_lowR t
  obtain ⟨hl,hlr,hr,hs,hq⟩ := i2P2Ul_low_endpoints ht
  ext u
  change (u ∈ Ioo (0 : ℝ) 1 ∧ i2P2Ul_lowQ t < u*(1-u)) ↔ u ∈ Ioo l r
  have he : u*(1-u)-i2P2Ul_lowQ t = (u-l)*(r-u) := by
    change l+r = 1 at hs
    change l*r = i2P2Ul_lowQ t at hq
    rw [← hq, ← hs]
    ring
  constructor
  · intro h
    have hp : 0 < (u-l)*(r-u) := by rw [← he]; exact sub_pos.mpr h.2
    rcases mul_pos_iff.mp hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨sub_pos.mp ha,sub_pos.mp hb⟩
    · exact (hlr.not_gt ((sub_neg.mp hb).trans (sub_neg.mp ha))).elim
  · intro h
    exact ⟨⟨hl.trans h.1,h.2.trans hr⟩,
      sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2))⟩

private theorem i2P2Ul_low_inv_mem {l r u : ℝ} (hl : 0 < l) (hu : u ∈ Ioo l r) :
    l*r/u ∈ Ioo l r := by
  have hu0 := hl.trans hu.1
  have hr := hu0.trans hu.2
  exact ⟨(lt_div_iff₀ hu0).2 (by nlinarith [mul_pos hl (sub_pos.mpr hu.2)]),
    (div_lt_iff₀ hu0).2 (by nlinarith [mul_pos hr (sub_pos.mpr hu.1)])⟩

private theorem i2P2Ul_low_inv_simp {l r u : ℝ} (hl : 0 < l) (hu : u ∈ Ioo l r) :
    l*r/(l*r/u) = u := by
  have hu0 := hl.trans hu.1
  have hr := hu0.trans hu.2
  field_simp [hl.ne', hr.ne', hu0.ne']

private theorem i2P2Ul_low_inv_image {l r : ℝ} (hl : 0 < l) :
    (fun u => l*r/u) '' Ioo l r = Ioo l r := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact i2P2Ul_low_inv_mem hl hu
  · intro hx
    exact ⟨l*r/x,i2P2Ul_low_inv_mem hl hx,i2P2Ul_low_inv_simp hl hx⟩

private theorem i2P2Ul_low_inv_inj {l r : ℝ} (hl : 0 < l) :
    InjOn (fun u => l*r/u) (Ioo l r) := by
  intro u hu v hv h
  have he := congrArg (fun z : ℝ => l*r/z) h
  simpa only [i2P2Ul_low_inv_simp hl hu, i2P2Ul_low_inv_simp hl hv] using he

private theorem i2P2Ul_low_inv_deriv {l r u : ℝ} (hl : 0 < l) (hu : u ∈ Ioo l r) :
    HasDerivWithinAt (fun x => l*r/x) (-(l*r/u^2)) (Ioo l r) u := by
  refine (((hasDerivAt_const u (l*r)).div (hasDerivAt_id' u)
    (hl.trans hu.1).ne').congr_deriv ?_).hasDerivWithinAt
  simp only [zero_mul, mul_one, zero_sub, neg_div]

private theorem i2P2Ul_low_inv_density {l r u : ℝ} (hl : 0 < l) (hu : u ∈ Ioo l r)
    (f : ℝ → ℝ) : |-(l*r/u^2)| • (f (l*r/u)/(l*r/u)) = f (l*r/u)/u := by
  have hu0 := hl.trans hu.1
  have hr := hu0.trans hu.2
  rw [abs_neg, abs_of_nonneg (by positivity), smul_eq_mul]
  field_simp [hl.ne',hr.ne',hu0.ne']

/-- Invariance of the logarithmic measure under the low-branch reflection. -/
theorem i2P2Ul_low_involution {l r : ℝ} (hl : 0 < l) (f : ℝ → ℝ) :
    (∫ u in Ioo l r, f u/u) = ∫ u in Ioo l r, f (l*r/u)/u := by
  conv_lhs => rw [← i2P2Ul_low_inv_image (r := r) hl]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hu => i2P2Ul_low_inv_deriv hl hu) (i2P2Ul_low_inv_inj hl)]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hu => i2P2Ul_low_inv_density hl hu f

theorem integrableOn_i2P2Ul_low_involution {l r : ℝ} (hl : 0 < l) (f : ℝ → ℝ) :
    IntegrableOn (fun u => f u/u) (Ioo l r) ↔
      IntegrableOn (fun u => f (l*r/u)/u) (Ioo l r) := by
  conv_lhs => rw [← i2P2Ul_low_inv_image (r := r) hl]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun _ hu => i2P2Ul_low_inv_deriv hl hu) (i2P2Ul_low_inv_inj hl)]
  exact integrableOn_congr_fun (fun _ hu => i2P2Ul_low_inv_density hl hu f) measurableSet_Ioo

end QED.ThreeLoopD
