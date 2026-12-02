/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowWeights
public import QED.ThreeLoopD.SetDMastersI2P2UlLowChange

/-!
# Scalar angular moments in the low branch

Average each angular weight with its reciprocal reflection under the
logarithmic measure. This transports the signed marginal to two scalar
functions of the rationalized shifted-photon parameter.
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

/-- Integrated lower length weight. -/
@[expose] noncomputable def i2P2Ul_lowA (t : ℝ) : ℝ :=
  ∫ u in Ioo (i2P2Ul_lowL t) (i2P2Ul_lowR t),
    i2P2Ul_lowWeightZero u (i2P2Ul_lowQ t/u)/u

/-- Integrated lower angular weight including the shifted-photon logarithm. -/
@[expose] noncomputable def i2P2Ul_lowF (t : ℝ) : ℝ :=
  ∫ u in Ioo (i2P2Ul_lowL t) (i2P2Ul_lowR t),
    i2P2Ul_lowWeightLog u (i2P2Ul_lowQ t/u)/u

private theorem i2P2Ul_low_average {l r : ℝ} (hl : 0 < l) {f A : ℝ → ℝ}
    (hi : IntegrableOn (fun u => f u/u) (Ioo l r))
    (he : ∀ u ∈ Ioo l r, (f u+f (l*r/u))/2 = A u) :
    IntegrableOn (fun u => A u/u) (Ioo l r) ∧
      (∫ u in Ioo l r, f u/u) = ∫ u in Ioo l r, A u/u := by
  have hj := (integrableOn_i2P2Ul_low_involution hl f).1 hi
  let g (u : ℝ) := f u/u+f (l*r/u)/u
  have hG : IntegrableOn g (Ioo l r) := hi.add hj
  have hd : EqOn (fun u => A u/u) (fun u => g u/2) (Ioo l r) := by
    intro u hu
    change A u/u = g u/2
    rw [← he u hu]
    dsimp only [g]
    ring
  refine ⟨(integrableOn_congr_fun hd measurableSet_Ioo).2 (hG.div_const 2),?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hd, integral_div]
  change _ = (∫ u in Ioo l r, f u/u+f (l*r/u)/u)/2
  rw [integral_add hi hj, ← i2P2Ul_low_involution hl f]
  ring

private theorem i2P2Ul_low_sym {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let l := i2P2Ul_lowL t
    let r := i2P2Ul_lowR t
    let q := i2P2Ul_lowQ t
    (∫ u in Ioo l r, i2P2Ul_W0 q u) = i2P2Ul_lowA t ∧
    (∫ u in Ioo l r, i2P2Ul_W1 q u+log q*i2P2Ul_W0 q u) = i2P2Ul_lowF t := by
  dsimp only
  let l := i2P2Ul_lowL t
  let r := i2P2Ul_lowR t
  let q := i2P2Ul_lowQ t
  obtain ⟨hl,hlr,hr,_,hqr⟩ := i2P2Ul_low_endpoints ht
  change l*r = q at hqr
  have hq : 0 < q := hqr ▸ mul_pos hl (hl.trans hlr)
  have hdom : Ioo l r ⊆ Ioo (0 : ℝ) 1 := fun _ h => ⟨hl.trans h.1,h.2.trans hr⟩
  let f (u : ℝ) := u*i2P2Ul_W0 q u
  let g (u : ℝ) := u*(i2P2Ul_W1 q u+log q*i2P2Ul_W0 q u)
  have ef u (hu : u ∈ Ioo l r) : f u/u = i2P2Ul_W0 q u :=
    mul_div_cancel_left₀ _ (hdom hu).1.ne'
  have eg u (hu : u ∈ Ioo l r) : g u/u = i2P2Ul_W1 q u+log q*i2P2Ul_W0 q u :=
    mul_div_cancel_left₀ _ (hdom hu).1.ne'
  have h0 : IntegrableOn (fun u => f u/u) (Ioo l r) := by
    apply (integrableOn_congr_fun ef measurableSet_Ioo).2
    simpa only [one_mul,zero_mul,add_zero] using
      (integrableOn_i2P2Ul_W hq 1 0).mono_set hdom
  have h1 : IntegrableOn (fun u => g u/u) (Ioo l r) := by
    apply (integrableOn_congr_fun eg measurableSet_Ioo).2
    simpa only [one_mul,add_comm] using (integrableOn_i2P2Ul_W hq (log q) 1).mono_set hdom
  have hpair u (hu : u ∈ Ioo l r) :
      (f u+f (l*r/u))/2 = i2P2Ul_lowWeightZero u (q/u) ∧
      (g u+g (l*r/u))/2 = i2P2Ul_lowWeightLog u (q/u) := by
    have hu0 := (hdom hu).1
    have hh : q < u*(1-u) := ((i2P2Ul_lowSet_eq ht).symm ▸ hu).2
    have hp : 0 < q/u := div_pos hq hu0
    have hR : 0 < 1-u-q/u := sub_pos.mpr ((div_lt_iff₀ hu0).2 (by simpa [mul_comm] using hh))
    have he : u*(q/u) = q := by field_simp
    simpa only [hqr,f,g,he] using i2P2Ul_low_weight_pair hu0 hp hR
  change (∫ u in Ioo l r, i2P2Ul_W0 q u) = _ ∧
    (∫ u in Ioo l r, i2P2Ul_W1 q u+log q*i2P2Ul_W0 q u) = _
  rw [← setIntegral_congr_fun measurableSet_Ioo ef, ← setIntegral_congr_fun measurableSet_Ioo eg]
  exact ⟨(i2P2Ul_low_average hl h0 (fun u hu => (hpair u hu).1)).2,
    (i2P2Ul_low_average hl h1 (fun u hu => (hpair u hu).2)).2⟩

/-- The low-branch marginal after the angular symmetrization. -/
theorem i2P2Ul_lowMarginal_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let q := i2P2Ul_lowQ t
    i2P2Ul_lowMarginal q =
      (i2P2Ul_elM q*i2P2Ul_lowF t+i2P2Ul_elN q*i2P2Ul_lowA t)/q := by
  dsimp only
  let l := i2P2Ul_lowL t
  let r := i2P2Ul_lowR t
  let q := i2P2Ul_lowQ t
  obtain ⟨hl,hlr,hr,_,hqr⟩ := i2P2Ul_low_endpoints ht
  have hq : 0 < q := by
    change l*r = q at hqr
    rw [← hqr]
    exact mul_pos hl (hl.trans hlr)
  have hdom : Ioo l r ⊆ Ioo (0 : ℝ) 1 := fun _ h => ⟨hl.trans h.1,h.2.trans hr⟩
  have h0 : IntegrableOn (i2P2Ul_W0 q) (Ioo l r) := by
    simpa only [one_mul,zero_mul,add_zero] using
      (integrableOn_i2P2Ul_W hq 1 0).mono_set hdom
  have h1 : IntegrableOn (fun u => i2P2Ul_W1 q u+log q*i2P2Ul_W0 q u) (Ioo l r) := by
    simpa only [one_mul,add_comm] using (integrableOn_i2P2Ul_W hq (log q) 1).mono_set hdom
  rw [i2P2Ul_lowMarginal, i2P2Ul_lowSet_eq ht]
  congr 1
  have hg (u : ℝ) : i2P2Ul_branchIntegrand q u =
      i2P2Ul_elM q*(i2P2Ul_W1 q u+log q*i2P2Ul_W0 q u)+i2P2Ul_elN q*i2P2Ul_W0 q u := by
    unfold i2P2Ul_branchIntegrand
    ring
  change (∫ u in Ioo l r, i2P2Ul_branchIntegrand q u) = _
  simp_rw [hg]
  obtain ⟨e0,e1⟩ := i2P2Ul_low_sym ht
  rw [integral_add (h1.const_mul _) (h0.const_mul _), integral_const_mul, integral_const_mul,
    e0,e1]

end QED.ThreeLoopD
