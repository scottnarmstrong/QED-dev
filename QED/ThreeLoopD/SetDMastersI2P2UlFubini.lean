/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlDomain
public import QED.ThreeLoopD.SetDMastersI2P2UlFiber
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signed Fubini reduction to the shifted photon variable and simplex

A measure-preserving permutation groups the angular and electron-line
coordinates. Integrating out that pair transports both the value and
integrability of the mixed moment to the three remaining coordinates.
-/

public section

open Set Real MeasureTheory Filter Function

namespace QED.ThreeLoopD

/-- Domain in the coordinates `(q,u,v)`. -/
@[expose] def i2P2UlFoldDom : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Ioo 0 1 ∧ p.2.2 ∈ Ioo 0 (1-p.2.1) ∧ p.2.1*p.2.2 < p.1}

/-- The mixed integrand after integrating in the angular and electron variables. -/
@[expose] noncomputable def i2P2Ul_fold (p : ℝ × ℝ × ℝ) : ℝ := by
  classical
  exact if p ∈ i2P2UlFoldDom then
    let q := p.1
    let u := p.2.1
    let v := p.2.2
    let A := u*(1-u-v)
    let B := v*(1-u-v)
    let s := q-u*v
    (i2P2Ul_length A B s * (log q * i2P2Ul_elM q + i2P2Ul_elN q) +
      i2P2Ul_angular A B s * i2P2Ul_elM q) / (s*q)
    else 0

private def i2P2Ul_foldEquiv : ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ℝ × ℝ × ℝ × ℝ × ℝ :=
  let e : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  (MeasurableEquiv.prodCongr e (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodAssoc))

private theorem i2P2Ul_foldEquiv_apply (q u v θ z : ℝ) :
    i2P2Ul_foldEquiv ((q,u,v),(θ,z)) = (u,v,q,θ,z) := rfl

private theorem i2P2Ul_foldEquiv_preserving : MeasurePreserving i2P2Ul_foldEquiv := by
  let e : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e :=
    volume_preserving_prodAssoc.comp Measure.measurePreserving_swap
  have h1 : MeasurePreserving (MeasurableEquiv.prodCongr e
      (MeasurableEquiv.refl (ℝ × ℝ))) := he.prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving (MeasurableEquiv.prodCongr
      (MeasurableEquiv.refl ℝ) (MeasurableEquiv.prodAssoc :
         (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ)) :=
    (MeasurePreserving.id volume).prod volume_preserving_prodAssoc
  exact h2.comp (volume_preserving_prodAssoc.comp h1)

private noncomputable def i2P2Ul_foldIntegrand
    (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  i2P2UlDom.indicator i2P2Ul_normal (i2P2Ul_foldEquiv p)

private theorem integrable_i2P2Ul_foldIntegrand : Integrable i2P2Ul_foldIntegrand := by
  have h := integrableOn_i2P2Ul_normal.integrable_indicator measurableSet_i2P2UlDom
  exact (i2P2Ul_foldEquiv_preserving.integrable_comp_emb
    i2P2Ul_foldEquiv.measurableEmbedding).2 h

private theorem i2P2Ul_fold_ae :
    (fun p : ℝ × ℝ × ℝ => ∫ r : ℝ × ℝ, i2P2Ul_foldIntegrand (p,r)) =ᵐ[volume]
      i2P2Ul_fold := by
  have H := integrable_i2P2Ul_foldIntegrand
  rw [Measure.volume_eq_prod] at H
  filter_upwards [H.prod_right_ae] with p hp
  obtain ⟨q,u,v⟩ := p
  let A := u * (1-u-v)
  let B := v * (1-u-v)
  let s := q-u*v
  let T := Ioo (max 0 (1-s/B)) (min 1 (s/A))
  by_cases h : (q,u,v) ∈ i2P2UlFoldDom
  · have hu : u ∈ Ioo (0 : ℝ) 1 := h.1
    have hv : v ∈ Ioo (0 : ℝ) (1-u) := h.2.1
    have hw : 0 < 1-u-v := by linarith [hv.2]
    have hA : 0 < A := mul_pos hu.1 hw
    have hB : 0 < B := mul_pos hv.1 hw
    have hs : 0 < s := sub_pos.mpr h.2.2
    have hq : 0 < q := (mul_nonneg hu.1.le hv.1.le).trans_lt h.2.2
    rw [Measure.volume_eq_prod] at hp
    rw [Measure.volume_eq_prod, integral_prod _ hp, i2P2Ul_fold, ite_eq_left h]
    let F (θ z : ℝ) := (1/s) * ((1/q) *
      (log (q/z * (s / (θ * (1-θ)))) * i2P2Ul_ell q z))
    have he (θ z : ℝ) :
        i2P2Ul_foldIntegrand ((q,u,v),(θ,z)) =
          T.indicator (fun θ => (Ioo (0 : ℝ) 1).indicator (F θ) z) θ := by
      unfold i2P2Ul_foldIntegrand
      rw [i2P2Ul_foldEquiv_apply]
      have hq' : u*v < q := h.2.2
      have hh : (u,v,q,θ,z) ∈ i2P2UlDom ↔ θ ∈ T ∧ z ∈ Ioo 0 1 := by
        simp only [i2P2UlDom, mem_ofPred_eq, hu, hv, hq', true_and]
        rfl
      by_cases ht : θ ∈ T <;> by_cases hz : z ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem (hh.2 ⟨ht,hz⟩), indicator_of_mem ht, indicator_of_mem hz]
        rfl
      · rw [indicator_of_notMem (fun h => hz (hh.1 h).2), indicator_of_mem ht,
          indicator_of_notMem hz]
      · rw [indicator_of_notMem (fun h => ht (hh.1 h).1), indicator_of_notMem ht]
      · rw [indicator_of_notMem (fun h => ht (hh.1 h).1), indicator_of_notMem ht]
    simp_rw [he, integral_indicator₂, integral_indicator measurableSet_Ioo]
    rw [integral_indicator (show MeasurableSet T from measurableSet_Ioo)]
    exact integral_i2P2Ul_fiber hA hB hs hq
  · have hn (r : ℝ × ℝ) : i2P2Ul_foldIntegrand ((q,u,v),r) = 0 := by
      obtain ⟨θ,z⟩ := r
      unfold i2P2Ul_foldIntegrand
      rw [i2P2Ul_foldEquiv_apply]
      exact indicator_of_notMem (fun hr : (u,v,q,θ,z) ∈ i2P2UlDom =>
        h ⟨hr.1, hr.2.1, hr.2.2.1⟩) _
    simp only [i2P2Ul_fold, ite_eq_right h, hn, integral_zero]

/-- Integrability survives integrating out the two fiber coordinates. -/
theorem integrable_i2P2Ul_fold : Integrable i2P2Ul_fold := by
  have h := integrable_i2P2Ul_foldIntegrand
  rw [Measure.volume_eq_prod] at h
  exact h.integral_prod_left.congr i2P2Ul_fold_ae

/-- Reduction of the original mixed moment to the three-dimensional signed integral. -/
theorem integral_i2P2Ul_eq_fold :
    ∫ p in i2Dom, i2P2Ul p = ∫ p, i2P2Ul_fold p := by
  rw [integral_i2P2Ul_eq_normal, ← integral_indicator measurableSet_i2P2UlDom,
    ← i2P2Ul_foldEquiv_preserving.integral_comp']
  change (∫ p, i2P2Ul_foldIntegrand p) = _
  have h := integrable_i2P2Ul_foldIntegrand
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h]
  exact integral_congr_ae i2P2Ul_fold_ae

end QED.ThreeLoopD
