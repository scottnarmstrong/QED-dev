/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighTrip
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetric high-branch marginal

Reflection of the simplex coordinate exchanges (1/u) and (1/(1-u))
while preserving the quadratic. Averaging the two densities replaces
them by (1/(2u(1-u))).
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

/-- Symmetric high-branch density before the photon scaling. -/
@[expose] noncomputable def i2P2Ul_highDensity (q u z : ℝ) : ℝ :=
  let k := i2P2Ul_k u
  let G := i2P2Ul_rhoG (q/k)
  if k < q then
    i2P2Ul_ell q z/(2*k*q)*((2*log q+2-log z)*G-G^2/2)
  else 0

theorem measurable_i2P2Ul_highDensity :
    Measurable (fun p : ℝ × (ℝ × ℝ) => i2P2Ul_highDensity p.1 p.2.1 p.2.2) := by
  unfold i2P2Ul_highDensity
  dsimp only
  apply Measurable.ite (measurableSet_lt _ measurable_fst) _ measurable_const
  all_goals simp only [i2P2Ul_k, i2P2Ul_rhoG, i2P2Ul_ell]; fun_prop

private theorem i2P2Ul_highSet_reflect (q : ℝ) :
    (fun u : ℝ => 1-u) ⁻¹' i2P2Ul_highSet q = i2P2Ul_highSet q := by
  ext u
  change ((1-u ∈ Ioo (0:ℝ) 1) ∧ (1-u)*(1-(1-u)) < q) ↔
    ((u ∈ Ioo (0:ℝ) 1) ∧ u*(1-u) < q)
  rw [show (1-u)*(1-(1-u)) = u*(1-u) by ring]
  exact and_congr_left' ⟨fun h => ⟨by linarith [h.2],by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2],by linarith [h.1]⟩⟩

private theorem i2P2Ul_high_reflect (q : ℝ) :
    MeasurePreserving (fun u : ℝ => 1-u)
      (volume.restrict (i2P2Ul_highSet q)) (volume.restrict (i2P2Ul_highSet q)) := by
  have h := (volume.measurePreserving_sub_left (1:ℝ)).restrict_preimage
    (measurableSet_i2P2Ul_highSet q)
  simpa only [i2P2Ul_highSet_reflect] using h

private theorem i2P2Ul_high_reflect_emb :
    MeasurableEmbedding (fun u : ℝ => 1-u) := by
  have h : Continuous (fun u : ℝ => 1-u) := by fun_prop
  exact h.measurableEmbedding (fun u v huv => by linarith)

private theorem i2P2Ul_high_avg {q : ℝ} (hq : 0 < q) :
    let f := i2P2Ul_branchIntegrand q
    (∫ u in i2P2Ul_highSet q, f u) =
      ∫ u in i2P2Ul_highSet q, (f u+f (1-u))/2 := by
  dsimp only
  let f := i2P2Ul_branchIntegrand q
  let A := i2P2Ul_highSet q
  have h : IntegrableOn f A :=
    (integrableOn_i2P2Ul_W hq _ _).mono_set (fun _ hu => hu.1)
  have he := (i2P2Ul_high_reflect q).integral_comp i2P2Ul_high_reflect_emb f
  have hi := ((i2P2Ul_high_reflect q).integrable_comp_emb
    i2P2Ul_high_reflect_emb (g := f)).2 h
  change IntegrableOn (fun u => f (1-u)) A at hi
  change (∫ u in A, f (1-u)) = (∫ u in A, f u) at he
  change (∫ u in A, f u) = (∫ u in A, (f u+f (1-u))/2)
  rw [integral_div, integral_add h hi, he]
  ring

private theorem i2P2Ul_high_fiber {q u : ℝ} (hq : 0 < q) (hu : u ∈ i2P2Ul_highSet q) :
    (i2P2Ul_branchIntegrand q u+i2P2Ul_branchIntegrand q (1-u))/2/q =
      ∫ z in Ioo (0:ℝ) 1, i2P2Ul_highDensity q u z := by
  let k := i2P2Ul_k u
  let G := i2P2Ul_rhoG (q/k)
  have hU : u ∈ Ioo (0:ℝ) 1 := hu.1
  have hp := sub_pos.mpr hU.2
  have hK := (i2P2Ul_k_mem hU).1
  have hq' : k < q := hu.2
  have hR : 1-u ∈ i2P2Ul_highSet q := by
    change u ∈ (fun v : ℝ => 1-v) ⁻¹' i2P2Ul_highSet q
    exact (i2P2Ul_highSet_reflect q).symm ▸ hu
  obtain ⟨e0,e1⟩ := i2P2Ul_W_high hU hu.2
  obtain ⟨e0',e1'⟩ := i2P2Ul_W_high hR.1 hR.2
  rw [show (1-u)*(1-(1-u)) = k by unfold k i2P2Ul_k; ring] at e0' e1'
  change i2P2Ul_W0 q u = G/u at e0
  change i2P2Ul_W1 q u = ((log q+2)*G-G^2/2)/u at e1
  change i2P2Ul_W0 q (1-u) = G/(1-u) at e0'
  change i2P2Ul_W1 q (1-u) = ((log q+2)*G-G^2/2)/(1-u) at e1'
  unfold i2P2Ul_branchIntegrand
  rw [e0,e1,e0',e1']
  have he (z : ℝ) : i2P2Ul_highDensity q u z =
      ((2*log q+2)*G-G^2/2)/(2*k*q)*i2P2Ul_ell q z +
        G/(2*k*q)*(-log z*i2P2Ul_ell q z) := by
    unfold i2P2Ul_highDensity
    dsimp only
    rw [ite_eq_left hq']
    change i2P2Ul_ell q z/(2*k*q)*((2*log q+2-log z)*G-G^2/2) = _
    ring
  obtain ⟨h0,h1⟩ := integrableOn_i2P2Ul_el hq
  simp_rw [he]
  rw [integral_add (h0.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul]
  change _ = _*i2P2Ul_elM q+_*i2P2Ul_elN q
  unfold k i2P2Ul_k
  field_simp [hU.1.ne',hp.ne',hq.ne']
  ring

theorem i2P2Ul_highMarginal_eq {q : ℝ} (hq : 0 < q) :
    i2P2Ul_highMarginal q = ∫ u in Ioo (0:ℝ) 1, ∫ z in Ioo (0:ℝ) 1,
      i2P2Ul_highDensity q u z := by
  rw [i2P2Ul_highMarginal, i2P2Ul_high_avg hq, ← integral_div]
  let F (u : ℝ) := ∫ z in Ioo (0:ℝ) 1, i2P2Ul_highDensity q u z
  change _ = ∫ u in Ioo (0:ℝ) 1, F u
  rw [setIntegral_congr_fun (measurableSet_i2P2Ul_highSet q) (fun _ hu => i2P2Ul_high_fiber hq hu)]
  have he : EqOn ({u : ℝ | i2P2Ul_k u<q}.indicator F) F (Ioo 0 1) := by
    intro u _hu
    by_cases h : i2P2Ul_k u < q
    · exact indicator_of_mem (show u ∈ {v : ℝ | i2P2Ul_k v<q} from h) F
    · rw [indicator_of_notMem (show u ∉ {v : ℝ | i2P2Ul_k v<q} from h)]
      symm
      unfold F
      simp only [i2P2Ul_highDensity,ite_eq_right h,integral_zero]
  let H : Set ℝ := {u | i2P2Ul_k u<q}
  have hm : MeasurableSet H := measurableSet_lt (by unfold i2P2Ul_k; fun_prop) measurable_const
  have e : Ioo (0:ℝ) 1 ∩ H = i2P2Ul_highSet q := rfl
  rw [← e, ← setIntegral_indicator hm]
  exact setIntegral_congr_fun measurableSet_Ioo he

end QED.ThreeLoopD
