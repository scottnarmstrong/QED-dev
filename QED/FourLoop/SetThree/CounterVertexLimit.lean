/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterStatement
public import QED.FourLoop.SetThree.CounterVertexKinds
public import QED.FourLoop.SetThree.PhotonDressed
public import QED.FourLoop.SetThree.RotateLowRead

/-!
# Limits of sums of open-line graphs

* `restValue_sum`: the value at rest of a finite sum of graphs, as an integral over the shifted
  contour.
* `integral_units`: the change of variables to photon momenta in units of the mass, with the sign
  of the labels of the traces.
* `lightFun`, `metricFun`: the regulated photon and the metric part of the photon with one vacuum
  polarization as photon functions.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ThreeLoopE.SetETrace
open QED.ChainProof.RepsIntBB QED.ChainProof.SetEFixed QED.ChainProof.SetECtSmooth
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Link
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

/-! ### Finite sums of graphs -/

/-- **The value at rest of a finite sum of graphs** with `c` photons, each with its own photon
functions. -/
theorem restValue_sum {X : Params} (hm : 0 < X.m) {G : ℝ} (hG : 0 < G) {c : ℕ} {ι : Type*}
    [Fintype ι] (f : ι → Word c) (hf : ∀ r, (f r).graph.Fit) (E : Ct)
    (A : ι → Fin c → PhotonFun) (hA : ∀ r k, (A r k).Decays (G ^ 2)) {β : Fin c → ℝ}
    (hβ : LowShift (G / X.m) β) (z : ℂ) :
    (Integrable fun ℓ : Fin c → Fin 4 → ℝ => ∑ r, linkProj X.m
      ((f r).graph.ker X E (A r) 0 (lowPt X.m β ℓ))) ∧
    ∀ Y : ℝ → VertexFun,
      (∀ ε p' p μ, Y ε p' p μ = z • ∑ r, (f r).graph.amp X E (A r) ε p' p μ) →
      HasRestValue X Y (I * (X.e : ℂ)⁻¹ * (z * (I ^ c * ∫ ℓ : Fin c → Fin 4 → ℝ, ∑ r,
        linkProj X.m ((f r).graph.ker X E (A r) 0 (lowPt X.m β ℓ))))) := by
  have hi (r : ι) : Integrable fun ℓ : Fin c → Fin 4 → ℝ => linkProj X.m
      ((f r).graph.ker X E (A r) 0 (lowPt X.m β ℓ)) := by
    obtain ⟨V, -, hV⟩ := (LineGraph.smooth_low (hf r) hm hG (hA r) E).exists_linkDiff
    exact (LineGraph.linkProj_low (hf r) hm (hA r) hβ E hV).1
  refine ⟨integrable_finsetSum _ fun r _ => hi r, fun Y hY => ?_⟩
  obtain rfl : Y = fun ε p' p μ => ∑ r ∈ Finset.univ, z • (f r).graph.amp X E (A r) ε p' p μ := by
    funext ε p' p μ
    rw [hY, Finset.smul_sum]
  obtain ⟨V, hV, hL⟩ := (LineGraph.smooth_rows (S := Finset.univ) (y := fun r => (f r).graph)
    (B := A) (E := fun _ => E) (fun _ => z) (fun r _ => hf r) hm hG
      fun r _ => hA r).exists_linkDiff
  refine ⟨V, hV, hL, ?_⟩
  rw [LineGraph.linkProj_rows (S := Finset.univ) (y := fun r => (f r).graph) (B := A)
    (E := fun _ => E) (b := fun _ => β) (fun _ => z) (fun r _ => hf r) hm (fun r _ => hA r)
      (fun _ _ => hβ) hL, integral_finsetSum _ fun r _ => hi r]
  simp only [Finset.mul_sum]

/-! ### Units of the mass -/

/-- **Photon momenta in units of the mass.** The point `-m ℓ` on the contour `-m β` is `-m` times
the point `ℓ` on the contour `β`. -/
theorem integral_units {c : ℕ} {m : ℝ} (hm : 0 < m) (β : Fin c → ℝ)
    (F : (Fin c → Fin 4 → ℂ) → ℂ) :
    (Integrable (fun ℓ => F (lowPt m β ℓ)) →
      Integrable fun ℓ => F fun s => (m : ℂ) • -shiftPt I β ℓ s) ∧
    ∫ ℓ, F (lowPt m β ℓ) =
      (m : ℂ) ^ (4 * c) * ∫ ℓ, F fun s => (m : ℂ) • -shiftPt I β ℓ s := by
  have hs (ℓ : Fin c → Fin 4 → ℝ) : (fun s => (m : ℂ) • -shiftPt I β ℓ s) =
      lowPt m β ((-m) • ℓ) := by
    funext s μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp only [lowPt, shiftPt, Pi.smul_apply, Pi.neg_apply, Fin.cons_zero, smul_eq_mul,
        ofReal_mul, ofReal_neg]
      ring
    · simp only [lowPt, shiftPt, Pi.smul_apply, Pi.neg_apply, Fin.cons_succ, smul_eq_mul,
        ofReal_mul, ofReal_neg]
      ring
  simp only [hs]
  have hn : -m ≠ 0 := neg_ne_zero.2 hm.ne'
  refine ⟨fun h => (integrable_comp_smul_iff volume
    (fun ℓ => F (lowPt m β ℓ)) hn).2 h, ?_⟩
  rw [Measure.integral_comp_smul volume (fun ℓ => F (lowPt m β ℓ))]
  have hd : Module.finrank ℝ (Fin c → Fin 4 → ℝ) = 4 * c := by
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  have hp : (-m) ^ (4 * c) = m ^ (4 * c) := by
    rw [pow_mul, pow_mul, show (-m) ^ 4 = m ^ 4 by ring]
  have hm' : (m : ℂ) ^ (4 * c) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hm.ne')
  rw [hd, hp, abs_of_pos (by positivity), Complex.real_smul]
  push_cast
  rw [mul_inv_cancel_left₀ hm']

/-! ### The photon functions -/

section Photons

variable {X : Params}

/-- The regulated photon, with the factor `1 / i` of the rules. -/
noncomputable def lightFun (X : Params) (ε : ℝ) (s : ℂ) : ℂ := (1 / I) * photC X ε s

/-- The metric part of the photon with one renormalized vacuum polarization. -/
noncomputable def metricFun (X : Params) (D : Ct) (ε : ℝ) (s : ℂ) : ℂ :=
  (1 / I) * (photC X ε s * gainC X D ε s)

theorem light_tensor (X : Params) (ε : ℝ) (q : Fin 4 → ℝ) (a b : Id) :
    light { X with ε := ε } q a b = (PhotonFun.scalar (lightFun X)).tensor ε (cv q) a b := by
  rw [light_eq, PhotonFun.tensor, dotC_cv]
  simp only [PhotonFun.scalar, lightFun, photC]
  ring

theorem metric_tensor (X : Params) (D : Ct) (ε : ℝ) (q : Fin 4 → ℝ) (a b : Id) :
    metricPhoton { X with ε := ε } D q a b =
      (PhotonFun.scalar (metricFun X D)).tensor ε (cv q) a b := by
  rw [metricPhoton, light_eq, PhotonFun.tensor, dotC_cv]
  simp only [PhotonFun.scalar, metricFun]
  change 1 / I * ((Minkowski.metric a b : ℂ) * photC X ε _) * gainC X D ε _ = _
  ring

theorem decays_light (h : Physical X) :
    (PhotonFun.scalar (lightFun X)).Decays ((X.mγ / 2) ^ 2) :=
  PhotonFun.decays_scalar ((fast_photC h).const_mul _)

theorem decays_metric (h : Physical X) (D : Ct) :
    (PhotonFun.scalar (metricFun X D)).Decays ((X.mγ / 2) ^ 2) :=
  PhotonFun.decays_scalar ((fast_gain h D).const_mul _)

theorem lightFun_unit (h : Physical X) {c : ℝ} (hc : Rate X c) {z : ℂ} (hz : -c < z.re) :
    lightFun X 0 ((X.m : ℂ) ^ 2 * z) =
      (1 / I) * (1 / (X.m : ℂ) ^ 2) * photonOf (plainWeight X) z := by
  rw [lightFun, photC_unit h hc hz, plainWeight]
  ring

theorem metricFun_unit (h : Physical X) (he : X.e ≠ 0) {D : Ct} (hd : lower X D) {c : ℝ}
    (hc : Rate X c) {z : ℂ} (hz : -c < z.re) :
    metricFun X D 0 ((X.m : ℂ) ^ 2 * z) =
      (1 / I) * (4 * loopUnit X / (X.m : ℂ) ^ 2) * photonOf (metricWeight X) z := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [metricFun, photC_gainC_unit h he hd hc hz, loopUnit]
  push_cast
  field_simp
  ring

end Photons

end QED.FourLoop.Rows

end
