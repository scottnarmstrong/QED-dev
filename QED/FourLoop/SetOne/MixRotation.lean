/-
Adapted from QED/ChainProof/RepsIntBBJoint.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixFamily

/-!
# Both stages of absolute integrability at positive prescription
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {Y : Type} {u s : ℝ}


variable {O : Mom → ℂ} {F : Clegs d} {G : Clegs e}

open QED.TwoLoop.JointIntegralInvariance

theorem tilt_join {n : ℕ} (z : ℂ) (τ : Fin n → ℝ) (v : Fin n → Spatial) :
    tilt z ∘ joinMomenta τ v = rotate z τ v := funext fun i => tilt_cons z (τ i) (v i)

theorem rotate_diff {n : ℕ} (z : ℂ) (τ : Fin n → ℝ) (v : Fin n → Spatial) :
    DifferentiableAt ℂ (fun w => rotate w τ v) z := by
  refine differentiableAt_pi.mpr fun i => ?_
  change DifferentiableAt ℂ (fun w : ℂ => (Fin.cons (w * (τ i:ℂ) + ↑(0:ℝ))
    (fun j => (v i j:ℂ)) : Mom)) z
  exact differentiableAt_cons ((differentiableAt_id.mul_const _).add_const _) (differentiableAt_const _)

theorem join_cont {n : ℕ} (v : Fin n → Spatial) : Continuous (fun τ => joinMomenta τ v) :=
  continuous_pi fun i => Continuous.finCons (A:=fun _ => ℝ) (continuous_apply i) continuous_const

theorem both_stages (ho : Outer O u) (hf : Local P F) (hg : Local P G)
    (he : 0 < P.ε) (hu : 0 < u) (hu1 : u ≤ 1) :
    jointEnergyFirstIntegrable (d+e+1) (stitch (O ∘ cv) (realPart F) (realPart G)) := by
  let n := d+e+1
  let s := u/2
  have hs : 0 < s := half_pos hu
  have hsu : s < u := half_lt_self hu
  have hc {z : ℂ} (hz : z ∈ rotRect u) (v : Fin n → Spatial) :
      Continuous (fun τ => combined O F G (rotate z τ v)) := by
    have h := (combined_cont ho hf hg hz).comp (join_cont v)
    change Continuous (fun τ => combined O F G (tilt z ∘ joinMomenta τ v)) at h
    simpa only [tilt_join] using h
  have hd {z : ℂ} (hz : z ∈ rotRect u) (v : Fin n → Spatial) (τ : Fin n → ℝ) :
      DifferentiableAt ℂ (fun w => combined O F G (rotate w τ v)) z := by
    have h := combined_diff ho hf hg hz (joinMomenta τ v)
    rw [tilt_join] at h
    exact h.comp (f:=fun w => rotate w τ v) z (rotate_diff z τ v)
  change (∀ v : Fin n → Spatial, Integrable fun τ =>
      combined O F G (cv ∘ joinMomenta τ v)) ∧
    Integrable (fun v : Fin n → Spatial => ∫ τ, combined O F G (cv ∘ joinMomenta τ v))
  simp only [Energy.real_axis]
  constructor
  · intro v
    obtain ⟨W,hw,h⟩ := combined_rect ho hf hg he hu1 v
    exact hw.mono' (hc (one_mem_rotRect hu.le) v).aestronglyMeasurable
      (.of_forall (h 1 (one_mem_rotRect hu.le)))
  have eq (v : Fin n → Spatial) :
      (∫ τ, combined O F G (rotate 1 τ v)) =
        (1+s*I)^n * ∫ τ, combined O F G (rotate (1+s*I) τ v) := by
    obtain ⟨W,hw,h⟩ := combined_rect ho hf hg he hu1 v
    exact integral_eq_rotate (f:=fun z τ => combined O F G (rotate z τ v))
      (fun z τ a _ => by rw [Energy.rescale]) hu hw h (fun τ z hz => hd hz v τ)
      (fun z hz => (hc hz v).aestronglyMeasurable) hs hsu
  simp_rw [eq]
  apply Integrable.const_mul
  have hi := combined_rot ho hf hg he hu1 hs hsu
  have h := ((Energy.join_measure n).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hj : Integrable fun v : Fin n → Spatial =>
      ∫ τ, combined O F G (tilt (1+s*I) ∘ joinMomenta τ v) := h.integral_prod_left
  simpa only [tilt_join] using hj

end

end QED.ChainPilot.Mixed
end
