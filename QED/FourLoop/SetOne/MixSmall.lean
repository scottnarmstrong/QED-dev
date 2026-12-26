/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixQuadratic

/-!
# The first insertion at fixed inner spatial momentum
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

open QED.ChainProof.SetANestV QED.ChainProof.SetASpec QED.GradedProof.RPi4
open QED.ChainProof.SetANestedAt QED.TwoLoop.NestedVPFubiniBound

variable (h : PositiveData P D)

open QED.WickModel.VacuumPolarizationLimit

theorem ray_neg (w : Spatial) (s : ℝ) : -ray w s = ray (-w) (-s) := by
  funext i
  cases i using Fin.cases <;> simp [ray]

theorem tree_fiber (P : Params) (D : Ct) (g : ℕ) (j : Fin 2) (a : Duo) (w : Spatial)
    (s : ℝ) (v : Fin 0 → Spatial) :
    fiber (realLeg P D (.tree g j) a) w s v = (1/I)*ctTerm P D g (ray w s) a := by
  simp only [fiber,realLeg,tree_eq]
  change (∫ _ : Fin 0 → ℝ, (1/I)*ctTerm P D g (ray w s) a) = _
  rw [volume_pi,Measure.pi_of_empty (x:=Fin.elim0),integral_dirac]

theorem tree_fixed (P : Params) (D : Ct) (g : ℕ) (j : Fin 2) (a : Duo) :
    Fixed (realLeg P D (.tree g j) a) := by
  refine ⟨⟨fun w => ?_⟩,fun w v => ?_⟩
  · obtain ⟨C,hc,hC⟩ := (ct_bound P D g w a).weaken (b:=17/2) (by norm_num)
    refine ⟨C,hc,fun s => ?_⟩
    rw [show fiber (realLeg P D (.tree g j) a) w s =
      fun _ : Fin 0 → Spatial => (1/I)*ctTerm P D g (ray w s) a from funext (tree_fiber P D g j a w s)]
    rw [volume_pi,Measure.pi_of_empty (x:=Fin.elim0),integral_dirac]
    exact ⟨integrable_const _,hC s⟩
  · simp_rw [tree_fiber]
    exact ct_bound P D g w a

theorem tree_complete (P : Params) (D : Ct) (g : ℕ) (j : Fin 2) (a : Duo) :
    Complete (realLeg P D (.tree g j) a) := by
  refine ⟨(tree_fixed P D g j a).toSliceL1,fun w => ?_⟩
  change Growth (fun t => input P D (ray w t) (.tree g j) a) 4
  simp_rw [input_tree]
  exact ct_bound P D g w a

include h

theorem bubble_fixed (a : Duo) : Fixed (realLeg P D .bubble a) := by
  have r := h.regular
  unfold realLeg
  simp only [inner_bubble]
  let U := fun k q => vacuumPolarizationIntegrand P P.ε (-k) q a.1 a.2
  refine ⟨one_profile (U:=U) (a:=17/2) (b:=7/2) (by norm_num) le_rfl (by norm_num)
    (fun k => integrable_integral_vacuumPolarizationIntegrand r.hm r.hm₁ r.hm₂ r.pv₁ r.pv₂
      r.he (-k) a.1 a.2) ?_ _, fun w v => ?_⟩
  · obtain ⟨C,_,hC⟩ := exists_norm_spatialG_le_poly r.hm r.hm₁ r.hm₂ r.pv₁ r.pv₂ r.he a.1 a.2
    refine ⟨C,fun k v => ?_⟩
    simp only [U,integral_vacuumPolarizationIntegrand_time r.he]
    simpa only [norm_neg] using hC (-k) v
  · have hw := (of_decay (a:=4) (Energy.slice_decays r (-w) a (v 0)) (by norm_num)).neg_ray
    have e : (fun t => fiber (d:=1) (fun k q => (1/I) * U k (q 0)) w t v) =
        (fun s => (1/I) * Energy.slice P (-w) a (-s) (v 0)) := by
      funext s
      rw [one_fiber]
      unfold U
      rw [ray_neg]
      rfl
    exact e.symm ▸ hw.scale (1/I)

theorem first_fixed (i : Fin 3) (a : Duo) : Fixed (realLeg P D (first i) a) := by
  fin_cases i
  · exact bubble_fixed h a
  · exact tree_fixed P D 0 0 a
  · exact tree_fixed P D 0 1 a

end QED.ChainPilot.Mixed
end
