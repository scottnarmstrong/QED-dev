/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixSpectral

/-!
# Spatial estimates for both orders of the two insertions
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

include h

theorem second_complete (i : Fin 9) (a : Duo) :
    Complete (realLeg P D (second i) a) := by
  obtain ⟨sVA,sVB,sVC,sG0,sG1,sF0,sF1⟩ :=
    saUForm_val0_seven P (flavors P) D leptonRep P.m h.phys.hm h.mass h.phys.hγ h.phys.hΛ
      leptonRep_idem h.block₁ h.block₂ h.ct
  fin_cases i
  · refine ⟨h.profile_VA a, fun w => ?_⟩
    change Growth (fun t => input P D (ray w t) .VA a) 4
    simp_rw [input_VA P D _ h.he.ne' a]
    exact ((form_bound sVA h.he h.ht w a).scale (1/I)).scale (-1)
  · refine ⟨h.profile_VB a, fun w => ?_⟩
    change Growth (fun t => input P D (ray w t) .VB a) 4
    simp_rw [input_VB P D _ h.he.ne' a]
    exact ((form_bound sVB h.he h.ht w a).scale (1/I)).scale (-1)
  · refine ⟨h.profile_VC a, fun w => ?_⟩
    change Growth (fun t => input P D (ray w t) .VC a) 4
    simp_rw [input_VC P D _ h.he.ne' a]
    exact ((form_bound sVC h.he h.ht w a).scale (1/I)).scale (-1)
  · refine ⟨h.profile_G0 a, fun w => ?_⟩
    change Growth (fun t => input P D (ray w t) .G0 a) 4
    simp_rw [input_G0 P D _ a]
    exact ((form_bound sG0 h.he h.ht w a).scale (1/I)).scale (-1)
  · refine ⟨h.profile_G1 a, fun w => ?_⟩
    change Growth (fun t => input P D (ray w t) .G1 a) 4
    simp_rw [input_G1 P D _ a]
    exact ((form_bound sG1 h.he h.ht w a).scale (1/I)).scale (-1)
  · refine ⟨h.profile_F0 a, fun w => ?_⟩
    change Growth (fun t => input P D (ray w t) .F0 a) 4
    simp_rw [input_F0 P D _ a]
    exact ((form_bound sF0 h.he h.ht w a).scale (1/I)).scale (-1)
  · refine ⟨h.profile_F1 a, fun w => ?_⟩
    change Growth (fun t => input P D (ray w t) .F1 a) 4
    simp_rw [input_F1 P D _ a]
    exact ((form_bound sF1 h.he h.ht w a).scale (1/I)).scale (-1)
  · exact tree_complete P D 1 0 a
  · exact tree_complete P D 1 1 a

noncomputable def along (P : Params) (p' p : Momentum) (t : Ends) (d : Keys) :=
  fun k => outer P p' p k t d

theorem exchange_both (p' p : Momentum) (t : Ends) (j : Label) (d : Keys)
    (co : Continuous (along P p' p t d))
    (ca : RegularLeg (realLeg P D (left j) d.2.1))
    (cb : RegularLeg (realLeg P D (right j) d.2.2))
    (w : Spatial) :
    Exchange (fun s => along P p' p t d (ray w s))
      (fiber (realLeg P D (left j) d.2.1) w) (fiber (realLeg P D (right j) d.2.2) w) := by
  obtain ⟨b,i,j⟩ := j
  cases b
  · exact exchange_legs co ca cb (outer_growth h.he p' p t d)
      (first_fixed h i d.2.1) (second_complete h j d.2.2) w
  · exact (exchange_legs co cb ca (outer_growth h.he p' p t d)
      (first_fixed h i d.2.2) (second_complete h j d.2.1) w).flip

end QED.ChainPilot.Mixed
end
