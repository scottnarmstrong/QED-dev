/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixProfiles
public import QED.FourLoop.SetOne.BubbleSlices

/-!
# Applying the one- and two-loop spatial bounds to the seven nonlocal terms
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

structure PositiveData (P : Params) (D : Ct) : Prop where
  phys : Physical P
  ren : OrderNine.lower P D
  he : 0 < P.ε
  ht : P.ε ≤ 1

namespace PositiveData

variable (h : PositiveData P D)
include h

theorem regular : Energy.Regular P :=
  ⟨h.phys.hm,h.phys.h₁,h.phys.h₂,h.phys.ha,h.phys.hb,h.he⟩

theorem mass (g : Fields) : P.m ≤ (flavors P).mass g :=
  le_leptonFlavors_mass P noHeavy h.phys.h₁ h.phys.h₂
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) g

theorem block₁ (b : Fields) (hb : leptonRep b = b) :
    ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = b), (flavors P).coeff f = 0 :=
  leptonFlavors_blockPV₁ P noHeavy h.phys.ha (fun j => j.elim0) b hb

theorem block₂ (b : Fields) (hb : leptonRep b = b) :
    ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = b),
      (flavors P).coeff f * (flavors P).mass f ^ 2 = 0 :=
  leptonFlavors_blockPV₂ P noHeavy h.phys.hb (fun j => j.elim0) b hb

theorem ct (f : Fields) :
    D.d₁ f 0 = D.d₁ (leptonRep f) 0 ∧ D.d₂ f 0 = D.d₂ (leptonRep f) 0 ∧
    D.dm f 0 = D.dm (leptonRep f) 0 :=
  hD_of_renormalized P (flavors P) D h.ren f

theorem profile_F0 (a : Duo) : SliceL1 (realLeg P D .F0 a) := by
  unfold realLeg
  simp only [inner_F0 P D _ _ a]
  have hb : OneLoopInnerBound 8 4 (faInner P (flavors P) D) := by
    rw [faInner_eq P _ _ leptonRep fun f => (h.ct f).2]
    exact oneLoopInnerBound_insBubble (flavors P) leptonRep h.phys.hm h.mass leptonRep_idem
      h.block₁ h.block₂ (fun r => P.e ^ 2 * D.d₂ r 0) (fun r => P.e ^ 2 * D.dm r 0)
      h.he (kF P.e) (fun a b => gamma b) (fun a b => gamma a) (fun a b => isOddG_gamma b)
      (fun a b => isOddG_gamma a) (-1) (by norm_num)
  exact of_one_bound (by norm_num) (by norm_num) (by norm_num) hb a (-1 * (1/I))

theorem profile_F1 (a : Duo) : SliceL1 (realLeg P D .F1 a) := by
  unfold realLeg
  simp only [inner_F1 P D _ _ a]
  have hb : OneLoopInnerBound 8 4 (fbInner P (flavors P) D) := by
    rw [fbInner_eq P _ _ leptonRep fun f => (h.ct f).2]
    exact oneLoopInnerBound_insBubble (flavors P) leptonRep h.phys.hm h.mass leptonRep_idem
      h.block₁ h.block₂ (fun r => P.e ^ 2 * D.d₂ r 0) (fun r => P.e ^ 2 * D.dm r 0)
      h.he (kF P.e) (fun a b => gamma a) (fun a b => gamma b) (fun a b => isOddG_gamma a)
      (fun a b => isOddG_gamma b) 1 (by norm_num)
  exact of_one_bound (by norm_num) (by norm_num) (by norm_num) hb a (-1 * (1/I))

theorem profile_G0 (a : Duo) : SliceL1 (realLeg P D .G0 a) := by
  unfold realLeg
  simp only [inner_G0 P D _ _ a]
  have hb : OneLoopInnerBound (17/2) (7/2) (guInner P (flavors P) D) := by
    rw [guInner_eq P _ _ leptonRep fun f => (h.ct f).1]
    exact oneLoopInnerBound_blockBubbleNeg P (flavors P) leptonRep h.phys.hm h.mass
      leptonRep_idem h.block₁ h.block₂ h.he _
  exact of_one_bound (by norm_num) (by norm_num) (by norm_num) hb a (-1 * (1/I))

theorem profile_G1 (a : Duo) : SliceL1 (realLeg P D .G1 a) := by
  unfold realLeg
  simp only [inner_G1 P D _ _ a]
  have hb : OneLoopInnerBound (17/2) (7/2) (gwInner P (flavors P) D) := by
    rw [gwInner_eq P _ _ leptonRep fun f => (h.ct f).1]
    exact oneLoopInnerBound_blockBubbleNeg P (flavors P) leptonRep h.phys.hm h.mass
      leptonRep_idem h.block₁ h.block₂ h.he _
  exact of_one_bound (by norm_num) (by norm_num) (by norm_num) hb a (-1 * (1/I))

theorem profile_VA (a : Duo) : SliceL1 (realLeg P D .VA a) := by
  unfold realLeg
  simp only [inner_VA P D _ h.he.ne' _ a]
  apply of_double_bound
  exact innerBoundL1_vSumF_neg _ _ _ _ _ _ _ (el1_VA (flavors P) leptonRep h.phys.hm
    h.mass leptonRep_idem h.block₁ h.block₂ P.e P.mγ P.Λ) h.he (-1*(1/I)) a.1 a.2

theorem profile_VB (a : Duo) : SliceL1 (realLeg P D .VB a) := by
  unfold realLeg
  simp only [inner_VB P D _ h.he.ne' _ a]
  apply of_double_bound
  exact innerBoundL1_vSumF_neg _ _ _ _ _ _ _ (el1_VB (flavors P) leptonRep h.phys.hm
    h.mass leptonRep_idem h.block₁ h.block₂ P.e P.mγ P.Λ) h.he (-1*(1/I)) a.1 a.2

theorem profile_VC (a : Duo) : SliceL1 (realLeg P D .VC a) := by
  unfold realLeg
  simp only [inner_VC P D _ h.he.ne' _ a]
  apply of_double_bound
  exact innerBoundL1_vSumF_neg _ _ _ _ _ _ _ (el1_VC (flavors P) leptonRep h.phys.hm
    h.mass leptonRep_idem h.block₁ h.block₂ P.e P.mγ P.Λ) h.he (-1*(1/I)) a.1 a.2

end PositiveData

end QED.ChainPilot.Mixed
end
