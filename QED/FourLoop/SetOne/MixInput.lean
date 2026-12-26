/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixBubble
public import QED.FourLoop.SetOne.MixG
public import QED.FourLoop.SetOne.MixF
public import QED.FourLoop.SetOne.MixV

/-!
# Integrating each inner loop with its own energy prescription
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

open QED.ChainProof.SetANest QED.TwoLoop.Enumeration
open QED.GradedProof.SE2 (fv4 k_gC k_ggf)
variable (P : Params) (D : Ct) (k : Momentum)

open QED.TwoLoop Spectral.Path
noncomputable def input (A : Piece) (a : Duo) :=
  jointEnergyFirstIntegral A.d (fun q => inner P D A k q a)

theorem input_tree (g : ℕ) (j : Fin 2) (a : Duo) :
    input P D k (.tree g j) a = (1/I) * ctTerm P D g k a := by
  unfold input
  erw [jointEnergyFirstIntegral_zero,tree_eq]

theorem input_bubble (a : Duo) :
    input P D k .bubble a = (1/I) *
      energyFirstIntegral (fun q => vacuumPolarizationIntegrand P P.ε (-k) q a.1 a.2) := by
  rw [← jointEnergyFirstIntegral_one_eq, pull_const]
  exact congrArg (jointEnergyFirstIntegral 1) (funext (fun q => inner_bubble P D k q a))

theorem input_G0 (a : Duo) :
    input P D k .G0 a = -1 * ((1/I) * val0 P (flavors P) D (-k) a.1 a.2 repG0) := by
  rw [← efi_guInner P (flavors P) D,← jointEnergyFirstIntegral_one_eq,pull_const,pull_const]
  refine congrArg (jointEnergyFirstIntegral 1) (funext fun q => ?_)
  rw [inner_G0 P D k q a,mul_assoc]
  
theorem input_G1 (a : Duo) :
    input P D k .G1 a = -1 * ((1/I) * val0 P (flavors P) D (-k) a.1 a.2 repG1) := by
  rw [← efi_gwInner P (flavors P) D,← jointEnergyFirstIntegral_one_eq,pull_const,pull_const]
  refine congrArg (jointEnergyFirstIntegral 1) (funext fun q => ?_)
  rw [inner_G1 P D k q a,mul_assoc]
  
theorem input_F0 (a : Duo) :
    input P D k .F0 a = -1 * ((1/I) * val0 P (flavors P) D (-k) a.1 a.2 repF0) := by
  rw [← efi_faInner P (flavors P) D,← jointEnergyFirstIntegral_one_eq,pull_const,pull_const]
  refine congrArg (jointEnergyFirstIntegral 1) (funext fun q => ?_)
  rw [inner_F0 P D k q a,mul_assoc]
  
theorem input_F1 (a : Duo) :
    input P D k .F1 a = -1 * ((1/I) * val0 P (flavors P) D (-k) a.1 a.2 repF1) := by
  rw [← efi_fbInner P (flavors P) D,← jointEnergyFirstIntegral_one_eq,pull_const,pull_const]
  refine congrArg (jointEnergyFirstIntegral 1) (funext fun q => ?_)
  rw [inner_F1 P D k q a,mul_assoc]
  
theorem input_VA (he : P.ε ≠ 0) (a : Duo) :
    input P D k .VA a = -1 * ((1/I) * val0 P (flavors P) D (-k) a.1 a.2 repVA) := by
  rw [← v3a_efi P (flavors P) D he,pull_const]
  refine congrArg (jointEnergyFirstIntegral 2) (funext fun q => ?_)
  rw [inner_VA P D k he q a,mul_assoc]
  rfl

theorem input_VB (he : P.ε ≠ 0) (a : Duo) :
    input P D k .VB a = -1 * ((1/I) * val0 P (flavors P) D (-k) a.1 a.2 repVB) := by
  rw [← v3b_efi P (flavors P) D he,pull_const]
  refine congrArg (jointEnergyFirstIntegral 2) (funext fun q => ?_)
  rw [inner_VB P D k he q a,mul_assoc]
  rfl

theorem input_VC (he : P.ε ≠ 0) (a : Duo) :
    input P D k .VC a = -1 * ((1/I) * val0 P (flavors P) D (-k) a.1 a.2 repVC) := by
  rw [← v3c_efi P (flavors P) D he,pull_const]
  refine congrArg (jointEnergyFirstIntegral 2) (funext fun q => ?_)
  rw [inner_VC P D k he q a,mul_assoc]
  rfl

end QED.ChainPilot.Mixed
end
