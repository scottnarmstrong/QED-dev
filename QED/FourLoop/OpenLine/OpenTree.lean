/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetEFixedTree, for general grades.
-/
module


public import QED.FourLoop.OpenLine.OpenGradedMatrix
public import QED.ChainProof.SetEFixedTree

/-!
# The only open tree at order nine
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open SetEFixed SetCPauli

theorem single_tree (l : ℕ) (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (pOut pIn kIn : Fin 1 → Fin 4 → ℝ)
    (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.contractionValue P Φ D seTree (fun _ => l) pOut pIn kIn αOut βIn μ =
      I * ((P.e ^ (2*(l+1)) * D.d₁ Φ.openLine l * P.e : ℝ) : ℂ) *
        Dirac.gamma (μ 0) (αOut 0) (βIn 0) := by
  have hamp : ∀ k : Line seTree → Fin 4 → ℝ,
      Graded.regulatedAmplitude P Φ D seTree (fun _ => l) pIn kIn k αOut βIn μ =
        I * ((P.e ^ (2*(l+1)) * D.d₁ Φ.openLine l * P.e : ℝ) : ℂ) *
          Dirac.gamma (μ 0) (αOut 0) (βIn 0) := by
    intro k
    rw [regulatedAmplitude_eq_ctLevel P Φ D seTree cycle_seTree l, contractionAmplitude₂]
    have hv : ∀ (α β : Wick.FermionVertex seKTree → Fin 4) (lor : Wick.PhotonSlot seKTree → Fin 4)
        (kψ : Wick.FermionVertex seKTree → Fin 4 → ℝ) (kA : Wick.PhotonSlot seKTree → Fin 4 → ℝ),
        Wick.vertexFactor (ctParamsLevel P Φ D l).e (ctParamsLevel P Φ D l).δ₁
          (ctParamsLevel P Φ D l).δ₂ (ctParamsLevel P Φ D l).δm (ctParamsLevel P Φ D l).δ₃
          (ctParamsLevel P Φ D l).m α β lor kψ kA 0 =
        I * ((P.e ^ (2*(l+1)) * D.d₁ Φ.openLine l * P.e : ℝ) : ℂ) *
          Dirac.gamma (lor treePs) (α treeFv) (β treeFv) := fun _ _ _ _ _ => rfl
    simp only [Fin.prod_univ_one, hv, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simp only [sum_pi_eq_of_forall_eq eq_treeFv, sum_pi_eq_of_forall_eq eq_treePs]
    simp [tree_perm.1, tree_perm.2.1, tree_perm.2.2, Unique.forall_iff,
      ite_and, eq_treeFv, eq_treePs]
  unfold Graded.contractionValue
  simp only [hamp]
  generalize I * ((P.e ^ (2*(l+1)) * D.d₁ Φ.openLine l * P.e : ℝ) : ℂ) *
    Dirac.gamma (μ 0) (αOut 0) (βIn 0) = c
  rw [loopCount_seTree, QED.TwoLoop.jointEnergyFirstIntegral_zero]
  simp

def treeRow : RepC 1 := ⟨seKTree,seTree,fun _ => 3⟩

theorem one_row : entries 9 1 = [treeRow] := by
  have h : codes 1 9 = [fun _ => 9] := by decide +kernel
  have hh : standard seKTree = [seTree] := by decide +kernel
  unfold entries
  rw [h,List.flatMap_singleton]
  have hv : kinds (fun _ : Fin 1 => 9) = seKTree := by
    funext v
    simp [kinds,kind,seKTree]
  have hg : grad (fun _ : Fin 1 => 9) = (fun _ => 3) := by funext t; norm_num [grad]
  conv => lhs; arg 1; ext c; unfold pack; rw [hg]
  rw [hv,hh]
  rfl

variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)

theorem tree_value (p' p : Vec) (μ i j : Lor) :
    tranche P Φ D p' p μ i j 0 =
      I * ((P.e ^ 8 * D.d₁ Φ.openLine 3 * P.e : ℝ) : ℂ) * Dirac.gamma μ i j := by
  rw [tranche_eq,one_row,List.map_singleton,List.sum_singleton]
  exact single_tree 3 P Φ D _ _ _ _ _ _

end
end QED.OpenCatalogue.Routing
end
