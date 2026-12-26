/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenFamilyLink
public import QED.ChainProof.SetECtNumLinkProj
public import QED.ChainProof.SetELinkRouting
public import QED.ChainProof.SetELinkIntegrable
public import QED.ChainProof.SetANestLRoute

/-!
# Independent loop lines suffice for an integer unimodular routing

The inverse reads the distinguished lines of the frozen routing. This
avoids checking a determinant for each choice of chord order.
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

abbrev Vec := Fin 4 → ℝ
abbrev Lor := Fin 4

variable {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

structure Rows (C : Contraction 1 1 κ) (L : ℕ) where
  row : Line C → Fin L → ℤ
  ext : Line C → Fin 2 → ℤ
  count : loopCount C = L
  balance : ∀ v s, inflowZ C (fun f => row f s) v = 0
  boundary : ∀ v s, inflowZ C (fun f => ext f s) v + extZ C v s = 0
  unit : ∀ j, ∃ f, ∀ s, row f s = if s = j then 1 else 0

namespace Rows

variable (R : Rows C L)

def chord (i : Fin L) : Line C :=
  ((chordEquiv (C:=C)).symm (Fin.cast R.count.symm i)).1

def M : Matrix (Fin L) (Fin L) ℤ := Matrix.of fun i => R.row (R.chord i)

def add (p p' : Vec) (i : Fin L) : Vec :=
  R.ext (R.chord i) 0 • p + R.ext (R.chord i) 1 • p'

theorem mapped (p p' : Vec) (ℓ : Fin L → Vec) (f : Line C) (hf : IsChord f) :
    rowMom R.row R.ext p p' ℓ f =
      chordMomentum (matAct R.M ℓ + R.add p p') f :=
  (chordMomentum_chordValues R.count (rowMom R.row R.ext p p' ℓ) hf).symm

theorem frozen (p p' : Vec) (ℓ : Fin L → Vec) (f : Line C) :
    rowMom R.row R.ext p p' ℓ f =
    lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p'-p)
      (matAct R.M ℓ + R.add p p') f :=
  eq_lineMomentum₂_of_isConserved (isConserved_rowMom R.balance R.boundary p p' ℓ)
    (R.mapped p p' ℓ) f

theorem left_inverse : ∃ H : Matrix (Fin L) (Fin L) ℤ, H * R.M = 1 := by
  choose f hf using R.unit
  have ht (s : Fin L) := IsIntAffine.lineMomentum₂ (L:=L)
    C (fun _ => 0) (fun _ => 0) (fun _ => (0:Vec)-0) (f s)
  choose a b ha using ht
  let H : Matrix (Fin L) (Fin L) ℤ := Matrix.of a
  refine ⟨H,eq_one_of_matAct fun ℓ => ?_⟩
  rw [← matAct_matAct]
  have hm (z : Fin L → Vec) (s : Fin L) :
      z s = matAct H (matAct R.M z) s + b s := by
    have hh := (R.frozen 0 0 z (f s)).trans (ha s _)
    have h0 : R.add 0 0 = 0 := by funext i; simp [add]
    simp only [rowMom,hf,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
      Finset.mem_univ,↓reduceIte,smul_zero,add_zero,h0] at hh
    exact hh
  funext i
  have hb := hm 0 i
  simp [matAct] at hb
  simpa only [← hb,add_zero] using (hm ℓ i).symm

theorem det_unit : IsUnit R.M.det := by
  obtain ⟨H,hH⟩ := R.left_inverse
  have hd : H.det * R.M.det = 1 := by rw [← Matrix.det_mul,hH,Matrix.det_one]
  exact ⟨⟨_,H.det,(mul_comm ..).trans hd,hd⟩,rfl⟩

theorem change_integral (p p' : Vec) (f : (Line C → Vec) → ℂ) :
    jointEnergyFirstIntegral (loopCount C) (fun ℓ =>
      f (lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p'-p) ℓ)) =
    jointEnergyFirstIntegral L (fun ℓ => f (rowMom R.row R.ext p p' ℓ)) := by
  rw [R.count]
  have h := JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add
    L (fun ℓ => f (lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p'-p) ℓ))
    R.M R.det_unit (R.add p p')
  have he (ℓ) := funext (R.frozen p p' ℓ)
  simp only [he]
  exact h.symm

theorem change_integrable (p p' : Vec) (f : (Line C → Vec) → ℂ)
    (h : jointEnergyFirstIntegrable (loopCount C) (fun ℓ =>
      f (lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p'-p) ℓ))) :
    jointEnergyFirstIntegrable L (fun ℓ => f (rowMom R.row R.ext p p' ℓ)) := by
  rw [R.count] at h
  have ht := NestedVP.jointEnergyFirstIntegrable_comp_matrix_add L _ R.M R.det_unit
    (R.add p p') h
  have he (ℓ) := funext (R.frozen p p' ℓ)
  simp only [he]
  exact ht

end Rows

end
end QED.OpenCatalogue.Routing
end
