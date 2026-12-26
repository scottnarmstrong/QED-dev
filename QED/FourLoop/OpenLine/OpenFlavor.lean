/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSoft
public import QED.FourLoop.OpenLine.OpenParentSum
import QED.GradedProof.Embed

/-!
# Eliminate the flavor sum at any grading on an open electron line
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
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

namespace Levels
variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
variable (O : OpenData C L) (g : Graded.Grading κ)

def level (v : Fin (n+1)) := if h : κ v = .gauge then 0 else g ⟨v,h⟩
def localParams (v : Fin (n+1)) := ctParamsLevel P Φ D (level g v)

include O in
theorem open_flavor (pIn kIn : Fin 1 → Vec) (k : Line C → Vec) (α β μ : Fin 1 → Lor) :
    Graded.regulatedAmplitude P Φ D C g pIn kIn k α β μ =
    Graded.contractionAmplitude P Φ D C (fun _ => Φ.openLine) g pIn kIn k α β μ := by
  classical
  have he : IsEmpty (ClosedLoop C) := ⟨fun q => q.2 0 ((Quotient.sound
    (s:=Equiv.Perm.SameCycle.setoid C.1.1) (O.hcyc q.1.out).symm).trans (Quotient.out_eq _))⟩
  have hp : (Finset.univ : Finset (Graded.Flavoring F κ)).filter (Graded.Preserves Φ C) =
      {fun _ => Φ.openLine} := by
    ext φ
    simp only [Finset.mem_filter,Finset.mem_singleton,Finset.mem_univ,true_and]
    refine ⟨fun hφ => funext fun t =>
      GradedProof.fermionFlavor_eq_of_sameCycle hφ (O.hcyc (.inr t)),?_⟩
    rintro rfl a
    cases a <;> cases h : C.1.1 _ <;> rfl
  rw [Graded.regulatedAmplitude,hp,Finset.sum_singleton,Graded.loopWeight,
    Fintype.prod_empty,ofReal_one,one_mul]

end Levels

end
end QED.OpenCatalogue.Routing
end
