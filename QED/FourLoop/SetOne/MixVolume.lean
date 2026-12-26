/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixMom
public import QED.FourLoop.SetOne.TripleReduce

/-!
# Separating the outer loop and the two independent inner loop spaces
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

open QED.TwoLoop
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

abbrev Bundle (X : Type) (d e : ℕ) := X × (Fin d → X) × (Fin e → X)

section Measure
variable (X : Type) [MeasureSpace X] [SigmaFinite (volume : Measure X)]

def separate (d e : ℕ) : (Fin ((d+e)+1) → X) ≃ᵐ Bundle X d e :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+e+1) => X) 0).trans
    ((MeasurableEquiv.refl X).prodCongr
      ((MeasurableEquiv.piCongrLeft (fun _ => X) (finSumFinEquiv (m:=d) (n:=e))).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => X))))

theorem preserves (d e : ℕ) : MeasurePreserving (separate X d e) := by
  have h := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin e => X)).comp
    (volume_measurePreserving_piCongrLeft (fun _ => X) finSumFinEquiv).symm
  exact ((MeasurePreserving.id (volume : Measure X)).prod h).comp
    (volume_preserving_piFinSuccAbove (fun _ => X) 0)
end Measure

variable {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
omit [SigmaFinite (volume : Measure X)] in
theorem sep_apply (x : Fin (d+e+1) → X) :
    separate X d e x = (x 0,qa x,qb x) := by
  apply Prod.ext rfl
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change x (Fin.succAbove 0 (i.castAdd e)) = _
    rw [Fin.zero_succAbove];rfl
  · change x (Fin.succAbove 0 (i.natAdd d)) = _
    rw [Fin.zero_succAbove];rfl

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem sep_int (f : Bundle X d e → Z) :
    (∫ x : Fin ((d+e)+1) → X, f (x 0,qa x,qb x)) =
    ∫ y, f y := by
  simpa only [sep_apply] using (preserves X d e).integral_comp' f

omit [NormedSpace ℝ Z] in
theorem sep_iff (f : Bundle X d e → Z) :
    Integrable (fun x : Fin ((d+e)+1) → X => f (x 0,qa x,qb x)) ↔
    Integrable f := by
  simpa only [Function.comp_def,sep_apply] using
    (preserves X d e).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g:=f)

theorem sep_of_int (f : Bundle X d e → Z)
    (h : Integrable f) :
    (∫ x : Fin ((d+e)+1) → X, f (x 0,qa x,qb x)) =
    ∫ y : X, ∫ z, f (y,z) :=
  (sep_int f).trans (integral_prod _ h)

end QED.ChainPilot.Mixed
end
