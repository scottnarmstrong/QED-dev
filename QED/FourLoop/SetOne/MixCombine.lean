/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixLarge
public import QED.FourLoop.Statement.KsIntegrated

/-!
# The amplitude identity under the joint integrability condition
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

def Ready (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) : Prop :=
  ∀ j : Label, ∀ d : Keys,
    Continuous (along P p' p t d) ∧ RegularLeg (realLeg P D (left j) d.2.1) ∧
    RegularLeg (realLeg P D (right j) d.2.2) ∧
    jointEnergyFirstIntegrable (L (left j) (right j))
      (stitch (along P p' p t d) (realLeg P D (left j) d.2.1) (realLeg P D (right j) d.2.2))

variable {p' p : Momentum} {t : Ends} (hr : Ready P D p' p t)
include h hr

theorem reduce_raw (j : Label) :
    Reduces (raw P D (left j) (right j) p' p t)
      (fun k => ∑ d, nested P D p' p t j d k) := by
  refine Reduces.sum (f:=fun d => stitch (along P p' p t d)
    (realLeg P D (left j) d.2.1) (realLeg P D (right j) d.2.2))
    (g:=nested P D p' p t j) fun d => ?_
  obtain ⟨co,ca,cb,hj⟩ := hr j d
  exact exchange_contract hj (exchange_both h p' p t j d co ca cb)

theorem reduce_all :
    selected P D p' p P.ε t.2.2 t.1 t.2.1 = mixedVertex P D p' p P.ε t.2.2 t.1 t.2.1 := by
  rw [wick,mixedVertex,Dispersion.vertex,Matrix.of_apply]
  congr 1
  have he := NestedVP.energyFirstIntegral_finsetSum Finset.univ
    (fun j k => ∑ d, nested P D p' p t j d k) (fun j _ => (reduce_raw h hr j).outer)
  simp only [sum_nested h.phys h.ren h.he h.ht] at he
  rw [he]
  exact Finset.sum_congr rfl fun j _ => (reduce_raw h hr j).value

end QED.ChainPilot.Mixed
end
