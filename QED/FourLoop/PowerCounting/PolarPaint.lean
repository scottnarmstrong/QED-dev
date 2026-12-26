/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One regulated flavor per fermion orbit
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}

def tint (u : Paint s) (i : Slot l s) := u (channel i)

def coefficient (P : Params) (u : Paint s) :=
  ∏ j, ((flavors P).coeff (u j) : ℂ)

namespace Valid
variable (h : Valid B w X g) (hl : 0 < w.length)
include h hl

def paintEquiv : Paint s ≃ Color C Fields :=
  Equiv.arrowCongr (h.loopEquiv hl) (Equiv.refl _)

def fill (P : Params) (u : Paint s) : Graded.Flavoring Fields κ :=
  coloring (flavors P) (h.paintEquiv hl u)

theorem filled (P : Params) (u : Paint s) (i : Slot w.length s) :
    h.fill hl P u (X.v i) = tint u i := by
  simp only [fill,coloring,h.tag_at hl,Option.elim_some]
  exact congrArg u ((h.loopEquiv hl).symm_apply_apply _)

theorem color (P : Params) (u : Paint s) :
    (∏ z, ((flavors P).coeff ((h.paintEquiv hl u) z):ℂ)) = coefficient P u := by
  rw [← (h.loopEquiv hl).prod_comp]
  exact Finset.prod_congr rfl fun _ _ => congrArg (fun f => ((flavors P).coeff f:ℂ))
    (congrArg u ((h.loopEquiv hl).symm_apply_apply _))

theorem flavor_sum (P : Params) (F : Graded.Flavoring Fields κ → ℂ) :
    (∑ φ ∈ Finset.univ.filter (Graded.Preserves (flavors P) C),
      (Graded.loopWeight (flavors P) C φ : ℂ) * F φ) =
      ∑ u : Paint s, coefficient P u * F (h.fill hl P u) := by
  rw [color_sum (flavors P) C F,← (h.paintEquiv hl).sum_comp]
  exact Finset.sum_congr rfl fun u _ => congrArg (· * _) (h.color hl P u)

end Valid

end
end QED.PowerCounting.Polarization
end
