/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pauli projection and interchange of the two loop variables
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Photon.Distinct
open QED.ChainProof.SetECtLine (lineProd)
variable {u : ℝ}

def chosen (P : Params) (T U : ℝ) (p' p : Vec) (x : E 2) :=
  let k := mainLine P 2 x 0
  let l := mainLine P 2 x 1
  (constant P) * (radial P T k * radial P U l) *
    pauliNum P.m p' p (series P.m p' p k l (transverse k) (transverse l))

theorem original_pauli (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p)
    (D : Ct) :
    Integrable (chosen P T U p' p) ∧
    (∫ x, chosen P T U p' p x) =
      pauliNum P.m p' p (Photon.Distinct.sample P D p' p (T,U)) := by
  let W (j : Idx) := pauliWt P.m p' p j.1 j.2.1 j.2.2
  let t (j : Idx) : Ends := (j.2.1,j.2.2,j.1)
  let f (j : Idx) (x : E 2) := W j * raw P T U p' p (t j) x
  have hi (j : Idx) (_ : j ∈ Finset.univ) : Integrable (f j) :=
    (original hp ht hu hb D (t j)).1.const_mul _
  have he : chosen P T U p' p = fun x => ∑ j, f j x := by
    funext x
    simp only [chosen,pauliNum_eq_sum_idx,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => mul_left_comm ..
  rw [he,integral_finsetSum _ hi,pauliNum_eq_sum_idx]
  refine ⟨integrable_finsetSum _ hi,Finset.sum_congr rfl fun j _ => ?_⟩
  simp only [f,integral_const_mul,(original hp ht hu hb D (t j)).2]
  rfl

def perm : E 2 ≃ᵐ E 2 :=
  MeasurableEquiv.arrowCongr' (Equiv.swap 0 1).symm (MeasurableEquiv.refl Vec)

theorem perm_measure : MeasurePreserving perm :=
  volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)

theorem perm_at (P : Params) (x : E 2) :
    mainLine P 2 (perm x) 0 = mainLine P 2 x 1 ∧
    mainLine P 2 (perm x) 1 = mainLine P 2 x 0 := by
  have e : perm x = x ∘ Equiv.swap 0 1 := rfl
  rw [e]
  exact ⟨rfl,rfl⟩

def bothAt (P : Params) (T U : ℝ) (p' p : Vec) (x : E 2) :=
  let k := mainLine P 2 x 0
  let l := mainLine P 2 x 1
  (constant P) * (radial P T k * radial P U l) *
    pauliNum P.m p' p (coupled P.m p' p k l (transverse k) (transverse l))

theorem add_chosen (P : Params) (T U : ℝ) (p' p : Vec) :
    bothAt P T U p' p = fun x => chosen P T U p' p x + chosen P U T p' p (perm x) := by
  funext x
  have e (μ : Id) := series_pair P.m p' p (mainLine P 2 x 0) (mainLine P 2 x 1)
    (transverse (mainLine P 2 x 0)) (transverse (mainLine P 2 x 1)) μ
  dsimp [bothAt,chosen]
  rw [funext e,PauliZeroLimit.pauliNum_add,(perm_at P x).1,(perm_at P x).2]
  ring
end
end QED.ChainPilot.Twin.Ward
end
