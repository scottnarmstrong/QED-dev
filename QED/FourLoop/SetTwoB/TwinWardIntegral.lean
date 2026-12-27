/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardSymmetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Remove the double longitudinal term from the symmetric physical numerator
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

def keep (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :=
  coupled m p' p k l (pureG k) (pureG l) μ -
    halfK m p' p k l μ - halfK m p' p l k μ

theorem paired (m : ℝ) (p' p : Vec) (k l : CVec) :
    coupled m p' p k l (transverse k) (transverse l) =
      fun μ => keep m p' p k l μ + long m p' p k l μ := by
  funext μ
  rw [split,double_eq,mixed_eq,mixed_eq]
  rfl

def fewer (P : Params) (T U : ℝ) (p' p : Vec) (x : E 2) :=
  let k := mainLine P 2 x 0
  let l := mainLine P 2 x 1
  (constant P) * (radial P T k * radial P U l) * pauliNum P.m p' p (keep P.m p' p k l)

theorem separate (P : Params) (T U : ℝ) (p' p : Vec) :
    fewer P T U p' p = fun x => bothAt P T U p' p x - constant P * doubleAt P T U p' p x := by
  funext x
  dsimp [fewer,bothAt,doubleAt]
  rw [paired,PauliZeroLimit.pauliNum_add]
  ring

theorem integral (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p)
    (hd : Integrable (doubleAt P T U p' p) ∧ (∫ x, doubleAt P T U p' p x) = 0) (D : Ct) :
    Integrable (fewer P T U p' p) ∧
    (∫ x, fewer P T U p' p x) =
      pauliNum P.m p' p (Photon.Distinct.sample P D p' p (T,U)) +
      pauliNum P.m p' p (Photon.Distinct.sample P D p' p (U,T)) := by
  obtain ⟨hi,he⟩ := original_pauli hp ht hu hb D
  obtain ⟨hi',he'⟩ := original_pauli hp hu ht hb D
  have hh := perm_measure.integrable_comp_of_integrable hi'
  rw [separate,add_chosen]
  refine ⟨(hi.add hh).sub (hd.1.const_mul _),?_⟩
  erw [integral_sub (hi.add hh) (hd.1.const_mul _),integral_add hi hh,integral_const_mul,
      hd.2,mul_zero,sub_zero,perm_measure.integral_comp',he,he']
end
end QED.ChainPilot.Twin.Ward
end
