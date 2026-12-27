/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostMatch
public import QED.FourLoop.SetTwoB.TwinHostStable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A metric sample on the shifted contour equals the regulated vertex
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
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

open Tube (turn strip)
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

open QED.ChainProof.SetCLink QED.ChainProof.SetCUnitM QED.ChainProof.SetCMain
open QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open Unity (twin baseG baseG_eq move numG pairG pairS sq denVal radial_eq cG)
variable {v : CVec}

def unit (C : Plate n r s) (P : Params) (D : Ct) (t : Ends) (T : ℝ) : TestFn (s+1) :=
  fun p' p ε w => first C P D p' p t ε w * spectral P T 4 ε (w C.j)

theorem carries (D : Ct) (t : Ends) (h : Drive.Sound C)
    (hp : Regulated P) (ht : Photon.admits P T) :
    Controlled P (unit C P D t T) := by
  have hf : Growth 2 (fun _ => 1) := (Growth.const 1).up (by decide)
  have ha := additional_ok hp ht (by norm_num : (0:ℝ)<4) C.j
  refine (controlled D t h hp hf ha).congr hp fun p' p ε w _ => ?_
  rw [unit,additional_apply,mul_one]

open QED.TwoLoop.ClassLimit QED.TwoLoop.ClassIntegrable

theorem sample (hp : Regulated P) (hs : Unity.Shell P p p') (hb : band P p' p)
    (ht : Photon.admits P T) (i : Fin 12) (D : Ct) (t : Ends) :
    value (bare i) P D p' p t (Single.signal P T) =
      Photon.alpha P * (cG P * Unity.G i P p p' T t.2.2 t.1 t.2.1) := by
  have hh := ((carries D t (Drive.raw i) hp ht).scale hb).limit
  have hz : value (bare i) P D p' p t (Single.signal P T) =
      Photon.alpha P * integralAtZero (fun ε x =>
        unit (bare i) P D t T p' p ε (mainLine P 2 x)) := by
    have he : test (bare i) P D p' p t (Single.signal P T) =
        fun x => Photon.alpha P * unit (bare i) P D t T p' p 0 (mainLine P 2 x) := by
      funext x
      simp only [test,unit,Single.weight_signal hp,spectral_zero hp ht,
        mul_left_comm (Photon.alpha P)]
    rw [value,integralAtZero,he,integral_const_mul,mul_left_comm (Photon.alpha P)]
  rw [hz]
  congr 1
  obtain ⟨h₀,h₁,h₂,h₃⟩ := Unity.floor_ok hp ht
  obtain ⟨_,hg⟩ := unitM_repB (repBClass_mem i) P hp.hm (four_le_repBSlot i)
    h₀ h₁ h₂ hs.left hs.right hs.space Unity.half_mem h₃
  refine tendsto_nhds_unique hh (((hg t.2.2 t.1 t.2.1).const_mul (cG P)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  have h : (fun x => unit (bare i) P D t T p' p ε (cv ∘ x)) =
      fun x => cG P * Unity.g i P p p' t T ε (move i x) := by
    funext x
    exact dressed_eq i P p p' x t ε D T he
  change _ = jointEnergyFirstIntegral 2 (fun x => unit (bare i) P D t T p' p ε (cv ∘ x))
  rw [h,jointEnergyFirstIntegral_const_mul,Unity.change]
  rfl
end
end QED.ChainPilot.Twin.Ward.Host
end
