/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalProducts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Control every prescription term left by the Ward identity
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}

theorem repeated {q : Vec} {N : Vec → ℂ} (h : Engine N 0) (hp : Regulated P)
    (ht : Photon.admits P T) (hq : Minkowski.dot q q = -P.m ^ 2) (hq0 : 0 < q 0) :
    Reaches (solo P T q q N 1) (powLimit 0 N P.m q q 1 (poles P T)) := by
  obtain ⟨_,b⟩ := h.bound
  exact ⟨fun he => efInt_powInt hp.hm (low_pos hp ht) hq hq hq0 hq0
    h.cont h.quad b (by decide : 1 ≤ 3) (low_le P T) (fun _ => he) he,
    tendsto_efi_powInt hp.hm (low_pos hp ht) hq hq hq0 hq0
      h.cont h.quad b tendsto_id 1 3 (by decide) _ (fun ε _ => ε) (low_le P T)
      (fun _ => tendsto_id)⟩

theorem ward_zero (hp : Regulated P) (ht : Photon.admits P T)
    (hs : Shell P p' (restMomentum P.m)) (d : Fin 2) :
    Reaches (ward P T p' (restMomentum P.m) d) 0 := by
  let p := restMomentum P.m
  have hl := spatial_engine P.m d p' p
  have hq : Minkowski.dot (side d p' p) (side d p' p) = -P.m^2 := by
    unfold side
    split
    · exact hs.right
    · exact hs.left
  have hq0 : 0 < side d p' p 0 := by
    unfold side
    split
    · exact hs.inPos
    · exact hs.outPos
  have h := (((trail_zero hp ht hs d).add (repeated hl hp ht hq hq0).vanish).add
    (hl.solo_lim hp ht hs (by decide : 1 ≤ 3)).vanish).add
      (hl.double_lim hp ht hs (by decide : 1 ≤ 3) d).vanish.vanish
  exact (h.changeVal (by simp : (0:ℂ) + 0 + 0 + 0 = 0)).changeFn
    fun he k => (ward_eq P T p' p k d he).symm
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
