/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalSplit
public import QED.ChainProof.HCBB2Value
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Evaluate the prescription limit at fixed spacelike transfer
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
open QED.ChainProof.HCBB2 QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalfAtAssembly
open QED.OneLoop.VertexLimit
open QED.Integration (feynmanMeasure)
open scoped Real

theorem poles_pos (hp : Regulated P) (ht : Photon.admits P T) (i : Fin 5) :
    0 < poles P T i := (low_pos hp ht).trans_le (low_le P T i)

theorem g_engine (P : Params) (p' p : Vec) :
    ∃ c, Engine (pauliChain P.e P.m p' p) c := by
  obtain ⟨c,hc⟩ := pauliChain_quadratic P.e P.m p' p
  exact ⟨c,continuous_pauliChain ..,hc,pauliChain_bound ..⟩

theorem u_engine (P : Params) (p' p : Vec) (d : Fin 2) :
    Engine (undChain P.e P.m d p' p) 0 := by
  obtain ⟨a,b,c⟩ := undChain_engine P.e P.m d p' p
  exact ⟨a,b,_,c⟩

def GV (P : Params) (T : ℝ) (p' p : Vec) :=
  valG P.e P.m p' p 2 (poles P T)
def MV (P : Params) (T : ℝ) (p' p : Vec) (d : Fin 2) :=
  combVal P.e P.m (Minkowski.dot (p'-p) (p'-p)) 2 (poles P T) d

variable (hp : Regulated P) (ht : Photon.admits P T) (hs : Shell P p' p)
include hp ht hs in
theorem g_val : Reaches (g P T p' p) (GV P T p' p) := by
  obtain ⟨_,h⟩ := g_engine P p' p
  exact (h.solo_lim hp ht hs (by decide : 2 ≤ 3)).changeVal
    (powLimit_pauliChain_eq hp.hm hs.left hs.right hs.outPos hs.inPos hs.transfer h.quad
      2 _ (by decide : 2 ≤ 3) (poles_pos hp ht))

include hp ht hs in
theorem gd_val (d : Fin 2) :
    Reaches (gd P T p' p d) (dblValJ P.e P.m p' p 2 (poles P T) d) := by
  obtain ⟨_,h⟩ := g_engine P p' p
  exact (h.double_lim hp ht hs (by decide : 2 ≤ 3) d).changeVal
    (dblPowLimit_pauliChain_eq hp.hm hs.left hs.right hs.outPos hs.inPos hs.transfer
      h.quad 2 _ (by decide : 2 ≤ 3) (poles_pos hp ht) d)

include hp ht hs in
theorem u_val (d : Fin 2) : Reaches (u P T p' p d) (undValJ P.e P.m p' p 2 (poles P T)) :=
  ((u_engine P p' p d).solo_lim hp ht hs (by decide : 2 ≤ 3)).changeVal
    (powLimit_undChain_eq hp.hm hs.left hs.right hs.outPos hs.inPos hs.transfer
      2 _ (by decide : 2 ≤ 3) (poles_pos hp ht) d)

include hp ht in
theorem reduced_val (h : Shell P p' (restMomentum P.m)) (D : Ct) (d : Fin 2) :
    let q := restMomentum P.m
    Reaches (reduced P D T p' q d)
      (base P * (w P D * GV P T p' q + b P D * MV P T p' q d)) := by
  intro q
  have hd := gd_val hp ht h d
  have hu := (u_engine P p' q d).double_lim hp ht h (by decide : 2 ≤ 3) d
  have hc := ((g_val hp ht h).add hd.vanish).mul (w P D)
  have hm := ((((u_val hp ht h d).add hu.vanish).add (hd.mul (-(2*(P.m:ℂ))))).add
    ((ward_zero hp ht h d).mul (-chainC P.e))).mul (b P D)
  refine ((hc.add hm).mul (base P)).changeVal ?_
  simp only [add_zero,mul_zero,neg_mul,← sub_eq_add_neg]
  rw [undValJ_sub_dblValJ hp.hm (low_pos hp ht) _ _ h.transfer.le
    (by decide : 2 ≤ 3+2) (low_le P T) d]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
