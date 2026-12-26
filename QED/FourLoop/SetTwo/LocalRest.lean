/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalMirror
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The longitudinal remainder has zero Pauli limit in either placement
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

theorem Shell.swap (h : Shell P p' p) : Shell P p p' where
  left := h.right
  right := h.left
  outPos := h.inPos
  inPos := h.outPos
  transfer := by rw [dot_sub_comm]; exact h.transfer

theorem odd_tail (P : Params) (T : ℝ) (ε : ℝ) (p' p : Vec) (d : Fin 2)
    (h : side d p' p = restMomentum P.m)
    (hs : ∀ (t : ℝ) (v : Fin 3 → ℝ), spatial P.m d p' p (Fin.cons t (-v)) =
      -spatial P.m d p' p (Fin.cons t v)) :
    energyFirstIntegral (trail P T p' p d ε) = 0 := by
  apply efi_eq_zero_of_odd
  intro t v
  have hdot : Minkowski.dot (Fin.cons t (-v)) (Fin.cons t (-v)) =
      Minkowski.dot (Fin.cons t v) (Fin.cons t v) := by
    simp [Minkowski.dot_eq,cons_eq_vec]
  simp only [trail,light,cloud,phDen,h,hdot,propDenom_rest_neg,propDenom_neg_spatial,hs,mul_neg]

theorem trail_zero (hp : Regulated P) (ht : Photon.admits P T)
    (hs : Shell P p' (restMomentum P.m)) (d : Fin 2) :
    Reaches (trail P T p' (restMomentum P.m) d) 0 := by
  refine (trail_lim hp ht hs d).changeVal ?_
  fin_cases d
  · refine tendsto_nhds_unique (trail_lim hp ht hs 0).limit ?_
    refine tendsto_const_nhds.congr fun ε => (odd_tail P T ε _ _ _ rfl ?_).symm
    simp only [spatial_zero]
    exact spatL_neg hp.hm.ne' hs.left hs.transfer
  · rw [exchange_frame hp ht hs]
    refine tendsto_nhds_unique (trail_lim hp ht hs.swap 1).limit ?_
    refine tendsto_const_nhds.congr fun ε => (odd_tail P T ε _ _ _ rfl ?_).symm
    simp only [spatial_one]
    exact spatLO_neg hp.hm.ne' hs.left hs.swap.transfer
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
