/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalOdd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reflection and the longitudinal Pauli remainder at finite spectral mass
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

def trail (P : Params) (T : ℝ) (p' p : Vec) (d : Fin 2) : Field :=
  fun ε k => (Minkowski.dot k k : ℂ) * light P T d p' p ε k * spatial P.m d p' p k

def remnant (P : Params) (T : ℝ) (p' p : Vec) (d : Fin 2) :=
  pauliNum P.m p' p (pieceLim (light P T d p' p) (cubic d))

theorem trail_lim (hp : Regulated P) (ht : Photon.admits P T) (hs : Shell P p' p)
    (d : Fin 2) : Reaches (trail P T p' p d) (remnant P T p' p d) := by
  let F (ε : ℝ) (k : Vec) : Mat := fun μ => light P T d p' p ε k • cubic d μ k
  have hr (μ i j : Fin 4) : Reaches (fun ε k => F ε k μ i j)
      (pieceLim (light P T d p' p) (cubic d) μ i j) := by
    obtain ⟨v,_,hv,hv'⟩ := pieceLim_entry (m:=8) (by decide) (lines d) (labels P T)
      hp.hm (low_pos hp ht) (electrons P T d) (photons hp ht d) (crit d) (by decide) (useful d)
      hs.right hs.left hs.transfer.le (light P T d p' p) (cubic d)
      (fun μ i j => (cubic_poly d μ i j).isLoopPoly) (fun ε _ => factor P T d p p' ε) μ i j
    rw [hv']
    exact ⟨light_int P T p' p d μ i j,hv⟩
  refine (Reaches.trace (F:=F) P.m p' p hr).changeFn ?_
  intro ε _ k
  simp only [F,cubic,pauliNum_smul,trail,spatial]
  ring

theorem exchange_frame (hp : Regulated P) (ht : Photon.admits P T) (hs : Shell P p' p)
    (d : Fin 2) : remnant P T p' p d = remnant P T p p' d := by
  have h := isSpinLift_reflect hs.transfer.ne'
  obtain ⟨e₁,e₂⟩ := reflect_sub_swap hs.left hs.right hs.transfer.ne'
  have hL' : (reflectMatrix (p'-p)).mulVec p' = p := (reflectMatrix_mulVec _ _).trans e₁
  have hL : (reflectMatrix (p'-p)).mulVec p = p' := (reflectMatrix_mulVec _ _).trans e₂
  have hW := fun μ => pieceLim_map (m:=8) (by decide) (lines d) (labels P T) hp.hm
    (low_pos hp ht) (electrons P T d) (photons hp ht d) (crit d) (by decide) (useful d) h
    (fun p p' => light P T d p' p) (fun _ _ => cubic d)
    (fun _ _ μ i j => (cubic_poly d μ i j).isLoopPoly)
    (fun p p' ε _ => factor P T d p p' ε) (fun _ _ => cubic_map h d)
    hs.right hs.left hs.transfer.le μ
  have key := pauliNum_map h P.m p' p hW
  simp only [hL,hL'] at key
  exact key.symm
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
