/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityPauli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The actual doubly marked bare hosts at a noncoincident spectral point
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.ChainProof.SetCLink QED.ChainProof.SetCUnitM QED.ChainProof.SetCMain
open QED.ChainProof.SetCMainB QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.Integration.TwoLoop (lineDenom lineMomentum castLoopMatrix class5LoopMatrix pvLines)
open QED.ChainPilot.Mixed (realize)
variable {i : Fin 12} {T : ℝ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCRegDisp
open QED.ChainPilot.KS (Physical)

def full (C : Plate n r s) (P : Params) (D : Ct) (T : ℝ) : VFn :=
  fun p' p μ => Matrix.of fun a b => Photon.lineValue P D p' p (a,b,μ) C.expand T

def differences (P : Params) (T : ℝ) (F : ℝ → VFn) : VFn := fun p' p μ =>
  ((Photon.large P/(Photon.large P-T) : ℝ):ℂ) •
      (F T p' p μ - F (Photon.large P) p' p μ) -
    ((Photon.small P/(Photon.small P-T) : ℝ):ℂ) •
      (F T p' p μ - F (Photon.small P) p' p μ)

theorem diff_pauli {F : ℝ → VFn} {R : ℝ → ℂ} (hp : Regulated P) (ht : Photon.admits P T)
    (h : ∀ {u}, Photon.admits P u → PiecePauli P.m (F u) (R u)) :
    PiecePauli P.m (differences P T F) (Ports.extra P T R) := by
  let b := ((Photon.large P/(Photon.large P-T) : ℝ):ℂ)
  let a := ((Photon.small P/(Photon.small P-T) : ℝ):ℂ)
  have hh := (((h ht).add (h (Photon.fixed hp).2).neg).smul b).add
    ((((h ht).add (h (Photon.fixed hp).1).neg).smul a).neg)
  unfold differences
  simpa only [Ports.extra,sub_eq_add_neg,b,a] using hh

theorem full_pauli {C : Plate n r s} {R : ℝ → ℂ} (hp : Regulated P) (hs : Drive.Sound C)
    (h : Regular P T) (D : Ct)
    (hr : ∀ {u}, Photon.admits P u → PiecePauli P.m (read C P D u) (R u)) :
    PiecePauli P.m (full C P D T) (Photon.alpha P * Ports.extra P T R) := by
  refine congr_near ((diff_pauli hp h.spectral hr).smul (Photon.alpha P)) ?_
  filter_upwards [nearby hp] with u hu
  funext μ
  ext a b
  simp only [Matrix.smul_apply,differences,Matrix.sub_apply,smul_eq_mul,full,read,Matrix.of_apply]
  exact (C.integrate D _ _ _ hp h (hs.good D _ hp hu.1)).symm

theorem raw_pauli (hp : Physical P) (h : Regular P T) (D : Ct) (i : Fin 12) :
    PiecePauli P.m (full (bare i) P D T)
      (Photon.alpha P * (divisor P * Ports.extra P T (uBD P i P.mγ P.Λ))) := by
  rw [← extra_mul]
  exact full_pauli hp.toRegulated (Drive.raw i) h D fun ht => barePauli hp ht i D
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
