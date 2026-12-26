/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityMomentum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All ten propagator denominators in the class and in photon coordinates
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

def twin (P : Params) (ε : ℝ) (v : CVec) :=
  (denC P.mγ ε v)⁻¹ * (denC P.Λ ε v)⁻¹

variable (i : Fin 12) (P : Params) (p p' : Vec) (x : E 2) (t : Ends) (ε : ℝ)

def denVal :=
  fermiDen i P p p' x ε * twin P ε (cv (x ((bare i).other 0).1)) *
    twin P ε (cv (x (bare i).j)) ^ 2

def indexD (j : Fin 6) (m : ℝ) :=
  (dnD (sqD (repBClass i) p p' (move i x) j) m ε)⁻¹

theorem index_eq (j : Fin 6) (m : ℝ) :
    indexD i p p' x ε j m = (denC m ε (cv (classLine i p p' j x)))⁻¹ := by
  simp only [indexD,dnD,sqD,denC,dotC_cv,classLine,ofReal_add,ofReal_pow]

theorem four :
    fermiDen i P p p' x ε =
      indexD i p p' x ε 0 P.m * indexD i p p' x ε 1 P.m *
      indexD i p p' x ε 2 P.m * indexD i p p' x ε 3 P.m := by
  have he (j : Fin 4) :
      indexD i p p' x ε (em j) P.m = (denC P.m ε (cv (fermi i p p' x j)))⁻¹ := by
    rw [index_eq,segment,fermi]
  simp only [fermiDen,← he,Fin.prod_univ_four]
  rfl

theorem twins (j : Fin 6) (k : Fin 2) (h : classLine i p p' j x = -x k) :
    twin P ε (cv (x k)) =
      indexD i p p' x ε j P.mγ * indexD i p p' x ε j P.Λ := by
  simp only [twin,index_eq,h,cv_neg,denC,Photon.dot_neg]

theorem ten :
    (∏ k, (lineDenom (unitMMatrix (repBClass i) (repBSlot i) ![1,1])
      (unitMMomenta (repBClass i) (repBSlot i) ![1,1] p p') (dkMasses P) ε k (move i x))⁻¹) =
      denVal i P p p' x ε := by
  rw [dkMasses,prod_lineDenom_unitM_two,denVal,four,
    twins i P p p' x ε _ _ (active _ _ _ _),twins i P p p' x ε _ _ (idle _ _ _ _)]
  unfold indexD
  rcases slotD_cases i with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
