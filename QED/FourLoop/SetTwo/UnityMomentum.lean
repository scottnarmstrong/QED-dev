/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityGamma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two momentum insertions in the same basis, including the metric signs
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

variable (i : Fin 12) (P : Params) (p p' : Vec) (x : E 2) (t : Ends)

def pairK (i : Fin 12) (x : E 2) (l : Fin 4 → Id) :=
  cov (cv (x (bare i).j)) (l (bare i).a) * cov (cv (x (bare i).j)) (l (bare i).b)

def numK := cost P * ∑ l, pairK i x l * pairS i P l * spineVal i P p p' x t l

theorem low (v : Vec) (a : Id) : lowD v a = cov (cv v) a := by
  rw [lowD,ofReal_mul]
  rfl

theorem longitudinal :
    ClassLimit.twoLoopNorm * ((I * P.e)^5 * (1/I)^4) *
      kChainD (repBClass i) P (repBSlot i) (Fin.rev (skE i)) (ctEndA i 0) (ctEndB i 0)
        (Fin.rev (skR i)) (Fin.rev (skT i)) p p' t.2.2 t.1 t.2.1 (move i x) = numK i P p p' x t := by
  rw [kChainD,numK,cost]
  congr 1
  simp only [mul_assoc]
  rw [probe]
  obtain ⟨e,f,g,h⟩ := locations i
  simp only [e,f,g,h,paint_at,sameChain,pairK,pairS,elem,lowD_neg]
  simp only [low]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pvEta_symm]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
