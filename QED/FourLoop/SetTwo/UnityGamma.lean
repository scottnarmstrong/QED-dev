/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityElectron
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Put the metric part of the class numerator in the bare port basis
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

def cost (P : Params) :=
  ClassLimit.twoLoopNorm * ((I * P.e)^5 * (1/I)^4)

def pairG (i : Fin 12) (P : Params) (l : Fin 4 → Id) :=
  pvEta P (l (bare i).a) (l (bare i).b)

def pairS (i : Fin 12) (P : Params) (l : Fin 4 → Id) :=
  pvEta P (l ((bare i).other 0).2.1) (l ((bare i).other 0).2.2)

def numG := cost P * ∑ l, pairG i P l * pairS i P l * spineVal i P p p' x t l

theorem elem :
    elemMom (repBClass i) (repBSlot i) p p' (move i x) = -x (bare i).j :=
  active i p p' x

theorem square :
    elemSq (repBClass i) (repBSlot i) p p' (move i x) =
      dotC (cv (x (bare i).j)) (cv (x (bare i).j)) := by
  rw [elemSq,← dotC_cv,elem,cv_neg,Photon.dot_neg]

theorem sameChain (l : Fin 4 → Id) :
    openChain (fun u => gamma (paint i t.2.2 l u))
      (fun j => electronNumerator P.m (lineMomentum (castLoopMatrix
        (class5LoopMatrix (repBClass i))) (extMomenta (repBClass i) p p')
          (Fin.castLE (by decide) j) (move i x))) t.1 t.2.1 = spineVal i P p p' x t l := by
  change openChain _ (fun j => electronNumerator P.m (classLine i p p' (em j) x)) _ _ = _
  simp only [segment]
  rfl

theorem metric :
    unitNum (repBClass i) P p p' t.2.2 t.1 t.2.1 (move i x) = numG i P p p' x t := by
  obtain ⟨h₀,hp⟩ := chainPermD_repD i 0
  rw [unitNum,classNumeratorE_chainD (repBClass_mem i),
    chainNum_apply_pairsD _ _ _ _ _ _ h₀ hp]
  unfold numG cost

  simp only [mul_assoc]
  rw [probe]
  obtain ⟨e,f,g,h⟩ := locations i
  simp only [e,f,g,h,paint_at,sameChain,pairG,pairS]
  simp only [pvEta_symm P]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
