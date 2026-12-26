/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveSpans
public import QED.ChainProof.SetCMainBKKLink
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Six unimodular changes from the bare photon variables to the class variables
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

def shift : Class5 → Matrix (Fin 2) (Fin 2) ℤ
  | .L => !![1,1;1,0]
  | .Cp | .Sp => !![1,1;0,-1]
  | .Sm => !![1,0;0,-1]
  | _ => !![1,1;0,1]

theorem det (c : Class5) : IsUnit (shift c).det := by
  rw [Int.isUnit_iff]
  cases c <;> simp [shift,Matrix.det_fin_two]

def move (i : Fin 12) (x : E 2) : E 2 :=
  fun j => ∑ l, shift (repBClass i) j l • x l

def classLine (i : Fin 12) (p p' : Vec) (j : Fin 6) (x : E 2) : Vec :=
  lineMomentum (castLoopMatrix (class5LoopMatrix (repBClass i)))
    (extMomenta (repBClass i) p p') j (move i x)

def pack (a : Linear 2) : Fin 4 → ℤ :=
  ![a (.inl 0),a (.inl 1),a (.inr false)+a (.inr true),a (.inr true)]

theorem interpret (p' p : Vec) (x : E 2) (a : Linear 2) :
    mvReal x p (p'-p) (pack a) = realize p' p x a := by
  funext j
  simp only [mvReal,pack,realize,ZeroHom.coe_mk,AddMonoidHom.coe_mk,Fin.sum_univ_two,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,smul_eq_mul,Int.cast_add]
  simp only [zsmul_eq_mul]
  ring

def enc (i : Fin 12) := classVecD (repBClass i) (shift (repBClass i)) 0

theorem class_eq (i : Fin 12) (p p' : Vec) (j : Fin 6) (x : E 2) :
    classLine i p p' j x = mvReal x p (p'-p) (enc i j) := by
  rw [enc,← lineMomentum_chgD]
  have h : chgD (shift (repBClass i)) 0 p (p'-p) x = move i x := by
    funext j
    simp [chgD,Unity.move]
  rw [h]
  rfl

def em (j : Fin 4) : Fin 6 := Fin.castLE (by decide) j

theorem electron_test : ∀ i j, enc i (em j) = pack ((bare i).row j) := by decide +kernel

theorem photon_test : ∀ i,
    enc i (pvLines (repBSlot i)) = pack (-basis (.inl (bare i).j)) ∧
    enc i (pvLines (oSlotD i)) = pack (-basis (.inl ((bare i).other 0).1)) := by decide +kernel

theorem segment (i : Fin 12) (p p' : Vec) (x : E 2) (j : Fin 4) :
    classLine i p p' (em j) x = realize p' p x ((bare i).row j) := by
  rw [class_eq,electron_test,interpret]

theorem real_basis {L : ℕ} (p' p : Vec) (x : E L) (j : Fin L) :
    realize p' p x (basis (.inl j)) = x j := by simp [realize,basis]

theorem active (i : Fin 12) (p p' : Vec) (x : E 2) :
    classLine i p p' (pvLines (repBSlot i)) x = -x (bare i).j := by
  rw [class_eq,(photon_test i).1,interpret,map_neg,real_basis]

theorem idle (i : Fin 12) (p p' : Vec) (x : E 2) :
    classLine i p p' (pvLines (oSlotD i)) x = -x ((bare i).other 0).1 := by
  rw [class_eq,(photon_test i).2,interpret,map_neg,real_basis]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
