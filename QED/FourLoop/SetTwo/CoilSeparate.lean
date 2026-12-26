/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilVolume
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Auxiliary loop variables appear only inside their own polarization
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}

variable (s : Function.Bijective (branches H))

def w (P : Params) (H : Host) (x : E H.l) := point (shift P H) x

def zero (L : ℕ) (x : E L) := point 0 x

theorem inner_loop (P : Params) (h : Tidy H) (y : Bundle H) (i : Fin H.r) :
    pickLoop H (w P H (scatter s y)) i = zero _ (y.2 i) := by
  funext j
  have hj : bearing H.s (H.localLoop i j) = 0 := ite_eq_right (not_lt.mpr (h.2.2.2.2 i j))
  simp only [pickLoop,Function.comp_apply,w,zero,point,bent,PowerCounting.move,times,spaces,side,
    shift,hj,Int.cast_zero,neg_zero,zero_mul,Pi.zero_apply]

theorem at_host (P : Params) (h : Tidy H) (y : Bundle H) (i : Fin H.s) :
    w P H (scatter s y) (H.mainLoop i) = point (fun _ => -delta P) y.1 i := by
  have hj : bearing H.s (H.mainLoop i) = 1 := ite_eq_left (h.2.2.2.1 i)
  simp only [w,point,bent,PowerCounting.move,times,spaces,main,shift,hj,Int.cast_one,neg_mul,one_mul]

def onMain (H : Host) (p' p : Vec) (x : CLoops H.s) (a : Linear H.l) :=
  (∑ i, a (.inl (H.mainLoop i)) • x i) + (a (.inr false) • cv p + a (.inr true) • cv p')

theorem reduce_row (P : Params) (h : Tidy H) (p' p : Vec) (y : Bundle H)
    {a : Linear H.l} (ha : outerRow H a) :
    applyRow p' p (w P H (scatter s y)) a =
      onMain H p' p (point (fun _ => -delta P) y.1) a := by
  let e := Equiv.ofBijective _ s
  change (∑ i, a (.inl i) • w P H (scatter s y) i) + _ = _
  rw [← e.sum_comp (fun i => a (.inl i) • w P H (scatter s y) i),
    Fintype.sum_sum_type,Fintype.sum_sigma]
  unfold outerRow at ha
  simp only [e,Equiv.ofBijective_apply,branches,ha,zero_smul,Finset.sum_const_zero,add_zero]
  simp only [at_host s P h,onMain]
end
end QED.ChainPilot.Marked.Coil
end
