/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarVolume
public import QED.ChainProof.SetANestLRoute
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transport a contour through an integer change of loop momenta
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Detour
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.TwoLoop.Routing QED.TwoLoop.Relabel
open QED.Graded QED.OrderNine QED.ChainProof.SetANest QED.PowerCounting.Frame
variable {L N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {P : Params} {D : Ct} {g : Grading κ}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec}

abbrev ZMat (L : ℕ) := Matrix (Fin L) (Fin L) ℤ

def point (b : Times L) (x : Loops L) := bent (fun _ => b) x
def path (b : Times L) (x : Loops L) (t : ℝ) : Loops L := fun i => Frame.axis (point b x i) t
def base (b : Times L) : Loops L := fun i => Fin.cons (b i) 0

def normal (r : Vec) : Vec := Fin.cons 0 (Fin.tail r)

def change (M : ZMat L) (r : Loops L) (x : Loops L) :=
  matrixAct Vec M x + fun i => normal (r i)

def head (M : ZMat L) (r : Loops L) (b : Times L) :=
  times (matrixAct Vec M (base b) + r)

theorem path_zero (b : Times L) (x : Loops L) (t : ℝ) (i : Fin L) :
    path b x t i 0 = (zeta.re + t * zeta.im) * x i 0 + b i := by
  simp [path,Frame.axis,point,bent,move,mk_zero,times]
  ring

theorem path_succ (b : Times L) (x : Loops L) (t : ℝ) (i : Fin L) (j : Fin 3) :
    path b x t i j.succ = x i j.succ := by
  fin_cases j <;> simp [path,Frame.axis,point,bent,move,spaces,Fin.tail]

theorem path_change (M : ZMat L) (r : Loops L) (b : Times L) (x : Loops L) (t : ℝ) :
    path (head M r b) (change M r x) t = matrixAct Vec M (path b x t) + r := by
  funext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [path_zero,head,times,change,matrixAct_apply,normal,base,Pi.add_apply,
      Finset.sum_apply,Pi.smul_apply,Fin.cons_zero,add_zero]
    simp only [zsmul_eq_mul]
    rw [← add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
    exact congrArg (· + _) (Finset.sum_congr rfl (fun _ _ => by ring))
  · simp only [path_succ,change,matrixAct_apply,normal,Pi.add_apply,
      Finset.sum_apply,Pi.smul_apply,Fin.cons_succ,Fin.tail]

theorem axis_lc (a : Row L) (v : Vec) (k : CLoops L) (t : ℝ) :
    Frame.axis (lc a v k) t = momentum a v (fun i => Frame.axis (k i) t) := by
  funext i
  simp [Frame.axis,lc,momentum,cv,Finset.sum_apply,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  rw [add_right_comm]
  refine congrArg (· + _) (congrArg (_ + ·) ?_)
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sliced_along (C : Contraction nf na κ) (M : ZMat (n C)) (r : Loops (n C))
    (b : Times (n C)) (x : Loops (n C)) (t : ℝ) :
    sliced (along po pi q C (fun _ => head M r b) (change M r x)) t =
      lineMomentum₂ C po pi q (matrixAct Vec M (path b x t) + r) := by
  rw [← path_change]
  funext i
  rw [sliced,along,axis_lc,momentum_eq]
  rfl
end
end QED.PowerCounting.Detour
end
