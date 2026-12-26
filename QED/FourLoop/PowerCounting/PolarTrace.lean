/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic spin sums for a closed word of any positive length
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof

def readOr (a : Fin l → Idx) (j : Idx) (i : ℕ) :=
  if h : i < l then a ⟨i,h⟩ else j

theorem readOr_zero (a : Fin l → Idx) (j b : Idx) :
    readOr (l:=l+1) (Fin.cons b a) j 0 = b := by simp [readOr]

theorem readOr_succ (a : Fin l → Idx) (j b : Idx) (k : ℕ) :
    readOr (l:=l+1) (Fin.cons b a) j (k+1) = readOr a j k := by
  unfold readOr
  by_cases h : k < l
  · rw [dite_eq_left (Nat.succ_lt_succ h),dite_eq_left h]
    exact Fin.cons_succ (α:=fun _ => Idx) b a ⟨k,h⟩
  simp [h]

theorem wrap (a : Fin (l+1) → Idx) (i : Fin (l+1)) :
    a (advance i) = readOr a (a 0) (i.val+1) := by
  unfold advance readOr
  split <;> rfl

variable (M : Step t G → Mat)

def along (w : Word t G) (a : Fin w.length → Idx) (j : Idx) :=
  ∏ i, M (w.get i) (a i) (readOr a j (i.val+1))

theorem along_cons (u : Step t G) (w : Word t G) (a : Fin w.length → Idx) (j b : Idx) :
    along M (u::w) (Fin.cons b a) j =
      M u b (readOr a j 0) * along M w a j := by
  unfold along
  erw [Fin.prod_univ_succ]
  simp only [List.get_cons_zero,Fin.cons_zero,Fin.val_zero,readOr_succ,
    Fin.cons_succ,Fin.val_succ]
  rfl

theorem path (w : Word t G) (A : Mat) (i j : Idx) :
    (A * (w.map M).prod) i j =
    ∑ a, A i (readOr a j 0) * along M w a j := by
  induction w generalizing A with
  | nil => simp [along,readOr]
  | cons u w ih =>
    erw [List.map_cons,List.prod_cons,← Matrix.mul_assoc,ih,
      ← (Fin.consEquiv (n:=w.length) (fun _ => Idx)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    change _ = A i (readOr (l:=w.length+1) (Fin.cons b a) j 0) *
      along M (u::w) (Fin.cons b a) j
    rw [readOr_zero,along_cons,mul_assoc]

theorem cycle_trace (w : Word t G) (hl : 0 < w.length) :
    (∑ a : Fin w.length → Idx, ∏ i, M (w.get i) (a i) (a (advance i))) =
      (w.map M).prod.trace := by
  cases w with
  | nil => exact False.elim (Nat.lt_irrefl _ hl)
  | cons u w =>
    erw [List.map_cons,List.prod_cons,Matrix.trace,
      ← (Fin.consEquiv (n:=w.length) (fun _ => Idx)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply,path]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc (f : Fin (u::w).length → Idx) :
        (∏ i, M ((u::w).get i) (f i) (f (advance i))) = along M (u::w) f (f 0) :=
      Finset.prod_congr rfl fun i _ => congrArg (M _ _) (wrap f i)
    exact (hc (Fin.cons j a)).trans (along_cons M u w a j j)

end
end QED.PowerCounting.Polarization
end
