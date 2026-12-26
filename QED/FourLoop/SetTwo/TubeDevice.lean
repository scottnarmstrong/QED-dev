/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeBead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Individual substitutions for both photon counterterms and the one-loop bubble
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}

open QED.PowerCounting.Frame (Continues)
variable {k : CVec}

def spaceOf (k : CVec) : Space := fun i => (k i.succ).re

def oneLoop (P : Params) (D : Ct) : Device
  | .tree g _,k,a => localCT P D g k a
  | .bubble,k,a => totalAt P 0 (spaceOf (-k)) a ((-k) 0)
  | A,k,a => zeta^A.d * ∫ x, bead P D A k a x

theorem space_mk (z : ℂ) (y : Space) : spaceOf (mk z y) = y := by
  funext i
  simp [spaceOf,QED.ChainProof.RepsIntBB.mk]

theorem one_eq (P : Params) (D : Ct) (z : ℂ) (y : Space) (a : Duo) :
    oneLoop P D .bubble (-(mk z y)) a = totalAt P 0 y a z := by
  rw [oneLoop,neg_neg,space_mk,mk_zero]

theorem local_equal (P : Params) (D : Ct) (g : ℕ) (j : Fin 2)
    (k : CVec) (a : Duo) (x : E 0) :
    bead P D (.tree g j) k a x = localCT P D g k a := by
  have h : Allowed P (.tree g j) k (zero 0 x) := ⟨fun i => i.elim0,fun i => i.elim0⟩
  refine ((Continues.const I).mul (lift_inner h D a)).unique (ct_lift P D k g a) fun z => ?_
  rw [Mixed.tree_eq,← mul_assoc,mul_one_div_cancel I_ne_zero,one_mul]
  rfl

theorem tree (P : Params) (D : Ct) (k : CVec) (g : ℕ) (j : Fin 2) :
    Good P D (oneLoop P D) (.tree g j) k := by
  intro a
  change Integrable (bead P D (.tree g j) k a : E 0 → ℂ) ∧
    zeta^0 * (∫ y : E 0, bead P D (.tree g j) k a y) = localCT P D g k a
  rw [funext (local_equal P D g j k a)]
  rw [volume_pi,Measure.pi_of_empty (x:=Fin.elim0),integral_dirac,pow_zero,one_mul]
  exact ⟨integrable_const _,rfl⟩

theorem bubble (hp : Regulated P) (D : Ct) (y : Space) (hz : z ∈ strip P.m) :
    Good P D (oneLoop P D) .bubble (-(mk z y)) := by
  intro a
  have h (x : E 1) : bead P D .bubble (-(mk z y)) a x = data P 0 y a z (x 0) := by
    have he : zero 1 x = fun _ => turn 0 (x 0) := by
      funext i
      fin_cases i
      rfl
    unfold bead
    change I * insert P D .bubble _ (zero 1 x) a = _
    rw [he]
    exact insertion (shifted hp le_rfl _ hz y) (origin hp le_rfl _) D a
  have hi := integrable hp le_rfl y a hz
  have hv := volume_preserving_funUnique (Fin 1) Vec
  rw [funext h,one_eq]
  refine ⟨(hv.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  change zeta^1 * _ = _
  rw [pow_one,totalAt,← hv.integral_comp' (data P 0 y a z)]
  rfl
end
end QED.ChainPilot.Marked.Coil.Tube
end
