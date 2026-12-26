/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveResolvent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Group each internal vertex with its incoming electron propagator
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

open Growth (fee)

abbrev Paint (n : ℕ) := (Fin n → Id) × (Fin n → Id)

def spinA (t : Ends) (x : Paint n) : Fin (n+1) → Id := Fin.snoc x.1 t.1
def spinB (t : Ends) (x : Paint n) : Fin (n+1) → Id := Fin.cons t.2.1 x.2

variable (C : Plate n r s) (P : Params) (D : Ct) (t : Ends) (l : Fin r → Id) (x : Paint n)

def start : ℂ := node P D l t 0 (C.rule 0) (spinA t x 0) (spinB t x 0)

def segment (i : Fin n) : Factor (s+1) where
  u := C.row i
  N := fun k =>
    node P D l t k (C.rule i.succ) (spinA t x i.succ) (spinB t x i.succ) *
      ((1/I)*numC P.m k (x.2 i) (x.1 i))
  ms := [P.m]
  b := 1
  M := P.m
  d := fee (C.rule i.succ) + 1

theorem segment_apply (p' p : Vec) (ε : ℝ) (w : CLoops (s+1)) (i : Fin n) :
    let k := applyRow p' p w (C.row i)
    (segment C P D t l x i).eval p' p ε w =
      node P D l t k (C.rule i.succ) (spinA t x i.succ) (spinB t x i.succ) *
        ((1/I)*epC P.m ε k (x.2 i) (x.1 i)) := by
  simp only [Factor.eval,segment,one_mul,epC,dProdC,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,Matrix.smul_apply,smul_eq_mul]
  ring

theorem spin (h : C.rule 0 ≠ .kinetic) (p' p : Vec) (ε : ℝ) (w : CLoops (s+1)) :
    C.spin P D p' p t ε w l = ∑ x : Paint n, start C P D t l x *
      ∏ i, (segment C P D t l x i).eval p' p ε w := by
  rw [Plate.spin,← contract]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : node P D l t (cv p) (C.rule 0) = node P D l t 0 (C.rule 0) := by
    cases h' : C.rule 0
    · rfl
    · rfl
    · exact False.elim (h h')
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,segment_apply,Finset.prod_mul_distrib,he,
    start,spinA,spinB,mul_assoc,Matrix.of_apply]
  rfl

variable {P}

theorem segment_ok (hp : Regulated P) (i : Fin n) (h : supported (s+1) (C.row i)) :
    Factor.Valid P (segment C P D t l x i) := by
  refine ⟨one_pos,?_,?_,?_,
    (Growth.at_node P D l t _ _ _).mul ((Growth.num P.m _ _).scalar _)⟩
  · intro m hm
    simp only [segment,List.mem_singleton] at hm
    rw [hm]
    exact le_rfl
  · intro p' p hb
    have he : shift P C.expand.plain = fun _ => -delta P := by
      funext j
      simp [shift,bearing,show j.val < C.expand.plain.s from j.isLt]
    have hh := strong (H:=C.expand.plain) hp hb (a:=C.row i) h
    rw [he] at hh
    exact hh
  · change fee (C.rule i.succ) + 1 ≤ 2
    cases C.rule i.succ <;> simp [fee]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
