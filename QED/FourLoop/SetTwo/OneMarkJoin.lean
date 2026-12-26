/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Contract the two adjoining propagators and normalize the one-mark response
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}

theorem alpha_ne (hp : Regulated P) : Photon.alpha P ≠ 0 := by
  exact ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hp.he) (by positivity))

def weight (P : Params) (f : ℂ → ℂ) (k : CVec) := f (dotC k k) / Photon.alpha P

theorem factor (hp : Regulated P) (f : ℂ → ℂ) (k : CVec) (a : Duo) :
    link f k a = Photon.plain P k a * weight P f k := by
  unfold link Photon.plain weight
  have := alpha_ne hp
  field_simp

variable (C : Plate n r s) (o : Fin s ⊕ Fin 2 ≃ Fin (s+2))

theorem joined (P : Params) (p' p : Vec) (x : E (s+1)) (l : Fin r → Id)
    (d : Fin 1 → Duo) :
    let w := mainLine P (s+1) x
    let X := light P 0 (w C.j)
    linkVal P p' p (expand C o) x (l,d) = C.spectators P 0 w l *
      (X (l C.a) (d 0).1 * X (d 0).2 (l C.b)) := by
  intro w X
  unfold linkVal expand
  rw [← o.prod_comp,Fintype.prod_sum_type,Fin.prod_univ_two]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Plate.photon_row,connect]
  rfl

theorem join (hp : Regulated P) (f : ℂ → ℂ) (p' p : Vec) (x : E (s+1)) (l : Fin r → Id) :
    let w := mainLine P (s+1) x
    (∑ d, linkVal P p' p (expand C o) x (l,d) *
      ∏ i, link f (mark P (expand C o).plain p' p x i) (d i)) =
      C.spectators P 0 w l * (singly P 0 (w C.j) (l C.a) (l C.b) * weight P f (w C.j)) := by
  intro w
  have he (i : Fin 1) : mark P (expand C o).plain p' p x i = w C.j :=
    Photon.feed_eq (S:=expand C o) (j:=C.j) P p' p x i rfl
  rw [← once_eq,once,← (Equiv.funUnique (Fin 1) Duo).symm.sum_comp,Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [joined,Fin.prod_univ_one,he,factor hp]
  simp only [mul_assoc]
  rfl

def test (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (f : ℂ → ℂ) (x : E (s+1)) :=
  let w := mainLine P (s+1) x
  C.first P D p' p t 0 w * weight P f (w C.j)

theorem compress (hp : Regulated P) (D : Ct) (p' p : Vec) (t : Ends) (f : ℂ → ℂ) :
    body P D p' p t (expand C o) (link f) = test C P D p' p t f := by
  funext x
  simp only [test,Plate.first]
  rw [separate_body P D p' p t (expand C o) (link f) x,mul_assoc,Finset.sum_mul]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ => ?_)
  erw [join C o hp f p' p x l]
  simp only [mul_assoc]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
