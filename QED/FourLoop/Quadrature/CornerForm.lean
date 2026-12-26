/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerPack
public import QED.FourLoop.Quadrature.CornerAccuracy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control bilinear expressions in the elementary functions
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

structure Row where
  coeff : List ℤ
  a : Atom
  b : Atom

abbrev Rows := List Row

def meaning (f : Atom → ℝ → ℝ) (x : ℝ) : Rows → ℝ
  | [] => 0
  | t::r => ev t.coeff x * (f t.a x * f t.b x) + meaning f x r

def cost : Rows → ℤ
  | [] => 0
  | t::r => Packed.mass t.coeff + cost r

def legal (m : ℕ) : Rows → Bool
  | [] => true
  | t::r => (allowed m t.a && allowed m t.b) && legal m r

def approx (a : Atom) := val (table a)

theorem propagated {m : ℕ} {r : Rows} (h : legal m r = true) {z : ℝ} (hz : z ∈ J) :
    |meaning source z r - meaning approx z r| ≤ (cost r:ℝ) * (63*tol*z^m) := by
  induction r with
  | nil => simp [meaning,cost]
  | cons t r ih =>
    simp only [legal,Bool.and_eq_true] at h
    rw [meaning,meaning,add_sub_add_comm,← mul_sub,cost,Int.cast_add,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih h.2))
    rw [abs_mul]
    exact mul_le_mul (evaluation t.coeff hz) (product_error h.1.1 h.1.2 hz) (abs_nonneg _)
      (by exact_mod_cast Packed.nonneg t.coeff)

open Packet

theorem Packet.Represents.congr {a : Packet} {f g : ℝ → ℝ} (hf : a.Represents f)
    (h : f = g) : a.Represents g := h ▸ hf

def packet : Rows → Packet
  | [] => ofList [0]
  | t::r => ((ofList t.coeff).mul ((ofList (table t.a)).mul (ofList (table t.b)))).add (packet r)

theorem contains (r : Rows) :
    (packet r).Represents (fun z => (D:ℝ)^2 * meaning approx z r) := by
  induction r with
  | nil => simpa [packet,meaning] using num 0
  | cons t r ih =>
    have h := ((literal t.coeff).prod
      ((literal (table t.a)).prod (literal (table t.b)))).sum ih
    rw [packet]
    refine h.congr ?_
    funext z
    rw [meaning,approx,approx,val,val]
    have := Dpos
    field_simp


def residue (r : Rows) (q p s : List ℤ) :=
  (packet r).add (((ofList [-1]).mul (ofList q)).mul
    (((ofList [D]).mul (ofList p)).add ((ofList [lg]).mul (ofList s))))

theorem residue_rep (r : Rows) (q p s : List ℤ) :
    (residue r q p s).Represents (fun z => (D:ℝ)^2 *
      (meaning approx z r - ev q z * (val p z + c*val s z))) := by
  have h := (contains r).sum (((num (-1)).prod (literal q)).prod
    (((num D).prod (literal p)).sum ((num lg).prod (literal s))))
  rw [residue]
  refine h.congr ?_
  funext z
  rw [c,val,val]
  push_cast
  have := Dpos
  field_simp
  ring

end
end QFT.Corner
end
