/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFormsPair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Independent control of the two heavy photon endpoints
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
variable {D E F G : Form}

def box (a b x y : ℝ) := pair (atom a x) (atom b y)

theorem box_swap (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    box a b x y = box b a y x :=
  swap (D:=atom a x) (E:=atom b y) ⟨ha,hx⟩ ⟨hb,hy⟩

theorem box_step (a b x y t : ℝ) : box a b x y - box a b x t = box a t x y := by
  simp only [box,pair,value,Form.read,sub_sub_sub_cancel_right]

theorem box_le (h : 4 ≤ K) (ha : K ≤ a) (hx : K ≤ x) (hb : 0 < b) (hy : 0 < y) :
    |box a b x y| ≤ width / √K := by
  have hv : (atom a x).valid := ⟨by linarith,by linarith⟩
  have hw : (atom b y).valid := ⟨hb,hy⟩
  simpa only [box,Form.cost,mul_one,mul_one_div] using estimate hv hw (high h ha hx)

theorem box_gap (h : 4 ≤ K) (ha : 0 < a) (hb : 0 < b)
    (hx : K ≤ x) (hy : K ≤ y) (hs : K ≤ s) (ht : K ≤ t) :
    |box a b x y - box a b s t| ≤ 2*width / √K := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have hu : 0 < s := by linarith
  have hv : 0 < t := by linarith
  refine (abs_sub_le _ (box a b s y) _).trans ?_
  have h₁ : box a b x y - box a b s y = box s b x y := by
    rw [box_swap ha hb hp hq,box_swap ha hb hu hq,box_step,box_swap hb hu hq hp]
  rw [h₁,box_step,box_swap ha hv hu hq,two_mul,add_div]
  exact add_le_add (box_le h hs hx hb hq) (box_le h ht hy ha hu)

def net (a b : ℝ) (z : ℝ × ℝ) := box a b z.1 z.2
def limit (a b : ℝ) := limUnder atTop (net a b)
end
end QED.ChainPilot.Twin.Line
end
