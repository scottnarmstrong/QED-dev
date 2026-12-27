/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFormsLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Mass decay and consistency of the two-mass kernel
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

theorem limit_le (ha : 4 ≤ a) (hb : 0 < b) :
    |limit a b| ≤ width / √a := by
  have ha' : 0 < a := by linarith
  refine le_of_tendsto (independent ha' hb tendsto_id tendsto_id).abs ?_
  filter_upwards [eventually_ge_atTop a] with x hx
  exact box_le ha le_rfl hx hb (ha'.trans_le hx)

theorem limit_le_both (ha : 4 ≤ a) (hb : 4 ≤ b) :
    |limit a b| ≤ min (width/√a) (width/√b) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  exact le_min (limit_le ha hb') (by rw [limit_swap ha' hb'];exact limit_le hb ha')

theorem oriented (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    pair (atom x a) (atom y b) = box a b x y := by
  rw [pair_atom hx ha hy hb,box,pair_atom ha hx hb hy]
  rw [reverse (diff_regular hx ha) (sqrt_pos.mpr hy) (sqrt_pos.mpr hb),
    Exchange.mirror hx ha hb hy,
    reverse (diff_regular hb hy) (sqrt_pos.mpr hx) (sqrt_pos.mpr ha),
    Exchange.mirror hb hy ha hx,neg_neg]
end
end QED.ChainPilot.Twin.Line
end
