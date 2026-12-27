/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two classes of finite samples as the photon cutoffs move
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Axes
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Difference (Range)
open Nodes (Step approx triple coeff left right center)
abbrev Point := ℝ × ℝ
abbrev Track := Point → Form
abbrev axes : Filter Point := 𝓝[>] (0:ℝ) ×ˢ atTop
variable {D E F G : Track} {f g : Point → ℝ} {l r h : ℝ}

def far (T k : ℝ) (z : Point) := atom (k*z.2) T
def near (T k : ℝ) (z : Point) := (atom (k*z.1) T).scale z.1

theorem small_tends : Tendsto (fun z : Point => z.1) axes (𝓝 0) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem large_tends : Tendsto (fun z : Point => z.2) axes atTop := tendsto_snd

theorem tilt (hl : 1 ≤ l) : Tendsto (fun z : Point => l*z.2) axes atTop :=
  large_tends.const_mul_atTop (zero_lt_one.trans_le hl)

theorem range : ∀ᶠ z in axes, Range z.1 z.2 := by
  have hp : ∀ᶠ z in axes, 0 < z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [hp,small_tends.eventually (ge_mem_nhds zero_lt_one),
    large_tends.eventually (eventually_ge_atTop 4)] with z hp ha hb
  exact ⟨hp,ha,hb⟩

def Valid (D : Track) := ∀ᶠ z in axes, (D z).valid

theorem far_valid (ht : 4 ≤ T) (hl : 1 ≤ l) : Valid (far T l) := by
  filter_upwards [range] with z h
  exact ⟨mul_pos (zero_lt_one.trans_le hl) h.upper,by linarith⟩

theorem near_valid (ht : 4 ≤ T) (hl : 1 ≤ l) : Valid (near T l) := by
  filter_upwards [range] with z h
  exact ⟨mul_pos (zero_lt_one.trans_le hl) h.pos,by linarith⟩

theorem far_small (d : Range A B) (ht : 4 ≤ T) (hl : 1 ≤ l) :
    Small 2 (far T l (A,B)).line := by
  have hp : 4 ≤ l*B := d.high.trans (le_mul_of_one_le_left d.upper.le hl)
  refine (high le_rfl hp ht).weaken ?_
  rw [root_four];norm_num

theorem near_small (d : Range A B) (ht : 4 ≤ T) (hl : 1 ≤ l) :
    Small 2 (near T l (A,B)).line := by
  have hp := le_mul_of_one_le_left d.pos.le hl
  have hq : A ≤ T := by linarith [d.low]
  refine ((low d.pos d.low hp hq).smul
    (diff_regular (d.pos.trans_le hp) (d.pos.trans_le hq)) A).weaken ?_
  rw [abs_of_pos d.pos,mul_div_cancel₀ _ d.pos.ne']
end
end QED.ChainPilot.Twin.Line.Axes
end
