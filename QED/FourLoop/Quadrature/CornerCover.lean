/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerBill
public import QED.FourLoop.Quadrature.CornerMeas
public import QED.FourLoop.Quadrature.CornerNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local absolute convergence and error on the nonsingular panels
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def turn (b : Bool) (z : ℝ) := if b then 2-z else z
def Panels.get (p : Panels) (b : Bool) := if b then p.high else p.low

structure Covers (a : Panels) (f : ℝ → ℝ) : Prop where
  fit : a.fits
  meas : Measurable f
  control : ∀ i : Bool, Controls (a.get i) (fun z => f (chart i z))

theorem turn_range (i : Bool) {z : ℝ} (hz : z ∈ J) :
    0 ≤ turn i z ∧ turn i z ≤ 2 := by
  cases i <;> simp only [turn,ite_true,Bool.false_eq_true,ite_false] <;>
    constructor <;> linarith [hz.1,hz.2]

theorem turn_meas (i : Bool) : Measurable (turn i) := by
  unfold turn
  cases i <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> fun_prop

theorem chart_turn (i : Bool) (z : ℝ) : chart i z = turn i z/2 := by
  cases i <;> simp [chart,turn]
  ring

def rp (f g : ℝ → ℝ) (i j : Bool) (z : ℝ × ℝ) :=
  f (chart i z.1) * g (chart j z.2) * R (turn i z.1 + turn j z.2)
def rq (a b : Panels) (i j : Bool) (z : ℝ × ℝ) :=
  (a.get i).eval z.1 * (b.get j).eval z.2 * Rq (turn i z.1 + turn j z.2)
def sp (f g : ℝ → ℝ) (i j : Bool) (z : ℝ × ℝ) :=
  f (chart i z.1) * g (chart j z.2) * S (turn i z.1) (turn j z.2)
def sqp (a b : Panels) (i j : Bool) (z : ℝ × ℝ) :=
  (a.get i).eval z.1 * (b.get j).eval z.2 * Sq (turn i z.1) (turn j z.2)
def regCost := (33*fee/2+256*(fee/30))*(2*2)
def smoothCost := (33*fee/2+256*(fee/100))*(2*2)

variable {a b : Panels} {f g : ℝ → ℝ}

theorem r_bill (ha : Covers a f) (hb : Covers b g)
    {i j : Bool} (hij : i = true ∨ j = true) :
    Bill (rp f g i j) (rq a b i j) (area (rp f g i j)) regCost := by
  have hm : Measurable (rp f g i j) := by
    have hf := ha.meas.comp (chart_meas i)
    have hg := hb.meas.comp (chart_meas j)
    exact ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul
      (measurable_const.div (measurable_const.mul
        (((turn_meas i).comp measurable_fst).add ((turn_meas j).comp measurable_snd))))
  apply Bill.make (c:=33*fee/2+256*(fee/30)) hm (W_integral.prod W_integral)
  intro z hz ht
  have h₁ := turn_range i hz
  have h₂ := turn_range j ht
  have hl : 1 ≤ turn i z.1 + turn j z.2 := by
    rcases hij with rfl|rfl
    · rw [show turn true z.1 = 2-z.1 from rfl];linarith [hz.2]
    · rw [show turn true z.2 = 2-z.2 from rfl];linarith [ht.2]
  have hk := r_error hl (by linarith)
  exact ⟨kernel_magnitude (ha.control i) (hb.control j) hz ht hk.1,
    kernel_cost (ha.control i) (hb.control j) hz ht hk⟩

theorem s_bill (ha : Covers a f) (hb : Covers b g) (i j : Bool) :
    Bill (sp f g i j) (sqp a b i j) (area (sp f g i j)) smoothCost := by
  have hm : Measurable (sp f g i j) := by
    have hf := ha.meas.comp (chart_meas i)
    have hg := hb.meas.comp (chart_meas j)
    have hx : Measurable (fun z : ℝ × ℝ => turn i z.1) := (turn_meas i).comp measurable_fst
    have hy : Measurable (fun z : ℝ × ℝ => turn j z.2) := (turn_meas j).comp measurable_snd
    exact ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul
      (hx.div (measurable_const.mul (measurable_const.add (hx.mul hy))))
  apply Bill.make (c:=33*fee/2+256*(fee/100)) hm (W_integral.prod W_integral)
  intro z hz ht
  have h₁ := turn_range i hz
  have h₂ := turn_range j ht
  have hk := s_error h₁.1 h₁.2 h₂.1 h₂.2
  exact ⟨kernel_magnitude (ha.control i) (hb.control j) hz ht hk.1,
    kernel_cost (ha.control i) (hb.control j) hz ht hk⟩

end
end QFT.Corner
end
