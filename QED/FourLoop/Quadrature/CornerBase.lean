/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerCover
public import QED.FourLoop.Quadrature.CornerTriangle
public import QED.FourLoop.Quadrature.CornerDuffy
public import QED.FourLoop.Quadrature.CornerTile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute convergence on the singular tile
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def tp (f g : ℝ → ℝ) (z : ℝ × ℝ) :=
  f (chart false z.1) * g (chart false (z.1*z.2)) * T z.2

def triCost := (33*fee/2+256*(fee/100))*(5*2)

variable {a b : Panels} {f g : ℝ → ℝ}

theorem t_bill (ha : Covers a f) (hb : Covers b g) :
    Bill (tp f g) (corner a.low b.low Tq) (area (tp f g)) triCost := by
  have hm : Measurable (tp f g) := by
    have hf := ha.meas.comp (chart_meas false)
    have hg := hb.meas.comp (chart_meas false)
    exact ((hf.comp measurable_fst).mul (hg.comp (measurable_fst.mul measurable_snd))).mul
      (measurable_const.div (measurable_const.mul (measurable_const.add measurable_snd)))
  apply Bill.make (c:=33*fee/2+256*(fee/100)) hm (W2_integral.prod W_integral)
  intro z hz ht
  have hv := prod_mem hz ht
  have hk := t_error ht
  have hw := corner_weight hz ht
  have h₁ := kernel_magnitude (ha.control false) (hb.control false) hz hv hk.1
  have h₂ := kernel_cost (ha.control false) (hb.control false) hz hv hk
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hw (by norm_num)),
    h₂.trans (mul_le_mul_of_nonneg_left hw (by norm_num [fee]))⟩

def plusKernel (f g : ℝ → ℝ) (z : ℝ × ℝ) := f z.1 * g z.2 * (1/(z.1+z.2))
def prodKernel (f g : ℝ → ℝ) (z : ℝ × ℝ) := f z.1 * g z.2 * (z.1/(1+z.1*z.2))

theorem plus_meas (hf : Measurable f) (hg : Measurable g) : Measurable (plusKernel f g) := by
  unfold plusKernel
  fun_prop

theorem prod_meas (hf : Measurable f) (hg : Measurable g) : Measurable (prodKernel f g) := by
  unfold prodKernel
  fun_prop

theorem base (ha : Covers a f) (hb : Covers b g) :
    Has square (tile (plusKernel f g) false false) (area (tp f g) + area (tp g f)) := by
  have hm : Measurable (tile (plusKernel f g) false false) := by
    have h := plus_meas ha.meas hb.meas
    have hc := chart_meas false
    exact (h.comp ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd))).div_const _
  apply both_triangles hm (t_bill ha hb).exactValue (t_bill hb ha).exactValue
  · intro r hr t ht
    have h₁ := hr.1
    have h₂ := ht.1
    simp only [tile,plusKernel,tp,T,chart,Bool.false_eq_true,ite_false]
    rw [show r/2+r*t/2=r*(1+t)/2 by ring]
    field_simp
    ring
  · intro r hr t ht
    have h₁ := hr.1
    have h₂ := ht.1
    simp only [tile,plusKernel,tp,T,chart,Bool.false_eq_true,ite_false]
    rw [show r*t/2+r/2=r*(1+t)/2 by ring]
    field_simp
    ring

end
end QFT.Corner
end
