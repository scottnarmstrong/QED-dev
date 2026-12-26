/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerBase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the nine quadrature pieces to one absolutely convergent integral
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

variable {a b : Panels} {f g : ℝ → ℝ}

def valueOf (f g : ℝ → ℝ) :=
  ((area (rp f g false true) + area (rp f g true false) + area (rp f g true true)) -
    (area (sp f g false false) + area (sp f g false true) + area (sp f g true false) +
      area (sp f g true true))) + (area (tp f g) + area (tp g f))

def density (f g : ℝ → ℝ) (z : ℝ × ℝ) := plusKernel f g z - prodKernel f g z

theorem rp_tile (f g : ℝ → ℝ) (i j : Bool) : tile (plusKernel f g) i j = rp f g i j := by
  funext z
  simp only [tile,plusKernel,rp,R,chart_turn]
  rw [← add_div,div_div_eq_mul_div,←div_div]
  ring

theorem sp_tile (f g : ℝ → ℝ) (i j : Bool) : tile (prodKernel f g) i j = sp f g i j := by
  funext z
  simp only [tile,prodKernel,sp,S,chart_turn]
  rw [show 1+turn i z.1/2*(turn j z.2/2)=(4+turn i z.1*turn j z.2)/4 by ring,
    div_div_eq_mul_div,←div_div]
  ring

theorem coupled (ha : Covers a f) (hb : Covers b g) :
    Has square (density f g) (valueOf f g) := by
  have hr := tiles (plus_meas ha.meas hb.meas) (base ha hb)
    (by rw [rp_tile]; exact (r_bill ha hb (Or.inr rfl)).exactValue)
    (by rw [rp_tile]; exact (r_bill ha hb (Or.inl rfl)).exactValue)
    (by rw [rp_tile]; exact (r_bill ha hb (Or.inl rfl)).exactValue)
  have hs (i j : Bool) : Has square (tile (prodKernel f g) i j) (area (sp f g i j)) := by
    rw [sp_tile]
    exact (s_bill ha hb i j).exactValue
  have ht := tiles (prod_meas ha.meas hb.meas) (hs false false) (hs false true)
    (hs true false) (hs true true)
  exact (hr.sub ht).eq (fun _ => rfl) (by unfold valueOf;ring)

end
end QFT.Corner
end
