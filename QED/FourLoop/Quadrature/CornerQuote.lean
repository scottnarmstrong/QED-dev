/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerCombine
public import QED.FourLoop.Quadrature.CornerRect
public import QED.FourLoop.Quadrature.CornerProduct
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrate the three kernel polynomials and keep the common denominator
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

variable {a b : Panels} {f g : ℝ → ℝ}

def quoted (a b : Panels) (z : ℝ × ℝ) :=
  ((rq a b false true z + rq a b true false z + rq a b true true z) -
    (sqp a b false false z + sqp a b false true z + sqp a b true false z +
      sqp a b true true z)) + (corner a.low b.low Tq z + corner b.low a.low Tq z)

def totalCost := (regCost+regCost+regCost +
    (smoothCost+smoothCost+smoothCost+smoothCost)) + (triCost+triCost)

theorem quoted_error (ha : Covers a f) (hb : Covers b g)
    {v : ℝ} (hv : Has square (quoted a b) v) : |valueOf f g-v| ≤ totalCost := by
  have hr := ((r_bill ha hb (i:=false) (Or.inr rfl)).add
    (r_bill ha hb (j:=false) (Or.inl rfl))).add (r_bill ha hb (j:=true) (Or.inl rfl))
  have hs := (((s_bill ha hb false false).add (s_bill ha hb false true)).add
    (s_bill ha hb true false)).add (s_bill ha hb true true)
  have ht := (t_bill ha hb).add (t_bill hb ha)
  exact ((hr.sub hs).add ht).bound hv

theorem combine_rat (x y z w u : ℝ) (m : ℕ) :
    x/u^2/5^m - y/u^2/(2*8^m) + (z/u^2/(2*2^m) + w/u^2/(2*2^m)) =
    (x*(2*8^m)-y*5^m+(z+w)*20^m)/(2*40^m*u^2) := by
  rw [show (40:ℝ)=5*8 by norm_num,mul_pow,show (20:ℝ)=5*4 by norm_num,mul_pow,
    show (8:ℝ)=4*2 by norm_num,mul_pow]
  simp only [div_eq_mul_inv,mul_inv]
  have h := pow_ne_zero m (by norm_num : (4:ℝ) ≠ 0)
  have h' := pow_ne_zero m (by norm_num : (5:ℝ) ≠ 0)
  have h'' := pow_ne_zero m (by norm_num : (2:ℝ) ≠ 0)
  field_simp

theorem quoted_integral (ha : a.fits) (hb : b.fits) :
    Has square (quoted a b) ((mix a b 159:ℝ)/scale 159) := by
  have hr := (rect_integral ha hb (p:=reg 159)
    ((geo_length _ _ _ _).trans (by decide))).div (5^159)
  have hs := (all_integral ha hb (p:=smooth 159)
    ((geo_length _ _ _ _).trans (by decide))).div (2*8^159)
  have ht := (tri_integral ha.1 hb.1 (p:=unit 159)
    ((geo_length _ _ _ _).trans (by decide))).div (2*2^159)
  have hv := (tri_integral hb.1 ha.1 (p:=unit 159)
    ((geo_length _ _ _ _).trans (by decide))).div (2*2^159)
  refine ((hr.sub hs).add (ht.add hv)).eq (fun z => ?_) ?_
  · simp only [quoted,rq,sqp,corner,Tq,Rq,Sq,three,four,Panels.get,turn,
      Bool.false_eq_true,ite_false,ite_true]
    ring
  · rw [mix,scale]
    push_cast
    rw [combine_rat]
    ring

end
end QFT.Corner
end
