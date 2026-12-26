/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerData
public import QED.FourLoop.Quadrature.CornerHigh
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified input polynomials for the two charts
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QFT.MomentBounds QED.Polylog

def c : ℝ := (lg:ℝ)/D

theorem c_close : |log 2-c| ≤ tol := by
  rw [abs_le,c]
  norm_num [lg,D,tol]
  constructor <;> linarith only [logTwo.1,logTwo.2]

theorem pi_close (z : ℝ) : |π^2-val (table .piSq) z| ≤ tol := by
  rw [show table .piSq = [ps] by rfl,val,ev,ev,abs_le]
  norm_num [ps,D,tol]
  constructor <;> linarith only [piSq.1,piSq.2]

theorem zero_of_head {p : List ℤ} (h : p.head? = some 0) : val p 0 = 0 := by
  cases p with
  | nil => simp at h
  | cons a p =>
    simp at h
    simp [val,ev,h]

theorem minus_accuracy {z : ℝ} (hz : z ∈ J) :
    |log (1-z/2)-val (table .minus) z| ≤ tol*z^3 := by
  have h := log_fit 2 (-1) _ (by
      intro t ht; norm_num; linarith [ht.2]) minus_defect
    (r:=0) (by rw [zero_of_head (by decide +kernel)];norm_num) hz
  rw [show ((2:ℤ):ℝ) + ((-1:ℤ):ℝ)*z = 2-z by push_cast; ring,
    show (2-z)/2 = 1-z/2 by ring,zero_add] at h
  exact h

theorem plus_accuracy {z : ℝ} (hz : z ∈ J) :
    |log (1+z/2)-val (table .plus) z| ≤ tol*z^3 := by
  have h := log_fit 2 1 _ (by
      intro t ht; norm_num; linarith [ht.1]) plus_defect
    (r:=0) (by rw [zero_of_head (by decide +kernel)];norm_num) hz
  rw [show ((2:ℤ):ℝ) + ((1:ℤ):ℝ)*z = 2+z by push_cast;ring,
    show (2+z)/2 = 1+z/2 by ring,zero_add] at h
  exact h

theorem high_accuracy {z : ℝ} (hz : z ∈ J) :
    |log (2-z/2)-val (table .high) z| ≤ 2*tol := by
  have h0 : val (table .high) 0 = c := by
    rw [val,table,ev,zero_mul,add_zero];rfl
  have h := log_fit 4 (-1) _ (by
      intro t ht; norm_num; linarith [ht.2]) high_defect
    (r:=tol) (by rw [h0,show ((4:ℤ):ℝ)/2=2 by norm_num];exact c_close) hz
  rw [show ((4:ℤ):ℝ) + ((-1:ℤ):ℝ)*z = 4-z by push_cast;ring,
    show (4-z)/2 = 2-z/2 by ring] at h
  linarith only [h,mul_le_of_le_one_right tol_pos.le (pow_le_one₀ hz.1.le hz.2.le (n:=3))]

theorem di_accuracy {z : ℝ} (hz : z ∈ J) :
    |Li₂ (z/2)-val (table .dilog) z| ≤ 2*tol*z^3 := by
  have h := li_fit (b:=1/2) di_defect (by norm_num) (zero_of_head (by decide +kernel))
    (fun t ht => by rw [show 1/2*t = t/2 by ring]; exact minus_accuracy ht) hz
  rwa [show 1/2*z = z/2 by ring] at h

theorem neg_accuracy {z : ℝ} (hz : z ∈ J) :
    |Li₂ (-(z/2))-val (table .negLi) z| ≤ 2*tol*z^3 := by
  have h := li_fit (b:=-1/2) neg_defect (by norm_num) (zero_of_head (by decide +kernel))
    (fun t ht => by rw [show 1- -1/2*t = 1+t/2 by ring]; exact plus_accuracy ht) hz
  rwa [show -1/2*z = -(z/2) by ring] at h

end
end QFT.Corner
end
