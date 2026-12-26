/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerGeo
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three kernel enclosures including the area factors
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def R (x : ℝ) := 1/(2*x)
def S (x y : ℝ) := x/(2*(4+x*y))
def T (x : ℝ) := 1/(2*(1+x))

def Rq (x : ℝ) := ev (reg 159) x / 5^159
def Sq (x y : ℝ) := x * ev (smooth 159) (x*y) / (2*8^159)
def Tq (x : ℝ) := ev (unit 159) x / (2*2^159)

theorem r_error {x : ℝ} (hl : 1 ≤ x) (hh : x ≤ 4) :
    |R x| ≤ 1/2 ∧ |R x - Rq x| ≤ fee/30 := by
  have hp : 0 < x := by linarith
  refine ⟨by rw [R,abs_of_pos (by positivity)]
             exact one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  have he := geometric_error 5 (-2) 5 159 x 3 (by norm_num)
    (by push_cast;linarith) (by push_cast;rw [abs_le];constructor <;> linarith)
  push_cast at he
  rw [show 5-(5+-2*x) = 2*x by ring] at he
  refine he.trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 2)
    (by linarith)).trans (by norm_num [fee])

theorem s_error {x y : ℝ} (hl : 0 ≤ x) (hh : x ≤ 2) (gl : 0 ≤ y) (gh : y ≤ 2) :
    |S x y| ≤ 1/2 ∧ |S x y - Sq x y| ≤ fee/100 := by
  have hp := mul_nonneg hl gl
  have hu : x*y ≤ 4 := by nlinarith
  have hd : 0 < 4+x*y := by linarith
  refine ⟨by rw [S,abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by norm_num)]
             linarith,?_⟩
  have he := geometric_error 4 (-1) 8 159 (x*y) 4 (by norm_num)
    (by push_cast;linarith) (by push_cast;rw [abs_le];constructor <;> linarith)
  push_cast at he
  rw [show 8-(4+-1*(x*y)) = 4+x*y by ring] at he
  rw [S,Sq,show x/(2*(4+x*y))-x*ev (smooth 159) (x*y)/(2*8^159) =
      (x/2)*(1/(4+x*y)-ev (smooth 159) (x*y)/8^159) by rw [←div_div]; ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ x/2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith : x/2 ≤ 1)).trans (he.trans ?_)
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 4)
    (by linarith)).trans (by norm_num [fee])

theorem t_error {x : ℝ} (hx : x ∈ J) :
    |T x| ≤ 1/2 ∧ |T x - Tq x| ≤ fee/100 := by
  have hp := hx.1
  have hh := hx.2
  refine ⟨by rw [T,abs_of_pos (by positivity)]
             exact one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  have he := geometric_error 1 (-1) 2 159 x 1 (by norm_num)
    (by push_cast;linarith) (by push_cast;rw [abs_le];constructor <;> linarith)
  push_cast at he
  rw [show 2-(1+-1*x) = 1+x by ring] at he
  rw [T,Tq,show 1/(2*(1+x))-ev (unit 159) x/(2*2^159) =
      (1/2)*(1/(1+x)-ev (unit 159) x/2^159) by rw [←div_div]; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans (he.trans ?_)
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 1)
    (by linarith)).trans (by norm_num [fee])

end
end QFT.Corner
end
