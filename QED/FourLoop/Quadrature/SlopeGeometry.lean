/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeChord
public import QED.FourLoop.Quadrature.PowerLinear
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative motion of all barycentric coordinates
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
namespace QFT.Slopes
noncomputable section

variable {n d : ℕ} {x y : Point n} {f : Point n → ℂ} {C : ℝ}

def width (d : ℕ) : ℝ := 2*((d:ℝ)+1)
theorem width_two (d : ℕ) : 2 ≤ width d := by unfold width; linarith
theorem width_pos (d : ℕ) : 0 < width d := by unfold width; positivity

theorem unit_power (d : ℕ) : (1+1/width d)^d ≤ 2 := by
  have h := width_pos d
  have h1 := width_two d
  have hv : (0:ℝ) < 1/width d := by positivity
  have hu : 1/width d ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h1
  have hb := one_add_mul_le_pow (a:=-(1/width d)) (by linarith) d
  have hl : (1:ℝ)/2 ≤ (1+ -(1/width d))^d := by
    refine le_trans ?_ hb
    field_simp
    unfold width
    linarith
  have h' : 1+ -(1/width d) ≤ (1+1/width d)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1/width d)]
  have ha := hl.trans (pow_le_pow_left₀ (by linarith) h' d)
  rw [inv_pow,←one_div] at ha
  rwa [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,one_mul] at ha

def arc (x y : Point n) (s : ℝ) (t : ℝ) := x + (t/s) • (y-x)

theorem arc_zero (x y : Point n) (s : ℝ) : arc x y s 0 = x := by simp [arc]
theorem arc_end {s : ℝ} (hs : 0 < s) : arc x y s s = y := by
  simp [arc,div_self hs.ne']

theorem arc_coord (x y : Point n) (s t : ℝ) (i : Fin (n+1)) :
    simplexPoint (arc x y s t) i = simplexPoint x i + t/s * (simplexPoint y i-simplexPoint x i) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [arc, simplexPoint_last,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
    ring
  | cast i => simp [arc,simplexPoint_castSucc]

def step (x y : Point n) := ((n:ℝ)+1)*‖x-y‖

theorem coord_le (x y : Point n) (i : Fin (n+1)) :
    |simplexPoint y i - simplexPoint x i| ≤ step x y := by
  have h (i : Fin n) : |y i - x i| ≤ ‖x-y‖ := by
    rw [abs_sub_comm,←Real.norm_eq_abs]
    exact norm_le_pi_norm (x-y) i
  induction i using Fin.lastCases with
  | last =>
    rw [simplexPoint_last,simplexPoint_last,sub_sub_sub_cancel_left,abs_sub_comm,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,step]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  | cast i =>
    rw [simplexPoint_castSucc,simplexPoint_castSucc]
    exact (h i).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))

theorem move_le {s t : ℝ} (hx : x ∈ inside n) (hs : 0 < s) (ht : |t| ≤ 1)
    (hh : ∀ i, width d * step x y ≤ s * simplexPoint x i) (i : Fin (n+1)) :
    0 < simplexPoint (arc x y s t) i ∧
    simplexPoint (arc x y s t) i ≤ (1+1/width d)*simplexPoint x i := by
  have hw := width_pos d
  have hc := hx i
  have h : |t/s * (simplexPoint y i-simplexPoint x i)| ≤ simplexPoint x i / width d := by
    rw [abs_mul,abs_div,abs_of_pos hs,div_mul_eq_mul_div,div_le_div_iff₀ hs hw]
    refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) ht).trans
      (coord_le x y i)) hw.le).trans ?_
    rw [mul_comm,mul_comm _ s]
    exact hh i
  have h' : simplexPoint x i / width d < simplexPoint x i :=
    div_lt_self hc (by linarith [width_two d])
  rw [arc_coord]
  constructor
  · linarith [(abs_le.mp h).1]
  · rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [(abs_le.mp h).2]

end
end QFT.Slopes
end
