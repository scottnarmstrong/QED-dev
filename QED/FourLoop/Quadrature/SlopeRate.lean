/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeGeometry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combine a face bound with local polynomial quotients
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
namespace QFT.Slopes
noncomputable section

variable {n d : ℕ} {x y : Point n} {f : Point n → ℂ} {C : ℝ}

structure RationalOn (d : ℕ) (f : Point n → ℂ) (g : Point n → ℝ) : Prop where
  pos : ∀ x ∈ inside n, 0 < g x
  scale : ∀ x ∈ inside n, ∀ y ∈ inside n, ∀ b : ℝ, 1 ≤ b →
    (∀ i, simplexPoint y i ≤ b*simplexPoint x i) → g y ≤ b^d*g x
  along : ∀ x y s, (∀ t : ℝ, |t| ≤ 1 → arc x y s t ∈ inside n) →
    OnSegment d (fun t => (g (arc x y s t):ℂ)) ∧
    OnSegment d (fun t => f (arc x y s t)*(g (arc x y s t):ℂ))

structure Edge (f : Point n → ℂ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  zero : ∀ x ∉ inside n, f x = 0
  bound : ∀ x ∈ inside n, ∀ i, ‖f x‖ ≤ C * simplexPoint x i

variable {g : Point n → ℝ}

theorem RationalOn.local_bound (h : RationalOn d f g) (hc : Edge f C)
    (hx : x ∈ inside n) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hh : ∀ i, width d * step x y ≤ s * simplexPoint x i)
    (i : Fin (n+1)) :
    ‖f y - f x‖ ≤ 4 * rate d * (C * (2*simplexPoint x i)) * s := by
  have hw := width_pos d
  have hu : 1 ≤ 1+1/width d := le_add_of_nonneg_right (by positivity)
  have hu' : 1+1/width d ≤ 2 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (width_two d)]
  have hm : ∀ t : ℝ, |t| ≤ 1 → arc x y s t ∈ inside n :=
    fun _ ht j => (move_le hx hs ht hh j).1
  obtain ⟨hg,hf⟩ := h.along x y s hm
  have ha : 0 < ‖(g (arc x y s 0):ℂ)‖ := by
    rw [arc_zero,Complex.norm_real,Real.norm_of_nonneg (h.pos _ hx).le]
    exact h.pos _ hx
  have hb (t : ℝ) (ht : |t| ≤ 1) :
      ‖f (arc x y s t)‖ ≤ C*(2*simplexPoint x i) ∧
      ‖(g (arc x y s t):ℂ)‖ ≤ 2*‖(g (arc x y s 0):ℂ)‖ := by
    have hl := move_le hx hs ht hh
    constructor
    · exact (hc.bound _ (hm t ht) i).trans (mul_le_mul_of_nonneg_left
        ((hl i).2.trans (mul_le_mul_of_nonneg_right hu' (hx i).le)) hc.nn)
    · simp only [arc_zero,Complex.norm_real,Real.norm_of_nonneg (h.pos _ hx).le,
        Real.norm_of_nonneg (h.pos _ (hm t ht)).le]
      exact (h.scale _ hx _ (hm t ht) _ hu (fun j => (hl j).2)).trans
        (mul_le_mul_of_nonneg_right (unit_power d) (h.pos _ hx).le)
  have hq := quotient (f:=fun t => f (arc x y s t)) hg hf
    (mul_nonneg hc.nn (mul_nonneg (by norm_num) (hx i).le)) ha hb
    ((abs_of_pos hs).trans_le hs')
  rwa [arc_zero,arc_end hs,abs_of_pos hs] at hq

def modulus (d : ℕ) (C : ℝ) : ℝ := 8 * rate d * C * width d

theorem Edge.far (hc : Edge f C) (hx : x ∈ inside n)
    {i : Fin (n+1)} (hi : simplexPoint x i ≤ width d * step x y) :
    ‖f x-f y‖ ≤ modulus d C * step x y := by
  have hn : 0 ≤ step x y := by unfold step; positivity
  have hw := width_two d
  have hs : ‖f y‖ ≤ C * (simplexPoint x i + step x y) := by
    by_cases hy : y ∈ inside n
    · exact (hc.bound _ hy i).trans (mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp (coord_le x y i)).2]) hc.nn)
    · rw [hc.zero y hy,norm_zero]
      exact mul_nonneg hc.nn (add_nonneg (hx i).le hn)
  refine (norm_sub_le _ _).trans ((add_le_add (hc.bound _ hx i) hs).trans ?_)
  rw [←mul_add,modulus,show 8 * rate d * C * width d * step x y =
    C * (8 * rate d * (width d * step x y)) by ring]
  apply mul_le_mul_of_nonneg_left _ hc.nn
  have ht := mul_le_mul_of_nonneg_right hw hn
  have ht' := mul_le_mul_of_nonneg_right (rate_one d)
    (mul_nonneg (width_pos d).le hn)
  linarith


theorem RationalOn.from_inside (h : RationalOn d f g) (hc : Edge f C)
    (hx : x ∈ inside n) : ‖f x - f y‖ ≤ modulus d C * step x y := by
  by_cases hxy : x=y
  · subst y; simp [step]
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ (simplexPoint x)
    Finset.univ_nonempty
  rcases le_or_gt (simplexPoint x i) (width d * step x y) with hi|hi
  · exact hc.far hx hi
  have hh : 0 < step x y := mul_pos (by positivity) (norm_sub_pos_iff.mpr hxy)
  have hw := width_pos d
  have ht := hx i
  let s := width d * step x y / simplexPoint x i
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := (div_le_one ht).mpr hi.le
  have hb : s * simplexPoint x i = width d * step x y := div_mul_cancel₀ _ ht.ne'
  have ha (j) : width d * step x y ≤ s * simplexPoint x j :=
    hb.symm.trans_le (mul_le_mul_of_nonneg_left (hmin j (Finset.mem_univ j)) hs.le)
  rw [norm_sub_rev]
  refine (h.local_bound hc hx hs hs' ha i).trans_eq ?_
  unfold modulus
  linear_combination 8 * rate d * C * hb

def constant (n d : ℕ) (C : ℝ) := modulus d C * (n+1:ℝ)

theorem const_nn (n d : ℕ) (h : 0 ≤ C) : 0 ≤ constant n d C := by
  have hw := width_pos d
  have hr := zero_le_one.trans (rate_one d)
  unfold constant modulus
  positivity

theorem RationalOn.lipschitz (h : RationalOn d f g) (hc : Edge f C) (x y : Point n) :
    ‖f x - f y‖ ≤ constant n d C * ‖x-y‖ := by
  rw [constant,mul_assoc]
  by_cases hx : x ∈ inside n
  · exact h.from_inside hc hx
  by_cases hy : y ∈ inside n
  · rw [norm_sub_rev,norm_sub_rev x]
    exact h.from_inside hc hy
  rw [hc.zero _ hx,hc.zero _ hy,sub_self,norm_zero]
  have hw := width_pos d
  have hr := zero_le_one.trans (rate_one d)
  have := hc.nn
  unfold modulus
  positivity

end
end QFT.Slopes
end
