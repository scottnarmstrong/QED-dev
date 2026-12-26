/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeRate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit linear bound at each face of the power simplex
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
namespace QFT.Slopes
noncomputable section

variable {n d : ℕ} {x y : Point n} {f : Point n → ℂ} {C : ℝ}

variable {r : ℕ}

def edgeCost (n r : ℕ) (C : ℝ) := ((2*r:ℕ):ℝ)^n * C * ((n:ℝ)+1)^(n+2)

theorem edge_nn (n r : ℕ) (h : 0 ≤ C) : 0 ≤ edgeCost n r C := by
  unfold edgeCost
  positivity

theorem max_coord (hx : x ∈ inside n) (j : Fin (n+1))
    (hj : ∀ i, simplexPoint x i ≤ simplexPoint x j) (i : Fin (n+1)) :
    1 ≤ ((n:ℝ)+1) * simplexPoint x j ∧
      product x ≤ simplexPoint x j ^ n * simplexPoint x i := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hj i
  rw [sum_simplexPoint,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hh
  refine ⟨hh,?_⟩
  rw [product,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  apply mul_le_mul_of_nonneg_right _ (hx i).le
  refine (Finset.prod_le_prod₀ (fun k _ => (hx k).le) (fun k _ => hj k)).trans_eq ?_
  simp [Finset.card_erase_of_mem]

theorem scale_lower (hr : 0 < r) (hx : x ∈ inside n) (j : Fin (n+1)) :
    simplexPoint x j ^ (2*(n+1)) ≤
      (scale (↑(2*r:ℕ)) x ^ (n+1)) ^ (r:ℝ)⁻¹ := by
  have hj := hx j
  have hl : simplexPoint x j ^ (2*r) ≤ scale (↑(2*r:ℕ)) x := by
    rw [←Real.rpow_natCast]
    exact Finset.single_le_sum (f:=fun i => simplexPoint x i ^ (↑(2*r:ℕ):ℝ))
      (fun k _ => (Real.rpow_pos_of_pos (hx k) _).le) (Finset.mem_univ j)
  have ha := Real.rpow_le_rpow (by positivity)
    (pow_le_pow_left₀ (by positivity) hl (n+1))
    (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) r))
  rwa [←pow_mul,show 2*r*(n+1) = 2*(n+1)*r by ring,pow_mul _ _ r,
    Real.pow_rpow_inv_natCast (by positivity) hr.ne'] at ha

theorem face_factor (hr : 0 < r) (hx : x ∈ inside n) (i : Fin (n+1)) :
    product x ≤ ((n:ℝ)+1)^(n+2) * simplexPoint x i *
      ((scale (↑(2*r:ℕ)) x ^ (n+1)) ^ (r:ℝ)⁻¹) := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ (simplexPoint x) Finset.univ_nonempty
  obtain ⟨hc,hp⟩ := max_coord hx j (fun k => h k (Finset.mem_univ k)) i
  have hj := hx j
  have hi := hx i
  refine hp.trans ?_
  calc
    _ ≤ (simplexPoint x j^n * simplexPoint x i) *
        (((n:ℝ)+1) * simplexPoint x j)^(n+2) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hc)
    _ = ((n:ℝ)+1)^(n+2) * simplexPoint x i * simplexPoint x j^(2*(n+1)) := by
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_lower hr hx j) (by positivity)

theorem edge_pull (hr : 0 < r) (hc : 0 ≤ C) (h : Estimate r f C) :
    Edge (pull (2*r) f) (edgeCost n r C) := by
  refine ⟨edge_nn _ _ hc,fun x hx => pull_outside _ _ hx,fun x hx i => ?_⟩
  refine (estimate_pull hr hc h x).trans ?_
  have hp := Real.rpow_pos_of_pos (pow_pos (scale_pos (↑(2*r:ℕ)) hx) (n+1)) (r:ℝ)⁻¹
  rw [barrier,abs_of_pos (product_pos hx),abs_of_pos hp,div_le_iff₀ hp,edgeCost]
  exact (mul_le_mul_of_nonneg_left (face_factor hr hx i) (by positivity :
    0 ≤ (↑(2*r:ℕ):ℝ)^n*C)).trans_eq (by ring)

end
end QFT.Slopes
end
