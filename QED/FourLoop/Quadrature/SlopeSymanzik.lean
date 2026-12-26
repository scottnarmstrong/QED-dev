/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeSigns
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative first and second Symanzik forms at rest
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open QED.ChainProof.SetDWard QED.Integration.LoopParam Matrix
namespace QFT.Slopes
noncomputable section

variable {n L : ℕ}

abbrev External (n : ℕ) := Fin (n+1) → Fin 4 → ℝ
def v (a : Rows n L) (p : External n) (M : Weights n) (x : Point n) :=
  symanzikV a p M (simplexPoint x)
def second (a : Rows n L) (p : External n) (M : Weights n) (x : Point n) :=
  u a x * v a p M x
def den (a : Rows n L) (p : External n) (M : Weights n) (d r : ℕ) (x : Point n) :=
  u a x ^ (d+2) * second a p M x ^ r

variable (a : Rows n L) (p : External n) (M b : Weights n)

theorem second_pos (hu : ∀ x ∈ inside n, 0 < u a x) (ht : SignTest a b)
    (m : ℝ) (hm : ∀ i, m^2*b i^2 ≤ M i^2)
    (hv : ∀ x ∈ inside n, v a p M x = (∑ i, simplexPoint x i * M i^2)
        - m^2 * remainder a (simplexPoint x) b) :
    Positive (L+1) (second a p M) := by
  have hs := Positive.sum Finset.univ
    (fun i _ => (Positive.coord i).right (sub_nonneg.mpr (hm i)))
  have h := ((u_pos a).mul hs).add ((shift_positive a b hu ht).right (sq_nonneg m))
  refine h.congr fun x hx => ?_
  rw [second,hv x hx,shiftForm]
  have hh : (∑ i, simplexPoint x i * (m^2 * b i^2)) = m^2 * ∑ i, simplexPoint x i * b i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_sub,Finset.sum_sub_distrib,hh]
  ring

structure Valid (a : Rows n L) (p : External n) (M : Weights n) : Prop where
  U : Denominator L (u a)
  F : Denominator (L+1) (second a p M)

theorem Valid.of_test (hu : ∀ x ∈ inside n, 0 < u a x) (ht : SignTest a b)
    (m : ℝ) (hm : ∀ i, m^2*b i^2 ≤ M i^2)
    (hv : ∀ x ∈ inside n, v a p M x = (∑ i, simplexPoint x i * M i^2)
        - m^2 * remainder a (simplexPoint x) b) (hp : ∀ x ∈ inside n, 0 < v a p M x) :
    Valid a p M := by
  have h := second_pos a p M b hu ht m hm hv
  exact ⟨⟨(u_pos a).poly,hu,(u_pos a).grows⟩,h.poly,
    fun _ hx => mul_pos (hu _ hx) (hp _ hx),h.grows⟩

theorem Valid.denominator {a : Rows n L} {p : External n} {M : Weights n}
    (h : Valid a p M) (d r : ℕ) :
    Denominator ((d+r)*L+(2*L+r)) (den a p M d r) := by
  rw [show (d+r)*L+(2*L+r) = (d+2)*L+r*(L+1) by ring]
  exact (h.U.pow (d+2)).mul (h.F.pow r)

end
end QFT.Slopes
end
