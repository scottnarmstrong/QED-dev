/-
Released under Apache 2.0.
-/
module

import QED.GradedProof.RPi4Join

public import QED.Integration.LoopParamEnergy
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A bijective power substitution on an open Feynman simplex
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero simplexPoint_castSucc simplexPoint_last)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}

abbrev Point (n : ℕ) := Fin n → ℝ
def inside (n : ℕ) : Set (Point n) := {x | ∀ i, 0 < simplexPoint x i}
def cube (n : ℕ) : Set (Point n) := Set.Icc 0 1

theorem shape (x : Point n) :
    x ∈ inside n ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [simplexPoint_castSucc,simplexPoint_last] using h i.castSucc,
      by simpa [simplexPoint_castSucc,simplexPoint_last] using h (Fin.last n)⟩
  · rintro ⟨h,g⟩ i
    induction i using Fin.lastCases with
    | last => simpa [simplexPoint_castSucc,simplexPoint_last] using g
    | cast i => simpa [simplexPoint_castSucc,simplexPoint_last] using h i

open QED.GradedProof.RPi4 (mem_simplexSet_iff_forall)

theorem subset : inside n ⊆ simplexSet n := by
  intro x hx
  rw [shape] at hx
  exact (mem_simplexSet_iff_forall _).mpr ⟨fun i => (hx.1 i).le, hx.2.le⟩

theorem subcube : inside n ⊆ cube n := by
  intro x hx
  have h := (mem_simplexSet_iff_forall _).mp (subset hx)
  exact ⟨h.1,fun i => (Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ i)).trans h.2⟩

theorem isOpen_inside : IsOpen (inside n) := by
  unfold inside
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_simplexPoint i)

theorem ae_inside : inside n =ᵐ[volume] simplexSet n := by
  have h : ∀ᵐ x : Point n, ∀ i, simplexPoint x i ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact .of_forall fun x i => by
        have hh : simplexPoint x i = 1 := by simpa [Fin.eq_zero i] using sum_simplexPoint x
        rw [hh]; exact one_ne_zero
    exact ae_simplexPoint_ne_zero hn
  filter_upwards [h] with x hx
  exact propext ⟨fun h => subset h, fun h i =>
    lt_of_le_of_ne ((simplexPoint_mem_stdSimplex h).1 i) (hx i).symm⟩

def scale (a : ℝ) (x : Point n) := ∑ i, simplexPoint x i ^ a
def liftP (a : ℝ) (x : Point n) : Point n := fun i => x i ^ a / scale a x

variable (a b : ℝ) {x : Point n}

theorem scale_pos (hx : x ∈ inside n) : 0 < scale a x :=
  Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hx i) _) Finset.univ_nonempty

theorem bary (hx : x ∈ inside n) (i : Fin (n+1)) :
    simplexPoint (liftP a x) i = simplexPoint x i ^ a / scale a x := by
  induction i using Fin.lastCases with
  | cast i => simp [simplexPoint_castSucc,liftP]
  | last =>
    have hs := scale_pos a hx
    have h : scale a x = ∑ i, x i ^ a + (1 - ∑ i, x i) ^ a := by
      simp [scale,Fin.sum_univ_castSucc,simplexPoint_castSucc,simplexPoint_last]
    simp only [simplexPoint_last,liftP,← Finset.sum_div]
    field_simp
    linarith

theorem maps (hx : x ∈ inside n) : liftP a x ∈ inside n := by
  intro i
  rw [bary a hx]
  exact div_pos (Real.rpow_pos_of_pos (hx i) _) (scale_pos a hx)

theorem inverse (hab : a * b = 1) (hx : x ∈ inside n) :
    liftP b (liftP a x) = x := by
  have hb (i) : simplexPoint (liftP a x) i ^ b = simplexPoint x i / scale a x ^ b := by
    rw [bary a hx, Real.div_rpow (Real.rpow_pos_of_pos (hx i) _).le (scale_pos a hx).le,
      ← Real.rpow_mul (hx i).le, hab, Real.rpow_one]
  have h : scale b (liftP a x) = 1 / scale a x ^ b := by
    unfold scale at *
    simp only [hb,← Finset.sum_div,sum_simplexPoint]
  funext i
  have hi : liftP a x i ^ b = x i / scale a x ^ b := by
    simpa only [simplexPoint_castSucc] using hb i.castSucc
  have := scale_pos a hx
  rw [liftP, hi, h]
  field_simp

def move (k : ℕ) (x : Point n) : Point n := liftP k x
theorem image {k : ℕ} (hk : 0 < k) : move k '' inside n = inside n := by
  have hp : (k : ℝ) ≠ 0 := by positivity
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx => maps k hx)
    (fun x hx => ⟨liftP (k:ℝ)⁻¹ x,maps _ hx,inverse _ _ (inv_mul_cancel₀ hp) hx⟩)

theorem inj {k : ℕ} (hk : 0 < k) : Set.InjOn (move k) (inside n) := by
  have hp : (k : ℝ) ≠ 0 := by positivity
  intro x hx y hy h
  have := congrArg (liftP (k:ℝ)⁻¹) h
  rwa [move,move,inverse _ _ (mul_inv_cancel₀ hp) hx,inverse _ _ (mul_inv_cancel₀ hp) hy] at this

end
end QFT.PowerSimplex
end
