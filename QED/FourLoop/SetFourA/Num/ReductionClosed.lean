/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionSix
public import QED.FourLoop.SetFourA.Num.ReductionTable
public import QED.FourLoop.SetFourA.Num.ClosedTriangle
import QED.FourLoop.SetFourA.Num.ReductionTableCheck
import Mathlib.Tactic.FieldSimp

/-!
# The closed form of the weighted integrand

`closedForm : ClosedForm`. The sum over the six orders is a sum of six electron factors times
integrals over the triangle (`sixSum_eq`); each integral is a combination of the scalar triangle,
three bubbles and `1` with the coefficients of the table (`row_eq`); the scalar triangle, the
bubbles, the vacuum polarization and the electron factors have closed forms.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num

namespace Reduction

open Expr

/-! ### The rows -/

variable {a b c : ℝ}

private theorem row_of {K A' N N₀ I J β₀ β₁ β₂ m₀ m₁ m₂ m₃ m₄ R₀ R₁ R₂ R₃ R₄ : ℝ} (hA : A' ≠ 0)
    (h : 3 * N * I = m₀ * J + m₁ * β₀ + m₂ * β₁ + m₃ * β₂ + m₄) (hN : K * N = A' * N₀)
    (h₀ : K * m₀ = A' * (3 * R₀)) (h₁ : K * m₁ = A' * (3 * R₁)) (h₂ : K * m₂ = A' * (3 * R₂))
    (h₃ : K * m₃ = A' * (3 * R₃)) (h₄ : K * m₄ = A' * (3 * R₄)) :
    N₀ * I = R₀ * J + R₁ * β₀ + R₂ * β₁ + R₃ * β₂ + R₄ := by
  refine mul_left_cancel₀ (mul_ne_zero three_ne_zero hA) ?_
  linear_combination K * h - 3 * I * hN + J * h₀ + β₀ * h₁ + β₁ * h₂ + β₂ * h₃ + h₄

/-- The integrals which multiply the six electron factors. -/
noncomputable def rowInt (a b c : ℝ) : Fin 6 → ℝ :=
  ![∫ p in tri, rootFun a b c p.1 p.2, ∫ p in tri, rootFun b a c p.1 p.2,
    ∫ p in tri, rootFun c a b p.1 p.2, ∫ p in tri, angleFun b c a p.1 p.2,
    ∫ p in tri, angleFun a c b p.1 p.2, ∫ p in tri, angleFun a b c p.1 p.2]

/-- The monomials between the coefficients and the table. -/
noncomputable def rowWeight (r k s : ℝ) (i : Fin 6) : Fin 5 → ℝ :=
  ![r ^ 12 * s ^ 15 * k ^ 2, r ^ 10 * s ^ 15 * k ^ 2, r ^ 12 * s ^ 15 * k ^ 2, r ^ 12 * s ^ 15 * k,
    r ^ 10 * s ^ (if (i : ℕ) < 3 then 15 else 16) * k]

theorem ev_weightE (r h s : ℝ) (i : Fin 6) (j : Fin 5) :
    ev (tablePoint r h s) (weightE i j) = rowWeight r (1 + r * h) s i j := by
  fin_cases j <;> simp [weightE, rowWeight, kE, tablePoint]
  fin_cases i <;> simp [tablePoint]

/-- The integral of `1 / D` does not depend on the order of the sides. -/
theorem integral_inv_orders (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ p in tri, 1 / denA c b a p.1 p.2 = ∫ p in tri, 1 / denA c a b p.1 p.2 ∧
    ∫ p in tri, 1 / denA b a c p.1 p.2 = ∫ p in tri, 1 / denA c a b p.1 p.2 ∧
    ∫ p in tri, 1 / denA b c a p.1 p.2 = ∫ p in tri, 1 / denA c a b p.1 p.2 ∧
    ∫ p in tri, 1 / denA a b c p.1 p.2 = ∫ p in tri, 1 / denA c a b p.1 p.2 := by
  have i (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      IntegrableOn (fun p : ℝ × ℝ => 1 / denA c a b p.1 p.2) tri := by
    simpa using integrableOn_ev ha.le hb.le hc.le (int 1) 1
  have d := denA_orders a b c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← (integral_perms _ (i b a c hb ha hc)).1.2]; simp only [(d _ _).1]
  · rw [← (integral_perms _ (i a c b ha hc hb)).2.1.2]; simp only [(d _ _).2.1]
  · rw [← (integral_perms _ (i c a b hc ha hb)).2.2.1.2]; simp only [(d _ _).2.2.1]
  · rw [← (integral_perms _ (i b c a hb hc ha)).2.2.2.1.2]; simp only [(d _ _).2.2.2.1]

/-- **The six integrals in terms of the table.** -/
theorem row_eq {r h s : ℝ} (hr : 0 < r) (hh : 0 < 1 + r * h) (hs : 0 < s) (i : Fin 6) :
    let a := r ^ 2 * s
    let c := (1 + r * h) * s
    let W := rowWeight r (1 + r * h) s i
    let T := fun j => evalEntry (table i j) r h s
    (a ^ 4 * s ^ 3 * c ^ 3 * gram a s c ^ 2 * (gram a s c + a * s * c) ^ 2) * rowInt a s c i =
      W 0 * T 0 * (∫ p in tri, 1 / denA c a s p.1 p.2) + W 1 * T 1 * edgeInt a +
        W 2 * T 2 * edgeInt s + W 3 * T 3 * edgeInt c + W 4 * T 4 := by
  intro a c W T
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  have eA : ev (tablePoint r h s) fA = a := by simp [fA, tablePoint, a]
  have eB : ev (tablePoint r h s) fB = s := by simp [fB, tablePoint]
  have eC : ev (tablePoint r h s) fC = c := by simp [fC, kE, tablePoint, c]
  obtain ⟨j1, j2, j3, j4⟩ := integral_inv_orders ha hs hc
  have key (i : Fin 6) (j : Fin 5) : ev (tablePoint r h s) (rowE i j).1 =
      ev (tablePoint r h s) (rowE i j).2 *
        (3 * (rowWeight r (1 + r * h) s i j * evalEntry (table i j) r h s)) := by
    have := ev_eq_zero (table_check i j) (tablePoint r h s)
    rw [tableId, ev_sub, ev_mul, ev_mul, ev_mul, ev_weightE, ev_entryE, ev_int, sub_eq_zero] at this
    rw [this]; push_cast; ring
  have k := key i
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  have k3 := k 3
  have k4 := k 4
  have z0 := ev_coefE (t := baseRoot0) ⟨rfl, rfl⟩
  have z1 := ev_coefE (t := baseRoot1) ⟨rfl, rfl⟩
  have z2 := ev_coefE (t := baseRoot2) ⟨rfl, rfl⟩
  have z3 := ev_coefE (t := baseRoot3) ⟨rfl, rfl⟩
  have z4 := ev_coefE (t := baseRoot4) ⟨rfl, rfl⟩
  have y0 := ev_coefE (t := baseAngle0) ⟨rfl, rfl⟩
  have y1 := ev_coefE (t := baseAngle1) ⟨rfl, rfl⟩
  have y2 := ev_coefE (t := baseAngle2) ⟨rfl, rfl⟩
  have y3 := ev_coefE (t := baseAngle3) ⟨rfl, rfl⟩
  have y4 := ev_coefE (t := baseAngle4) ⟨rfl, rfl⟩
  have eG : ev (tablePoint r h s) (gramE fA fB fC + fA * fB * fC) = gram a s c + a * s * c := by
    simp only [gramE, ev_add, ev_sub, ev_mul, ev_pow, ev_int, eA, eB, eC, gram]
    push_cast; ring
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rowE, rootRow, angleRow, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, ev_mul, ev_pow, z0, z1, z2, z3, z4, y0, y1, y2,
      y3, y4, eA, eB, eC, eG] at k0 k1 k2 k3 k4
  · exact row_of (K := a) (A' := a) ha.ne' (integral_rootFun ha hs hc) (by ring) k0 k1 k2 k3 k4
  · have q := integral_rootFun hs ha hc
    rw [j1] at q
    exact row_of (K := a) (A' := s) hs.ne' (q.trans (by ring)) (by simp only [gram]; ring)
      k0 k1 k2 k3 k4
  · have q := integral_rootFun hc ha hs
    rw [j3] at q
    exact row_of (K := a) (A' := c) hc.ne' (q.trans (by ring)) (by simp only [gram]; ring)
      k0 k1 k2 k3 k4
  · have q := integral_angleFun hs hc ha
    rw [j4] at q
    exact row_of (A' := s) hs.ne' (q.trans (by ring)) (by simp only [gram]; ring) k0 k1 k2 k3 k4
  · have q := integral_angleFun ha hc hs
    rw [j2] at q
    exact row_of (A' := a) ha.ne' (q.trans (by ring)) (by simp only [gram]; ring) k0 k1 k2 k3 k4
  · exact row_of (A' := a) ha.ne' (integral_angleFun ha hs hc) (by ring) k0 k1 k2 k3 k4

/-! ### The factors -/

private theorem factor_eq {r q M d G π₀ I C β₀ β₁ β₂ T₀ T₁ T₂ T₃ T₄ e : ℝ} (hr : 0 < r)
    (hq : 0 < q) (hM : 0 < M) (hd : 0 < d) (hG : 0 < G) (hπ : 0 < π₀)
    (h : ((r ^ 2 * M ^ 2) ^ 4 * (M ^ 2) ^ 3 * (q ^ 2 * M ^ 2) ^ 3 * (M ^ 4 * r ^ 2 * d ^ 2) ^ 2 *
      (M ^ 4 * r ^ 2 * G) ^ 2) * I =
      r ^ 12 * (M ^ 2) ^ 15 * (q ^ 2) ^ 2 * T₀ * C + r ^ 10 * (M ^ 2) ^ 15 * (q ^ 2) ^ 2 * T₁ * β₀ +
        r ^ 12 * (M ^ 2) ^ 15 * (q ^ 2) ^ 2 * T₂ * β₁ + r ^ 12 * (M ^ 2) ^ 15 * q ^ 2 * T₃ * β₂ +
        r ^ 10 * ((M ^ 2) ^ 15 * e) * q ^ 2 * T₄) :
    r ^ 3 * M ^ 8 * q * d / (48 * π₀) * I =
      M ^ 2 / (48 * π₀ * r * q * d ^ 2 * d * G ^ 2) * (T₀ * C + T₁ * (β₀ / r ^ 2) + T₂ * β₁ +
        T₃ * (β₂ / q ^ 2) + T₄ * (e / (r * q) ^ 2)) := by
  have hI := eq_div_of_mul_eq (by positivity) ((mul_comm _ _).trans h)
  rw [hI]
  field_simp

end Reduction

open Reduction

/-- **The closed form of the weighted integrand.** -/
theorem closedForm : ClosedForm := by
  intro x r w hr hw
  have hM := Real.exp_pos x
  have hr0 := hr.1
  have hw0 := hw.1
  have hq : 0 < 1 + r * w := by positivity
  have hδ : 0 < areaFactor r w := by
    have h1 : 0 < 1 - w ^ 2 := by nlinarith [hw.2]
    have h2 : 0 < (2 + r * w) ^ 2 - r ^ 2 := by nlinarith [hr.2, mul_pos hr0 hw0]
    exact mul_pos h1 h2
  have hd : 0 < √(areaFactor r w) := Real.sqrt_pos.2 hδ
  have hd2 : √(areaFactor r w) ^ 2 = areaFactor r w := Real.sq_sqrt hδ.le
  have s0 : sideLen x r w 0 = Real.exp x * r := rfl
  have s1 : sideLen x r w 1 = Real.exp x := mul_one _
  have s2 : sideLen x r w 2 = Real.exp x * (1 + r * w) := rfl
  have hQ : ∀ i, 0 < sideLen x r w i := by
    intro i
    fin_cases i
    exacts [s0 ▸ mul_pos hM hr0, s1 ▸ hM, s2 ▸ mul_pos hM hq]
  have hk : 1 + r * (w * (2 + r * w)) = (1 + r * w) ^ 2 := by ring
  have a0 : sideLen x r w 0 ^ 2 = r ^ 2 * Real.exp x ^ 2 := by rw [s0]; ring
  have a1 : sideLen x r w 1 ^ 2 = Real.exp x ^ 2 := by rw [s1]
  have a2 : sideLen x r w 2 ^ 2 = (1 + r * w) ^ 2 * Real.exp x ^ 2 := by rw [s2]; ring
  have rw1 : r * w < r := by nlinarith [hw.2]
  have six := sixSum_eq hQ (by rw [s0, s1, s2]; nlinarith [hr.2, mul_pos hr0 hw0])
    (by rw [s0, s1, s2]; nlinarith [mul_pos hr0 hw0]) (by rw [s0, s1, s2]; nlinarith)
  have e0 := angle_closed (x := x) hr hw 0
  have e1 := angle_closed (x := x) hr hw 1
  have e2 := angle_closed (x := x) hr hw 2
  simp only [Fin.isValue, Fin.reduceAdd, zero_add] at e0 e1 e2
  have cT := triangle_closed (x := x) hr hw
  have g1 : gram (r ^ 2 * Real.exp x ^ 2) (Real.exp x ^ 2) ((1 + r * w) ^ 2 * Real.exp x ^ 2) =
      Real.exp x ^ 4 * r ^ 2 * √(areaFactor r w) ^ 2 := by
    rw [hd2]; simp only [gram, areaFactor]; ring
  have g2 : Real.exp x ^ 4 * r ^ 2 * √(areaFactor r w) ^ 2 + r ^ 2 * Real.exp x ^ 2 *
      Real.exp x ^ 2 * ((1 + r * w) ^ 2 * Real.exp x ^ 2) =
      Real.exp x ^ 4 * r ^ 2 * (areaFactor r w + (Real.exp x * (1 + r * w)) ^ 2) := by
    rw [hd2]; ring
  have b0 := bubble_closed (hQ 0)
  have b1 := bubble_closed (hQ 1)
  have b2 := bubble_closed (hQ 2)
  rw [a0] at b0
  rw [a1] at b1
  rw [a2] at b2
  rw [a0, a1, a2] at cT
  have row (i : Fin 6) : jacobian x r w * rowInt (sideLen x r w 0 ^ 2) (sideLen x r w 1 ^ 2)
      (sideLen x r w 2 ^ 2) i = tableFactor x r w *
        ∑ j, evalEntry (table i j) r (w * (2 + r * w)) (Real.exp x ^ 2) * loopClosed x r w i j := by
    have h := row_eq (r := r) (h := w * (2 + r * w)) (s := Real.exp x ^ 2) hr0
      (by rw [hk]; positivity) (by positivity) i
    simp only [hk, g1, g2, rowWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      edgeInt, b0, b1, b2, cT] at h
    rw [a0, a1, a2]
    let T (j : Fin 5) := evalEntry (table i j) r (w * (2 + r * w)) (Real.exp x ^ 2)
    have f := factor_eq (π₀ := Real.pi) (C := triangleClosed x r w) (T₀ := T 0) (T₁ := T 1)
      (T₂ := T 2) (T₃ := T 3) (T₄ := T 4) (β₀ := bubble (sideLen x r w 0))
      (β₁ := bubble (sideLen x r w 1)) (β₂ := bubble (sideLen x r w 2))
      (e := if (i : ℕ) < 3 then 1 else Real.exp x ^ 2) hr0 hq hM hd
      (add_pos hδ (pow_pos (mul_pos hM hq) 2)) Real.pi_pos
      (h.trans (by simp only [T]; split_ifs <;> ring))
    rw [hd2] at f
    simp only [jacobian, tableFactor, Fin.sum_univ_five, loopClosed, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact f
  have photon : photonWeight x r w = ∑ i, photonClosed (sideLen x r w i) :=
    Finset.sum_congr rfl fun i _ => photon_closed (hQ i)
  have total : jacobian x r w * sixSum (sideLen x r w) = tableFactor x r w * tableSum x r w := by
    have t : sixSum (sideLen x r w) = ∑ i, electronClosed x r w i *
        rowInt (sideLen x r w 0 ^ 2) (sideLen x r w 1 ^ 2) (sideLen x r w 2 ^ 2) i := by
      rw [six, e0, e1, e2, root_closed (hQ 0), root_closed (hQ 1), root_closed (hQ 2)]
      simp only [Fin.sum_univ_six, electronClosed, rowInt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    rw [t, tableSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, row i, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [weighted, closed, total, photon]

end QED.FourLoop.SetFourA.Num

end
