/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastLimits

/-! # Path tables from cut rows and a system over a common denominator -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open Polynomial
open QED.Algebra.RowCert (Side Pol2 py)
open QED.FourLoop.SetThree.Num (toFour)

noncomputable section

variable {n N : Nat} {hn : n ≤ N} {A : Bank} {F : Fin N → Side}
  {den : Fin n → Nat} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
  {d : Sheet N}

/-- Common denominator for the physical values and slopes, including the host factors. -/
structure Normalization (A : Bank) (d : Sheet N) (den : Fin n → Nat) where
  W : ℤ[X]
  a : Fin n → ℤ[X]
  b : Fin n → ℤ[X]
  ne : W ≠ 0
  values : ∀ j : Fin n, a j * den j * limitDen A d.D j = W
  slopes : ∀ i : Fin n, b i * den i * limitDen A d.D (N+i) = W

def Normalization.c (h : Normalization A d den) (e : Fin n → ℤ[X]) (i : Fin n) : ℤ[X] :=
  (e i).comp (1-X) * h.b i

def Normalization.M (h : Normalization A d den) (m : Fin n → Fin n → ℤ[X])
    (i : Fin n) (j : Fin N) : ℤ[X] :=
  if hj : j.val < n then -2 * X * (m i ⟨j,hj⟩).comp (1-X) * h.a ⟨j,hj⟩ else 0

def factor (m : Fin n → Fin n → ℤ[X]) (i j : Fin n) : ℤ[X] :=
  2 * X * (m i j).comp (1-X)

/-- Each normalized slope times its lead plus the weighted values vanishes. -/
def System (hn : n ≤ N) (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X])
    (h : Normalization A d den) : Prop :=
  ∀ i k, (e i).comp (1-X) * (h.b i * d.Y (N+i) k) +
    ∑ j, factor m i j * (h.a j * d.Y (Fin.castLE hn j) k) = 0

theorem Normalization.physical (h : Normalization A d den) (hn : n ≤ N) (i j : Fin n) :
    h.M m i (Fin.castLE hn j) = -2 * X * (m i j).comp (1-X) * h.a j := by
  simp only [M, Fin.val_castLE, dite_eq_left j.isLt]

/-- The host factors and the two limit denominators cancel against the common denominator. -/
theorem Normalization.coefficient (h : Normalization A d den) (hn : n ≤ N) (i j : Fin n) :
    h.M m i (Fin.castLE hn j) *
      ((e i).comp (1-X) * (den j : ℤ[X]) * limitDen A d.D j) =
    -2 * X * (den i : ℤ[X]) * (m i j).comp (1-X) * (h.c e i * limitDen A d.D (N+i)) := by
  rw [h.physical, c]
  calc
    _ = -2 * X * (m i j).comp (1-X) * (e i).comp (1-X) *
        (h.a j * (den j : ℤ[X]) * limitDen A d.D j) := by ac_rfl
    _ = _ := by rw [h.values, ← h.slopes i]; ac_rfl

theorem Normalization.system {h : Normalization A d den} (hs : System hn e m h)
    (i : Fin n) (k : Fin N) :
    h.c e i * d.Y (N+i) k = ∑ j : Fin N, h.M m i j * d.Y j k := by
  let f (j : Fin N) := h.M m i j * d.Y j k
  have he : ∑ j, f j = ∑ j : Fin n, f (Fin.castLE hn j) := by
    refine (Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _
      (fun j hj => ?_) fun _ => rfl).symm
    have hj' : ¬ j.val < n := fun h => hj ⟨⟨j,h⟩,rfl⟩
    simp [f, M, hj']
  rw [he, c, mul_assoc]
  rw [eq_neg_of_add_eq_zero_left (hs i k), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    dsimp only [f]
    rw [h.physical, factor, neg_mul, neg_mul, neg_mul, neg_mul]
    simp only [mul_assoc]

/-- A determinant test on the value numerators and the normalized system give matrix limits. -/
theorem matrix_limits (hp : Products A n d)
    (hd : (Matrix.of fun i k : Fin N => d.Y i k).det ≠ 0)
    (he : ∀ i, (e i).comp (1-X) ≠ 0)
    {h : Normalization A d den} (hs : System hn e m h) :
    HasMatrixLimits toFour hn F den e m (matrix A d.keys d.terms) (d.change A)
      d.Y (limitDen A d.D) (h.c e) (h.M m) := by
  refine ⟨hp.limits, hp.den_ne, hd, ?_, h.system hs, h.coefficient hn, ?_⟩
  · intro i
    refine mul_ne_zero (he i) fun hb => h.ne ?_
    rw [← h.slopes i, hb, zero_mul, zero_mul]
  · intro i j hj
    exact .inr (by simp [Normalization.M, Nat.not_lt.mpr hj])

/-- No coefficient of an uncut matrix is required for the path tables. -/
def cutTables {a : Fin N} (ha : Anchor (F a)) (hp : Products A n d)
    (rows : Rows A hn F d)
    (hd : (Matrix.of fun i k : Fin N => d.Y i k).det ≠ 0)
    (he : ∀ i, (e i).comp (1-X) ≠ 0)
    {h : Normalization A d den} (hs : System hn e m h) :
    PathTables toFour hn F den e m :=
  tables ha (row_errors hp rows) (matrix_limits hp hd he hs)

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
