/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Ends
public import QED.Quadrature.ResidualFrom
public import QED.Quadrature.ResidualJoin
public import QED.FourLoop.SetOneC.NumFinalCode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The passage of the thirty functions through a panel

* `Close G y P u w E`: at the point `y` the functions are the approximate functions `P` at `X = u`,
  up to `E / 2 ^ 360` times the weights `w`.
* `panel_step`: from the left end of a panel to its right end.
* `panel_next`: from the right end of a panel to the left end of the next one.
-/

@[expose] public section

open Set
namespace QED.FourLoop.QuenchedLoop.Num
noncomputable section
open QED.Quadrature.Residual

/-- At the point `y` the functions `G` are the approximate functions `P` at `X = u`, up to the
errors `E / 2 ^ 360`, relative to the weights `w`. -/
def Close (G : ℝ → Fin 30 → ℝ) (y : ℝ) (P : List Code) (u : ℤ) (w : List ℕ) (E : ℕ) : Prop :=
  ∀ i : Fin 30, |G y i - val 365 360 (P.getD i nil) u| ≤ (w.getD i 0 : ℝ) * (E / 2 ^ 360)

/-- The numbers of a panel of length `2 s / m`: the growth `x / y` over the panel is at most `c`,
and the error `E` at the left end with the residual `dn / dd` gives at most `E'` at the right end.
-/
def stepTest (p x y c s m dn dd E E' : ℕ) : Bool :=
  and (Nat.ble (Nat.mul x (Nat.mul 2 s)) (Nat.mul c (Nat.mul y m)))
    (Nat.ble (Nat.mul (Nat.pow 3 c) (Nat.add (Nat.mul E (Nat.mul dd m))
      (Nat.mul (Nat.mul dn (Nat.mul 2 s)) (Nat.pow 2 p)))) (Nat.mul E' (Nat.mul dd m)))

/-- **From the left end of a panel to its right end.** -/
theorem panel_step {G : ℝ → Fin 30 → ℝ} (hG : IsSol G) {k b wd n g δ x y dn dd s c : ℕ} {A : ℤ}
    {m : ℕ} {D : Code} {P : List Code} {R : List Row} {w : List ℕ} {p E E' : ℕ} {u v : ℝ}
    (hp : p = 360) (hw : w.length = 30) (hA : 0 < A) (hB : A + 2 * (s : ℤ) < m)
    (h4 : errAll (n * (g * dd)) (dn * (2 ^ p * ((1 : ℤ).toNat * s * δ))) R w = true)
    (h0 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      Nat.ble 1 dd && decide ((0 : ℤ) < 1) && Nat.beq P.length w.length && noInh R) = true)
    (h1 : rows b 365 wd 0 n D P P R = true)
    (h2 : matchAll b g (A + 1 * (s : ℕ)) (1 * (s : ℕ)) m D R (systemDen ++ List.replicate k 0)
      systemNum = true)
    (h3 : rateAll A 1 m δ x y w (systemDen ++ List.replicate k 0) systemNum s = true)
    (t : stepTest p x y c s m dn dd E E' = true)
    (hu : u = A / m) (hv : v = (A + 2 * s) / m) (h : Close G u P (-1) w E) :
    Close G v P 1 w E' := by
  rw [Close, ← hp] at h ⊢
  have h0' := h0
  simp only [Bool.and_eq_true] at h0'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hy⟩, -⟩, hs⟩, -⟩, hdd⟩, -⟩, -⟩, -⟩ := h0'
  replace hm : (0 : ℝ) < m := by exact_mod_cast Nat.le_of_ble_eq_true hm
  replace hy : (0 : ℝ) < y := by exact_mod_cast Nat.le_of_ble_eq_true hy
  replace hs : (0 : ℝ) < s := by exact_mod_cast Nat.le_of_ble_eq_true hs
  replace hdd : (0 : ℝ) < dd := by exact_mod_cast Nat.le_of_ble_eq_true hdd
  have hr : rad 1 s m = s / m := by rw [rad]; push_cast; ring
  have hr0 : 0 < rad 1 s m := by rw [hr]; positivity
  have ea : mid A 1 s m - rad 1 s m = u := by rw [hu, mid, rad]; push_cast; ring
  have eb : mid A 1 s m + rad 1 s m = v := by rw [hv, mid, rad]; push_cast; ring
  have xa : (u - mid A 1 s m) / rad 1 s m = ((-1 : ℤ) : ℝ) := by
    rw [← ea]; push_cast; field_simp; ring
  have xb : (v - mid A 1 s m) / rad 1 s m = ((1 : ℤ) : ℝ) := by
    rw [← eb]; push_cast; field_simp; ring
  have huv : u ≤ v := by linarith
  have u0 : 0 < u := by rw [hu]; exact div_pos (by exact_mod_cast hA) hm
  have v1 : v < 1 := by rw [hv, div_lt_one hm]; exact_mod_cast hB
  have key := panel_from (p := p) hw (Y := G) (e := E / 2 ^ p) (τ := u) (fun t ht =>
      (hG t (by rw [ea, eb] at ht; exact ⟨u0.trans_le ht.1, ht.2.trans_lt v1⟩)).congr_deriv (by
        funext i; exact Finset.sum_congr rfl fun j _ => by rw [gmat_append]))
    h0 h1 h2 h3 h4 (by rw [ea, eb]; exact ⟨le_rfl, huv⟩) (fun i => by
      rw [fn, xa]; exact h i)
  rw [stepTest, Bool.and_eq_true] at t
  have t1 : (x : ℝ) * (2 * s) ≤ c * (y * m) := by exact_mod_cast Nat.le_of_ble_eq_true t.1
  have t2 : (3 : ℝ) ^ c * (E * (dd * m) + dn * (2 * s) * 2 ^ p) ≤ E' * (dd * m) := by
    exact_mod_cast Nat.le_of_ble_eq_true t.2
  intro i
  have h5 := key v (by rw [ea, eb]; exact ⟨huv, le_rfl⟩) i
  rw [fn, xb] at h5
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine FourLoop.DressedLoop.Num.Final.exp_step (c := c) ?_ (by positivity) ?_
  · rw [hr, div_mul_eq_mul_div, div_le_iff₀ hy]
    calc (x : ℝ) * (2 * (s / m)) = x * (2 * s) / m := by ring
      _ ≤ c * (y * m) / m := div_le_div_of_nonneg_right t1 hm.le
      _ = c * y := by field_simp
  · rw [hr]
    have hz : (0 : ℝ) < 2 ^ p := by positivity
    generalize (2 : ℝ) ^ p = z at t2 hz ⊢
    have hq : 0 < z * (dd * m) := by positivity
    calc (3 : ℝ) ^ c * (E / z + dn / dd * (2 * (s / m)))
        = (3 : ℝ) ^ c * (E * (dd * m) + dn * (2 * s) * z) / (z * (dd * m)) := by field_simp
      _ ≤ E' * (dd * m) / (z * (dd * m)) := div_le_div_of_nonneg_right t2 hq.le
      _ = E' / z := by field_simp

/-- The numbers of a common end point: the quotient of the weights is at most `x / y` and the jump
is at most `η`. -/
def nextTest (η x y E E' : ℕ) : Bool :=
  and (Nat.ble 1 y) (Nat.ble (Nat.add (Nat.mul x E) (Nat.mul η y)) (Nat.mul E' y))

/-- **From the right end of a panel to the left end of the next one.** -/
theorem panel_next {G : ℝ → Fin 30 → ℝ} {v : ℝ} {η x y E E' : ℕ} {P P' : List Code}
    {w w' : List ℕ} (hw : w'.length = 30) (h : joinAll 365 365 η x y P P' w w' = true)
    (t : nextTest η x y E E' = true) (hN : Close G v P 1 w E) : Close G v P' (-1) w' E' := by
  rw [nextTest, Bool.and_eq_true] at t
  have hy : 0 < y := Nat.le_of_ble_eq_true t.1
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have t2 : (x : ℝ) * E + η * y ≤ E' * y := by exact_mod_cast Nat.le_of_ble_eq_true t.2
  intro i
  have h1 := panel_join (p := 360) (e := E / 2 ^ 360)
    (Y := fun i => if h : i < 30 then G v ⟨i, h⟩ else 0) hy (by positivity) h (fun j hj => by
      have hj' : j < 30 := by rwa [hw] at hj
      simp only [hj', dite_true]
      exact_mod_cast hN ⟨j, hj'⟩) i (by rw [hw]; exact i.2)
  simp only [i.2, dite_true, Fin.eta] at h1
  push_cast
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, div_add' _ _ _ hy'.ne', div_le_iff₀ hy']
  exact t2

end
end QED.FourLoop.QuenchedLoop.Num
end
