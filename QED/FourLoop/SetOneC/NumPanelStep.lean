/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPathSystem
public import QED.FourLoop.SetOneC.NumOuterSystem
public import QED.Quadrature.ResidualJoin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group I(c), decimals: one regular panel

The functions `secondFun` solve the second form of the system on `(0, 1)`. For a panel inside this
interval, `panel_step` turns an error bound at the left end point into one at the right end point.
The hypotheses on the data are finite tests; the errors are counted in units of `2 ^ (-q)`.
-/

@[expose] public section

open Set QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.Panel

noncomputable section

/-- The test of the end points and of the errors. The panel `[A / m, (A + 2 H s) / m]` is inside
`(0, 1)`, there are `N` functions, `k` is at least eight times the exponent of the growth, and the
error `U` at the left end point becomes at most `V` at the right end point. The number
`11332 / 10000` is an upper bound of `exp (1 / 8)`. -/
def stepTest (N q k U V : ℕ) (A H : ℤ) (m x y dn dd s : ℕ) (w : List ℕ) : Bool :=
  Nat.beq w.length N && decide (0 < A) && decide (A + 2 * H * (s : ℤ) < (m : ℤ)) &&
    Nat.ble (8 * (x * (2 * H.toNat * s))) (k * (y * m)) &&
    Nat.ble (11332 ^ k * (U * (dd * m) + dn * (2 * H.toNat * s) * 2 ^ q))
      (V * (10000 ^ k * (dd * m)))

/-- `exp t ≤ 1.1332 ^ k` if `8 t ≤ k`. -/
theorem exp_le_pow {t : ℝ} {k : ℕ} (h : 8 * t ≤ k) : Real.exp t ≤ (11332 / 10000 : ℝ) ^ k := by
  have h₁ : Real.exp (1 / 8) ≤ 11332 / 10000 := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by norm_num) ?_
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  calc Real.exp t ≤ Real.exp (k * (1 / 8)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (1 / 8) ^ k := Real.exp_nat_mul _ _
    _ ≤ _ := by gcongr

/-- `panel_forward` for a system of `N` functions, where `N` is the length of the list of the
weights. -/
theorem panel_forward_of_length {N b a wd n p g δ x y dn dd s : ℕ} {A H : ℤ} {m : ℕ} {D : Code}
    {P : List Code} {R : List Row} {w : List ℕ} {d : List ℤ} {G : List (List (List ℤ))}
    {Y : ℝ → Fin N → ℝ} {e : ℝ} (hN : w.length = N)
    (hY : ∀ t ∈ Icc ((A : ℝ) / m) ((A + 2 * H * s) / m), HasDerivWithinAt Y
      (fun i => ∑ j, gmat d G t i j * Y t j) (Icc ((A : ℝ) / m) ((A + 2 * H * s) / m)) t)
    (h0 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      Nat.ble 1 dd && decide (0 < H) && Nat.beq P.length w.length && noInh R) = true)
    (h1 : rows b a wd 0 n D P P R = true)
    (h2 : matchAll b g (A + H * (s : ℕ)) (H * (s : ℕ)) m D R d G = true)
    (h3 : rateAll A H m δ x y w d G s = true)
    (h4 : errAll (n * (g * dd)) (dn * (2 ^ p * (H.toNat * s * δ))) R w = true)
    (he : ∀ i, |Y (A / m) i - val a p (P.getD i nil) (-1)| ≤ (w.getD i 0 : ℝ) * e) (i : Fin N) :
    |Y ((A + 2 * H * s) / m) i - val a p (P.getD i nil) 1| ≤
      (w.getD i 0 : ℝ) *
        (Real.exp (x / y * (2 * H * s / m)) * (e + dn / dd * (2 * H * s / m))) := by
  subst hN
  exact panel_forward hY h0 h1 h2 h3 h4 he i

/-- **One regular panel for the functions of the system.** The hypotheses `h0` to `h5` are finite
tests of the data. The denominator `Path.secondDen` is given with `z` zeros at its end, which fix
the common length of the lists. -/
theorem panel_step {b a wd n p g δ x y dn dd s z q k U V : ℕ} {A H : ℤ} {m : ℕ} {D : Code}
    {P : List Code} {R : List Row} {w : List ℕ} {l r : ℝ} (hl : l = A / m)
    (hr : r = (A + 2 * H * s) / m)
    (h0 : (Nat.ble 1 m && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g &&
      Nat.ble 1 dd && decide (0 < H) && Nat.beq P.length w.length && noInh R) = true)
    (h1 : rows b a wd 0 n D P P R = true)
    (h2 : matchAll b g (A + H * (s : ℕ)) (H * (s : ℕ)) m D R
      (Path.secondDen ++ List.replicate z 0) Path.secondNum = true)
    (h3 : rateAll A H m δ x y w (Path.secondDen ++ List.replicate z 0) Path.secondNum s = true)
    (h4 : errAll (n * (g * dd)) (dn * (2 ^ p * (H.toNat * s * δ))) R w = true)
    (h5 : stepTest 20 q k U V A H m x y dn dd s w = true)
    (he : ∀ i : Fin 20, |Path.secondFun l i - val a p (P.getD i nil) (-1)| ≤
      (w.getD i 0 : ℝ) * (U / 2 ^ q)) (i : Fin 20) :
    |Path.secondFun r i - val a p (P.getD i nil) 1| ≤ (w.getD i 0 : ℝ) * (V / 2 ^ q) := by
  have h0' := h0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hy⟩, -⟩, -⟩, -⟩, hd⟩, hH⟩, -⟩, -⟩ := h0'
  simp only [stepTest, Bool.and_eq_true, decide_eq_true_eq] at h5
  obtain ⟨⟨⟨⟨hN, hA⟩, hB⟩, hk⟩, hV⟩ := h5
  replace hN : w.length = 20 := Nat.eq_of_beq_eq_true hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.le_of_ble_eq_true hm
  have hy' : (0 : ℝ) < y := by exact_mod_cast Nat.le_of_ble_eq_true hy
  have hd' : (0 : ℝ) < dd := by exact_mod_cast Nat.le_of_ble_eq_true hd
  have hT : ((H.toNat : ℕ) : ℝ) = H := by exact_mod_cast Int.toNat_of_nonneg hH.le
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hB' : (A + 2 * H * s : ℝ) < m := by exact_mod_cast hB
  have hY : ∀ t ∈ Icc ((A : ℝ) / m) ((A + 2 * H * s) / m), HasDerivWithinAt Path.secondFun
      (fun i => ∑ j : Fin 20, gmat (Path.secondDen ++ List.replicate z 0) Path.secondNum t i j *
        Path.secondFun t j) (Icc ((A : ℝ) / m) ((A + 2 * H * s) / m)) t := by
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(by positivity : (0 : ℝ) < A / m).trans_le ht.1, ht.2.trans_lt ((div_lt_one hm').2 hB')⟩
    simp only [gmat_append]
    exact (Path.hasDerivAt_secondFun Outer.systemStatement ht').hasDerivWithinAt
  have key := panel_forward_of_length hN hY h0 h1 h2 h3 h4 (hl ▸ he) i
  rw [← hr] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hk' : 8 * (x / y * (2 * H * s / m) : ℝ) ≤ k := by
    have h₁ : (8 * (x * (2 * H.toNat * s)) : ℝ) ≤ k * (y * m) := by
      exact_mod_cast Nat.le_of_ble_eq_true hk
    rw [hT] at h₁
    calc _ = 8 * (x * (2 * H * s)) / (y * m : ℝ) := by field_simp
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 h₁
  have hV' : (11332 ^ k * (U * (dd * m) + dn * (2 * H.toNat * s) * 2 ^ q) : ℝ) ≤
      V * (10000 ^ k * (dd * m)) := by exact_mod_cast Nat.le_of_ble_eq_true hV
  rw [hT] at hV'
  calc _ ≤ (11332 / 10000 : ℝ) ^ k * (U / 2 ^ q + dn / dd * (2 * H * s / m)) := by
        gcongr
        exact exp_le_pow hk'
    _ = (11332 ^ k * (U * (dd * m) + dn * (2 * H * s) * 2 ^ q) : ℝ) /
          (10000 ^ k * (dd * m)) / 2 ^ q := by
        rw [div_pow]
        field_simp
    _ ≤ _ := by
        gcongr
        exact (div_le_iff₀ (by positivity)).2 hV'

/-- **The passage to the next panel** for `N` functions, with the errors in units of `2 ^ (-p)`. -/
theorem panel_next {N a a' p η x y V U : ℕ} {P P' : List Code} {w w' : List ℕ} {Y : Fin N → ℝ}
    (hN : w'.length = N) (hy : 0 < y) (h : joinAll a a' η x y P P' w w' = true)
    (hU : x * V + η * y ≤ y * U)
    (he : ∀ i : Fin N, |Y i - val a p (P.getD i nil) 1| ≤ (w.getD i 0 : ℝ) * (V / 2 ^ p))
    (i : Fin N) :
    |Y i - val a' p (P'.getD i nil) (-1)| ≤ (w'.getD i 0 : ℝ) * (U / 2 ^ p) := by
  subst hN
  have key := panel_join (p := p) (e := V / 2 ^ p)
    (Y := fun i => if hi : i < w'.length then Y ⟨i, hi⟩ else 0) hy (by positivity) h
    (fun i hi => by simpa only [dite_eq_left hi] using he ⟨i, hi⟩) i i.2
  simp only [i.2, dite_eq_left] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hU' : (x * V + η * y : ℝ) ≤ y * U := by exact_mod_cast hU
  calc (x / y * (V / 2 ^ p) + η / 2 ^ p : ℝ) = (x * V + η * y) / y / 2 ^ p := by field_simp
    _ ≤ _ := by
        gcongr
        exact (div_le_iff₀ hy').2 (by linarith)

end

end QED.FourLoop.DressedLoop.Num.Panel

end
