/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPathOrigin
public import QED.FourLoop.SetOneC.NumFinalEnclosure
public import QED.FourLoop.SetOneC.NumFinalCode
public import QED.FourLoop.SetOneC.NumStartStatement
public import QED.FourLoop.SetOneC.NumOuterSystem
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the values at the end of the first panel

The fifteen functions, the three constants and the two integrals at `x = 1 / 2`, as combinations of
`1`, `2 log 2` and `7 ζ(3)` with rational coefficients. This is the hypothesis of
`Final.start_change`.
-/

@[expose] public section

open Real Set MeasureTheory QED.Polylog QED.TwoLoop.UnitVPLink QED.Quadrature.ListPoly
  QED.Quadrature.Residual QED.FourLoop.DressedLoop.Num.Final

namespace QED.FourLoop.DressedLoop.Num.Path

noncomputable section

/-- The rational coefficients at `x = 1 / 2` from the solution `P` and the primitives `J`, `J'`. -/
def endCoef (a p Λ : ℕ) (P : List Code) (J J' : Code) (j : Fin 20) : ℚ :=
  (if (j : ℕ) < 18 then (Final.atOne a (P.getD j nil) : ℚ) else
    if (j : ℕ) = 18 then (Final.atOne a J - origin a [J] 0 : ℚ) else
      (Final.atOne a J' - origin a [J'] 0 : ℚ)) /
      (Λ * 2 ^ p)

section
variable (a p Λ : ℕ) (P : List Code) (J J' : Code)

theorem endCoef_lt {j : Fin 20} (hj : (j : ℕ) < 18) : (endCoef a p Λ P J J' j : ℝ) =
    (Final.atOne a (P.getD j nil) : ℝ) / (Λ * 2 ^ p) := by
  rw [endCoef, ite_eq_left hj]; push_cast; rfl

theorem endCoef_eighteen : (endCoef a p Λ P J J' 18 : ℝ) =
    (Final.atOne a J - origin a [J] 0 : ℝ) / (Λ * 2 ^ p) := by
  rw [endCoef, ite_eq_right (by decide), ite_eq_left (by decide)]; push_cast; rfl

theorem endCoef_nineteen : (endCoef a p Λ P J J' 19 : ℝ) =
    (Final.atOne a J' - origin a [J'] 0 : ℝ) / (Λ * 2 ^ p) := by
  rw [endCoef, ite_eq_right (by decide), ite_eq_right (by decide)]; push_cast; rfl

end

theorem coef_sum {Λ : ℕ} (hΛ : 0 < Λ) (p : ℕ) (u : Fin 3 → ℝ) :
    ∑ σ, originCoef Λ σ * (u σ / 2 ^ p) = u 0 / (Λ * 2 ^ p) + u 1 / (Λ * 2 ^ p) * (2 * log 2) +
      u 2 / (Λ * 2 ^ p) * (7 * zeta3) := by
  have hΛ' : (Λ : ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_three]
  simp only [originCoef, Matrix.cons_val]
  field_simp

/-- **The end of the first panel.** The numbers `B` and `η` bound the errors; everything else is a
finite test. The tests `t` belong to the system, `u` and `v` to the two integrals. -/
theorem first_panel_end {b a wd n p g δ x y x₁ y₁ T s Λ m₁ : ℕ} {H₁ : ℤ} {D : Code}
    {P : Fin 3 → List Code} {R : List Row} {w : List ℕ} (hw : w.length = 18)
    (t0 : (Nat.ble 1 2 && Nat.ble 1 m₁ && Nat.ble 1 y && Nat.ble 1 y₁ && Nat.ble 1 x₁ &&
      Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g && decide ((0 : ℤ) < 1) && decide (0 < H₁) &&
      decide (0 < hd (tl firstDen)) && decide (2 * H₁ * s * (2 : ℕ) = 1 * m₁) && noInh R) = true)
    (hΛ : 0 < Λ) (hP : ∀ σ, (P σ).length = 18)
    (t1 : ∀ σ, rows b a wd 5 n D (P σ) (P σ) R = true)
    (t2 : matchAll b g 0 1 2 D R firstDen firstNum = true)
    (t3 : rateAll 0 H₁ m₁ δ x y w ((tl firstDen).map (Int.mul (hd (tl firstDen))))
      (rests (tl firstDen) firstNum) s = true)
    (t4 : errAll 1 T R w = true) (t5 : signs x₁ y₁ (tl firstDen) firstNum w = true)
    (t6 : originTest a p Λ P = true)
    -- the integrals
    {b' wd' n' g' δ' x' y' s' m' : ℕ} {H' : ℤ} {D' : Code} {J J' : Fin 3 → Code} {ρ ρ' : Row}
    (u0 : (Nat.ble 1 2 && Nat.ble 1 m' && Nat.ble 1 y' && Nat.ble 1 δ' && Nat.ble 1 s' &&
      Nat.ble 1 g' && decide ((0 : ℤ) < 1) && decide (0 < H') &&
      decide (2 * H' * s' * (2 : ℕ) = 1 * m') && Nat.beq ρ.f.len 0) = true)
    (u1 : ∀ σ, row b' a wd' 4 n' D' (P σ) (J σ) ρ = true)
    (u2 : matchAll b' g' 0 1 2 D' [ρ] (startDen ++ List.replicate 7 0)
      [startNum.getD 0 []] = true)
    (u3 : rateAll 0 H' m' δ' x' y' w (startDen.drop 4 ++ List.replicate 7 0)
      [startNum.getD 0 []] s' = true)
    (v0 : Nat.beq ρ'.f.len 0 = true)
    (v1 : ∀ σ, row b' a wd' 4 n' D' (P σ) (J' σ) ρ' = true)
    (v2 : matchAll b' g' 0 1 2 D' [ρ'] (startDen ++ List.replicate 7 0)
      [startNum.getD 1 []] = true)
    (v3 : rateAll 0 H' m' δ' x' y' w (startDen.drop 4 ++ List.replicate 7 0)
      [startNum.getD 1 []] s' = true)
    -- the errors
    {B : ℝ} {η : Fin 20 → ℚ} (hB : originErr n p g T x y m₁ δ Λ ≤ B)
    (hη : ∀ j : Fin 20, (j : ℕ) < 18 → (w.getD j 0 : ℝ) * (B / 16) ≤ η j)
    (hη₁ : primErr 4 n' p g' ρ.e 17 (w.getD 0 0) (1 / 2) 2 (m' * δ' / m' ^ 13) (11 / Λ) (x' / y') B
      / 2 ≤ η 18)
    (hη₂ : primErr 4 n' p g' ρ'.e 17 (w.getD 0 0) (1 / 2) 2 (m' * δ' / m' ^ 13) (11 / Λ) (x' / y') B
      / 2 ≤ η 19) (j : Fin 20) :
    |startFun j - (endCoef a p Λ (P 0) (J 0) (J' 0) j +
      endCoef a p Λ (P 1) (J 1) (J' 1) j * (2 * log 2) +
        endCoef a p Λ (P 2) (J 2) (J' 2) j * (7 * zeta3))| ≤ η j := by
  have he : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), ∀ i, |originFun w.length t i -
      mix a p P (originCoef Λ) (1 / 2) t i| ≤ (w.getD i 0 : ℝ) * (B * t ^ 4) := fun t ht i =>
    ((first_panel Outer.systemStatement startStatement hw t0 hΛ hP t1 t2 t3 t4 t5 t6 t ht i).trans
      (originErr_le n p g T x y m₁ δ Λ ht)).trans (by have := ht.1; gcongr)
  have hK : photonVar (1 / 2) = 1 / 2 := by unfold photonVar; norm_num
  have ho (C : Code) : val a p C 0 = origin a [C] 0 / 2 ^ p := Path.val_zero a p [C] 0
  have int (i : ℕ) (F : ℝ → (Fin 15 → ℝ) → ℝ) (I : Fin 3 → Code) (ε : ℝ)
      (h : |(∫ t in (0 : ℝ)..1 / 2, (1 - t) * F (photonVar t) (outer (photonVar t))) -
        ∑ σ, originCoef Λ σ * (val a p (I σ) 1 - val a p (I σ) 0)| ≤ ε) :
      |(∫ t in (0 : ℝ)..1 / 2, integrand F t) -
        ((Final.atOne a (I 0) - origin a [I 0] 0 : ℝ) / (Λ * 2 ^ p) +
          (Final.atOne a (I 1) - origin a [I 1] 0 : ℝ) / (Λ * 2 ^ p) * (2 * log 2) +
          (Final.atOne a (I 2) - origin a [I 2] 0 : ℝ) / (Λ * 2 ^ p) * (7 * zeta3))| ≤ ε := by
    have e : ∑ σ, originCoef Λ σ * (val a p (I σ) 1 - val a p (I σ) 0) =
        ∑ σ, originCoef Λ σ * ((Final.atOne a (I σ) - origin a [I σ] 0 : ℝ) / 2 ^ p) :=
      Finset.sum_congr rfl fun σ _ => by rw [Final.val_one, ho, sub_div]
    rw [e, coef_sum hΛ p fun σ => (Final.atOne a (I σ) - origin a [I σ] 0 : ℝ)] at h
    exact h
  rcases lt_or_ge (j : ℕ) 18 with hj | hj
  · have h1 := he (1 / 2) ⟨by norm_num, le_rfl⟩ ⟨j, hw ▸ hj⟩
    have h2 : mix a p P (originCoef Λ) (1 / 2) (1 / 2) (⟨j, hw ▸ hj⟩ : Fin w.length) =
        ∑ σ, originCoef Λ σ * ((Final.atOne a ((P σ).getD j nil) : ℝ) / 2 ^ p) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [fn, sub_zero, div_self (by norm_num), Final.val_one]
    rw [h2, coef_sum hΛ p fun σ => (Final.atOne a ((P σ).getD j nil) : ℝ), originFun, hK] at h1
    have h3 : startFun j = (firstVals (1 / 2) (outer (1 / 2))).getD j 0 := by
      rw [startFun]
      exact List.getD_append _ _ _ _ hj
    rw [h3, endCoef_lt _ _ _ _ _ _ hj, endCoef_lt _ _ _ _ _ _ hj, endCoef_lt _ _ _ _ _ _ hj]
    refine h1.trans (le_trans (le_of_eq ?_) (hη j hj))
    change (w.getD j 0 : ℝ) * (B * (1 / 2) ^ 4) = (w.getD j 0 : ℝ) * (B / 16)
    ring
  · have hj2 : j = 18 ∨ j = 19 := by omega
    rcases hj2 with rfl | rfl
    · have h := int 0 polRow J _ (first_integral Outer.systemStatement 0 polRow
        (fun A y => start_row_0 A y) hw u0 hP u1 u2 u3 he).2
      rw [endCoef_eighteen, endCoef_eighteen, endCoef_eighteen]
      exact h.trans hη₁
    · have h := int 1 polPi J' _ (first_integral (ρ := ρ') Outer.systemStatement 1 polPi
        (fun A y => start_row_1 A y) hw (by
          rw [Bool.and_eq_true] at u0 ⊢; exact ⟨u0.1, v0⟩) hP v1 v2 v3 he).2
      rw [endCoef_nineteen, endCoef_nineteen, endCoef_nineteen]
      exact h.trans hη₂

end

end QED.FourLoop.DressedLoop.Num.Path

end
