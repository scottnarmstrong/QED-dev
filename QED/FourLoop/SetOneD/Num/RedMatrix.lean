/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedData
public import QED.FourLoop.SetOneD.Num.Rel.Link
public import QED.FourLoop.SetOneD.Num.Rel.Sectors

/-!
# The reduction to a closed system

`reduction ρ z` is the reduction of the renormalized function to 38 values of labels, and the
closed system of 29 functions. The functions `ρ` and the number `z` occur only in the first row of
the combinations. The matrix `aMat` of the limit system does not depend on them.

The lists contain the coefficients for the masters times powers of `d - 4` (`scale`). In these
terms the derivatives have no pole at `d = 4`.
-/

@[expose] public section

open QED.Quadrature.ListPoly (ev)

namespace QED.FourLoop.QuenchedLoop.Num.Red

noncomputable section

/-- The packed labels of the masters. The last two are used at rest. -/
def masterKeys : List ℕ :=
  [2845272668023, 1401879558007, 2501406848887, 2501423626103, 2570126325623, 2570126329719,
    1470599034743, 2363984672631, 2432688420727, 2501406852983, 2501406849143, 2707565279095,
    2707565344631, 439804659847, 508524136583, 645963217015, 645963221111, 714682693751,
    714682697847, 852121651319, 1058280081271, 1126999558007, 1333157988215, 714682759287,
    1126999623543, 1126999562103, 27487790967, 1745475827575, 1745476876151, 1745475831671,
    2020354783095, 2226513213303, 2432687372151, 2432704149367, 2982711621495, 2982980056951,
    164926748535, 508524132215]

/-- The denominator of the row `i` of the limit system. -/
def aDen (i : ℕ) (s : ℝ) : ℝ :=
  let e := aExp.getD i []
  aCon.getD i 0 * (s ^ e.getD 0 0 * (s + 1) ^ e.getD 1 0 * (s + 2) ^ e.getD 2 0 *
    (s + 4) ^ e.getD 3 0 * (s + 16) ^ e.getD 4 0)

theorem aCon_ne : ∀ i < 29, aCon.getD i 0 ≠ 0 := by decide +kernel

theorem aDen_ne {i : ℕ} (hi : i < 29) {s : ℝ} (hs : 0 < s) : aDen i s ≠ 0 := by
  have h1 : (aCon.getD i 0 : ℝ) ≠ 0 := by exact_mod_cast aCon_ne i hi
  rw [aDen]
  exact mul_ne_zero h1 (by positivity)

/-- **The matrix of the limit system.** -/
def aMat (s : ℝ) (i j : Fin 29) : ℝ := ev ((aNum.getD i []).getD j []) s / aDen i s

/-- The matrix of the system for `d < 4`. -/
def bMat (d s : ℝ) (i j : Fin 29) : ℝ :=
  aMat s i j + (d - 4) * if (j : ℕ) = 2 then ev (aLam.getD i []) s / aDen i s else 0

/-- The derivatives of the masters, in the terms of the lists. -/
def slopeF (d s : ℝ) (a b : ℕ) : ℝ := ((slopes.getD a []).getD b .o).val fac (d - 4) s

/-- The four sums, in the terms of the lists. -/
def sumF (d s : ℝ) (w a : ℕ) : ℝ := ((sums.getD w []).getD a .o).val fac (d - 4) s

/-- The combinations for `d` close to `4`, in the terms of the lists. -/
def combF (d s : ℝ) (i a : ℕ) : ℝ :=
  pv ((combNum.getD i []).getD a []) (d - 4) s /
    ((d - 4) ^ 4 * (442368 * (s ^ 4 * (s + 1) ^ 3 * (s + 2) ^ 2 * (s + 4) ^ 4)))

/-- The combinations, in the terms of the lists. The first one is the renormalized function without
`z insertOne d`. -/
def rowF (ρ : ℝ → ℝ) (z d s : ℝ) (i a : ℕ) : ℝ :=
  if i = 0 then ∑ w : Fin 4, factor ρ z d w * sumF d s w a else combF d s i a

/-- The rows of the derivatives of the first component, `c (k + 1) = c k' + c k A`. -/
def chain : ℕ → ℝ → Fin 29 → ℝ
  | 0 => fun _ => Pi.single 0 1
  | k + 1 => fun s j => deriv (fun s => chain k s j) s + ∑ i, chain k s i * aMat s i j

/-- **The reduction.** The remainder is defined by the identity `C' + C D = B C + R`; that it is
small is a theorem (`smallRest`). -/
def reduction (ρ : ℝ → ℝ) (z : ℝ) : Reduction where
  m := 38
  n := 29
  point a := ⟨Rel.unpack Rel.sectors (masterKeys.getD a 0), decide (36 ≤ (a : ℕ))⟩
  P d s w a := (d - 4) ^ scale.getD a 0 * sumF d s w a
  i₀ := 0
  D d s a b := (d - 4) ^ scale.getD b 0 / (d - 4) ^ scale.getD a 0 * slopeF d s a b
  C d s i a := (d - 4) ^ scale.getD a 0 * rowF ρ z d s i a
  B := bMat
  R d s i a := deriv (fun s => (d - 4) ^ scale.getD a 0 * rowF ρ z d s i a) s +
    ∑ b : Fin 38, (d - 4) ^ scale.getD b 0 * rowF ρ z d s i b *
      ((d - 4) ^ scale.getD a 0 / (d - 4) ^ scale.getD b 0 * slopeF d s b a) -
    ∑ j : Fin 29, bMat d s i j * ((d - 4) ^ scale.getD a 0 * rowF ρ z d s j a)
  A := aMat
  order a := if (a : ℕ) < 36 then scale.getD a 0 else 3
  c := chain
  s₀ := 1

end

end QED.FourLoop.QuenchedLoop.Num.Red
