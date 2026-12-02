/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Sector
public import QED.DimReg.ThreeLoopVal3

/-!
# The three-loop integrals with `ν₈ ≤ 0` through the face `x₈ = 0`

At a label `n` with `n₈ = -k ≤ 0` the factor `1/Γ(ν₈)` of the normalization turns the integral
over `x₈` into a derivative at `0` (the face theorem, one variable):
`(1/Γ(s)) ∫₀^∞ x^{s-1} g → (-1)^k g^{(k)}(0)` as `s → -k`. As in
`QED/DimReg/ThreeLoopVal3.lean`, `∂₈^k G^{-d/2} = Σⱼ (-d/2)↓ⱼ G^{-d/2-j} Aⱼ` with
`Aⱼ = (aPolys8 k)ⱼ` (`QED.DimReg.ThreeLoop.derivStep` in `x₈` only). Restricted to the face,
each monomial `c x^β` of `Aⱼ` gives a Lee–Pomeransky integral of `G₈` at the label `n' + β` in
dimension `d + 2j`, with the normalization ratio `(-1)^j (z)_{4j-|β|-k} ∏_b (n_b)_{β_b}`
(rising factorials, `z = 2d - |n'| + k`, `n'` the first eight entries of `n`). Unlike the face
`x₇ = x₈ = 0`, the entry `n₇` is arbitrary.

* `Iline8`: this combination of the continued integrals `QED.DimReg.ThreeLoop.F8.Iline` along
  the lines of `F8`; `val8`: the same combination of the values `F8.val`;
* `tendsto_Iline8`: at every label and every `d₀ ∉ ℚ`, `Iline8 → val8` as `λ → 0`.

That `Iline8` is the continuation of the nine-variable integral at labels with `n₈ ≤ 0` is the
face theorem in `x₈` alone, not proved here.
-/

@[expose] public section

open Complex Filter Topology QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (poch Irr analyticAt_poch)

namespace QED.DimReg.ThreeLoop

/-- The polynomials `Aⱼ` of `∂₈^k G^{-d/2} = Σⱼ (-d/2)↓ⱼ G^{-d/2-j} Aⱼ`. -/
def aPolys8 (k : ℕ) : List ZPoly := (derivStep 8)^[k] [[([], 1)]]

/-- The terms of a polynomial in nine variables with `x₈`-exponent `0`, in the first eight
variables. -/
def faceZ8 (P : ZPoly) : ZPoly :=
  (P.filter fun t => t.1.getD 8 0 == 0).map fun t => (t.1.take 8, t.2)

/-- The terms `(j, (β, c))` of the face restrictions of the `Aⱼ`. -/
def terms8 (n : Fin 9 → ℤ) : List (ℕ × (List ℕ × ℤ)) :=
  (List.range (ord8 n + 1)).flatMap fun j =>
    (faceZ8 ((aPolys8 (ord8 n)).getD j [])).map fun t => (j, t)

/-- The eight-variable label `n' + β`. -/
def lbl8 (n : Fin 9 → ℤ) (β : List ℕ) : Fin 8 → ℤ := fun b =>
  n (Fin.castSucc b) + β.getD b 0

/-- The coefficient of the term `(j, (β, c))` along the line, `λ ↦ (n' + λw₈, d₀ + 2h₈λ)`. -/
noncomputable def coef8 (n : Fin 9 → ℤ) (d₀ : ℂ) (j : ℕ) (β : List ℕ) (c : ℤ) (l : ℂ) : ℂ :=
  (-1) ^ (ord8 n + j) * c *
    poch (2 * lineD h8 d₀ l - ∑ b : Fin 8, lineNu w8 (lbl8 n []) l b + ord8 n)
      (4 * j - β.sum - ord8 n) *
    ∏ b : Fin 8, poch (lineNu w8 (lbl8 n []) l b) (β.getD b 0)

/-- **The combination of continued integrals of `G₈`** along the line through `n`. -/
noncomputable def Iline8 (n : Fin 9 → ℤ) (d₀ : ℂ) (l : ℂ) : ℂ :=
  ((terms8 n).map fun t =>
    coef8 n d₀ t.1 t.2.1 t.2.2 l * F8.Iline (lbl8 n t.2.1) (d₀ + 2 * t.1) l).sum

/-- **The three-loop integral at a label with `n₈ ≤ 0`**, by the derivative formula in `x₈`. -/
noncomputable def val8 (n : Fin 9 → ℤ) (d₀ : ℂ) : ℂ :=
  ((terms8 n).map fun t =>
    coef8 n d₀ t.1 t.2.1 t.2.2 0 * F8.val (lbl8 n t.2.1) (d₀ + 2 * t.1)).sum

theorem continuous_coef8 (n : Fin 9 → ℤ) (d₀ : ℂ) (j : ℕ) (β : List ℕ) (c : ℤ) :
    Continuous (coef8 n d₀ j β c) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hz : AnalyticAt ℂ (fun l => 2 * lineD h8 d₀ l - ∑ b : Fin 8, lineNu w8 (lbl8 n []) l b +
      (ord8 n : ℂ)) z := by
    unfold lineD lineNu; fun_prop
  have hp : AnalyticAt ℂ (fun l => ∏ b : Fin 8, poch (lineNu w8 (lbl8 n []) l b) (β.getD b 0))
      z :=
    Finset.analyticAt_fun_prod _ fun b _ => analyticAt_poch (by unfold lineNu; fun_prop) _
  unfold coef8
  exact ((analyticAt_const.mul (analyticAt_poch hz _)).mul hp).continuousAt

/-- **The limit at every label**: `Iline8 n d₀ λ → val8 n d₀` as `λ → 0`, for `d₀ ∉ ℚ`. -/
theorem tendsto_Iline8 (n : Fin 9 → ℤ) {d₀ : ℂ} (hd : Irr d₀) :
    Tendsto (Iline8 n d₀) (𝓝[≠] 0) (𝓝 (val8 n d₀)) := by
  refine TwoLoopSESector.tendsto_list_sum (terms8 n) fun t _ => ?_
  exact ((continuous_coef8 n d₀ t.1 t.2.1 t.2.2).tendsto 0 |>.mono_left
    nhdsWithin_le_nhds).mul (F8.tendsto_Iline (lbl8 n t.2.1) (irr_add_two_mul hd t.1))

end QED.DimReg.ThreeLoop
