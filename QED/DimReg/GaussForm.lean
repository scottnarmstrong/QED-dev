/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SchwingerJet

/-!
# Values of integrals with numerators, from the quadratic form of the exponent

A `GaussForm L K` has `K` variables, those of the lines and those of the numerators. Each variable
`h` has a real symmetric form `B h` in the `L` loop momenta and the external momentum (the last
index) and a real constant `m h`, for example a squared mass.

* `gauss d s y`: the integral over the loop momenta, with the measure `π ^ (-d / 2) dᵈp`, of the
  exponential of `-∑ h, y h (B h (p, p) + m h)`, at the squared external momentum `s`;
* `dens g d s n k`: the density of the label `n` in the parameters of the lines `g`. All powers
  `n h ≤ 0` belong to numerators. The powers are lifted by the orders `k` of derivatives;
* `Lines g s`: the conditions on the lines; they pass to a part of the lines;
* `IsVal g d s n v`: all these densities have the value `v` in the sense of `DilVal.HasVal`;
* `Valued g d s`: each label has a value; `val g d s n` is this value.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop

namespace QED.DimReg

/-- **The exponent**: a quadratic form in the momenta and a constant for each variable. The last
index is the external momentum. -/
structure GaussForm (L K : ℕ) where
  /-- The quadratic form of a variable. -/
  B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ
  /-- The constant of a variable. -/
  m : Fin K → ℝ

/-- The block of the loop momenta. -/
def loopBlock {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Q.submatrix Fin.castSucc Fin.castSucc

/-- The coefficient of the external square after the integration over the loop momenta. -/
noncomputable def schur {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : ℝ :=
  Q (Fin.last L) (Fin.last L) - (fun i : Fin L => Q i.castSucc (Fin.last L)) ⬝ᵥ
    (loopBlock Q)⁻¹.mulVec fun i => Q i.castSucc (Fin.last L)

/-- The form with the only entry `1` at the square of the external momentum. -/
def extSq (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := single (Fin.last L) (Fin.last L) 1

namespace GaussForm

variable {L K N : ℕ} (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ)

/-- The quadratic form at the parameters `y`. -/
def Q (y : Fin K → ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := ∑ h, y h • E.B h

/-- The integral over the loop momenta of the exponential. -/
noncomputable def gauss (y : Fin K → ℝ) : ℝ :=
  (loopBlock (E.Q y)).det ^ (-d / 2) * Real.exp (-(∑ h, y h * E.m h) - s * schur (E.Q y))

/-- **The conditions on the lines `g`**: each line has the square of one combination of the momenta,
with a loop momentum in it, and a constant that is not negative; without numerators the determinant
is not identically `0`. There is no condition on the external square, which is an argument only so
that the statements name it. That the integrals can be continued at a given external square is the
subject of `Family`, whose coefficients are positive. -/
structure Lines (_s : ℝ) : Prop where
  symm : ∀ h, (E.B h).IsSymm
  line : ∀ i, ∃ u : Fin (L + 1) → ℝ, E.B (g i) = vecMulVec u u ∧ ∃ j : Fin L, u j.castSucc ≠ 0
  mass : ∀ i, 0 ≤ E.m (g i)
  det : ∃ x : Fin N → ℝ, (∀ i, 0 < x i) ∧ (loopBlock (E.Q (mellinZeroExtend g x))).det ≠ 0

/-- The powers are at most `0` off the lines. -/
def Off (n : Fin K → ℤ) : Prop := ∀ b ∉ range g, n b ≤ 0

/-- The orders `k` lift the powers `n` to at least `1` on the lines and to `0` off the lines. -/
structure Lift (n : Fin K → ℤ) (k : Fin K → ℕ) : Prop where
  one_le : ∀ i, 1 ≤ n (g i) + k (g i)
  off : ∀ b ∉ range g, n b + k b = 0

/-- **The density of the label `n`**, lifted by the orders `k`. -/
noncomputable def dens (n : Fin K → ℤ) (k : Fin K → ℕ) (x : Fin N → ℝ) : ℂ :=
  (∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) * (Complex.Gamma (n (g i) + k (g i)))⁻¹) *
    insPow k (fun y => (E.gauss d s y : ℂ)) (mellinZeroExtend g x)

/-- **`v` is the value of the label `n`**, for all lifts. -/
def IsVal (n : Fin K → ℤ) (v : ℂ) : Prop := ∀ k, Lift g n k → HasVal (E.dens g d s n k) v

/-- Each label of the lines `g` has a value. -/
def Valued : Prop := ∀ n, Off g n → ∃ v, E.IsVal g d s n v

open Classical in
/-- **The value of a label**, and `0` if it has none. -/
noncomputable def val (n : Fin K → ℤ) : ℂ :=
  if h : ∃ v, E.IsVal g d s n v then h.choose else 0

/-- The combination of values that a polynomial in the operators `n ↦ n - e_b` describes. -/
noncomputable def polyVal (n : Fin K → ℤ) (q : MvPolynomial (Fin K) ℝ) : ℂ :=
  ∑ α ∈ q.support, (q.coeff α : ℂ) * E.val g d s fun b => n b - α b

variable {E g d s} {n : Fin K → ℤ} {v : ℂ}

theorem exists_lift (hn : Off g n) : ∃ k, Lift g n k := by
  classical
  refine ⟨fun b => if b ∈ range g then (1 - n b).toNat else (-n b).toNat, fun i => ?_,
    fun b hb => ?_⟩
  · simp only [mem_range_self, ite_true]; omega
  · have := hn b hb
    simp only [hb, ite_false]; omega

theorem IsVal.unique (hn : Off g n) {v' : ℂ} (h : E.IsVal g d s n v) (h' : E.IsVal g d s n v') :
    v = v' := by
  obtain ⟨k, hk⟩ := exists_lift hn
  exact (h k hk).unique (h' k hk)

theorem IsVal.val_eq (hn : Off g n) (h : E.IsVal g d s n v) : E.val g d s n = v := by
  have h' : ∃ v, E.IsVal g d s n v := ⟨v, h⟩
  rw [val, dite_eq_left h']
  exact h'.choose_spec.unique hn h

theorem Valued.isVal (h : E.Valued g d s) (hn : Off g n) :
    E.IsVal g d s n (E.val g d s n) := by
  obtain ⟨v, hv⟩ := h n hn
  rwa [hv.val_eq hn]

end GaussForm

end QED.DimReg
