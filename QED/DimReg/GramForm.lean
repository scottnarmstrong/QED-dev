/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussForm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Values of integrals with several external momenta, from the quadratic form of the exponent

The definitions of `GaussForm` for `X` external momenta in place of one. A `GramForm L X K` has `K`
variables, those of the lines and those of the numerators. Each variable `h` has a real symmetric
form `B h` in the `L` loop momenta and the `X` external momenta and a real constant `m h`. The
scalar products of the external momenta are given by a matrix `G`.

* `gauss d G y`: the integral over the loop momenta, with the measure `π ^ (-d / 2) dᵈp`, of the
  exponential of `-∑ h, y h (B h (p, p) + m h)`;
* `dens g d G n k`: the density of the label `n` in the parameters of the lines `g`. The powers are
  lifted by the orders `k` of derivatives;
* `Lines g`: the conditions on the lines;
* `IsVal g d G n v`: all these densities have the value `v` in the sense of `DilVal.HasVal`;
* `Valued g d G`: each label has a value; `val g d G n` is this value.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.GaussForm (Off Lift exists_lift)

namespace QED.DimReg

/-- **The exponent**: for each variable a quadratic form in the loop momenta and the external
momenta, and a number. -/
structure GramForm (L X K : ℕ) where
  /-- The quadratic form of a variable. -/
  B : Fin K → Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ
  /-- The constant of a variable. -/
  m : Fin K → ℝ

/-- The quadratic form of the external momenta after the integration over the loop momenta. -/
noncomputable def schurExt {L X : ℕ} (Q : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ) :
    Matrix (Fin X) (Fin X) ℝ :=
  Q.toBlocks₂₂ - Q.toBlocks₂₁ * Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂

namespace GramForm

variable {L X K N : ℕ} (E : GramForm L X K) (g : Fin N ↪ Fin K) (d : ℝ)
  (G : Matrix (Fin X) (Fin X) ℝ)

/-- The quadratic form at the parameters `y`. -/
def Q (y : Fin K → ℝ) : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ := ∑ h, y h • E.B h

/-- The integral over the loop momenta of the exponential. -/
noncomputable def gauss (y : Fin K → ℝ) : ℝ :=
  (E.Q y).toBlocks₁₁.det ^ (-d / 2) *
    Real.exp (-(∑ h, y h * E.m h) - (G * schurExt (E.Q y)).trace)

/-- **The conditions on the lines `g`**: each line has the square of one combination of the
momenta, with a loop momentum in it, and a constant that is not negative; without numerators the
determinant is not identically `0`. -/
structure Lines : Prop where
  symm : ∀ h, (E.B h).IsSymm
  line : ∀ i, ∃ u : Fin L ⊕ Fin X → ℝ, E.B (g i) = vecMulVec u u ∧ ∃ j : Fin L, u (.inl j) ≠ 0
  mass : ∀ i, 0 ≤ E.m (g i)
  det : ∃ x : Fin N → ℝ, (∀ i, 0 < x i) ∧ (E.Q (mellinZeroExtend g x)).toBlocks₁₁.det ≠ 0

/-- **The density of the label `n`**, lifted by the orders `k`. -/
noncomputable def dens (n : Fin K → ℤ) (k : Fin K → ℕ) (x : Fin N → ℝ) : ℂ :=
  (∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) * (Complex.Gamma (n (g i) + k (g i)))⁻¹) *
    insPow k (fun y => (E.gauss d G y : ℂ)) (mellinZeroExtend g x)

/-- **`v` is the value of the label `n`**, for all lifts. -/
def IsVal (n : Fin K → ℤ) (v : ℂ) : Prop := ∀ k, Lift g n k → HasVal (E.dens g d G n k) v

/-- Each label of the lines `g` has a value. -/
def Valued : Prop := ∀ n, Off g n → ∃ v, E.IsVal g d G n v

open Classical in
/-- **The value of a label**, and `0` if it has none. -/
noncomputable def val (n : Fin K → ℤ) : ℂ :=
  if h : ∃ v, E.IsVal g d G n v then h.choose else 0

/-- The combination of values that a polynomial in the operators `n ↦ n - e_b` describes. -/
noncomputable def polyVal (n : Fin K → ℤ) (q : MvPolynomial (Fin K) ℝ) : ℂ :=
  ∑ α ∈ q.support, (q.coeff α : ℂ) * E.val g d G fun b => n b - α b

variable {E g d G} {n : Fin K → ℤ} {v : ℂ}

theorem IsVal.unique (hn : Off g n) {v' : ℂ} (h : E.IsVal g d G n v) (h' : E.IsVal g d G n v') :
    v = v' := by
  obtain ⟨k, hk⟩ := exists_lift hn
  exact (h k hk).unique (h' k hk)

theorem IsVal.val_eq (hn : Off g n) (h : E.IsVal g d G n v) : E.val g d G n = v := by
  have h' : ∃ v, E.IsVal g d G n v := ⟨v, h⟩
  rw [val, dite_eq_left h']
  exact h'.choose_spec.unique hn h

theorem Valued.isVal (h : E.Valued g d G) (hn : Off g n) :
    E.IsVal g d G n (E.val g d G n) := by
  obtain ⟨v, hv⟩ := h n hn
  rwa [hv.val_eq hn]

end GramForm

end QED.DimReg
