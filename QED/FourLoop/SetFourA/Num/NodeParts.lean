/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalLane
public import QED.FourLoop.SetFourA.Num.NodeForm
public import QED.FourLoop.SetFourA.Num.NodeSpan

/-!
# The interface between the parts of the node evaluator

The integrand at one node is computed in parts, each in its own file. This file fixes the records
which the parts exchange, and what the numbers in them mean.

* `Yields R c`: unless the computation `c` fails, it hands to its continuation something with the
  property `R`. `Gives P x` is the case of one enclosure.
* `Scale`: the scale `x = log M`, in the upper form for `x ≥ 0` and in the lower form for `x ≤ 0`.
* `Side`: one photon at one scale. With `Q = exp x * d` the lengths are divided by `unit`, which is
  `exp x` in the upper form and `1` in the lower form, so all numbers stay bounded.
* `Angle`: one angle of the triangle, independent of the scale.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeParts
open NodeSpan NodeForm

/-- Unless it fails, the computation hands something with the property `R` to its continuation. -/
def Yields {α : Type} (R : α → Prop) (c : (α → ℕ) → ℕ) : Prop :=
  ∀ k : α → ℕ, c k ≠ 0 → ∃ a : α, R a ∧ c k = k a

theorem gives_iff {P : ℕ} {x : ℝ} {c : (Span → ℕ) → ℕ} :
    Gives P x c ↔ Yields (fun s : Span => s.Holds P x) c := Iff.rfl

/-! ### The scale -/

/-- The numbers of one scale. -/
structure Scale where
  /-- The upper form, for `x ≥ 0`. -/
  up : Bool
  /-- `exp (-2 x)` in the upper form, `exp (2 x)` in the lower form. -/
  square : Span
  /-- `1` in the upper form, `exp x` in the lower form. -/
  length : Span
  /-- `2 x` in the upper form, `0` in the lower form. -/
  double : Span

/-- The meaning of the numbers. -/
structure Scale.Holds (P : ℕ) (S : Scale) (x : ℝ) : Prop where
  sign : if S.up then 0 ≤ x else x ≤ 0
  square : S.square.Holds P (if S.up then Real.exp (-2 * x) else Real.exp (2 * x))
  length : S.length.Holds P (if S.up then 1 else Real.exp x)
  double : S.double.Holds P (if S.up then 2 * x else 0)

/-- The unit of the lengths. -/
noncomputable def unit (up : Bool) (x : ℝ) : ℝ := if up then Real.exp x else 1

/-! ### One photon -/

/-- The numbers of one photon with the length `Q`. -/
structure Side where
  /-- `Q / unit`. -/
  length : Span
  /-- `√(Q ^ 2 + 4) / unit`. -/
  root : Span
  /-- `(Q + √(Q ^ 2 + 4)) / unit`. -/
  sum : Span
  /-- `-log (decay Q ^ 2)`. -/
  log : Span
  /-- `decay Q ^ 2`. -/
  square : Span
  /-- `2 Q decay Q`. -/
  electron : Span
  /-- `-4 log (decay Q) Q / √(Q ^ 2 + 4)`. -/
  loop : Span

/-- The meaning of the numbers. -/
structure Side.Holds (P : ℕ) (up : Bool) (S : Side) (x Q : ℝ) : Prop where
  length : S.length.Holds P (Q / unit up x)
  root : S.root.Holds P (√(Q ^ 2 + 4) / unit up x)
  sum : S.sum.Holds P ((Q + √(Q ^ 2 + 4)) / unit up x)
  log : S.log.Holds P (-Real.log (decay Q ^ 2))
  square : S.square.Holds P (decay Q ^ 2)
  electron : S.electron.Holds P (2 * Q * decay Q)
  loop : S.loop.Holds P (-4 * Real.log (decay Q) * Q / √(Q ^ 2 + 4))

/-! ### One angle -/

/-- The numbers of the angle `α` opposite to a side. The dilogarithms are evaluated at the angle
`θ = 2 α`, or at `2 π - 2 α` if `α` is obtuse; so `0 < θ < π`. -/
structure Angle where
  /-- The angle `α` is obtuse. -/
  obtuse : Bool
  /-- `sin α`. -/
  sine : Span
  /-- `|cos α|`. -/
  cosine : Span
  /-- `θ`. -/
  double : Span
  /-- `sin θ`. -/
  doubleSine : Span
  /-- `cos θ` is negative or zero. -/
  negative : Bool
  /-- `|cos θ|`. -/
  doubleCosine : Span
  /-- `2 (a b) ^ 2 / (r √δ)` for the two sides `a`, `b` at the angle, as ratios. -/
  ratio : Span
  /-- `8 + dilogAngle 1 θ`. -/
  clausen : Span

/-- The angle at which the dilogarithms are evaluated. -/
noncomputable def reduced (obtuse : Bool) (α : ℝ) : ℝ :=
  if obtuse then 2 * Real.pi - 2 * α else 2 * α

/-- The meaning of the numbers, for the angle opposite to the side `i`. -/
structure Angle.Holds (P : ℕ) (A : Angle) (r w : ℝ) (i : Fin 3) : Prop where
  obtuse : if A.obtuse then shapeCos r w i < 0 else 0 < shapeCos r w i
  sine : A.sine.Holds P √(1 - shapeCos r w i ^ 2)
  cosine : A.cosine.Holds P |shapeCos r w i|
  range : 0 < reduced A.obtuse (shapeAngle r w i) ∧ reduced A.obtuse (shapeAngle r w i) < Real.pi
  double : A.double.Holds P (reduced A.obtuse (shapeAngle r w i))
  doubleSine : A.doubleSine.Holds P (Real.sin (reduced A.obtuse (shapeAngle r w i)))
  negative : if A.negative then Real.cos (reduced A.obtuse (shapeAngle r w i)) ≤ 0
    else 0 ≤ Real.cos (reduced A.obtuse (shapeAngle r w i))
  doubleCosine : A.doubleCosine.Holds P |Real.cos (reduced A.obtuse (shapeAngle r w i))|
  ratio : A.ratio.Holds P (2 * (ratioLen r w (i + 1) * ratioLen r w (i + 2)) ^ 2 /
    (r * √(areaFactor r w)))
  clausen : A.clausen.Holds P (8 + dilogAngle 1 (reduced A.obtuse (shapeAngle r w i)))

/-! ### Packed rows of the table -/

/-- The packed number `X` contains the `25` numbers `a 0, …, a 24` in digits of `W` bits, the last
one lowest. The index `5 j + e` belongs to the column `j` and to the power `e`. -/
def Packed (W : ℕ) (X : ℕ) (a : ℕ → ℕ) : Prop :=
  X = Eval.packFun W (fun m => a (24 - m)) 25

/-- One row of the table with nonnegative coefficients, both ends of the enclosures. -/
structure Row where
  lo : ℕ
  hi : ℕ

/-- The meaning of a row: the coefficients `c`, which are at most one. -/
structure Row.Holds (P W : ℕ) (R : Row) (c : ℕ → ℝ) : Prop where
  ends : ∃ a b : ℕ → ℕ, Packed W R.lo a ∧ Packed W R.hi b ∧
    ∀ m < 25, a m ≤ 2 ^ (P + 1) ∧ b m ≤ 2 ^ (P + 1) ∧ (⟨a m, b m⟩ : Span).Holds P (c m)

end QED.FourLoop.SetFourA.Num.NodeParts
end
