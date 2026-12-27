/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRimData
public import QED.FourLoop.SetTwoB.TwinSpaceEnds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The coefficients of the expansions at equal squares and at infinity

The coefficients of the expansions of a certificate at `t = s` and at infinity are combinations of
fourteen functions of `s`. The coefficients in these combinations are the rational functions of
`root s` in the tables. Thus it is a test of polynomials whether a coefficient vanishes.
-/

@[expose] public section

open Real Set
namespace QED.ChainPilot.Twin.Space.Rim
noncomputable section
open Tele Forms Ends
variable {s y x : ℝ}

/-! ### The functions and the symbols -/

/-- The seven values at `t = s`, and their products with the angle; the last two are zero. -/
def near (s : ℝ) : Fin 16 → ℝ :=
  ![1, Edge.twoAt s, Edge.rightAt s, Diag.joined 4 s s, Diag.joined 5 s s, Diag.joined 6 s s,
    Edge.bend s, angle s, angle s * Edge.twoAt s, angle s * Edge.rightAt s,
    angle s * Diag.joined 4 s s, angle s * Diag.joined 5 s s, angle s * Diag.joined 6 s s,
    angle s * Edge.bend s, 0, 0]

/-- The value of a combination. -/
def linVal (x : ℝ) (v : Fin 16 → ℝ) : Lin → ℝ
  | [] => 0
  | r :: l => r.2.val x * v r.1 + linVal x v l

/-- A combination in the form of the test. -/
def comb (l : Lin) : Comb := l.map fun r => (r.1, r.2.frac)

theorem comb_val (v : Fin 16 → ℝ) : ∀ l, Comb.val x y v (comb l) = linVal x v l
  | [] => rfl
  | r :: l => by
    have ih := comb_val v l
    unfold comb at ih ⊢
    simp only [List.map, Comb.val, ih, linVal, coef_val]

/-- Quantities at `t = s` in the variable `x = root s`. -/
structure Point (s x : ℝ) : Prop where
  hx : 0 < x
  hm : 1 - x ≠ 0
  hl : 1 + x ≠ 0
  h₂ : 1 + x ^ 2 ≠ 0
  h₃ : 1 - x + x ^ 2 ≠ 0
  e₀ : s = (1 - x) ^ 2 / x
  e₁ : s + 1 = (1 - x + x ^ 2) / x
  e₂ : s + 4 = (1 + x) ^ 2 / x
  e₃ : s + s + 4 = 2 * (1 + x ^ 2) / x
  p : phi s = x / (1 - x)
  q : disc s = (1 - x ^ 2) / x

theorem point (hs : 0 < s) : Point s (root s) := by
  have h₀ := root_pos hs
  have h₁ := sub_pos.mpr (root_lt hs)
  have e := eq_root hs
  have p := phi_root hs
  have q := disc_root hs
  generalize root s = x at *
  refine ⟨h₀, h₁.ne', by positivity, by positivity, by nlinarith [sq_nonneg (1 - x)],
    e, ?_, ?_, ?_, p, q⟩ <;> rw [e] <;> field_simp <;> ring

/-- The average of `1/C` at `t = s`. -/
theorem one_value (hs : 0 < s) : Diag.joined 0 s s =
    (3 * s + 2) / s - 4 * (s + 1) * Edge.twoAt s - 3 * Edge.rightAt s := by
  linear_combination Edge.edge_zero hs

/-! ### The tables -/

local macro "table" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  have P := point ‹0 < s›
  have o := one_value ‹0 < s›
  obtain ⟨hx, hm, hl, h₂, h₃, e₀, e₁, e₂, e₃, p, q⟩ := P
  simp only [$l,*, linVal, near, Coef.val, Rows.val₁, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.zero_apply, o,
    p, q, e₁, e₂, e₃]
  try push_cast
  try generalize Edge.twoAt s = a at *
  try generalize Edge.rightAt s = b at *
  try generalize Diag.joined 4 s s = c at *
  try generalize Diag.joined 5 s s = d at *
  try generalize Diag.joined 6 s s = e at *
  try generalize Edge.bend s = f at *
  try generalize angle s = l at *
  try generalize root s = x at *
  try rw [e₀]
  try field_simp
  try ring))

theorem unit_table (i : Fin 4) : linVal (root s) (near s) (jetUnit i) = jet 0 s i := by
  fin_cases i <;> simp [jetUnit, jet, linVal, near, Coef.val, Rows.val₁]

theorem arc_table (hs : 0 < s) (i : Fin 4) :
    linVal (root s) (near s) (Rim.jetArc i) = Ends.jetArc s i := by
  fin_cases i <;> table [Rim.jetArc, Ends.jetArc, arcD, arcDD, arc, Tele.slope]

theorem one_table (hs : 0 < s) (i : Fin 4) :
    linVal (root s) (near s) (Rim.jetOne i) = Ends.jetOne s i := by
  fin_cases i <;> table [Rim.jetOne, Ends.jetOne, Edge.tiltOne, Edge.gamma]

theorem two_table (hs : 0 < s) (i : Fin 4) :
    linVal (root s) (near s) (Rim.jetTwo i) = Ends.jetTwo s i := by
  fin_cases i <;> table [Rim.jetTwo, Ends.jetTwo, Edge.tiltTwo, Edge.gamma, Edge.bendTwo]

theorem right_table (hs : 0 < s) (i : Fin 4) :
    linVal (root s) (near s) (Rim.jetRight i) = Ends.jetRight s i := by
  fin_cases i <;> table [Rim.jetRight, Ends.jetRight, Edge.tiltRight, Edge.gamma, Edge.bendRight]

theorem one_arc_table (hs : 0 < s) (i : Fin 4) :
    linVal (root s) (near s) (jetOneArc i) = withArc s (Ends.jetOne s) i := by
  fin_cases i <;> table [jetOneArc, withArc, Ends.jetOne, Edge.tiltOne, Edge.gamma, arcD, arcDD,
    arc, Tele.slope]

theorem two_arc_table (hs : 0 < s) (i : Fin 4) :
    linVal (root s) (near s) (jetTwoArc i) = withArc s (Ends.jetTwo s) i := by
  fin_cases i <;> table [jetTwoArc, withArc, Ends.jetTwo, Edge.tiltTwo, Edge.gamma, Edge.bendTwo,
    arcD, arcDD, arc, Tele.slope]

theorem right_arc_table (hs : 0 < s) (i : Fin 4) :
    linVal (root s) (near s) (jetRightArc i) = withArc s (Ends.jetRight s) i := by
  fin_cases i <;> table [jetRightArc, withArc, Ends.jetRight, Edge.tiltRight, Edge.gamma,
    Edge.bendRight, arcD, arcDD, arc, Tele.slope]

/-- **The expansions at `t = s`** are given by the table. -/
theorem jet_table (hs : 0 < s) (c : Fin 16) (i : Fin 4) :
    linVal (root s) (near s) (jetLin c i) = jet c s i := by
  fin_cases c
  · exact unit_table i
  · exact rfl
  · exact rfl
  · exact arc_table hs i
  · exact one_table hs i
  · exact two_table hs i
  · exact right_table hs i
  · exact rfl
  · exact rfl
  · exact rfl
  · exact one_arc_table hs i
  · exact two_arc_table hs i
  · exact right_arc_table hs i
  · exact rfl
  · exact rfl
  · exact rfl

/-- **The values at `t = s`** are given by the table. -/
theorem whole_table (hs : 0 < s) (c : Fin 16) :
    linVal (root s) (near s) (wholeLin c) = whole c s s := by
  have e₁ : Diag.joined 1 s s = Edge.twoAt s := rfl
  have e₃ : Diag.joined 3 s s = Edge.rightAt s := rfl
  fin_cases c <;> simp only [whole, wholeLin, e₁, e₃] <;> clear e₁ e₃ <;> table [arc]

/-- The powers at `t = s`. -/
theorem power_table (hs : 0 < s) (m : Fin 12) (hm : m < 10) :
    (powerAt m).val (root s) = Tele.power m s s := by
  fin_cases m <;> first
    | exact absurd hm (by decide)
    | table [powerAt, Tele.power]

/-- The coefficients at infinity. -/
theorem head_table (hs : 0 < s) (k : Fin 40) (i : Fin 4) :
    (headAt k i).val (root s) = head k s i := by
  have P := point hs
  have hx := P.hx
  have e₀ := P.e₀
  have n (n : ℤ) : (num n).val (root s) = n := by simp [num, Coef.val, Rows.val₁]
  have r (n : ℤ) : (ramp n).val (root s) = n * (s + 2) := by
    simp only [ramp, Coef.val, Rows.val₁, Matrix.cons_val]
    generalize root s = x at *
    rw [e₀]; field_simp; push_cast; ring
  have p : ratio.val (root s) = phi s := by simp [ratio, Coef.val, Rows.val₁, P.p]
  fin_cases k <;> first
    | exact (n 0).trans (by simp [head])
    | (fin_cases i <;> simp [headAt, head, n, r, p])

end
end QED.ChainPilot.Twin.Space.Rim
end
