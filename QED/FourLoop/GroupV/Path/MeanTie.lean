/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Mean
public import QED.FourLoop.GroupV.Below

/-!
# The parts of the test in the seventeen families: definitions

`templateOf` writes a relation of integration by parts in the form of the test, and `changeOf` does
it for a change of the momenta. The statements `TemplateSound`, `MomentumChangeSound`,
`ZeroSectorSound` say that these constants are true for the integrals.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (Term dgt)
open QED.DimReg.TwoLoopSESector (Irr)

/-- The field of `1`, `e`, `z` in the entries of a relation. -/
def fieldUnit : ℕ → ℕ | 0 => 1 | 1 => 2 ^ 320 | _ => 2 ^ 40

/-- The coefficient of a term as constants and linear forms in the digits. An entry `(x, a, c)` is
`c` times the power of the variable `a`, which is the digit minus `6`; for `a = 14` it is the
constant `c`. -/
def coefficientForm (l : List (ℕ × ℕ × ℤ)) : ℕ × ℕ × DigitForm × DigitForm := l.foldr (fun u r =>
  let m := u.2.2.natAbs * fieldUnit u.1
  bif Nat.beq u.2.1 14 then (bif decide (0 < u.2.2) then (r.1 + m, r.2) else (r.1, r.2.1 + m,
      r.2.2))
  else bif decide (0 < u.2.2) then (r.1, r.2.1 + 6 * m, .c (4 * u.2.1) m r.2.2.1, r.2.2.2)
  else (r.1 + 6 * m, r.2.1, r.2.2.1, .c (4 * u.2.1) m r.2.2.2)) (0, 0, .z, .z)

/-- The relation in the form of the test. -/
def templateOf (l : List Term) : TemplateTerms := l.foldr (fun u t =>
  .c (shNum 14 u.sh) (coefficientForm u.lin).1 (coefficientForm u.lin).2.1 (coefficientForm
      u.lin).2.2.1 (coefficientForm u.lin).2.2.2 t) .z

/-- **The relations of integration by parts are true.** -/
def TemplateSound : Prop := ∀ (k : Fin 17) (i j : ℕ) (q : Template), i < 4 → j ≤ 4 → q.h = k →
  q.t = templateOf (prob.relTerms k (scal k) 0 i j) → smallTemplate q.t = true →
  coeffBudget (templateBound q.t) ≤ 2500 →
  ((prob.relTerms k (scal k) 0 i j).all fun u => u.lin.all fun w => Nat.blt w.2.2.natAbs 4096) =
      true →
  ∀ d z : ℝ, Irr d → z < 1 → TemplateTrue (prob.packVal 14 d z) z ((d : ℂ) - 4) q

/-- The test of a zero sector: it is one of the list. -/
def checkZeroSector (k : Fin 17) (Z : ZeroSector) : Bool := Nat.beq Z.h k && (zeros k).any fun y =>
    Nat.beq y.1 Z.m

/-- **The labels of the zero sectors have the value zero.** -/
def ZeroSectorSound : Prop := ∀ (k : Fin 17) (Z : ZeroSector), checkZeroSector k Z = true →
  ∀ d z : ℝ, Irr d → 0 < d → z < 1 → ZeroSectorTrue (prob.packVal 14 d z) Z

/-- The sum of `f a 16 ^ a` over the digits that satisfy `p`. -/
def digitSum (p : ℕ → Bool) (f : ℕ → ℕ) : ℕ := ((List.range 14).map fun a => bif p a then f a * 16 ^
    a else 0).sum

/-- **The constant of a change of the momenta** for labels with the powers `w` of the numerators. -/
def changeOf (m : Chg) (w : ℕ) : MomentumChange where
  la := digitSum (fun a => m.ls.any fun u => Nat.beq u.1 a) fun _ => 15
  v := m.k * 16 ^ 14 + digitSum (fun a => !(m.ls.any fun u => Nat.beq u.1 a)) fun a => 6 - dgt w a
  li := (m.ls.map fun u => 8 * 16 ^ u.1).sum
  pm := m.ls.foldr (fun u p => .c (15 * 16 ^ u.1) (4 * u.1) (4 * u.2) p) .z
  c0 := m.k' * 16 ^ 14 + digitSum (fun b => !(m.ls.any fun u => Nat.beq u.2 b)) fun _ => 6
  D := m.D ^ digSum 14 w
  l := (expn m.fs w).foldr (fun u t => .c (decide (u.2 < 0)) u.2.natAbs (40 * (u.1 % 16)) (u.1 / 16)
      t) .z

/-- The powers of the numerators and the numbers of the change are small, and `w` has no digit at a
line. -/
def checkNumerators (m : Chg) (w : ℕ) (T : MomentumChange) : Bool :=
  (List.range 14).all (fun a => Nat.beq (dgt w a) 0 || !(m.ls.any fun u => Nat.beq u.1 a)) &&
  (Nat.ble (digSum 14 w) 6 && (Nat.ble 1 T.D && (Nat.ble T.D 1023 &&
  (Nat.ble (T.l.list.map fun u => u.2.1).sum 300 && T.l.list.all fun u => Nat.ble u.2.2.1 80))))

/-- **The changes of the momenta are true.** -/
def MomentumChangeSound : Prop := ∀ (k k' : Fin 17) (m : Chg) (w : ℕ) (T : MomentumChange),
    m.k = k → m.k' = k' → prob.ChgOk m → changeOf m w = T →
  checkNumerators m w T = true → ∀ d z : ℝ, Irr d → 0 < d → 0 ≤ z → z < 1 → MomentumChangeTrue
      (prob.packVal 14 d z) z T

end QED.FourLoop.GroupV.Path

end
