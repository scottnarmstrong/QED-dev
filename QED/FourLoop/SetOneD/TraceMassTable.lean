/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronTable

/-!
# Trace tables of the words with mass insertions

The coefficients of the products of scalar products of lines in the Dirac traces of the words with
one photon and one mass insertion, and with one or two mass insertions and no photon, at electron
mass one. The products are those of `matchings` in which only the lines of the word occur. The
coefficients are data. That they give the traces is the statement `MassTraceStatement` of
`QED.FourLoop.SetOneD.TraceMassForm`, proved as `Trace.massTraceStatement` in TraceMass.lean.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop

/-- The coefficients for the 17 words. A word is given by the numbers `0` for the external vertex,
`1` for the photon and `3` for a mass insertion. -/
def massData : List (List ℕ × List ℤ) := [
  ([3, 0, 1, 1], [16, -16, 8, -4, 8, 8, -4, 8, 8, -16, 8, -8, 0, 0, 16, 0, 0, -8, 0, 0, 4, -4,
    4, 4, -4, 4]),
  ([3, 1, 0, 1], [-8, 8, -4, -4, -4, -4, -4, -4, -4, -4, -4, 4, 4, -4, 4, 4, -4, 4, 4, -4, 0,
    -8, 0, 0, -8, 0]),
  ([3, 1, 1, 0], [16, -16, 8, -16, 8, 8, -16, 8, 8, -4, 8, -8, 8, -8, 4, -4, 4, -8, 8, -8, 4,
    -4, 4, 4, -4, 4]),
  ([0, 3, 1, 1], [16, 8, 8, -4, 8, -16, 8, -16, 8, -16, 8, 4, -4, 4, -8, 8, -8, 4, -4, 4, 4, -4,
    4, -8, 8, -8]),
  ([0, 1, 3, 1], [16, 8, -4, -4, 8, 8, 8, -16, -16, 8, 8, -8, 0, 0, 4, -4, 4, 4, -4, 4, 0, 0,
    -8, 0, 0, 16]),
  ([0, 1, 1, 3], [16, 8, -4, 8, 8, 8, -16, -16, 8, 8, -16, 4, -4, 4, 4, -4, 4, -8, 8, -8, 4, -4,
    4, -8, 8, -8]),
  ([1, 3, 0, 1], [-8, -4, -4, -4, -4, 8, -4, -4, -4, -4, -4, -4, 4, 4, -4, 4, 4, 0, -8, 0, 0,
    -8, 0, 4, 4, -4]),
  ([1, 3, 1, 0], [16, 8, 8, -16, 8, -16, 8, -4, 8, -4, 8, 0, 0, 16, 0, 0, -8, 4, -4, 4, 4, -4,
    4, -8, 0, 0]),
  ([1, 0, 3, 1], [-8, -4, -4, -4, -4, -4, -4, -4, 8, -4, -4, 4, 4, -4, 0, -8, 0, 0, -8, 0, -4,
    4, 4, -4, 4, 4]),
  ([1, 0, 1, 3], [-8, -4, -4, -4, -4, -4, -4, -4, -4, -4, 8, 0, -8, 0, 0, -8, 0, 4, 4, -4, 4, 4,
    -4, 4, 4, -4]),
  ([1, 1, 3, 0], [16, 8, -16, -16, 8, 8, 8, -4, -16, 8, 8, -8, 8, -8, 4, -4, 4, 4, -4, 4, -8, 8,
    -8, 4, -4, 4]),
  ([1, 1, 0, 3], [16, 8, -16, 8, 8, 8, -4, -4, 8, 8, -16, 4, -4, 4, 4, -4, 4, -8, 0, 0, 16, 0,
    0, -8, 0, 0]),
  ([3, 0], [4, -4, 2, 2]),
  ([0, 3], [4, 2, 2, -4]),
  ([3, 3, 0], [4, -4, -4, 2, -4, 2, 2, -2, 2, -2]),
  ([3, 0, 3], [4, -4, 2, 2, 2, 2, -4, 4, 0, 0]),
  ([0, 3, 3], [4, 2, 2, 2, -4, -4, -4, -2, 2, -2])]

/-- The number of a vertex. -/
def massCode {n : ℕ} : Letter n → ℕ
  | .leg => 0
  | .light _ => 1
  | .mass => 3

/-- The products of `matchings` in which only the first `m` lines occur. -/
def matchingsBelow (m : ℕ) : List (List (Fin 9 × Fin 9)) :=
  matchings.filter fun P => P.all fun p => (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m

/-- The coefficients and the products of scalar products in the trace of the word `l`. -/
def massTable {n : ℕ} (l : List (Letter n)) : List (ℤ × List (Fin 9 × Fin 9)) :=
  ((massData.lookup (l.map massCode)).getD []).zip (matchingsBelow (l.length + 1))

/-- What is needed of the table of a word with `m` lines and `c` products: in every product each
line of the word occurs at most once, and no other line occurs. -/
def TableSpec {n : ℕ} (m c : ℕ) (l : List (Letter n)) : Prop :=
  l.length + 1 = m ∧ (massTable l).length = c ∧ ∀ r ∈ massTable l, r.2.length ≤ 2 ∧
    (r.2.flatMap fun p => [p.1, p.2]).Nodup ∧ ∀ p ∈ r.2, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m

instance {n : ℕ} (m c : ℕ) (l : List (Letter n)) : Decidable (TableSpec m c l) := by
  unfold TableSpec
  infer_instance

/-- Every word with one photon and one mass insertion has its table. -/
theorem massTable_one : ∀ l ∈ loopWords 1 1, TableSpec 5 26 l := by decide +kernel

/-- Every word with one mass insertion and no photon has its table. -/
theorem massTable_single : ∀ l ∈ loopWords 0 1, TableSpec 3 4 l := by decide +kernel

/-- Every word with two mass insertions and no photon has its table. -/
theorem massTable_double : ∀ l ∈ loopWords 0 2, TableSpec 4 10 l := by decide +kernel

end QED.FourLoop.QuenchedLoop
end
