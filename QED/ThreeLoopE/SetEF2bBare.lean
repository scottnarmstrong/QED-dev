/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SchwingerJetAvg
public import QED.ThreeLoopE.SetECertF2bS0
public import QED.ThreeLoopE.SetECertF2bV0t
public import QED.ThreeLoopE.SetELabelNum
public import QED.ThreeLoopE.SetEThmRJ2bData
public import QED.ThreeLoopE.SetEY2bFix
import Mathlib.Tactic.FinCases

/-!
# The bare terms of the two-loop densities of f2b as densities of labels

The two loops of `f2b` are written as three loops, the third with the single line `k₃²` of parameter
`1`. Labels are `(n₀, n₁, n₃, n₄, n₅)`; the last line `(k₁ + k₂)²` is a numerator.
`chk0`: the numerator of the bare term of `Y2b.data` is `-2` times the numerator of the labels
of the certificate `f2bS0Target` and two scaleless labels. `chkJ0`: the first term of `J2b.data` has
the numerator of the labels of `f2bV0tTarget`, five scaleless labels and the two labels of the
two-soft letter. By `nChk_sound` both hold for every `d`. `insPow_pad` relates the insertions.
-/

public section

open QED.Algebra.IBPCert QED.DimReg QED.DimReg.LineCont QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum QED.ChainProof.SetDModel

namespace QED.ThreeLoopE.F2bBare

@[expose] section Data

/-- The loop momenta of the lines. -/
def line : Fin 9 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 0],
  ![0, 0, 1], 0, 0, 0]

/-- The coefficients of the external momentum. -/
def lineExt : Fin 9 → ℤ := ![0, 0, 1, 1, 0, 0, 0, 0, 0]

/-- The five parameters, and `1` on the line of the third loop. -/
def pad (β : Fin 5 → ℝ) : Fin 9 → ℝ := ![β 0, β 1, β 2, β 3, β 4, 1, 0, 0, 0]

/-- The sign `(-1) ^ Σ n`. -/
def sgn (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- The labels as labels of nine lines. -/
def pad9 (T : LinComb) : LinComb := T.map fun t => (t.1 ++ [0, 0, 0, 0], t.2)

/-- The scaleless labels of the self-energy. -/
def s0Completion : LinComb := [([0, 1, 2, 0, 0], [-4, 4, -1]), ([1, 1, 2, 0, 0], [8, -4])]

/-- The scaleless labels of the form factor. -/
def v0tCompletion : LinComb := [([-1, 1, 3, 0, 0], [32, -32, 8]),
  ([0, 1, 2, 0, 0], [-48, 48, -12]), ([0, 1, 3, 0, 0], [-128, 96, -16]),
  ([1, 1, 2, 0, 0], [64, -32]), ([1, 1, 3, 0, 0], [128, -64])]

/-- The labels of the two-soft letter `D`. -/
def softD : LinComb := [([1, 1, 2, 2, 0], [-128]), ([1, 1, 3, 1, 0], [-256])]

/-- The means and half covariances in the variables `y, x, r/2, w/2, 1/2`. -/
def blk : List DomPoly :=
  let v := domVar
  [[(v 0, 1)], [(v 1, 1), (v 0 + v 1, -1)], [], [(v 2, 1)], [(v 1 + v 2, -1)], [],
    [(v 3, 1), (2 * v 1 + v 2, 1)], [], [(v 4, 1)]]

/-- The atoms `y, x, r, w` of the data. -/
def atm : List (ℕ × ℤ) := [(0, 1), (1, 1), (2, 2), (3, 2)]

end Data

/-- The bare term of the mass function, lifted to the powers `(1, 1, 2, 2)`. -/
theorem chk0 : nChk line lineExt sgn [1, 1, 2, 2, 0, 0, 0, 0, 0]
    (pad9 (SetECert.f2bS0Target ++ s0Completion)) blk atm (-2)
    (ThmR.Y2b.data.terms.getD 0 ⟨0, [], []⟩).num = true := by decide +kernel

/-- The bare term and the two-soft letter of `j₂`, lifted to the powers `(1, 1, 3, 2)`. -/
theorem chkJ0 : nChk line lineExt sgn [1, 1, 3, 2, 0, 0, 0, 0, 0]
    (pad9 (SetECert.f2bV0tTarget ++ v0tCompletion ++ softD)) blk atm 1
    (ThmR.J2b.data.terms.getD 0 ⟨0, [], []⟩).num = true := by decide +kernel

theorem ins_pad (i : Fin 5) (m : ℕ) (G : (Fin 9 → ℝ) → ℂ) :
    (F3cJet.ins i)^[m] (fun β => G (pad β)) =
      fun β => (gIns (Fin.castLE (by decide) i))^[m] G (pad β) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext β
    have h (t : ℝ) : pad (Function.update β i t) =
        Function.update (pad β) (Fin.castLE (by decide) i) t := by
      fin_cases i <;> funext j <;> fin_cases j <;> simp [pad]
    have h' : pad β (Fin.castLE (by decide) i) = β i := by fin_cases i <;> rfl
    simp only [F3cJet.ins, gIns, h, h']

/-- The insertions of the five lines are those of the nine lines. -/
theorem insPow_pad {k : Fin 5 → ℕ} {k' : Fin 9 → ℕ} (G : (Fin 9 → ℝ) → ℂ)
    (h : ∀ i, k (i : Fin 5) = k' (Fin.castLE (by decide) i))
    (h0 : ∀ i : Fin 9, 5 ≤ i.val → k' i = 0) (β : Fin 5 → ℝ) :
    insPow k (fun β => G (pad β)) β = gInsPow k' G (pad β) := by
  have h1 : List.finRange 9 = (List.finRange 5).map (Fin.castLE (by decide)) ++ [5, 6, 7, 8] := by
    decide
  rw [insPow, gInsPow, h1, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil, h0 5 (by decide), h0 6 (by decide),
    h0 7 (by decide), h0 8 (by decide), Function.iterate_zero, id, List.foldr_map]
  suffices H : ∀ l : List (Fin 5), l.foldr (fun i => (F3cJet.ins i)^[k i]) (fun β => G (pad β)) =
      fun β => l.foldr (fun i g => (gIns (Fin.castLE (by decide) i))^[k' (Fin.castLE (by decide) i)]
        g) G (pad β) from congrFun (H _) β
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, ins_pad, h]; rfl

end QED.ThreeLoopE.F2bBare
