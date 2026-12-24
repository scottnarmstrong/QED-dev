/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetRowSh
public import QED.ChainProof.SetELetF3bA
public import QED.ChainProof.SetELetF3bAfw
public meta import QED.ThreeLoopE.SetESplitElab
public meta import QED.ThreeLoopE.SetEMassGen

/-!
# The sharp row of f3b

The two letters of the self-energy block of f3b with the sharp one-loop function are `1 / 4` of
`shK` times the part `V₀a` of the two-loop form factor. The certificate has one primitive: the
first term of `a₂`, lifted on the line `2` of the block. Its multipliers are those of
`b R₁₁ - x₀ R₀₁ = 1 - S₁`, which removes the photon parameter from the numerator.
All polynomials are computed at elaboration; the kernel checks the certificate.
-/

@[expose] public section

open QED.ThreeLoopE Engine QED.ThreeLoopE.SetEF3i.LetC
open QED.ThreeLoopE.GaussLetter (crossFix)

namespace QED.ChainProof.SetECrossMaj.F3b

run_cmd do
  let rd (n : Lean.Name) := Lean.Elab.Command.liftTermElabM do
    El.rdPoly (Lean.mkConst (`QED.ChainProof.SetECrossMaj.F3b ++ n))
  let num (n : Lean.Name) := Lean.Elab.Command.liftTermElabM do
    El.rdNum (Lean.mkConst (`QED.ThreeLoopE.ThmR.A2a ++ n))
  let at' (i : ℕ) : List ℕ := (List.range 11).map fun j => if j == i then 1 else 0
  let N := El.comb [([], 1)] (← rd `AN) [([], 1), (at' 10, -2)] (← rd `AfwG0)
  let l := (← num `num0_0) ++ (← num `num0_1) ++ (← num `num0_2) ++ (← num `num0_3) ++
    (← num `num0_4)
  let V := MassGen.ofNum 10 [(4, 5, 1), (2, 6, 1), (1, 7, 1), (0, 8, 1), (3, 9, -1)] [1, 1, 1] l
  -- the coefficient of the photon parameter
  let Z := N.filterMap fun t => if t.1.getD 4 0 == 0 then none else
    some ((t.1.set 4 (t.1.getD 4 0 - 1)).set 6 (t.1.getD 6 0 - 1), 16 * t.2)
  ThmR.El.addList `rowN 500 N
  ThmR.El.addList `rowP 500 (El.comb [([], -1), (at' 10, 2), ((at' 10).map (2 * ·), -1)] V [] [])
  ThmR.El.addList `rowM0 500 (El.comb [(at' 9, -1)] Z [] [])
  ThmR.El.addList `rowM1 500 (El.comb [(at' 6, -1)] Z [] [])
  ThmR.El.addList `rowM3 500 (El.comb [(at' 8, 1)] Z [] [])
  ThmR.El.addList `rowM5 500 (El.comb [(at' 7, 1), ([], -1)] Z [] [])

/-- The parameters of the packed check. -/
def rowPar : Pack.Par :=
  ⟨[4, 3, 4, 2, 3, 6, 7, 11, 10, 8, 11], [2, 1, 2, 0, 1, 3, 4, 8, 7, 5, 8], 880, 56⟩

/-- **The certificate of the sharp row.** -/
theorem row_check : LetterCert.packedCheck rowPar
    (massTwoTab mom) ⟨rowN, rowNum, [([], 16)], valueP, [(2, rowP)],
      [rowM0, rowM1, [], rowM3, [], rowM5]⟩ = true := by
  decide +kernel

/-- **Control**: with one changed coefficient the check fails. -/
theorem row_control : LetterCert.packedCheck rowPar
    (massTwoTab mom) ⟨([1, 1, 1], 1) :: rowN, rowNum, [([], 16)], valueP, [(2, rowP)],
      [rowM0, rowM1, [], rowM3, [], rowM5]⟩ = false := by
  decide +kernel

theorem row_N : Pack.isZero ⟨List.replicate 11 16, List.replicate 11 9, 16, 80⟩
    [(rowN, [(none, [([], -1)])]), (AN, [(none, [([], 1)])]),
      (AfwG0, [(none, rowFw)])] = true := by
  decide +kernel

/-- **The two-loop factor of the sharp row of f3b.** -/
theorem massVal_sharp (d a b : ℝ) (h4 : 4 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal mom AN d a b - (d - 1) * massVal mom AfwG0 d a b =
      (d - 2) ^ 2 / 4 * crossFix d a b :=
  massVal_row (eval_comb_of_isZero _ row_N) row_check h4 ha hb

/-- **The sharp row of f3b**: `1 / 4` of `shK V₀a`. -/
theorem row_sharp {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    lsum [.two (fun d => 256 * (d - 1) / d) (cx expSh) (massC mom AN),
      .two (fun d => -256 * (d - 1) ^ 2 / d) (cx expSh) (massC mom AfwG0)] d a =
      lsum [.two (fun _ => 1 / 4) shK rowV₀a] d a :=
  SetECrossMaj.row_sharp massVal_sharp h4 h5 ha

end QED.ChainProof.SetECrossMaj.F3b
