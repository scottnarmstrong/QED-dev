/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import QED.Build478.WholeSumFinal
import certificates.«group-v-478».statements.OtherFive
import certificates.«group-v-478».statements.GroupV
import certificates.«group-v-478».statements.WholeSum
meta import Lean.Meta.Basic
meta import Lean.Util.CollectAxioms

/-! Check the exact three approved propositions and the axioms of their archived proofs. -/

open Lean

-- Compare the whole type of each theorem with the approved proposition by Lean's
-- definitional equality at reducible-and-instances transparency. This allows
-- proof irrelevance and equivalent instance expressions. The separate seal
-- checks the statement texts and their reached definitions.
run_meta do
  let pairs := [
    (`QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem.otherFive_coefficient_near_478,
      `QED.Certificate478.OtherFive, `QED.Build478.FinalOtherFive,
      `certificates.«group-v-478».statements.OtherFive),
    (`QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem.groupV_coefficient_near_518,
      `QED.Certificate478.GroupV, `QED.Build478.FinalGroupV,
      `certificates.«group-v-478».statements.GroupV),
    (`QED.GradedProof.Lande.electron_pauli_through_four_loops,
      `QED.Certificate478.WholeSum, `QED.Build478.WholeSumFinal,
      `certificates.«group-v-478».statements.WholeSum)]
  let expected := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for (proof, statement, proofModule, statementModule) in pairs do
    for (decl, mod) in [(proof, proofModule), (statement, statementModule)] do
      let some idx := env.getModuleIdxFor? decl | throwError "{decl} is not imported"
      unless env.header.moduleNames[idx.toNat]? == some mod do
        throwError "Wrong module for {decl}: {env.header.moduleNames[idx.toNat]?}"
    let thm ← getConstInfo proof
    let .defnInfo defn ← getConstInfo statement | throwError "{statement} is not a definition"
    unless thm.levelParams.isEmpty && defn.levelParams.isEmpty &&
        defn.type == mkSort Level.zero &&
        (← Meta.withReducibleAndInstances (Meta.isDefEq thm.type defn.value)) do
      throwError "Statement mismatch: {proof}"
    let axioms ← collectAxioms proof
    unless axioms.size == expected.size && expected.all axioms.contains do
      throwError "Unexpected axioms for {proof}: {axioms}"
    logInfo m!"SEALED THEOREM OK: {proof}; axioms {axioms}"

-- The kernel also checks the three proofs against the separately written propositions.
example : QED.Certificate478.OtherFive :=
  QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem.otherFive_coefficient_near_478

example : QED.Certificate478.GroupV :=
  QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem.groupV_coefficient_near_518

example : QED.Certificate478.WholeSum :=
  QED.GradedProof.Lande.electron_pauli_through_four_loops
