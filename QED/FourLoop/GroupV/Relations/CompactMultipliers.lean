/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CoefficientCancellation
public meta import Lean.Elab.Command
public meta import Lean.DocString.Add

/-!
# Compact Multipliers

Defines the command that assembles certified multiplier functions from their data and proofs.
-/

@[expose] public meta section

open Lean Elab Command Meta

namespace QED.FourLoop.GroupV.Relations

/-- Assembles a multiplier record and checks its final proof field in the kernel. -/
elab doc:docComment "kdef " name:ident binders:bracketedBinder* " : " type:term " := "
    fields:term " =: " proof:term : command => do
  withExporting (isExporting := (← getScope).isPublic) <| liftTermElabM do
    Term.elabBinders binders fun vars => do
      let type ← Term.elabType type
      let fields ← Term.elabTerm fields none
      Term.synthesizeSyntheticMVarsNoPostponing
      let proof ← Term.elabTerm proof none
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars (← mkLambdaFVars vars (mkApp fields proof))
      let type ← instantiateMVars (← mkForallFVars vars type)
      let name := (← getCurrNamespace) ++ name.getId
      addDecl (.defnDecl {
        name
        levelParams := []
        type
        value
        hints := .abbrev
        safety := .safe
      }) (forceExpose := true)
      addDocString name (mkNullNode binders) doc

end QED.FourLoop.GroupV.Relations
