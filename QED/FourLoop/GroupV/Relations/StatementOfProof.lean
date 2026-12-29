/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import Lean.Elab.Command
public meta import Lean.DocString.Add

/-!
# Statement of Proof

Defines the command that reads a theorem statement from an elaborated proof term.
-/

@[expose] public meta section

open Lean Elab Command Meta

/-- Declares a theorem with the inferred type of its proof. -/
elab doc:docComment "kthm " name:ident binders:bracketedBinder* " := " proof:term : command => do
  withExporting (isExporting := (← getScope).isPublic) <| liftTermElabM do
    Term.elabBinders binders fun vars => do
      let proof ← Term.elabTerm proof none
      Term.synthesizeSyntheticMVarsNoPostponing
      let proof ← instantiateMVars proof
      let value ← mkLambdaFVars vars proof
      let type ← mkForallFVars vars (← instantiateMVars (← inferType proof)).headBeta
      let name := (← getCurrNamespace) ++ name.getId
      addDecl <| .thmDecl { name, levelParams := [], type, value }
      addDocString name (mkNullNode binders) doc
