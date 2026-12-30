/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Path.EliminationText

/-!
# Checking literal list positions by conversion
-/

public meta section

namespace QED.FourLoop.GroupV.Path.FastB

open Lean Elab Command Term Text

/-- Add a closed equality whose two sides are definitionally equal. -/
elab "kernel_eq " name:ident " : " p:term : command => liftTermElabM do
  let expr ← elabTermEnsuringType p (mkSort .zero)
  synthesizeSyntheticMVarsNoPostponing
  let expr ← instantiateMVars expr
  let some (ty, left, right) := expr.eq? | throwError "expected an equality"
  addEq ((← getCurrNamespace) ++ name.getId) ty left right

end QED.FourLoop.GroupV.Path.FastB
end
