/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalConstants
public meta import Lean.Elab.Term

/-!
# Constants of a given precision as literals

`Constants.build P` describes the constants for `P` binary places by functions. `evaluated% e`
replaces all numbers in `e` by literals, so that a definition by this term contains the results and
no computation. Nothing is assumed about the results: `Constants.ok` tests them.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

noncomputable section

/-- The table for `P` binary places. -/
def Table.build (P : ℕ) : Table where
  bits := P
  terms := oddSeriesOf P (termCount P)
  logs := buildLogs P
  angles := buildAngles P
  logTwo := lane (Nat.add P 25) (buildLogs P) 256
  halfPi := Nat.mul 2 (lane (Nat.add P 25) (buildAngles P) 256)

/-- The constants for `P` binary places. -/
def Constants.build (P : ℕ) : Constants where
  table := Table.build P
  angleTerms := oddSeriesOf P ((P + 4) / 4)
  polarTerms := polarSeriesOf P ((P + 3) / 4)
  bernoulliTiny := bernoulliSeries P (P / 14)
  bernoulliSmall := bernoulliSeries P (P / 8)
  bernoulliMedium := bernoulliSeries P (P / 5)
  bernoulliFull := bernoulliSeries P ((2 * P - 1) / 7)

end

end QED.FourLoop.SetFourA.Num.Eval

end

public meta section

open Lean Meta Elab Term

/-- Replaces the numbers in a value of a structure by literals. -/
partial def QED.FourLoop.SetFourA.Num.Eval.literalOf (e : Expr) : MetaM Expr := do
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  match e with
  | .app .. => return mkAppN e.getAppFn (← e.getAppArgs.mapM literalOf)
  | .lit (.natVal n) => return mkRawNatLit n
  | _ => return e

/-- `evaluated% e` is the value of `e`, with literals for all numbers. -/
elab "evaluated% " t:term : term <= type => do
  let e ← elabTermEnsuringType t type
  synthesizeSyntheticMVarsNoPostponing
  QED.FourLoop.SetFourA.Num.Eval.literalOf (← instantiateMVars e)

end
