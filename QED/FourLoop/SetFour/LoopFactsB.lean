/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OuterLimitB
public import QED.FourLoop.SetFour.LoopRadBoundB

/-!
# Group IV(b): the facts on the two-loop tensor

* `tensorFacts`: the renormalized two-loop tensor has the bound that the outer integral needs;
* `integrable_integrandIVb`: the integral that defines `a1EightSetIVb` converges.
-/

public section

open MeasureTheory

namespace QED.FourLoop.LoopB

/-- **The facts on the renormalized two-loop tensor.** -/
theorem tensorFacts : TensorFacts := ⟨exists_radTensor_bound⟩

/-- **The integral of the coefficient of group IV(b) converges.** -/
theorem integrable_integrandIVb : Integrable integrandIVb := tensorFacts.integrable_integrandIVb

end QED.FourLoop.LoopB

end
