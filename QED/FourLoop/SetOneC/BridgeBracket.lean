/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeCoefficient
public import QED.FourLoop.SetOneC.BridgeKernel

/-!
# Integrability of the bracket, and the coefficient of group I(c)

`KernelDecay K` is the bound of the kernel of `dressedPol K` for `1 ≤ L`. The theorems of this file
take it as a hypothesis; it is proved for every `0 < K` as `kernel_decay` in BridgeDecay.lean. Near
`L = 0` no hypothesis is needed.

* `integrableOn_bracket_of_decay`: `KernelDecay K` implies that `Num.RelMain.bracket K` is
  integrable over `0 < L`.
* `dressedPol_eq_bracket_of_decay`: hence `dressedPol K` is the integral of the bracket plus an
  explicit term.
* `coefficientIc_eq_integral`: the coefficient of group I(c) as the integral of
  `(1 - x) * dressedPol (x ^ 2 / (1 - x))`, without hypothesis.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

variable {K : ℝ}

/-- **Integrability of the bracket** from the decay of the kernel. -/
theorem integrableOn_bracket_of_decay (hK : 0 < K) (hd : KernelDecay K) :
    IntegrableOn (Num.RelMain.bracket K) (Ioi 0) :=
  (integrableOn_kernel_iff hK).1 (integrableOn_kernel hK hd)

/-- **The dressed polarization in terms of the bracket**, from the decay of the kernel. -/
theorem dressedPol_eq_bracket_of_decay (hK : 0 < K) (hd : KernelDecay K) :
    dressedPol K = -(1 / 48) * (∫ L in Ioi (0 : ℝ), Num.RelMain.bracket K L) +
      (π ^ 2 - 25 / 8 - 8 * log 2) * (2 / 3 * (Num.loopJ K - 1) / K + 1 / 9) :=
  dressedPol_eq_bracket hK (integrableOn_bracket_of_decay hK hd)

/-- The coefficient of group I(c) as an integral of the dressed polarization. This is the
definition, with the photon variable written out. -/
theorem coefficientIc_eq_integral :
    coefficientIc = ∫ x in Ioo (0 : ℝ) 1, (1 - x) * dressedPol (x ^ 2 / (1 - x)) := rfl

end

end QED.FourLoop.DressedLoop.Bridge

end
