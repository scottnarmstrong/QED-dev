/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkLimit
public import QED.FourLoop.LoopB.LinkSub

/-!
# Group IV(b): the limit of the combination of values

* `tendsto_bareAt_integral`: **the combination of the values of the diagrams tends to the integral
  of the subtracted integrand** over sixteen dimensions, jointly in the dimension and in the loop
  mass.
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.DimReg
open QED.FourLoop.SetThree.Num (toFour toFour_dims)

namespace QED.FourLoop.LoopB.Link

/-- **The combination of values tends to the integral of the subtracted integrand.** -/
theorem tendsto_bareAt_integral {M : ℝ} (hM : 1 / 2 < M) :
    Tendsto (fun z : ℝ × ℝ => bareAt z.1 z.2) (toFour ×ˢ 𝓝 M) (𝓝 ((Real.pi ^ 8)⁻¹ *
      ∫ k : Fin 4 → Fin 4 → ℝ, integrand 4 M (gramAt 0 2 (k, 0)))) := by
  refine (tendsto_subAt_integral hM).congr' ?_
  filter_upwards [(tendsto_fst (f := toFour) (g := 𝓝 M)).eventually toFour_dims,
    tendsto_snd.eventually (lt_mem_nhds hM)] with z h1 h2
  exact subAt_eq_bareAt (by linarith) h1

end QED.FourLoop.LoopB.Link

end
