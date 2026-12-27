/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyFinal
public import QED.FourLoop.SetThree.Num.NumbersProof

/-!
# The decimals of group III, with the numbers put in

`coefficientIII_decimals_of_orders` is `coefficientIII_decimals` with the integral of the closed
system put in. The two hypotheses that remain are the vertex and the derivatives by the masters.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

/-- The empty list of points needs no enclosures. -/
theorem boxes_nil {Q : Reduction} (w : ℝ → Fin Q.J → ℝ) : Q.Boxes w [] :=
  fun _ _ _ _ hu => absurd hu List.not_mem_nil

/-- **Fifty decimals of group III from the two orders** `hV`, for the vertex, and `hD`, for the
derivatives of the masters. -/
theorem coefficientIII_decimals_of_orders (hV : VertexOrder) (hD : ∀ a : Fin 91, SlopeOrder a) :
    |coefficientIII - numValue| ≤ 10 ^ (-((50 : ℕ) : ℤ)) :=
  coefficientIII_decimals hV hD (boxes_nil _) (system_quadrature badSet)

end QED.FourLoop.SetThree.Num
end
