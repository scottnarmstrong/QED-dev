/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.WardWords

/-!
# Group IV(d): the closed loops of the three orders, read from the photon `2`

* `plainCode`: the loops with four plain vertices; `boxCodes`: the loops of `boxes`;
* `FourPaired`, `NoLoop`: the letters in the place of the indices of the photons;
* `CodeSum`: the statement that both have the same values in the sum over the orders.
-/

@[expose] public section

open QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.FourLoop.LoopC (Mom one)

namespace QED.FourLoop.LoopD

/-- The loop `loopWord F`, read from the photon `2`. -/
def plainCode : Fin 3 → Code := ![[(2, 0), (3, 4), (0, 5), (1, 7)],
  [(2, 0), (0, 1), (1, 3), (3, 7)], [(2, 0), (1, 2), (3, 6), (0, 7)]]

/-- The loops `boxes F`, in the same order, read from the photon `2`. -/
def boxCodes : Fin 3 → List Code := ![
  [[(2, 0), (3, 0), (5, 4), (4, 5), (0, 5), (1, 7)],
    [(2, 0), (3, 0), (5, 4), (4, 5), (1, 7), (0, 7)]],
  [[(2, 0), (0, 0), (4, 1), (1, 3), (5, 7), (3, 7)]],
  [[(2, 0), (3, 0), (1, 2), (5, 6), (4, 7), (0, 7)],
    [(2, 0), (1, 2), (3, 2), (5, 6), (4, 7), (0, 7)]]]

/-- The letters that replace the indices of the photons do not contain the loop momentum. -/
def NoLoop (σ : ℕ → Letter Mom) : Prop := ∀ q v, σ q = .vec v → v 3 = 0

/-- Each index occurs twice or not at all among the letters that replace the indices of the
photons. -/
def FourPaired (σ : ℕ → Letter Mom) : Prop :=
  ∀ q, one q (σ 0) + one q (σ 1) + one q (σ 2) + one q (σ 3) = 0 ∨
    one q (σ 0) + one q (σ 1) + one q (σ 2) + one q (σ 3) = 2

/-- **The Ward identities for the sum over the orders.** -/
def CodeSum (d : ℝ) : Prop := ∀ x ∈ Out, ∀ σ : ℕ → Letter Mom, FourPaired σ → NoLoop σ →
  ∑ F, V d x σ (plainCode F) = ∑ F, ((boxCodes F).map (V d x σ)).sum

end QED.FourLoop.LoopD

end
