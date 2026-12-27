/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyData
public import QED.FourLoop.SetThree.Num.AssemblyOrders
public import QED.FourLoop.SetThree.Num.AssemblySystem
public import QED.FourLoop.SetThree.Num.AssemblyZero
public import QED.FourLoop.SetThree.Num.System.Checks

/-!
# The decimals of group III: the last step

`coefficientIII_decimals` derives decimals of the coefficient of group III from four statements:
the vertex (`hV`) and the derivatives of the 91 masters (`hD`) are the combinations of the masters
that the closed system has, up to the needed order in `d - 4`; some enclosures of the solution
(`hB`); and the integral of the closed system (`hN`).

The other parts of the proof are theorems that are put in here: the bare densities of the 19 pairs
(`pairComb_small`), the counterterms by 14 products (`CtRed.ctVal_re`), the orders of the poles of
all labels in `poleList` (`poleList_bound`), the start values and the limit at infinity
(`System.startLimit`, `System.farLimit`) and the checks of the closed system (`System.checks`).

The second part of the file has the tools for proofs of `hV` and `hD`: `VertexOrder.of_check` and
`SlopeOrder.of_check` derive them from finite checks and from the certified rows (`allRows_holds`).
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

open QED.FourLoop.SetThree.Num.System (key data startValue)

/-- **The vertex by the masters** (`hV`): the difference to the row of the closed system vanishes at
`d = 4`. -/
def VertexOrder : Prop := BigO badSet 1 fun d T =>
  (vertexRed pairComb CtRed.ctRed).val prob d T - (system badSet).rowComb.val prob d T

/-- **The derivative of the master `a` by the masters** (`hD`), up to the order that the closed
system needs. -/
def SlopeOrder (a : Fin 91) : Prop := BigO badSet ((System.depths.getD a 0 : ℕ) + 1) fun d T =>
  (masterSlope a).val prob d T - ((system badSet).derivComb a).val prob d T

/-- **Decimals of group III from four statements.** `hV`, `hD`: the vertex and the derivatives by
the masters; `hB`: the enclosures `X` of the solution; `hN`: the quadrature. -/
theorem coefficientIII_decimals {X : List (ℝ × (Fin (system badSet).n → ℝ) × ℝ)} {v : ℝ} {N : ℕ}
    (hV : VertexOrder)
    (hD : ∀ a : Fin 91, SlopeOrder a)
    (hB : (system badSet).Boxes startValue X)
    (hN : (system badSet).Quadrature startValue X v (10 ^ (-(N : ℤ)))) :
    |coefficientIII - v| ≤ 10 ^ (-(N : ℤ)) := by
  have h : ({1, 2, 4, 6, 16} : Finset ℝ) ⊆ badSet := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [badSet, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine decimals_data_of_order (S := badSet) (O := poleList) (fun x hx => h ?_) pairComb_small
    poleList_bound (fun _ => mem_poleList) hV hD (System.checks h) hB hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  tauto

/-! ### Material for the proofs of `hV` and `hD` -/

/-- **The labels of `poleList` have the poles of the list.** -/
theorem poles_poleList : Poles prob poleList := PoleAll.poles_of_bound poleList_bound

/-- **The masters have no poles.** -/
theorem masters_order (a : Fin 91) : BigO badSet 0 fun d T => (key a).val prob d T := by
  have h := masterPoles_of (Q := system badSet) (system_key fun _ => mem_poleList) poles_poleList
    special_poles' a
  rw [show -(((system badSet).order a : ℕ) : ℤ) = 0 from neg_zero] at h
  exact h

/-- The multipliers `L` use only the rows of the assembly and the labels of the masters. -/
def UsesRows (L : List ((ℝ → ℝ → ℝ) × Row)) : Prop :=
  ∀ u ∈ L, u.2 ∈ allRows ∨ ∃ a : Fin 91, u.2 = ⟨key a, 0⟩

theorem UsesRows.holds {L : List ((ℝ → ℝ → ℝ) × Row)} (h : UsesRows L) :
    ∀ u ∈ L, u.2.Holds prob badSet := fun u hu => by
  rcases h u hu with h1 | ⟨a, h1⟩
  · exact allRows_holds _ h1
  · rw [h1]
    exact masters_order a

/-- The order for the vertex from a finite check with multiples `L` of rows. -/
theorem VertexOrder.of_check
    {L : List ((ℝ → ℝ → ℝ) × Row)} (hL : UsesRows L) (h : Reduces badSet poleList 1
      (vertexRed pairComb CtRed.ctRed ++ (system badSet).rowComb.scale fun _ _ => -1) L) :
    VertexOrder :=
  h.bigO_sub (hL.holds) poles_poleList poleList_nodup

/-- The order for a derivative from a finite check with multiples `L` of rows. -/
theorem SlopeOrder.of_check {a : Fin 91}
    {L : List ((ℝ → ℝ → ℝ) × Row)} (hL : UsesRows L)
    (h : Reduces badSet poleList ((System.depths.getD a 0 : ℕ) + 1)
      (masterSlope a ++ ((system badSet).derivComb a).scale fun _ _ => -1) L) : SlopeOrder a :=
  h.bigO_sub (hL.holds) poles_poleList poleList_nodup

/-- The first derivative: the master without a massive photon line has the derivative zero. -/
theorem slopeOrder_zero : SlopeOrder 0 :=
  .of_check (L := []) (by simp [UsesRows]) (reduces_slope_zero badSet)

end QED.FourLoop.SetThree.Num

end
