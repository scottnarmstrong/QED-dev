/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinalRows
public import QED.FourLoop.SetThree.Num.System.Identity0
public import QED.FourLoop.SetThree.Num.System.Identity1
public import QED.FourLoop.SetThree.Num.System.Identity2
public import QED.FourLoop.SetThree.Num.System.Identity3
public import QED.FourLoop.SetThree.Num.System.Identity4

/-!
# The closed system of group III: the finite checks

The identities `C' + C D = B C + R` between the coefficients, the orders of the poles, the limit of
the matrix, the row of the vertex and the start rows hold for the data (`checks`). So the
propositions `Closed`, `SmallRest`, `MatrixLimit`, `Shallow`, `FirstRow` and `StartRows` are true
for the reduction, with any set of excluded points that contains `1`, `2`, `4`, `6` and `16`
(`coefficients`).
-/

@[expose] public section

open QED.Quadrature.ListPoly (ev_nil ev_cons)
open QED.FourLoop.QuenchedLoop.Num.Red (pv_nil pv_cons mon mon_nil)

namespace QED.FourLoop.SetThree.Num.System

theorem depth_ok : (List.range data.n).all (fun i => (List.range data.m).all fun a =>
    (((data.U.getD i []).getD a []).take (data.τ - data.depth a)).all
      (fun r => r.all (· == 0))) = true := by
  decide +kernel

/-- The identities `C' + C D = B C + R` for all rows. -/
theorem system_holds :
    SystemHolds data.toSys data.n data.m (data.orders (data.τ + data.κ)) := by
  refine ⟨(systemN_ok check0 u_eq dm_eq bm_eq orders_le).1, fun i hi => ?_⟩
  have h : ∀ i < 50, i ∈ rowList0 ∨ i ∈ rowList1 ∨ i ∈ rowList2 ∨ i ∈ rowList3 ∨ i ∈ rowList4 := by
    decide +kernel
  rcases h i hi with h | h | h | h | h
  exacts [rows0 i h, rows1 i h, rows2 i h, rows3 i h, rows4 i h]

theorem limit_ok : (List.range data.n).all (fun i => combK 480 80 1 data.F
    [⟨[[1]], data.ak.getD i 0, data.ae.getD i [], data.bm.getD i []⟩,
      ⟨[[-1]], data.bk.getD i 0, data.be.getD i [], (data.am.getD i []).map fun r => [r]⟩]
    (List.replicate data.n 1)) = true := by
  decide +kernel

theorem first_ok : combK 480 80 3 data.F
    [⟨[[1]], data.rk, data.re, data.U.getD data.i₀ []⟩, ⟨[[-1]], data.qk, data.qe, data.rm⟩]
    (data.orders data.τ) = true := by
  decide +kernel

theorem start_ok : (List.range data.J).all (fun j => combK 480 80 3 data.F
    (⟨[[-1]], 1, [], data.qm.getD j []⟩ :: (List.range data.n).map fun i =>
      ⟨(data.lm.getD j []).getD i [], 1, [], data.U.getD i []⟩) (data.orders data.τ)) = true := by
  decide +kernel

theorem bk_ok : (List.range data.n).all (fun i => data.bk.getD i 0 != 0) = true := by
  decide +kernel

theorem isFinal (B : Finset ℝ) : Final.IsFinal { data with bad := B } := by
  constructor <;> intros <;> rfl

variable {B : Finset ℝ}

/-- **The finite checks** of the closed system, for each set `B` of excluded points that contains
`1`, `2`, `4`, `6` and `16`. -/
theorem checks (hB : {1, 2, 4, 6, 16} ⊆ B) :
    { data with bad := B }.Checks ⟨480, 80, 1⟩ ⟨480, 80, 3⟩ ⟨480, 80, 3⟩ where
  factor f hf T h0 h := by
    change f ∈ Final.fac at hf
    replace h : T ∉ ({1, 2, 4, 6, 16} : Finset ℝ) := fun h' => h (hB h')
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    obtain ⟨h1, h2, h4, h6, h16⟩ := h
    simp only [Final.fac, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp only [pv_cons, pv_nil, ev_cons, ev_nil] <;>
      push_cast <;> intro e
    exacts [h0.ne' (by linarith), h1 (by linarith), h2 (by linarith), h4 (by linarith),
      h16 (by linarith)]
  limit_ne := Final.limit_ne (isFinal B)
  sub := by
    refine Finset.Subset.trans (show ({1, 4, 16} : Finset ℝ) ⊆ {1, 2, 4, 6, 16} from ?_) hB
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  dk_ne := (by decide +kernel : data.dk ≠ 0)
  qk_ne := (by decide +kernel : data.qk ≠ 0)
  rk_ne := (by decide +kernel : data.rk ≠ 0)
  bk_ne i hi := by simpa using List.all_eq_true.1 bk_ok i (List.mem_range.2 hi)
  lk_ne := (by decide +kernel : ∀ j < data.J, data.lk.getD j 0 ≠ 0)
  q_eq t s := by
    simp only [data, Final.fac, mon, pv_cons, pv_nil, ev_cons, ev_nil]
    push_cast
    ring
  depth i hi a ha := List.all_eq_true.1 (List.all_eq_true.1 depth_ok i (List.mem_range.2 hi)) a
    (List.mem_range.2 ha)
  system := system_holds
  limit i hi := List.all_eq_true.1 limit_ok i (List.mem_range.2 hi)
  limit_le := le_rfl
  first := first_ok
  first_le := orders_le
  start j hj := List.all_eq_true.1 start_ok j (List.mem_range.2 hj)
  start_le := orders_le

/-- **The rows are independent.** -/
theorem independent (hB : {1, 2, 4, 6, 16} ⊆ B) :
    { data with bad := B }.reduction.Independent :=
  Final.independent (isFinal B) (checks hB).sub

/-- **The propositions about the coefficients** that follow from the finite checks. -/
theorem coefficients (hB : {1, 2, 4, 6, 16} ⊆ B) :
    let S := { data with bad := B }
    S.reduction.Closed ∧ S.reduction.SmallRest ∧ S.reduction.MatrixLimit ∧ S.reduction.Shallow ∧
      S.reduction.FirstRow ∧ S.reduction.StartRows :=
  let h := checks hB
  ⟨h.closed, h.smallRest, h.matrixLimit, h.shallow, h.firstRow, h.startRows⟩

end QED.FourLoop.SetThree.Num.System

end
