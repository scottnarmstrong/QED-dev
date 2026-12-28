/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Combined
public import QED.FourLoop.LoopD.NumD.SlopeDecay
public import QED.FourLoop.LoopD.NumD.Deriv.B0
public import QED.FourLoop.LoopD.NumD.Deriv.B1
public import QED.FourLoop.LoopD.NumD.Deriv.B2
public import QED.FourLoop.LoopD.NumD.Deriv.B3
public import QED.FourLoop.LoopD.NumD.Deriv.B4
public import QED.FourLoop.LoopD.NumD.Deriv.B5
public import QED.FourLoop.LoopD.NumD.Deriv.B6
public import QED.FourLoop.LoopD.NumD.Deriv.B7
public meta import QED.FourLoop.LoopB.ConvStored

/-!
# The derivatives of some functions: convergence and decay

* `derivs`: the entries `(k, p, q)`, with the number `k` of the function; the numbers increase;
* `slope_decays`: **the derivative of the function `k` decays like `x ^ (-(p / q))`**;
* `slope_conv`: **all labels of these derivatives converge at `d = 4`**.

The labels of the derivatives are the functions with the power of one massive line raised by one.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopD.NumD.Deriv

open QED.Algebra.RowCert (Poly Side)
open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage

conv_fast convSet "
  0x66676877786776 0x66686777786776 0x166676877787676 0x166686777787676 0x166676877877676
  0x166686777877676 0x166676797787676 0x166676887787676 0x166686787787676 0x166676787977676
  0x166676877977676 0x166686777977676 0x166676797877676 0x166676887877676 0x166686787877676
  0x66667787877776 0x66667877877776 0x66668777877776 0x66676887776777 0x66676977776777
  0x66686877776777 0x166676887777677 0x166676977777677 0x166686877777677 0x166676887777776
  0x166676977777776 0x166686877777776 0x166677877777667 0x166678777777667 0x166687777777667
  0x266677786787776 0x266677876787776 0x266678776787776 0x266687776787776 0x266677786877776
  0x266677876877776 0x266678776877776 0x266687776877776 0x266677887776677 0x266677977776677
  0x266678877776677 0x266687877776677 0x266687787776677 0x266688777776677 0x266697777776677
  0x266677788776767 0x266677878776767 0x266678778776767 0x266687778776767 0x266677887776767
  0x266677977776767 0x266678877776767 0x266687877776767 0x266677787786776 0x266677877786776
  0x266678777786776 0x266687777786776 0x266677787876776 0x266677877876776 0x266678777876776
  0x266687777876776 0x66677787776777 0x66677877776777 0x66678777776777 0x66687777776777
  0x66677787777677 0x66677877777677 0x66678777777677 0x66687777777677 0x166677787776777
  0x166677877776777 0x166678777776777 0x166687777776777 0x165677787777677 0x165677877777677
  0x165678777777677 0x165687777777677 0x256677787777677 0x256677877777677 0x256678777777677
  0x256687777777677 0x166677797777777 0x166677887777777 0x166678787777777 0x166687787777777
  0x166677977777777 0x166678877777777 0x166687877777777 0x166677787877667 0x166677877877667
  0x166678777877667 0x166687777877667
"

/-- The labels of the derivatives that are not functions, with their bounds and exponents. -/
def table : List (ℕ × (ℕ × ℕ) × ℕ × ℕ) :=
  part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7

theorem table_ok : LabFuns table := by
  refine Funs.labFuns ?_ fun u hu => convLab_spec ?_
  · exact
      part0_ok.append part1_ok |>.append part2_ok |>.append part3_ok |>.append part4_ok |>.append
      part5_ok |>.append part6_ok |>.append part7_ok
  · have h : (table.all fun u => convSet.has u.1) = true := by decide +kernel
    exact convSet_all.convLab _ (List.all_eq_true.1 h u hu)

/-- The entries `(k, p, q)`: the derivative of the function `k` decays like `x ^ (-(p / q))`. -/
def derivs : List (ℕ × ℕ × ℕ) := [
  (127, 7, 4), (154, 7, 4), (155, 7, 4), (159, 11, 4), (160, 7, 4), (161, 11, 4), (191, 7, 4),
  (195, 11, 4), (225, 11, 4), (226, 11, 4), (237, 7, 4), (245, 11, 4), (246, 11, 4), (250, 11, 4),
  (251, 11, 4), (253, 11, 4), (254, 11, 4), (255, 11, 4), (256, 11, 4), (268, 11, 4), (270, 11, 4),
  (274, 11, 4), (279, 7, 4), (286, 7, 4), (288, 15, 4), (289, 15, 4), (290, 11, 4)]

theorem derivs_lt : ∀ e ∈ derivs, e.1 < N := by
  decide +kernel

/-- The numbers of the functions increase. -/
theorem derivs_sorted : (derivs.map Prod.fst).Pairwise (· < ·) := by
  decide +kernel

/-- The tests for one entry: a single label, the exponents, and the convergence. -/
def test (e : ℕ × ℕ × ℕ) : Bool :=
  !Nat.beq e.1 298 && slopeTest (NumD.table ++ table) (one (nth labels e.1)) e.2 &&
    (slopeSide (one (nth labels e.1))).all fun u => NumD.convSet.has u.1 || convSet.has u.1

theorem tests : derivs.all test = true := by
  decide +kernel

theorem S_eq {e : ℕ × ℕ × ℕ} (he : e ∈ derivs) (hk : e.1 < N) :
    S ⟨e.1, hk⟩ = one (nth labels e.1) := by
  have h := List.all_eq_true.1 tests e he
  rw [test, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact S_ne fun h1 => Nat.ne_of_beq_eq_false h.1.1 (congrArg Fin.val h1)

/-- **The decay of the derivatives.** -/
theorem slope_decays (e : ℕ × ℕ × ℕ) (he : e ∈ derivs) (hk : e.1 < N) :
    SideDecays (slopeSide (S ⟨e.1, hk⟩)) e.2 := by
  have h := List.all_eq_true.1 tests e he
  rw [test, Bool.and_eq_true, Bool.and_eq_true] at h
  rw [S_eq he hk]
  exact sideDecays_slope (NumD.table_ok.append table_ok) h.1.2

/-- **The labels of the derivatives converge at `d = 4`.** -/
theorem slope_conv (e : ℕ × ℕ × ℕ) (he : e ∈ derivs) (hk : e.1 < N) :
    ∀ u ∈ slopeSide (S ⟨e.1, hk⟩), convLab u.1 = true := fun u hu => by
  have h := List.all_eq_true.1 tests e he
  rw [test, Bool.and_eq_true, List.all_eq_true] at h
  rw [S_eq he hk] at hu
  rcases Bool.or_eq_true_iff.1 (h.2 u hu) with h1 | h1
  · exact NumD.convSet_all.convLab _ h1
  · exact convSet_all.convLab _ h1

end QED.FourLoop.LoopD.NumD.Deriv

end

end
