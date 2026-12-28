/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LinkGroup
public import QED.FourLoop.LoopD.LineValue
public import QED.FourLoop.LoopD.Traces.Value
public import QED.FourLoop.LoopD.NumD.Solved
public import QED.FourLoop.LoopD.NumD.Deriv
public import QED.FourLoop.LoopD.NumD.Target.All
public import QED.FourLoop.LoopB.TargetSum
public import QED.FourLoop.LoopD.NumD.Row.BoundTest
public import QED.FourLoop.LoopD.NumD.Row.LabelTest
public import QED.FourLoop.LoopD.NumD.Row.TargetTest
public import QED.FourLoop.LoopD.NumD.Row.ValueTest
public import QED.FourLoop.LoopB.ElectronTadpole
public import QED.FourLoop.LoopB.NumberFrame
public import QED.FourLoop.LoopB.KnownLimit
public import QED.FourLoop.LoopB.WheelValue

/-!
# Group IV(d): from the certificates to the number

The coefficient is the limit `d → 4` of a finite combination `bareAt d` of values of integrals with
the loop mass `1`. This file puts the certificates into the general theorem
`Frame.OkAt.near_decimal`.

* The combination is a row, the *target*, applied to the functions `S` at the loop mass `1`, up to
  an error which tends to zero (`row_one`). The certificate is `Target.pieces`. It does not
  use the function which is a sum of labels, but its labels singly, among some further functions. At
  `d = 4` their coefficients are those of the sum times one number, and the others vanish.
* At `d = 4` the functions solve a linear system of differential equations in the loop mass `x`,
  outside of a finite set of points. It comes from the equations `sol_all`, which are combinations
  of relations between integrals. One of the functions is a sum of labels.
* The stored row consists of polynomials on finitely many legs from `x = 1` to infinity. It solves
  the adjoint system up to a small residual, and at `x = 1` it is the row of the target up to a
  small error. The functions have explicit bounds (`bound_S`).
* At infinity the row applied to the functions tends to a known number (`infinity`). Two functions
  are known there, `1 / (16 x)` and `5 ζ(5) / x`, and for the others their decay is used. For some
  functions the decay of the derivative is used too, which is faster (`Deriv.slope_decays`).

`near_decimal`: **every coefficient of the group differs from the rational number `Row.decimal` by
at most `1 / 10 ^ 50`.** All tests of the stored data are evaluated by the kernel.
-/

public section

open Filter Topology Matrix
open QED.Algebra.RowCert hiding Tab
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families (tabOneBox_moves tendsto_electron_dim convLab_spec
  wheelLab tendsto_wheel_dim)
open QED.FourLoop.Passage
open QED.FourLoop.SetThree.Num (toFour)
open QED.FourLoop.TraceModel (packTarget packTarget_flatMap)
open QED.FourLoop.Passage.Leg (Stored startVal knownVal)
open QED.Polylog (zeta5)
open QED.OrderNine QED.OrderNine.Campaign

noncomputable section

namespace QED.FourLoop.LoopD.NumD.Assembly

/-- The points that are left out: those of the row and those of the equations. They may lie inside
a leg: there the equations hold by continuity. -/
@[expose] def bad : Finset ℝ := by
  classical
  exact Row.bad ∪ solBad

theorem rowBad_subset : Row.bad ⊆ bad := by
  classical
  exact Finset.subset_union_left

theorem solBad_subset : solBad ⊆ bad := by
  classical
  exact Finset.subset_union_right

/-- Outside of the points that are left out no leading coefficient vanishes. -/
theorem lead_ne (i : Fin N) (x : ℝ) (h : 0 < x) (hb : x ∉ bad) :
    evp (Row.eqLead i) x ≠ 0 :=
  Row.lead_ne i x h (Finset.notMem_mono rowBad_subset hb)

/-- The factor of the target at `d = 4`. -/
@[expose] def factorLim : ℝ := -(1 / 3072)

/-- **The data in the general form.** The value at infinity is not rational. Therefore the field for
a rational value is not used, and has the entry `0`. -/
@[expose] def D : Frame N :=
  ⟨S, Row.stored, Row.tgtNum, Row.tgtDen, factorLim, bad, 0, Row.radius⟩

/-! ### The target -/

/-- The first functions of the certificate are those of the row. -/
theorem targetS_castAdd (i : Fin N) : Target.S (i.castAdd further.length) = S i :=
  Fin.append_left _ _ i

/-- The labels of the further functions converge at `d = 4`. -/
theorem targetS_natAdd (j : Fin further.length) (u : ℕ × Poly) (hu : u ∈ Target.S (j.natAdd N)) :
    Conv u.1 := by
  have h : Target.S (j.natAdd N) = NumberB.one (further.get j) := Fin.append_right _ _ j
  rw [h] at hu
  rw [List.mem_singleton.1 hu]
  exact convLab_spec (further_conv _ (further.get_mem j)).2

/-- The parts of the certificate together are the target. -/
theorem target_split : ((List.range Target.pieces.m).flatMap Target.pieces.bp).Perm
    (packTarget Traces.Target.target) := by
  rw [← Target.split]
  exact .of_eq (packTarget_flatMap Target.targetOf Target.pieces.m)

/-- The first further labels are those of the sum. -/
theorem further_take : further.take sumList.length = sumList.map Prod.fst := by
  decide +kernel

/-- The further functions, with the coefficients of the sum, together are the sum of labels. -/
theorem sum_further (d : ℝ) : ∑ j : Fin further.length, (listCoef sumList j : ℝ) *
    fam Target.S (fun _ => 0) d 1 (j.natAdd N) = fam S (fun _ => 0) d 1 lim := by
  have h (j : Fin further.length) : fam Target.S (fun _ => 0) d 1 (j.natAdd N) =
      (lab d 1 (further.get j)).re := by
    have h1 : Target.S (j.natAdd N) = NumberB.one (further.get j) := Fin.append_right _ _ j
    rw [fam, h1, sideVal_one, pow_zero, div_one]
  have h2 : fam S (fun _ => 0) d 1 lim =
      (sumList.map fun q => (q.2 : ℝ) * (lab d 1 q.1).re).sum := by
    rw [fam, S_lim, re_sumSide, pow_zero, div_one]
  rw [h2, ← sum_listCoef (fun κ => (lab d 1 κ).re) sumList further further_take]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]

/-- The row of the target in the dimension `d`: the certificate without the further functions. The
sum of labels, which the certificate does not use, has its coefficient at `d = 4`. -/
@[expose] def tar (d : ℝ) (i : Fin N) : ℝ :=
  (Target.pieces.cert Target.S).tarRow (fun _ => 0) factorD d (i.castAdd further.length) +
    (Pi.single lim (evp (Row.tgtNum lim) 1 / evp (Row.tgtDen lim) 1 * factorLim) : Fin N → ℝ) i

/-- **The combination of values is the row of the target**, applied to the functions at the loop
mass `1`, up to an error which tends to zero. -/
theorem row_one : Tendsto (fun d => (bareAt d).re - tar d ⬝ᵥ fam S (fun _ => 0) d 1) toFour
    (𝓝 0) :=
  tendsto_row_one_sum targetS_castAdd Target.good
    (tabOneBox_moves Target.chOne_ok Target.mvOne_ok) Target.lead target_split
    (fun _ hd => Traces.Value.bareAt_re_target hd) factor_ok targetS_natAdd (Row.tgtDen_ne lim)
    Row.further_test sum_further

/-! ### Infinity -/

/-- The first of the two known functions. -/
theorem value_start (x : ℝ) (hx : 0 < x) : sideLim x (S start) = 1 / 16 / x ^ 1 := by
  rw [S_ne start_ne, start_label, ← labVal_eq (tendsto_electron_dim x hx)]
  simp [NumberB.one, sideLim, Poly.eval]

/-- The number of the second known function. -/
@[expose] def wheel : Fin N := ⟨136, by decide⟩

theorem wheel_label : label wheel = wheelLab := by
  decide +kernel

theorem wheel_ne : wheel ≠ lim := by
  decide +kernel

/-- The second known function. -/
theorem value_wheel (x : ℝ) (hx : 0 < x) : sideLim x (S wheel) = 5 * zeta5 / x ^ 1 := by
  rw [S_ne wheel_ne, wheel_label, ← labVal_eq (tendsto_wheel_dim x hx)]
  simp [NumberB.one, sideLim, Poly.eval]

/-- The value of the row at infinity. -/
@[expose] def valueInf : ℝ := (Row.startWeight : ℝ) * (1 / 16) + Row.knownWeight * (5 * zeta5)

/-- The list of the known functions besides `start` has only the entry `wheel`. -/
theorem known_get (e : Fin Row.known.length) : e = ⟨0, by decide⟩ ∧ Row.known[e] = (136, 1) := by
  revert e
  decide +kernel

/-- **The value at infinity**: the row applied to the functions tends to the number `valueInf`. For
the functions in the list `Row.labels` also their derivatives are used, with the decay which is
proved in `Deriv.slope_decays`. The equations of these functions are those of the stored row. -/
theorem infinity : Tendsto (fun x => D.W.lam D.W.K x ⬝ᵥ D.limits x) atTop (𝓝 valueInf) := by
  have h := tendsto_infinity_known (S := S) (bad := bad) (c := fun _ => 5 * zeta5) Row.lastLeg_ok
    Row.labs_length (by decide +kernel) conv_S (sol_all solBad_subset)
    lead_ne value_start
    (fun e => by
      obtain ⟨rfl, -⟩ := known_get e
      filter_upwards [eventually_gt_atTop 0] with x hx using value_wheel x hx)
    (fun i _ _ => ⟨decay_pos i, decays_S i⟩)
    (fun e he hk u hu => convLab_spec (Deriv.slope_conv e (Row.labels_mem e he) hk u hu))
    fun e he hk => Deriv.slope_decays e (Row.labels_mem e he) hk
  refine h.trans (le_of_eq (congrArg 𝓝 ?_))
  rw [valueInf, Row.startWeight_eq, Row.knownWeight_eq]
  exact congrArg _ (Fin.sum_univ_one _)

/-! ### The number -/

/-- **All conditions of the general theorem hold.** -/
theorem ok : D.OkAt (fun d => (bareAt d).re) tar valueInf where
  seeds := seeds_S
  conv := conv_S
  lead := lead_ne
  eqs := sol_all solBad_subset
  row_one := row_one
  row_coef := tendsto_row_coef_sum Target.good Target.lead factor_ok Row.tgtDen_ne Row.tgt_test
  one := Row.W_start
  mono := Row.W_mono
  reg := Row.W_reg
  deriv := Row.W_deriv
  residual := Row.W_residual
  far := Row.W_far
  endOk := Row.end_ok (by norm_num [D, factorLim, Row.tgtFactor]) fun j => j.elim0
  joint := Row.W_joint
  total := Row.W_total
  bounds i := sideLim_le_bound Row.W_start Row.W_mono (bound_S i) (Row.bound_test i)
  infinity := infinity

/-- **Every coefficient of the group IV(d) is near the stored decimal number.** -/
theorem near_decimal {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVd C g) A) :
    |A - Row.decimal| ≤ 1 / 10 ^ 50 := by
  have h := ok.near_decimal (ε := 1 / 10 ^ 50)
    (Complex.continuous_re.continuousAt.tendsto.comp (coefficient_IVd_iff_limit.1 hA))
    (abs_zeta5_value_le Row.value_test) (add_sub_cancel _ _).le
  push_cast at h
  exact h

end QED.FourLoop.LoopD.NumD.Assembly

end

end
