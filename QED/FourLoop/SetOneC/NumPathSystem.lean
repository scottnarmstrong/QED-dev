/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPathStart
public import QED.FourLoop.SetOneC.NumPathSecond
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the systems in the variable of integration are satisfied

`firstFun` are the functions divided by their order at `x = 0`, followed by three constants.
`secondFun` are the combinations with a simple pole at `x = 1`, the two integrals from `0` to `x`,
and the same constants. On `(0, 1)` both solve a linear system without inhomogeneous term, whose
coefficients are quotients of the integer polynomials of `NumPathData`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology QED.Polylog QED.TwoLoop.UnitVPLink
  QED.Quadrature.ListPoly

namespace QED.FourLoop.DressedLoop.Num.Path

noncomputable section

/-- The functions of the first form. -/
def firstFun (x : ℝ) (i : Fin 18) : ℝ :=
  (firstVals (photonVar x) (outer (photonVar x))).getD i 0

/-- The integral from `0` to `x` of `1 - t` times a function of the momentum and the fifteen
functions, cut at `1 / 2`. -/
def partInt (G : ℝ → (Fin 15 → ℝ) → ℝ) (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1 / 2, (1 - t) * G (photonVar t) (outer (photonVar t))) +
    ∫ t in (1 / 2 : ℝ)..x, (1 - t) * G (photonVar t) (outer (photonVar t))

/-- The functions of the second form. -/
def secondFun (x : ℝ) (i : Fin 20) : ℝ :=
  (secondVals x (outer (photonVar x)) (partInt polRow x) (partInt polPi x)).getD i 0

section
variable {x : ℝ}

theorem photonVar_pos (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < photonVar x :=
  div_pos (pow_pos hx.1 2) (sub_pos.mpr hx.2)

theorem at_point (den : List ℤ) (hx : x ∈ Ioo (0 : ℝ) 1) : At den x (photonVar x) (ev den x) :=
  ⟨hx.1, hx.2, rfl, rfl⟩

theorem hasDerivAt_photonVar (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt photonVar (x * (2 - x) / (1 - x) ^ 2) x := by
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  refine ((hasDerivAt_pow 2 x).div ((hasDerivAt_id x).const_sub 1) h1).congr_deriv ?_
  simp only [id]
  field_simp
  push_cast
  ring

theorem hasDerivAt_outer (h : SystemStatement) (hx : x ∈ Ioo (0 : ℝ) 1) (i : Fin 15) :
    HasDerivAt (fun x => outer (photonVar x) i)
      (sysRow (photonVar x) (outer (photonVar x)) i * (x * (2 - x) / (1 - x) ^ 2)) x :=
  (h _ (photonVar_pos hx) i).comp x (hasDerivAt_photonVar hx)

theorem quotient (hx : x ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x => f x / photonVar x) (f' * (1 / photonVar x) +
      f x * (-(x * (2 - x) / (1 - x) ^ 2 / photonVar x ^ 2))) x := by
  have h0 := (photonVar_pos hx).ne'
  refine (hf.div (hasDerivAt_photonVar hx) h0).congr_deriv ?_
  field_simp
  ring

theorem reciprocal (hx : x ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x => f x / (1 - x)) (f' * (1 / (1 - x)) + f x * (1 / (1 - x) ^ 2)) x := by
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  refine (hf.div ((hasDerivAt_id x).const_sub 1) h1).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- A row of the system as a sum. -/
theorem row_eq_sum {n : ℕ} (N : List (List ℤ)) (den : List ℤ) {Y : List ℝ} (h : Y.length = n) :
    dot N Y x / ev den x = ∑ j : Fin n, ev (N.getD j []) x / ev den x * Y.getD j 0 := by
  rw [dot_eq_sum x n N Y h, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem constant {N : List (List ℤ)} {den : List ℤ} {Y : List ℝ} (h : N = []) :
    0 = dot N Y x / ev den x := by
  subst h; simp [dot]

theorem continuous_ev (l : List ℤ) : Continuous (ev l) := by
  induction l with
  | nil => exact continuous_const
  | cons c l ih => exact continuous_const.add (continuous_id.mul ih)

theorem secondDen_ne (hx : x ∈ Ioo (0 : ℝ) 1) : ev secondDen x ≠ 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (at_point secondDen hx).ne
  rw [secondDen_eq]
  positivity

/-- The two integrands are continuous. -/
theorem continuousAt_integrand (h : SystemStatement) (hx : x ∈ Ioo (0 : ℝ) 1) (i : ℕ)
    (G : ℝ → (Fin 15 → ℝ) → ℝ) (hG : ∀ {x k d : ℝ}, At secondDen x k d → ∀ y : Fin 15 → ℝ,
      (1 - x) * G k y = dot (secondNum.getD i []) (secondVals x y 0 0) x / ev secondDen x) :
    ContinuousAt (fun t => (1 - t) * G (photonVar t) (outer (photonVar t))) x := by
  have hc (j : Fin 15) : ContinuousAt (fun t => outer (photonVar t) j) x :=
    (hasDerivAt_outer h hx j).continuousAt
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  have key : ContinuousAt (fun t => ∑ j : Fin 20, ev ((secondNum.getD i []).getD j []) t /
      ev secondDen t * (secondVals t (outer (photonVar t)) 0 0).getD j 0) x := by
    refine tendsto_finsetSum _ fun j _ => ?_
    refine ContinuousAt.mul ((continuous_ev _).continuousAt.div (continuous_ev _).continuousAt
      (secondDen_ne hx)) ?_
    have ht : ContinuousAt (fun t : ℝ => 1 - t) x := by fun_prop
    fin_cases j
    · exact hc 0
    · exact hc 1
    · exact (hc 2).sub (continuousAt_const.mul (hc 1))
    · exact ht.mul (hc 3)
    · exact ht.mul (hc 4)
    · exact hc 5
    · exact hc 6
    · exact ht.mul (hc 7)
    · exact hc 8
    · exact (ht.mul (hc 9)).add (hc 8)
    · exact hc 10
    · exact hc 11
    · exact (hc 12).div ht h1
    · exact ht.mul (hc 13)
    · exact ht.mul (hc 14)
    all_goals exact continuousAt_const
  refine key.congr (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht => ?_)
  simp only []
  rw [hG (at_point secondDen ht), row_eq_sum (n := 20) _ _ rfl]

theorem hasDerivAt_integral (h : SystemStatement) (hx : x ∈ Ioo (0 : ℝ) 1) (i : ℕ)
    (G : ℝ → (Fin 15 → ℝ) → ℝ) (hG : ∀ {x k d : ℝ}, At secondDen x k d → ∀ y : Fin 15 → ℝ,
      (1 - x) * G k y = dot (secondNum.getD i []) (secondVals x y 0 0) x / ev secondDen x) :
    HasDerivAt (partInt G) ((1 - x) * G (photonVar x) (outer (photonVar x))) x := by
  have hc : ContinuousOn (fun t => (1 - t) * G (photonVar t) (outer (photonVar t))) (Ioo 0 1) :=
    fun t ht => (continuousAt_integrand h ht i G hG).continuousWithinAt
  have hs : uIcc (1 / 2) x ⊆ Ioo (0 : ℝ) 1 :=
    ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ hx
  exact (intervalIntegral.integral_hasDerivAt_right (hc.mono hs).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (continuousAt_integrand h hx i G hG)).const_add _

/-- **The first form of the system.** -/
theorem hasDerivAt_firstFun (h : SystemStatement) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt firstFun (fun i => ∑ j : Fin 18,
      ev ((firstNum.getD i []).getD j []) x / ev firstDen x * firstFun x j) x := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have hy := hasDerivAt_outer h hx
  have A := at_point firstDen hx
  refine HasDerivAt.congr_deriv (f' := dot (firstNum.getD i [])
    (firstVals (photonVar x) (outer (photonVar x))) x / ev firstDen x) ?_
    (row_eq_sum _ _ rfl)
  fin_cases i
  · exact (hy 0).congr_deriv (first_row_0 A _)
  · exact (quotient hx ((hy 1).sub_const (log 2))).congr_deriv (first_row_1 A _)
  · exact (quotient hx (hy 2)).congr_deriv (first_row_2 A _)
  · exact (quotient hx (hy 3)).congr_deriv (first_row_3 A _)
  · exact (quotient hx (hy 4)).congr_deriv (first_row_4 A _)
  · exact (hy 5).congr_deriv (first_row_5 A _)
  · exact (hy 6).congr_deriv (first_row_6 A _)
  · exact (quotient hx (hy 7)).congr_deriv (first_row_7 A _)
  · exact (quotient hx (hy 8)).congr_deriv (first_row_8 A _)
  · exact (quotient hx (hy 9)).congr_deriv (first_row_9 A _)
  · exact (hy 10).congr_deriv (first_row_10 A _)
  · exact (hy 11).congr_deriv (first_row_11 A _)
  · exact (hy 12).congr_deriv (first_row_12 A _)
  · exact (quotient hx (hy 13)).congr_deriv (first_row_13 A _)
  · exact (quotient hx (hy 14)).congr_deriv (first_row_14 A _)
  · exact (hasDerivAt_const x _).congr_deriv (constant (by rfl))
  · exact (hasDerivAt_const x _).congr_deriv (constant (by rfl))
  · exact (hasDerivAt_const x _).congr_deriv (constant (by rfl))

/-- **The second form of the system.** -/
theorem hasDerivAt_secondFun (h : SystemStatement) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt secondFun (fun i => ∑ j : Fin 20,
      ev ((secondNum.getD i []).getD j []) x / ev secondDen x * secondFun x j) x := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have hy := hasDerivAt_outer h hx
  have ht : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
  have A := at_point secondDen hx
  refine HasDerivAt.congr_deriv (f' := dot (secondNum.getD i []) (secondVals x (outer (photonVar x))
    (partInt polRow x) (partInt polPi x)) x / ev secondDen x) ?_ (row_eq_sum _ _ rfl)
  fin_cases i
  · exact (hy 0).congr_deriv (second_row_0 A _ _ _)
  · exact (hy 1).congr_deriv (second_row_1 A _ _ _)
  · exact ((hy 2).sub ((hy 1).const_mul 2)).congr_deriv (second_row_2 A _ _ _)
  · exact (ht.mul (hy 3)).congr_deriv (second_row_3 A _ _ _)
  · exact (ht.mul (hy 4)).congr_deriv (second_row_4 A _ _ _)
  · exact (hy 5).congr_deriv (second_row_5 A _ _ _)
  · exact (hy 6).congr_deriv (second_row_6 A _ _ _)
  · exact (ht.mul (hy 7)).congr_deriv (second_row_7 A _ _ _)
  · exact (hy 8).congr_deriv (second_row_8 A _ _ _)
  · exact ((ht.mul (hy 9)).add (hy 8)).congr_deriv (second_row_9 A _ _ _)
  · exact (hy 10).congr_deriv (second_row_10 A _ _ _)
  · exact (hy 11).congr_deriv (second_row_11 A _ _ _)
  · exact (reciprocal hx (hy 12)).congr_deriv (second_row_12 A _ _ _)
  · exact (ht.mul (hy 13)).congr_deriv (second_row_13 A _ _ _)
  · exact (ht.mul (hy 14)).congr_deriv (second_row_14 A _ _ _)
  · exact (hasDerivAt_integral h hx 15 polRow (fun A y => second_row_15 A y 0 0))
      |>.congr_deriv (second_row_15 A _ _ _)
  · exact (hasDerivAt_integral h hx 16 polPi (fun A y => second_row_16 A y 0 0))
      |>.congr_deriv (second_row_16 A _ _ _)
  · exact (hasDerivAt_const x _).congr_deriv (constant (by rfl))
  · exact (hasDerivAt_const x _).congr_deriv (constant (by rfl))
  · exact (hasDerivAt_const x _).congr_deriv (constant (by rfl))

end

end

end QED.FourLoop.DressedLoop.Num.Path

end
