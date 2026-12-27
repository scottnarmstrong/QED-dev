/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.PlaneEntry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full turn of the loop energies

The energies of all loop momenta are multiplied by one complex number `w` in the upper half plane.
If the external energy on every line is below the masses on that line, the integral of a graph,
summed over the regulator flavours and multiplied by the Jacobian `w ^ L`, does not depend on `w`.
For `w = I` the loop momenta are Euclidean.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.Turn
noncomputable section
open Complex QED.ChainProof QED.ChainProof.RepsIntBB QED.GradedProof.X0
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.TwoLoop.Routing QED.Graded QED.TwoLoop.Relabel QED.OrderNine QED.GradedProof.RPi4
open QED.Numerical.Level QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane
open scoped Classical
open Matrix
open scoped Matrix.Norms.Operator

/-- The plane on which the energies are multiplied by `w`. -/
def turnPlane (w : ℂ) : Mat := Matrix.diagonal (fun i => if i = 0 then w else 1)

theorem turn_zeta : turnPlane zeta = Plane.diag := rfl

theorem det_turn (w : ℂ) : (turnPlane w).det = w := by simp [turnPlane, Matrix.det_diagonal]

theorem turn_entire : Entire turnPlane := by
  intro i j
  by_cases h : i = j
  · subst h
    by_cases h0 : i = 0
    · simp [turnPlane, h0]
    · simp [turnPlane, h0]
  · simp [turnPlane, Matrix.diagonal_apply_ne _ h]

theorem turn_point (w : ℂ) (q r : Vec) :
    point (turnPlane w) q r = RepsIntBB.mk (w * r 0 + q 0) (Fin.tail r + Fin.tail q) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [point, turnPlane, Matrix.mulVec_diagonal, cv, RepsIntBB.mk, Fin.tail]

/-! ### The denominators -/

theorem norm_sq_le (r : Vec) : ‖r‖ ^ 2 ≤ r 0 ^ 2 + sq3 (Fin.tail r) := by
  have h : ∀ i, r i ^ 2 ≤ r 0 ^ 2 + sq3 (Fin.tail r) := by
    intro i
    have hs := sq3_nonneg (Fin.tail r)
    refine Fin.cases (by linarith) (fun j => ?_) i
    have : r j.succ ^ 2 ≤ sq3 (Fin.tail r) :=
      Finset.single_le_sum (f := fun j => Fin.tail r j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    nlinarith [sq_nonneg (r 0)]
  have h0 : 0 ≤ r 0 ^ 2 + sq3 (Fin.tail r) := le_trans (sq_nonneg _) (h 0)
  have : ‖r‖ ≤ √(r 0 ^ 2 + sq3 (Fin.tail r)) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (h i)
  exact (Real.le_sqrt (norm_nonneg _) h0).mp this

/-- A combination of the real and the imaginary part of the denominator is a sum of squares. -/
theorem den_real (m : ℝ) {w : ℂ} (hw : w.im ≠ 0) (T q : ℝ) (y : Space) :
    (denC m 0 (RepsIntBB.mk (w * T + q) y)).re -
        w.re / w.im * (denC m 0 (RepsIntBB.mk (w * T + q) y)).im =
      sq3 y + normSq w * T ^ 2 + m ^ 2 - q ^ 2 := by
  rw [denC_mk, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im,
    pow_two, I_re, I_im]
  field_simp
  ring

theorem den_lower {m : ℝ} {w : ℂ} (hw : 0 < w.im) (T q : ℝ) (y : Space) :
    sq3 y + normSq w * T ^ 2 + m ^ 2 - q ^ 2 ≤
      (1 + |w.re / w.im|) * ‖denC m 0 (RepsIntBB.mk (w * T + q) y)‖ := by
  rw [← den_real m hw.ne' T q y]
  set z := denC m 0 (RepsIntBB.mk (w * T + q) y)
  have h1 : z.re ≤ ‖z‖ := (le_abs_self _).trans (abs_re_le_norm z)
  have h2 : -(w.re / w.im * z.im) ≤ |w.re / w.im| * ‖z‖ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_im_le_norm z) (abs_nonneg _)
  linarith

section Lines
variable {F : Type} {P : Params} {Φ : Lepton.Flavors F}
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {q : Line C → Vec}

/-- The external energy on every line is below the masses that occur on it. -/
def Below (P : Params) (Φ : Lepton.Flavors F) (q : Line C → Vec) : Prop :=
  ∀ i, ∃ m : ℝ, |q i 0| < m ∧ ∀ M, occurs P Φ i M → m ^ 2 ≤ M ^ 2

theorem sq3_shift (x y : Space) : sq3 x ≤ 2 * sq3 (x + y) + 2 * sq3 y := by
  simp only [sq3, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + 2 * y i)]

/-- Uniform propagator bounds on every turned plane. -/
theorem Below.good (h : Below P Φ q) {w : ℂ} (hw : 0 < w.im) : Good P Φ q (turnPlane w) := by
  intro i
  obtain ⟨m, hm, hM⟩ := h i
  set y := Fin.tail (q i)
  have hw2 : 0 < normSq w := normSq_pos.mpr fun h => by simp [h] at hw
  have hg : 0 < m ^ 2 - q i 0 ^ 2 := by
    have := sq_lt_sq' (by linarith [abs_nonneg (q i 0)]) hm
    rw [sq_abs] at this
    linarith
  have hy := sq3_nonneg y
  let R := 1 + |w.re / w.im|
  have hR : 0 < R := by positivity
  let A := (2 + 4 * sq3 y) / (m ^ 2 - q i 0 ^ 2) + 4 + 2 / normSq w
  have hA : 0 < A := by positivity
  refine ⟨A * R, by positivity, fun M ho x => ?_⟩
  set r := reading (coefficients C i) x
  have hl := den_lower (m := M) hw (r 0) (q i 0) (Fin.tail r + y)
  rw [turn_point, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hA.le)
  have hm2 := hM M ho
  have hn := norm_sq_le r
  have hs := sq3_shift (Fin.tail r) y
  have hz := sq3_nonneg (Fin.tail r + y)
  have h1 : 2 + 4 * sq3 y = (2 + 4 * sq3 y) / (m ^ 2 - q i 0 ^ 2) * (m ^ 2 - q i 0 ^ 2) := by
    field_simp
  have h2 : 2 * r 0 ^ 2 = 2 / normSq w * (normSq w * r 0 ^ 2) := by field_simp
  have hT : 0 ≤ normSq w * r 0 ^ 2 := by positivity
  have a1 : 0 ≤ (2 + 4 * sq3 y) / (m ^ 2 - q i 0 ^ 2) := by positivity
  have a2 : 0 ≤ 2 / normSq w := by positivity
  calc nu r ^ 2 ≤ 2 + 2 * ‖r‖ ^ 2 := by
        unfold nu
        nlinarith [sq_nonneg (1 - ‖r‖)]
    _ ≤ (2 + 4 * sq3 y) + 4 * sq3 (Fin.tail r + y) + 2 * r 0 ^ 2 := by linarith
    _ = (2 + 4 * sq3 y) / (m ^ 2 - q i 0 ^ 2) * (m ^ 2 - q i 0 ^ 2) +
        4 * sq3 (Fin.tail r + y) + 2 / normSq w * (normSq w * r 0 ^ 2) := by rw [← h1, ← h2]
    _ ≤ A * (m ^ 2 - q i 0 ^ 2) + A * sq3 (Fin.tail r + y) + A * (normSq w * r 0 ^ 2) := by
        refine add_le_add (add_le_add ?_ ?_) ?_ <;>
          refine mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) ?_
        exacts [hg.le, hz, hT]
    _ = A * (sq3 (Fin.tail r + y) + normSq w * r 0 ^ 2 + m ^ 2 - q i 0 ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hA.le

end Lines

/-! ### Independence of the direction -/

section Value
variable {F : Type} [Fintype F] {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ} {g : Grading κ}
variable {pIn : Fin nf → Vec} {qIn : Fin na → Vec} {q : Line C → Vec}

/-- The integral on a turned plane converges absolutely. -/
theorem turn_integrable (hc : External C) (hv : PV Φ.mass Φ.coeff) (h : Below P Φ q) {w : ℂ}
    (hw : 0 < w.im) (e : Pins nf na) :
    Integrable (evalOn P Φ D g pIn qIn q e (turnPlane w)) :=
  integrable D g pIn qIn hc hv (h.good hw) e

/-- **The full turn.** With its Jacobian the integral is the same for all directions of the
energies in the upper half plane. -/
theorem value_turn (hc : External C) (hv : PV Φ.mass Φ.coeff) (h : Below P Φ q) {w w' : ℂ}
    (hw : 0 < w.im) (hw' : 0 < w'.im) (e : Pins nf na) :
    w ^ n C * value P Φ D g pIn qIn q e (turnPlane w) =
      w' ^ n C * value P Φ D g pIn qIn q e (turnPlane w') := by
  let S := {z : ℂ // 0 < z.im}
  have hS : PreconnectedSpace S :=
    Subtype.preconnectedSpace (convex_halfSpace_im_gt 0).isPreconnected
  let f (z : S) := z.1 ^ n C * value P Φ D g pIn qIn q e (turnPlane z.1)
  suffices hh : IsLocallyConstant f from hh.apply_eq_of_preconnectedSpace ⟨w, hw⟩ ⟨w', hw'⟩
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
  have hs0 : s.1 ≠ 0 := fun h0 => by simpa [h0] using s.2
  have hu : IsUnit (turnPlane s.1).det := by rw [det_turn]; exact isUnit_iff_ne_zero.mpr hs0
  have hcont : Continuous fun t : S => turnPlane t.1 := turn_entire.cont.comp continuous_subtype_val
  have ht : Tendsto (fun t : S => (turnPlane s.1)⁻¹ * turnPlane t.1) (𝓝 s) (𝓝 (1 : Mat)) := by
    have h0 : Continuous fun t : S => (turnPlane s.1)⁻¹ * turnPlane t.1 :=
      continuous_const.matrix_mul hcont
    simpa only [Matrix.nonsing_inv_mul _ hu] using h0.tendsto s
  filter_upwards [ht.eventually (change D g pIn qIn hc hv (h.good s.2) e)] with t hh
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, det_turn, det_turn, mul_pow, inv_pow] at hh
  change t.1 ^ n C * _ = s.1 ^ n C * _
  rw [← hh, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0), one_mul]

end Value

end
end QED.FourLoop.Turn
end
