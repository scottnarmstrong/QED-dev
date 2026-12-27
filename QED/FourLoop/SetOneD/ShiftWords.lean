/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ShiftLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The words of the closed loop at complex external momentum

`traceZ a M x z q l` is the trace `wordTraceAt` of a word at the external momentum `(0, z, 0, 0)`
with a complex `z`. On `|z| < 1/4` it is analytic in `z` (`trace_diff`), continuous in the loop
momenta (`trace_cont`), and bounded by a constant times the product `wordDecay` of the decays of
its lines (`trace_le`).
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.PowerCounting
open QED.ChainProof.RepsIntBB (gammaBound)
open Metric
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.QuenchedLoop

noncomputable section

variable {n : ℕ}

/-- The part of the momentum after the vertices `l` that comes from the photons. -/
def carried (q : Fin n → Vec) (l : List (Letter n)) : Vec :=
  ∑ i, if l.count (.light i) = 1 then q i else 0

/-- The line after the vertices `l`. The external momentum flows until the vertex `leg`. -/
def lineOf (M : ℝ) (x : Vec) (z : ℂ) (q : Fin n → Vec) (l : List (Letter n)) : Spin4 :=
  lineZ M (x + carried q l) (if Letter.leg ∈ l then 0 else z)

/-- The product of the vertices of a word and of the lines after them; `done` are the vertices
before. -/
def wordZ (a : Fin 4) (M : ℝ) (x : Vec) (z : ℂ) (q : Fin n → Vec) (ν : Fin n → Fin 4) :
    List (Letter n) → List (Letter n) → Spin4
  | _, [] => 1
  | done, b :: l => letterMatrixAt a ν b * lineOf M x z q (done ++ [b]) *
      wordZ a M x z q ν (done ++ [b]) l

/-- The trace of the closed loop at the external momentum `(0, z, 0, 0)`. -/
def traceZ (a : Fin 4) (M : ℝ) (x : Vec) (z : ℂ) (q : Fin n → Vec) (l : List (Letter n)) : ℂ :=
  ∑ ν : Fin n → Fin 4, (∏ i, (Minkowski.metric (ν i) (ν i) : ℂ)) *
    (Dirac.gamma a * lineOf M x z q [] * wordZ a M x z q ν [] l).trace

theorem lineOf_real (M : ℝ) (x : Vec) (κ : ℝ) (q : Fin n → Vec) (l : List (Letter n)) :
    lineOf M x κ q l = euclidLine M (lineAfter x ![0, κ, 0, 0] q l) := by
  have h0 : legVec 0 = 0 := by
    funext i
    fin_cases i <;> rfl
  unfold lineOf lineAfter
  split_ifs with h
  · rw [← Complex.ofReal_zero, lineZ_real, h0, add_zero, add_zero]
    rfl
  · rw [lineZ_real, add_right_comm]
    rfl

theorem wordZ_real (a : Fin 4) (M : ℝ) (x : Vec) (κ : ℝ) (q : Fin n → Vec) (ν : Fin n → Fin 4)
    (l done : List (Letter n)) :
    wordZ a M x κ q ν done l = wordProductAt a M x ![0, κ, 0, 0] q ν done l := by
  induction l generalizing done with
  | nil => rfl
  | cons b l ih => rw [wordZ, wordProductAt, ih, lineOf_real]

theorem traceZ_real (a : Fin 4) (M : ℝ) (x : Vec) (κ : ℝ) (q : Fin n → Vec)
    (l : List (Letter n)) : traceZ a M x κ q l = wordTraceAt a M x ![0, κ, 0, 0] q l := by
  simp only [traceZ, wordTraceAt, wordZ_real, lineOf_real]

/-! ### Regularity -/

variable {M : ℝ} {z : ℂ}

theorem leg_small (hz : ‖z‖ ≤ 1 / 4) (p : Prop) [Decidable p] : ‖if p then 0 else z‖ ≤ 1 / 4 := by
  split_ifs
  · norm_num
  · exact hz

theorem lineOf_diff (hM : 1 ≤ M) (x : Vec) (q : Fin n → Vec) (l : List (Letter n)) :
    DifferentiableOn ℂ (fun z => lineOf M x z q l) (ball 0 (1 / 4)) := by
  unfold lineOf
  split_ifs
  · exact differentiableOn_const _
  · exact line_diff hM _

theorem wordZ_diff (a : Fin 4) (hM : 1 ≤ M) (x : Vec) (q : Fin n → Vec) (ν : Fin n → Fin 4)
    (l done : List (Letter n)) :
    DifferentiableOn ℂ (fun z => wordZ a M x z q ν done l) (ball 0 (1 / 4)) := by
  induction l generalizing done with
  | nil => exact differentiableOn_const _
  | cons b l ih =>
    exact ((differentiableOn_const _).mul (lineOf_diff hM x q _)).mul (ih _)

theorem trace_diffOn {A : ℂ → Spin4} {s : Set ℂ} (h : DifferentiableOn ℂ A s) :
    DifferentiableOn ℂ (fun z => (A z).trace) s :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 4) ℂ ℂ)).differentiable
    |>.comp_differentiableOn h

theorem trace_diff (a : Fin 4) (hM : 1 ≤ M) (x : Vec) (q : Fin n → Vec) (l : List (Letter n)) :
    DifferentiableOn ℂ (fun z => traceZ a M x z q l) (ball 0 (1 / 4)) := by
  unfold traceZ
  refine DifferentiableOn.fun_sum fun ν _ => (differentiableOn_const _).mul (trace_diffOn ?_)
  exact ((differentiableOn_const _).mul (lineOf_diff hM x q _)).mul (wordZ_diff a hM x q ν l _)

theorem carried_cont (l : List (Letter n)) : Continuous fun q : Fin n → Vec => carried q l := by
  unfold carried
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

theorem lineOf_cont (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) (l : List (Letter n)) :
    Continuous fun p : Vec × (Fin n → Vec) => lineOf M p.1 z p.2 l :=
  (line_cont hM (leg_small hz _)).comp
    (continuous_fst.add ((carried_cont l).comp continuous_snd))

theorem trace_cont_of (a : Fin 4) (l : List (Letter n))
    (h : ∀ l, Continuous fun p : Vec × (Fin n → Vec) => lineOf M p.1 z p.2 l) :
    Continuous fun p : Vec × (Fin n → Vec) => traceZ a M p.1 z p.2 l := by
  have hw (ν : Fin n → Fin 4) (l done : List (Letter n)) :
      Continuous fun p : Vec × (Fin n → Vec) => wordZ a M p.1 z p.2 ν done l := by
    induction l generalizing done with
    | nil => exact continuous_const
    | cons b l ih => exact (continuous_const.mul (h _)).mul (ih _)
  unfold traceZ
  refine continuous_finsetSum _ fun ν _ => continuous_const.mul ?_
  exact Continuous.matrix_trace ((continuous_const.mul (h _)).mul (hw ν l _))

theorem trace_cont (a : Fin 4) (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) (l : List (Letter n)) :
    Continuous fun p : Vec × (Fin n → Vec) => traceZ a M p.1 z p.2 l :=
  trace_cont_of a l fun _ => lineOf_cont hM hz _

/-! ### Bounds -/

/-- The product of the decays of all lines of a word. -/
def wordDecay (x : Vec) (q : Fin n → Vec) (l : List (Letter n)) : ℝ :=
  ∏ j ∈ Finset.range (l.length + 1), decay (x + carried q (l.take j))

theorem wordDecay_nonneg (x : Vec) (q : Fin n → Vec) (l : List (Letter n)) :
    0 ≤ wordDecay x q l := Finset.prod_nonneg fun _ _ => (decay_pos _).le

theorem wordDecay_cont (l : List (Letter n)) :
    Continuous fun p : Vec × (Fin n → Vec) => wordDecay p.1 p.2 l := by
  unfold wordDecay
  exact continuous_finsetProd _ fun j _ => continuous_decay.comp
    (continuous_fst.add ((carried_cont _).comp continuous_snd))

theorem lineOf_le (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) (x : Vec) (q : Fin n → Vec)
    (l : List (Letter n)) : ‖lineOf M x z q l‖ ≤ lineBound M * decay (x + carried q l) :=
  line_le hM (leg_small hz _) _

theorem letter_le (a : Fin 4) (ν : Fin n → Fin 4) (b : Letter n) :
    ‖letterMatrixAt a ν b‖ ≤ 1 + gammaBound := by
  have h := QED.ChainProof.RepsIntBB.gammaBound_nonneg
  cases b with
  | leg => exact (QED.ChainProof.RepsIntBB.norm_gamma_le _).trans (by linarith)
  | light i => exact (QED.ChainProof.RepsIntBB.norm_gamma_le _).trans (by linarith)
  | mass =>
    simp only [letterMatrixAt, norm_one]
    linarith

/-- The constant of one vertex and one line. -/
def stepBound (M : ℝ) : ℝ := (1 + gammaBound) * lineBound M

theorem stepBound_nonneg (hM : 1 ≤ M) : 0 ≤ stepBound M :=
  mul_nonneg (by linarith [QED.ChainProof.RepsIntBB.gammaBound_nonneg]) (lineBound_nonneg hM)

/-- The constant in the bound of a trace. -/
def traceBound (n : ℕ) (M : ℝ) (l : List (Letter n)) : ℝ :=
  4 ^ n * (4 * stepBound M ^ (l.length + 1))

theorem traceBound_nonneg (hM : 1 ≤ M) (l : List (Letter n)) : 0 ≤ traceBound n M l := by
  have := stepBound_nonneg hM
  unfold traceBound
  positivity

theorem metric_le (ν : Fin n → Fin 4) : ‖∏ i, (Minkowski.metric (ν i) (ν i) : ℂ)‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  unfold Minkowski.metric
  split_ifs <;> simp

theorem indices_le {C : ℝ} {F : (Fin n → Fin 4) → ℂ} (h : ∀ ν, ‖F ν‖ ≤ C) :
    ‖∑ ν, F ν‖ ≤ 4 ^ n * C := by
  refine (norm_sum_le_of_le _ fun ν _ => h ν).trans (le_of_eq ?_)
  simp

/-- **The bound of a trace** by the decays of its lines, if every line is bounded by a multiple `K`
of its decay. -/
theorem trace_le_of (a : Fin 4) {K : ℝ} (hK : 0 ≤ K) (x : Vec) (q : Fin n → Vec)
    (h : ∀ l, ‖lineOf M x z q l‖ ≤ K * decay (x + carried q l)) (l : List (Letter n)) :
    ‖traceZ a M x z q l‖ ≤
      4 ^ n * (4 * ((1 + gammaBound) * K) ^ (l.length + 1)) * wordDecay x q l := by
  have hB : 0 ≤ (1 + gammaBound) * K :=
    mul_nonneg (by linarith [QED.ChainProof.RepsIntBB.gammaBound_nonneg]) hK
  set B := (1 + gammaBound) * K with hBdef
  have step (ν : Fin n → Fin 4) (b : Letter n) (l : List (Letter n)) :
      ‖letterMatrixAt a ν b * lineOf M x z q l‖ ≤ B * decay (x + carried q l) := by
    refine (norm_mul_le _ _).trans ?_
    rw [hBdef, mul_assoc]
    exact mul_le_mul (letter_le a ν b) (h l) (norm_nonneg _)
      (by linarith [QED.ChainProof.RepsIntBB.gammaBound_nonneg])
  have word (ν : Fin n → Fin 4) (l done : List (Letter n)) :
      ‖wordZ a M x z q ν done l‖ ≤ B ^ l.length *
        ∏ j ∈ Finset.range l.length, decay (x + carried q (done ++ l.take (j + 1))) := by
    induction l generalizing done with
    | nil => simp [wordZ]
    | cons b l ih =>
      rw [wordZ, List.length_cons, Finset.prod_range_succ', pow_succ]
      refine (norm_mul_le _ _).trans ?_
      have h1 := step ν b (done ++ [b])
      have h2 := ih (done ++ [b])
      have e : ∏ j ∈ Finset.range l.length,
          decay (x + carried q (done ++ [b] ++ l.take (j + 1))) =
          ∏ j ∈ Finset.range l.length,
            decay (x + carried q (done ++ (b :: l).take (j + 1 + 1))) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [List.take_succ_cons, List.append_assoc, List.singleton_append]
      rw [e] at h2
      refine (mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg hB (decay_pos _).le)).trans (le_of_eq ?_)
      simp only [zero_add, List.take_succ_cons, List.take_zero]
      ring
  rw [mul_assoc]
  refine indices_le fun ν => ?_
  have h1 := step ν Letter.leg []
  have h2 := word ν l []
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (metric_le ν)).trans ?_
  refine (QED.ChainProof.RepsIntBB.norm_trace_le _).trans ?_
  have h3 : ‖Dirac.gamma a * lineOf M x z q [] * wordZ a M x z q ν [] l‖ ≤
      B ^ (l.length + 1) * wordDecay x q l := by
    refine (norm_mul_le _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _)
      (mul_nonneg hB (decay_pos _).le)).trans (le_of_eq ?_))
    rw [wordDecay, Finset.prod_range_succ', pow_succ]
    simp only [List.nil_append, List.take_zero]
    ring
  linarith

/-- **The bound of a trace** by the decays of its lines. -/
theorem trace_le (a : Fin 4) (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1 / 4) (x : Vec) (q : Fin n → Vec)
    (l : List (Letter n)) : ‖traceZ a M x z q l‖ ≤ traceBound n M l * wordDecay x q l :=
  trace_le_of a (lineBound_nonneg hM) x q (lineOf_le hM hz x q) l

end

end QED.FourLoop.QuenchedLoop
end
