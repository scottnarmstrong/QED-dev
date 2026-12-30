/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonTrace
public import QED.Textbook.PhotonDecay
public import QED.Textbook.PhotonIntegral

@[expose] public section

open Filter Topology MeasureTheory Complex Matrix
open QED.WickModel QED.OrderNine
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open scoped Classical Matrix.Norms.Operator

namespace QED.Textbook

noncomputable section

variable {t G d s : ℕ} {P : Params} {D : Ct}

private def markedTraceSum (K L : Step t G → Mat) (U : Words t G) : ℂ :=
  (U.map fun w => (markedProduct K L w).trace).sum

/-- Sum of the traces of a list of words without a marked photon. -/
def plainTraceSum (K : Step t G → Mat) (U : Words t G) : ℂ :=
  (U.map fun w => (w.map K).prod.trace).sum

private theorem markedTraceSum_eq (K L : Step t G → Mat) (U : Words t G) :
    markedTraceSum K L U = (markedSum K L U).trace := by
  induction U with
  | nil => simp [markedTraceSum, markedSum]
  | cons a U ih =>
    simp only [markedTraceSum, markedSum, List.map_cons, List.sum_cons, trace_add]
    exact congrArg (_ + ·) ih

private theorem group_difference (K L : Step t G → Mat) (q c : ℂ) (U : Words t G)
    (hu : ∀ w ∈ U, unmarked w)
    (h : ∀ a : Step t G, a.port ≠ some (.inl 1) →
      K a - L a = q • (K a * L a.probe + if a.port.isSome then 0 else c • L a.probe)) :
    plainTraceSum K U - plainTraceSum L U =
      q * (markedTraceSum K L (U.flatMap cuts) + c * markedTraceSum K L (U.flatMap contacts)) := by
  induction U with
  | nil => simp [plainTraceSum, markedTraceSum]
  | cons w U ih =>
    have h1 := congrArg Matrix.trace (product_difference K L q c w (hu w (by simp)) h)
    rw [trace_sub, trace_smul, trace_add, trace_smul, ← markedTraceSum_eq,
      ← markedTraceSum_eq] at h1
    simp only [smul_eq_mul] at h1
    have h2 := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    simp only [plainTraceSum, List.map_cons, List.sum_cons, List.flatMap_cons, markedTraceSum,
      List.map_append, List.sum_append] at *
    linear_combination h1 + h2

/-- The recursive sum of unmarked traces whose finite difference cancels all the contact terms. -/
def contourPrimitive (K : Step t G → Mat) (c : ℂ) : List (Words t G) → ℂ
  | [] => 0
  | U :: R => plainTraceSum K U - c * contourPrimitive K c R

private theorem schedule_difference (K L : Step t G → Mat) (q c : ℂ)
    {A : Words t G} {R : List (Words t G)} (hs : Schedule A R)
    (hu : ∀ U ∈ R, ∀ w ∈ U, unmarked w)
    (h : ∀ a : Step t G, a.port ≠ some (.inl 1) →
      K a - L a = q • (K a * L a.probe + if a.port.isSome then 0 else c • L a.probe)) :
    contourPrimitive K c R - contourPrimitive L c R = q * markedTraceSum K L A := by
  induction hs with
  | done => simp [contourPrimitive, markedTraceSum]
  | step U line anchor more ih =>
    have h1 := group_difference K L q c U (hu U (by simp)) h
    have h2 := ih (fun V hV => hu V (List.mem_cons_of_mem _ hV))
    rw [line]
    simp only [contourPrimitive]
    linear_combination h1 - c * h2

/-- The sum of the marked contour integrands in a group of vacuum-polarization graphs. -/
def contourGroup (P : Params) (D : Ct) (B : Env t G d s) (A : Words t G) (z : ℝ)
    (x : Loops (t+1)) : ℂ :=
  (A.map fun w => contourTotal P D B w z x).sum

private theorem group_expand (B : Env t G d s) (A : Words t G) (z : ℝ) (x : Loops (t+1)) :
    contourGroup P D B A z x =
      ∑ u : Paint s, coefficient P u * ∑ y : Lor G,
        contourFixed P D B (Fin.tail x) u y.1 *
          markedTraceSum (contourLink P D (Fin.tail x) (slide (x 0) (-z)) u y.1)
            (contourLink P D (Fin.tail x) (x 0) u y.1) A := by
  induction A with
  | nil => simp [contourGroup, markedTraceSum]
  | cons w A ih =>
    simp only [contourGroup, List.map_cons, List.sum_cons] at *
    rw [ih]
    simp only [contourTotal, contourPaint, markedTraceSum, List.map_cons, List.sum_cons, mul_add,
      Finset.sum_add_distrib]

/-- The primitive of the group, including the spectator photon and fermion factors, and the
Pauli--Villars flavour sum. -/
def groupPrimitive (P : Params) (D : Ct) (B : Env t G d s) (R : List (Words t G))
    (x : Loops (t+1)) : ℂ :=
  ∑ u : Paint s, coefficient P u * ∑ y : Lor G, contourFixed P D B (Fin.tail x) u y.1 *
    contourPrimitive (contourLink P D (Fin.tail x) (x 0) u y.1)
      ((P.e^2 * D.d₂ (u (.inl ())) 0 : ℝ) : ℂ) R

/-- The finite-momentum Ward identity for a group with all insertions on its marked loop. -/
theorem contour_group_difference (hP : Regulated P) (B : Env t G d s)
    {A : Words t G} {R : List (Words t G)} (hs : Schedule A R)
    (hu : ∀ U ∈ R, ∀ w ∈ U, unmarked w) (z : ℝ) (x : Loops (t+1)) :
    groupPrimitive P D B R (shift x (-z)) - groupPrimitive P D B R x =
      ((z : ℂ) / P.e) * contourGroup P D B A z x := by
  simp only [groupPrimitive, shift_head, shift_tail, ← Finset.sum_sub_distrib, ← mul_sub,
    group_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  rw [schedule_difference _ _ _ _ hs hu (fun a _ => contourLink_difference hP _ _ _ _ _ a)]
  ring

private theorem primitive_continuous (hP : Regulated P) (R : List (Words t G))
    (r : Loops t) (v : Vec) (u : Paint s) (y : Gauge G) (c : ℂ) :
    Continuous (fun z => contourPrimitive (contourLink P D r (slide v z) u y) c R) := by
  have hU (U : Words t G) :
      Continuous (fun z => plainTraceSum (contourLink P D r (slide v z) u y) U) := by
    induction U with
    | nil => exact continuous_const
    | cons w U ih => exact (contourTrace_continuous hP w r v u y).add ih
  induction R with
  | nil => exact continuous_const
  | cons U R ih =>
    change Continuous (fun z => plainTraceSum (contourLink P D r (slide v z) u y) U -
      c * contourPrimitive (contourLink P D r (slide v z) u y) c R)
    exact (hU U).sub (continuous_const.mul ih)

private theorem primitive_limit {l : Filter ℝ} (h : Infinity l)
    {A : Words t G} {R : List (Words t G)} (hs : Schedule A R)
    (r : Loops t) (v : Vec) (u : Paint s) (y : Gauge G) (c : ℂ) :
    Tendsto (fun z => contourPrimitive (contourLink P D r (slide v z) u y) c R) l (𝓝 0) := by
  have hU (U : Words t G) (ha : U.all anchored = true) :
      Tendsto (fun z => plainTraceSum (contourLink P D r (slide v z) u y) U) l (𝓝 0) := by
    induction U with
    | nil => exact tendsto_const_nhds
    | cons w U ih =>
      rw [List.all_cons, Bool.and_eq_true] at ha
      simpa only [plainTraceSum, List.map_cons, List.sum_cons, add_zero] using
        (contourTrace_limit h ha.1 r v u y).add (ih ha.2)
  induction hs with
  | done => exact tendsto_const_nhds
  | step U _ ha _ ih =>
    simpa only [contourPrimitive, mul_zero, sub_zero] using (hU U ha).sub (ih.const_mul c)

/-- The absolute integral of a group of marked graphs is zero by the finite spatial-momentum
Ward identity, including the contact currents. -/
theorem contour_group_zero (hP : Regulated P) (B : Env t G d s)
    {A : Words t G} {R : List (Words t G)} (hs : Schedule A R)
    (hu : ∀ U ∈ R, ∀ w ∈ U, unmarked w) {z : ℝ} (hz : z ≠ 0)
    (hi : Integrable (contourGroup P D B A z)) :
    ∫ x, contourGroup P D B A z x = 0 := by
  let H (x : Loops (t+1)) (a : ℝ) := groupPrimitive P D B R (shift x a)
  have hc (x : Loops (t+1)) : Continuous (H x) := by
    simp only [H, groupPrimitive, shift_tail, shift_head]
    exact continuous_finsetSum _ fun u _ => continuous_const.mul
      (continuous_finsetSum _ fun y _ => continuous_const.mul (primitive_continuous hP R _ _ _ _ _))
  have hl {l : Filter ℝ} (h : Infinity l) (x : Loops (t+1)) :
      Tendsto (H x) l (𝓝 0) := by
    simp only [H, groupPrimitive, shift_tail, shift_head]
    refine sum_zero fun u => ?_
    have h1 := sum_zero fun y : Lor G => by
      simpa only [mul_zero] using (primitive_limit (P := P) (D := D) h hs (Fin.tail x) (x 0) u y.1
        ((P.e^2 * D.d₂ (u (.inl ())) 0 : ℝ) : ℂ)).const_mul
          (contourFixed P D B (Fin.tail x) u y.1)
    simpa only [mul_zero] using h1.const_mul (coefficient P u)
  let c : ℂ := (z : ℂ) / P.e
  have hne : c ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hz) (ofReal_ne_zero.mpr hP.he)
  have he (x : Loops (t+1)) (a : ℝ) :
      c * contourGroup P D B A z (x + a • direction t) = H x (a-z) - H x a := by
    rw [← shift_eq, ← contour_group_difference hP B hs hu z]
    have he' : shift (shift x a) (-z) = shift x (a-z) := by
      simp only [shift_eq, sub_eq_add_neg, add_smul, add_assoc]
    rw [he']
  have h := finite_difference_by_lines (direction t) componentTwo
    ((measurable_pi_apply 2).comp (measurable_pi_apply 0)) read_component
    (hi.const_mul c) H z hc he (hl Infinity.down) (hl Infinity.up)
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hne

end

end QED.Textbook

end
