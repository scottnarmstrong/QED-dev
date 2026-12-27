/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopLabelPlace
public import QED.FourLoop.SetFour.LoopWords
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The loop with four sites and an inner photon, and its derivative in the loop momentum

Let a loop have four sites `γ (m j)`, with the momentum `P j` on the line after the site `j`. There
are three kinds of places for an inner photon, up to rotations of the loop:

* `selfFour`: it begins and ends on the line `3`, with the subtracted self-energy;
* `vertFour`: it encloses the site `1`, with the subtracted vertex;
* `pairFour`: it encloses the sites `1` and `2`.

The derivative in the direction `u` of the loop momentum, at a fixed inner momentum `l`, inserts
the matrix `γ u` into each line, with a minus sign. The result is minus the sum of six places of
loops with five sites (`hasDerivAt_selfFour`, `hasDerivAt_vertFour`, `hasDerivAt_pairFour`). If the
photon encloses three sites, the place is written as the pair on the other side, with the momenta
`P j + l` and `-l`.

For large loop momenta the three functions tend to `0` (`tendsto_selfFour` and so on).
-/

@[expose] public section

open MeasureTheory Matrix Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB.Labels

open QED.FourLoop.Ring

/-! ### Definitions -/

/-- The self-energy on the last line of a loop with four sites, subtracted. -/
noncomputable def selfFour (m : Fin 4 → Fin 4) (P : Fin 4 → E4) (l : E4) : ℂ :=
  (gammaE (m 0) * propE (P 0) * (gammaE (m 1) * propE (P 1)) * (gammaE (m 2) * propE (P 2)) *
    (gammaE (m 3) * (propE (P 3) * Joint.selfSub (P 3) l * propE (P 3)))).trace

/-- The vertex correction at the site `1` of a loop with four sites, subtracted. -/
noncomputable def vertFour (m : Fin 4 → Fin 4) (P : Fin 4 → E4) (l : E4) : ℂ :=
  (gammaE (m 0) * propE (P 0) * (Joint.vertSub (gammaE (m 1)) (P 0) (P 1) l * propE (P 1)) *
    (gammaE (m 2) * propE (P 2)) * (gammaE (m 3) * propE (P 3))).trace

/-- The inner photon around two vertices. -/
noncomputable def boxE (N N' : Mat) (p p' p'' l : E4) : Mat :=
  ∑ ν, gammaE ν * (propE (p + l) * N * propE (p' + l) * N' * propE (p'' + l)) * gammaE ν

/-- The inner photon around the sites `1` and `2` of a loop with four sites. -/
noncomputable def pairFour (m : Fin 4 → Fin 4) (P : Fin 4 → E4) (l : E4) : ℂ :=
  (gammaE (m 0) * propE (P 0) * (boxE (gammaE (m 1)) (gammaE (m 2)) (P 0) (P 1) (P 2) l *
    propE (P 2)) * (gammaE (m 3) * propE (P 3))).trace

/-- The loop with five sites that has one more site `x` on the line `t`. -/
def siteAt (m : Fin 4 → Fin 4) (x : Fin 4) (t : Fin 4) : Fin 5 → Fin 4 :=
  Fin.insertNth (α := fun _ => Fin 4) t.succ x m

/-- The momenta of the five lines: the line `t` occurs twice. -/
def momAt (P : Fin 4 → E4) (t : Fin 4) (j : Fin 5) : E4 := P (t.predAbove j)

/-- A place for the inner photon around the sites `4` and `0`, written as the photon around the
three other sites. -/
noncomputable def farPlace (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) : ℂ :=
  subPlace m (fun j => P j + l) (-l) (2, 4)

/-! ### Derivatives of the matrices -/

section Derivatives

open scoped Matrix.Norms.Operator

/-- The momentum moves in the direction `u`. -/
private def go (u : Fin 4) (p : E4) (s : ℝ) : E4 := p + s • axis u

private theorem hasDerivAt_matrix {A : ℝ → Mat} {A' : Mat} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) : HasDerivAt A A' t := by
  have h1 : ∀ B : Mat, B = ∑ i, ∑ j, B i j • Matrix.single i j (1 : ℂ) := fun B => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    simp
  rw [h1 A']
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (h i j).smul_const (Matrix.single i j (1 : ℂ))).congr_of_eventuallyEq (.of_forall fun s => ?_)
  exact h1 (A s)

private theorem hasDerivAt_prop (u : Fin 4) (p : E4) (t : ℝ) :
    HasDerivAt (fun s => propE (go u p s)) (-(propE (go u p t) * gammaE u * propE (go u p t))) t :=
  hasDerivAt_matrix fun i j => by
    simpa [ins, run, total, go] using hasDerivAt_run u [] p t i j

private theorem hasDerivAt_prop' (u : Fin 4) (p l : E4) (t : ℝ) :
    HasDerivAt (fun s => propE (go u p s + l))
      (-(propE (go u p t + l) * gammaE u * propE (go u p t + l))) t := by
  have h := hasDerivAt_prop u (p + l) t
  simp only [go, add_right_comm p l] at h
  exact h

private theorem hasDerivAt_slash (u : Fin 4) (p : E4) (t : ℝ) :
    HasDerivAt (fun s => slashE (castE (go u p s))) (gammaE u) t := by
  have h : ∀ s, slashE (castE (go u p s)) = slashE (castE p) + s • gammaE u := fun s => by
    have h1 : ∀ μ, castE (go u p s) μ • gammaE μ =
        castE p μ • gammaE μ + if μ = u then s • gammaE u else 0 := fun μ => by
      by_cases hμ : μ = u
      · subst hμ
        simp [castE, go, axis, add_smul]
      · simp [castE, go, axis, hμ]
    simp only [slashE, h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [h]
  have h2 := (hasDerivAt_id' t).smul_const (gammaE u)
  rw [one_smul] at h2
  exact h2.const_add (slashE (castE p))

private theorem hasDerivAt_trace {A : ℝ → Mat} {A' : Mat} {t : ℝ} (h : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s).trace) A'.trace t := by
  have h1 := (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 4) ℝ ℂ)).hasFDerivAt
    |>.comp_hasDerivAt t h
  exact h1

/-- **The derivative of the subtracted self-energy** is minus the subtracted vertex. -/
private theorem hasDerivAt_selfSub (u : Fin 4) (p l : E4) (t : ℝ) :
    HasDerivAt (fun s => Joint.selfSub (go u p s) l)
      (-Joint.vertSub (gammaE u) (go u p t) (go u p t) l) t := by
  have e (q : E4) : Joint.selfSub q l = selfE q l - selfE 0 l +
      ∑ ν, gammaE ν * (propE l * slashE (castE q) * propE l) * gammaE ν := by
    rw [Joint.selfE_sub q l]
    abel
  simp only [e]
  have h1 : HasDerivAt (fun s => selfE (go u p s) l) (-vertE (gammaE u) (go u p t) (go u p t) l)
      t := by
    refine (HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) =>
      ((hasDerivAt_prop' u p l t).const_mul (gammaE ν)).mul_const (gammaE ν)).congr_deriv ?_
    rw [vertE, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => by noncomm_ring
  have h2 : HasDerivAt (fun s => ∑ ν, gammaE ν * (propE l * slashE (castE (go u p s)) * propE l) *
      gammaE ν) (vertE (gammaE u) 0 0 l) t := by
    refine (HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) =>
      ((((hasDerivAt_slash u p t).const_mul (propE l)).mul_const (propE l)).const_mul
        (gammaE ν)).mul_const (gammaE ν)).congr_deriv ?_
    rw [vertE]
    exact Finset.sum_congr rfl fun ν _ => by rw [zero_add]; noncomm_ring
  refine ((h1.sub_const (selfE 0 l)).fun_add h2).congr_deriv ?_
  rw [Joint.vertSub]
  abel

/-- The derivative of the subtracted vertex: the matrix `γ u` before or behind the vertex. -/
private theorem hasDerivAt_vertSub (u : Fin 4) (N : Mat) (p p' l : E4) (t : ℝ) :
    HasDerivAt (fun s => Joint.vertSub N (go u p s) (go u p' s) l)
      (-(boxE (gammaE u) N (go u p t) (go u p t) (go u p' t) l +
        boxE N (gammaE u) (go u p t) (go u p' t) (go u p' t) l)) t := by
  have h1 : HasDerivAt (fun s => vertE N (go u p s) (go u p' s) l)
      (-(boxE (gammaE u) N (go u p t) (go u p t) (go u p' t) l +
        boxE N (gammaE u) (go u p t) (go u p' t) (go u p' t) l)) t := by
    refine (HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) =>
      ((((hasDerivAt_prop' u p l t).const_mul (gammaE ν)).mul_const N).fun_mul
        (hasDerivAt_prop' u p' l t)).mul_const (gammaE ν)).congr_deriv ?_
    rw [boxE, boxE, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => by noncomm_ring
  exact h1.sub_const _

/-- The inner photon around three vertices. -/
private noncomputable def deepE (N N' N'' : Mat) (p p' p'' p₃ l : E4) : Mat :=
  ∑ ν, gammaE ν * (propE (p + l) * N * propE (p' + l) * N' * propE (p'' + l) * N'' *
    propE (p₃ + l)) * gammaE ν

private theorem hasDerivAt_boxE (u : Fin 4) (N N' : Mat) (p p' p'' l : E4) (t : ℝ) :
    HasDerivAt (fun s => boxE N N' (go u p s) (go u p' s) (go u p'' s) l)
      (-(deepE (gammaE u) N N' (go u p t) (go u p t) (go u p' t) (go u p'' t) l +
        deepE N (gammaE u) N' (go u p t) (go u p' t) (go u p' t) (go u p'' t) l +
        deepE N N' (gammaE u) (go u p t) (go u p' t) (go u p'' t) (go u p'' t) l)) t := by
  refine (HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) =>
    (((((((hasDerivAt_prop' u p l t).mul_const N).fun_mul
      (hasDerivAt_prop' u p' l t)).mul_const N').fun_mul
        (hasDerivAt_prop' u p'' l t)).const_mul (gammaE ν)).mul_const (gammaE ν))).congr_deriv ?_
  rw [deepE, deepE, deepE, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ν _ => by noncomm_ring

/-! ### The places as traces -/

/-- The trace of a loop with five sites. -/
private noncomputable def word (A B C D E : Mat) : ℂ := (A * (B * (C * (D * E)))).trace

private theorem five_word (N S : Fin 5 → Mat) : five N S =
    word (N 0 * S 0) (N 1 * S 1) (N 2 * S 2) (N 3 * S 3) (N 4 * S 4) := five_eq N S

/-- The matrix of a site and the line behind it. -/
private noncomputable def leg (m : Fin 4) (p : E4) : Mat := gammaE m * propE p

private theorem place_self_three (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    subPlace m P l (0, 3) = word (leg (m 0) (P 0)) (leg (m 1) (P 1)) (leg (m 2) (P 2))
      (gammaE (m 3) * (propE (P 3) * Joint.selfSub (P 3) l * propE (P 3)))
      (leg (m 4) (P 4)) := five_word _ _

private theorem place_self_four (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    subPlace m P l (0, 4) = word (leg (m 0) (P 0)) (leg (m 1) (P 1)) (leg (m 2) (P 2))
      (leg (m 3) (P 3))
      (gammaE (m 4) * (propE (P 4) * Joint.selfSub (P 4) l * propE (P 4))) := five_word _ _

private theorem place_vert_one (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    subPlace m P l (1, 1) = word (leg (m 0) (P 0))
      (Joint.vertSub (gammaE (m 1)) (P 0) (P 1) l * propE (P 1)) (leg (m 2) (P 2))
      (leg (m 3) (P 3)) (leg (m 4) (P 4)) := five_word _ _

private theorem place_vert_two (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    subPlace m P l (1, 2) = word (leg (m 0) (P 0)) (leg (m 1) (P 1))
      (Joint.vertSub (gammaE (m 2)) (P 1) (P 2) l * propE (P 2))
      (leg (m 3) (P 3)) (leg (m 4) (P 4)) := five_word _ _

private theorem place_vert_four (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    subPlace m P l (1, 4) = word (leg (m 0) (P 0)) (leg (m 1) (P 1)) (leg (m 2) (P 2))
      (leg (m 3) (P 3))
      (Joint.vertSub (gammaE (m 4)) (P 3) (P 4) l * propE (P 4)) := five_word _ _

private theorem siteAt_eq (m : Fin 4 → Fin 4) (x : Fin 4) :
    siteAt m x 0 = ![m 0, x, m 1, m 2, m 3] ∧ siteAt m x 1 = ![m 0, m 1, x, m 2, m 3] ∧
    siteAt m x 2 = ![m 0, m 1, m 2, x, m 3] ∧ siteAt m x 3 = ![m 0, m 1, m 2, m 3, x] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

private theorem momAt_eq (P : Fin 4 → E4) :
    momAt P 0 = ![P 0, P 0, P 1, P 2, P 3] ∧ momAt P 1 = ![P 0, P 1, P 1, P 2, P 3] ∧
    momAt P 2 = ![P 0, P 1, P 2, P 2, P 3] ∧ momAt P 3 = ![P 0, P 1, P 2, P 3, P 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

private theorem place_pair_one (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    subPlace m P l (2, 1) = (gammaE (m 0) * propE (P 0) *
      (boxE (gammaE (m 1)) (gammaE (m 2)) (P 0) (P 1) (P 2) l * propE (P 2) *
        (gammaE (m 3) * propE (P 3) * (gammaE (m 4) * propE (P 4))))).trace := by
  change pairFive (fun i => gammaE (m i)) P l 1 = _
  simp only [pairFive, five_eq, boxE, Finset.sum_mul, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun ν _ => congrArg trace ?_
  simp [Function.update, props, Matrix.mul_assoc]

private theorem place_pair_two (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    subPlace m P l (2, 2) = (gammaE (m 0) * propE (P 0) * (gammaE (m 1) * propE (P 1) *
      (boxE (gammaE (m 2)) (gammaE (m 3)) (P 1) (P 2) (P 3) l * propE (P 3) *
        (gammaE (m 4) * propE (P 4))))).trace := by
  change pairFive (fun i => gammaE (m i)) P l 2 = _
  simp only [pairFive, five_eq, boxE, Finset.sum_mul, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun ν _ => congrArg trace ?_
  simp [Function.update, props, Matrix.mul_assoc]

private theorem place_far (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    farPlace m P l = (gammaE (m 0) * propE (P 0) * (deepE (gammaE (m 1)) (gammaE (m 2))
      (gammaE (m 3)) (P 0) (P 1) (P 2) (P 3) l * propE (P 3) *
        (gammaE (m 4) * propE (P 4)))).trace := by
  have h : farPlace m P l = pairFive (fun i => gammaE (m i)) (fun j => P j + l) (-l) 4 := rfl
  have e1 : (4 : Fin 5) + 1 = 0 := rfl
  have e2 : (4 : Fin 5) - 1 = 3 := rfl
  rw [h]
  simp only [pairFive, five_eq, deepE, Finset.sum_mul, Finset.mul_sum, trace_sum, e1, e2]
  refine Finset.sum_congr rfl fun ν _ => congrArg trace ?_
  simp [Function.update, props, Matrix.mul_assoc]

/-! ### The derivatives of the three functions -/

variable (m : Fin 4 → Fin 4) (P : Fin 4 → E4) (l : E4) (u : Fin 4) (t : ℝ)

/-- Minus the derivative of `selfFour`. -/
noncomputable def selfSix (P : Fin 4 → E4) : ℂ :=
  subPlace (siteAt m u 0) (momAt P 0) l (0, 4) + subPlace (siteAt m u 1) (momAt P 1) l (0, 4) +
    subPlace (siteAt m u 2) (momAt P 2) l (0, 4) + subPlace (siteAt m u 3) (momAt P 3) l (0, 3) +
    subPlace (siteAt m u 3) (momAt P 3) l (0, 4) + subPlace (siteAt m u 3) (momAt P 3) l (1, 4)

/-- Minus the derivative of `vertFour`. -/
noncomputable def vertSix (P : Fin 4 → E4) : ℂ :=
  subPlace (siteAt m u 2) (momAt P 2) l (1, 1) + subPlace (siteAt m u 3) (momAt P 3) l (1, 1) +
    subPlace (siteAt m u 0) (momAt P 0) l (1, 2) + subPlace (siteAt m u 0) (momAt P 0) l (2, 1) +
    subPlace (siteAt m u 1) (momAt P 1) l (1, 1) + subPlace (siteAt m u 1) (momAt P 1) l (2, 1)

/-- Minus the derivative of `pairFour`. -/
noncomputable def pairSix (P : Fin 4 → E4) : ℂ :=
  subPlace (siteAt m u 3) (momAt P 3) l (2, 1) + subPlace (siteAt m u 0) (momAt P 0) l (2, 2) +
    farPlace (siteAt m u 0) (momAt P 0) l + farPlace (siteAt m u 1) (momAt P 1) l +
    subPlace (siteAt m u 2) (momAt P 2) l (2, 1) + farPlace (siteAt m u 2) (momAt P 2) l

theorem hasDerivAt_selfFour : HasDerivAt (fun s : ℝ => selfFour m (fun j => P j + s • axis u) l)
    (-selfSix m l u fun j => P j + t • axis u) t := by
  have h (i : Fin 4) := (hasDerivAt_prop u (P i) t).const_mul (gammaE (m i))
  have h3 := (((hasDerivAt_prop u (P 3) t).fun_mul (hasDerivAt_selfSub u (P 3) l t)).fun_mul
    (hasDerivAt_prop u (P 3) t)).const_mul (gammaE (m 3))
  refine (hasDerivAt_trace ((((h 0).fun_mul (h 1)).fun_mul (h 2)).fun_mul h3)).congr_deriv ?_
  obtain ⟨m0, m1, m2, m3⟩ := siteAt_eq m u
  obtain ⟨p0, p1, p2, p3⟩ := momAt_eq fun j => P j + t • axis u
  simp only [selfSix, place_self_three, place_self_four, place_vert_four]
  simp only [m0, m1, m2, m3, p0, p1, p2, p3, word, leg, ← trace_add, ← trace_neg]
  refine congrArg trace ?_
  simp only [Matrix.cons_val, go, mul_add, add_mul, neg_mul, mul_neg, neg_add, mul_assoc]
  abel

theorem hasDerivAt_vertFour : HasDerivAt (fun s : ℝ => vertFour m (fun j => P j + s • axis u) l)
    (-vertSix m l u fun j => P j + t • axis u) t := by
  have h (i : Fin 4) := (hasDerivAt_prop u (P i) t).const_mul (gammaE (m i))
  have h1 := (hasDerivAt_vertSub u (gammaE (m 1)) (P 0) (P 1) l t).fun_mul
    (hasDerivAt_prop u (P 1) t)
  refine (hasDerivAt_trace ((((h 0).fun_mul h1).fun_mul (h 2)).fun_mul (h 3))).congr_deriv ?_
  obtain ⟨m0, m1, m2, m3⟩ := siteAt_eq m u
  obtain ⟨p0, p1, p2, p3⟩ := momAt_eq fun j => P j + t • axis u
  simp only [vertSix, place_vert_one, place_vert_two,
    place_pair_one]
  simp only [m0, m1, m2, m3, p0, p1, p2, p3, word, leg, ← trace_add, ← trace_neg]
  refine congrArg trace ?_
  simp only [Matrix.cons_val, go, mul_add, add_mul, neg_mul, mul_neg, neg_add, mul_assoc]
  abel

theorem hasDerivAt_pairFour : HasDerivAt (fun s : ℝ => pairFour m (fun j => P j + s • axis u) l)
    (-pairSix m l u fun j => P j + t • axis u) t := by
  have h (i : Fin 4) := (hasDerivAt_prop u (P i) t).const_mul (gammaE (m i))
  have h1 := (hasDerivAt_boxE u (gammaE (m 1)) (gammaE (m 2)) (P 0) (P 1) (P 2) l t).fun_mul
    (hasDerivAt_prop u (P 2) t)
  refine (hasDerivAt_trace (((h 0).fun_mul h1).fun_mul (h 3))).congr_deriv ?_
  obtain ⟨m0, m1, m2, m3⟩ := siteAt_eq m u
  obtain ⟨p0, p1, p2, p3⟩ := momAt_eq fun j => P j + t • axis u
  simp only [pairSix, place_pair_one, place_pair_two, place_far]
  simp only [m0, m1, m2, m3, p0, p1, p2, p3, ← trace_add, ← trace_neg]
  refine congrArg trace ?_
  simp only [Matrix.cons_val, go, mul_add, add_mul, neg_mul, mul_neg, neg_add, mul_assoc]
  abel

/-! ### Large loop momenta -/

variable {f : Filter ℝ} {u}

private theorem tendsto_decay {p : E4} (h : Tendsto (fun s : ℝ => ‖go u p s‖) f atTop) :
    Tendsto (fun s => decay (go u p s)) f (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left f 1 h)

private theorem tendsto_prop {p : E4} (h : Tendsto (fun s : ℝ => ‖go u p s‖) f atTop) :
    Tendsto (fun s => propE (go u p s)) f (𝓝 0) :=
  squeeze_zero_norm (fun s => propE_le _) (by simpa using (tendsto_decay h).const_mul 7)

private theorem tendsto_trace {A : ℝ → Mat} (h : Tendsto A f (𝓝 0)) :
    Tendsto (fun s => (A s).trace) f (𝓝 0) := by
  have h1 : Continuous fun A : Mat => A.trace := continuous_id.matrix_trace
  have h2 := (h1.tendsto 0).comp h
  rw [trace_zero] at h2
  exact h2

variable (hf : ∀ p : E4, Tendsto (fun s : ℝ => ‖p + s • axis u‖) f atTop)

include hf

private theorem tendsto_prop' (p l : E4) : Tendsto (fun s => propE (go u p s + l)) f (𝓝 0) := by
  have h := tendsto_prop (hf (p + l))
  simp only [go, add_right_comm p l] at h
  exact h

private theorem tendsto_selfE (p l : E4) : Tendsto (fun s => selfE (go u p s) l) f (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 4))) =>
    ((tendsto_prop' hf p l).const_mul (gammaE ν)).mul_const (gammaE ν)
  simp only [mul_zero, zero_mul, Finset.sum_const_zero] at h
  exact h

private theorem tendsto_slash (p : E4) (A B : Mat) : Tendsto (fun s => propE (go u p s) *
    (A * slashE (castE (go u p s)) * B) * propE (go u p s)) f (𝓝 0) := by
  refine squeeze_zero_norm (a := fun s => 196 * ‖A‖ * ‖B‖ * decay (go u p s)) (fun s => ?_)
    (by simpa using (tendsto_decay (hf p)).const_mul (196 * ‖A‖ * ‖B‖))
  set q := go u p s
  have h1 := propE_le q
  have h2 := slashE_norm_le q
  have h0 := (decay_pos q).le
  have h3 : decay q * ‖q‖ ≤ 1 := by
    rw [decay, inv_mul_le_iff₀ (by positivity)]
    linarith
  calc _ ≤ 7 * decay q * (‖A‖ * (4 * ‖q‖) * ‖B‖) * (7 * decay q) :=
        norm_mul_le_of_le (norm_mul_le_of_le h1 (norm_mul_le_of_le (norm_mul_le_of_le le_rfl h2)
          le_rfl)) h1
    _ = 196 * ‖A‖ * ‖B‖ * decay q * (decay q * ‖q‖) := by ring
    _ ≤ 196 * ‖A‖ * ‖B‖ * decay q * 1 := by gcongr
    _ = _ := mul_one _

private theorem tendsto_selfSub (p l : E4) : Tendsto (fun s => propE (go u p s) *
    Joint.selfSub (go u p s) l * propE (go u p s)) f (𝓝 0) := by
  have h := tendsto_prop (hf p)
  have h1 := (h.mul (tendsto_selfE hf p l)).mul h
  have h2 := (h.mul_const (selfE 0 l)).mul h
  have h3 := tendsto_finsetSum Finset.univ fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 4))) =>
    tendsto_slash hf p (gammaE ν * propE l) (propE l * gammaE ν)
  have h4 := (h1.sub h2).add h3
  simp only [mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, add_zero] at h4
  refine h4.congr fun s => ?_
  have e : Joint.selfSub (go u p s) l = selfE (go u p s) l - selfE 0 l +
      ∑ ν, gammaE ν * propE l * slashE (castE (go u p s)) * (propE l * gammaE ν) := by
    rw [Joint.selfE_sub (go u p s) l]
    simp only [mul_assoc]
    abel
  rw [e, mul_add, add_mul, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]

theorem tendsto_selfFour :
    Tendsto (fun s : ℝ => selfFour m (fun j => P j + s • axis u) l) f (𝓝 0) := by
  have h (i : Fin 4) := (tendsto_prop (hf (P i))).const_mul (gammaE (m i))
  have h1 := (((h 0).mul (h 1)).mul (h 2)).mul
    ((tendsto_selfSub hf (P 3) l).const_mul (gammaE (m 3)))
  simp only [mul_zero] at h1
  exact tendsto_trace h1

theorem tendsto_vertFour :
    Tendsto (fun s : ℝ => vertFour m (fun j => P j + s • axis u) l) f (𝓝 0) := by
  have h (i : Fin 4) := (tendsto_prop (hf (P i))).const_mul (gammaE (m i))
  have h2 : Tendsto (fun s => Joint.vertSub (gammaE (m 1)) (go u (P 0) s) (go u (P 1) s) l) f
      (𝓝 (0 - vertE (gammaE (m 1)) 0 0 l)) := by
    refine Tendsto.sub_const ?_ _
    have h3 := tendsto_finsetSum Finset.univ fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 4))) =>
      ((((tendsto_prop' hf (P 0) l).const_mul (gammaE ν)).mul_const (gammaE (m 1))).mul
        (tendsto_prop' hf (P 1) l)).mul_const (gammaE ν)
    simp only [mul_zero, zero_mul, Finset.sum_const_zero] at h3
    exact h3
  have h1 := (((h 0).mul (h2.mul (tendsto_prop (hf (P 1))))).mul (h 2)).mul (h 3)
  simp only [mul_zero] at h1
  exact tendsto_trace h1

theorem tendsto_pairFour :
    Tendsto (fun s : ℝ => pairFour m (fun j => P j + s • axis u) l) f (𝓝 0) := by
  have h (i : Fin 4) := (tendsto_prop (hf (P i))).const_mul (gammaE (m i))
  have h2 : Tendsto (fun s => boxE (gammaE (m 1)) (gammaE (m 2)) (go u (P 0) s) (go u (P 1) s)
      (go u (P 2) s) l) f (𝓝 0) := by
    have h3 := tendsto_finsetSum Finset.univ fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 4))) =>
      ((((((tendsto_prop' hf (P 0) l).mul_const (gammaE (m 1))).mul
        (tendsto_prop' hf (P 1) l)).mul_const (gammaE (m 2))).mul
          (tendsto_prop' hf (P 2) l)).const_mul (gammaE ν)).mul_const (gammaE ν)
    simp only [mul_zero, zero_mul, Finset.sum_const_zero] at h3
    exact h3
  have h1 := ((h 0).mul (h2.mul (tendsto_prop (hf (P 2))))).mul (h 3)
  simp only [mul_zero] at h1
  exact tendsto_trace h1

end Derivatives

end QED.FourLoop.LoopB.Labels

end
