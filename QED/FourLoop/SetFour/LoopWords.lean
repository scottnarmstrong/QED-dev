/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopInnerB
import QED.TotalProof.LblWordDirac
import QED.TotalProof.LblLoopMoment
import Mathlib.Analysis.Matrix.Normed

/-!
# Products of propagators along a closed loop, and their Ward identities

A `Site` is a vertex matrix with the momentum which it brings to the line. `run q w` is the product
of propagators and vertices along the list `w` of sites, which ends with a propagator of momentum
`q`; the line before a site has in addition the momenta of this site and of all later ones.

* `run_ward`: the sum over all places of a vertex `k̸`, which takes the momentum `k` away, is the
  difference of the products with the momenta `q - k` and `q`;
* `run_ward_pair`: the same with a further vertex at zero momentum before it;
* `hasDerivAt_run`: the derivative in `q` is minus the sum over all places of a vertex at zero
  momentum;
* `trace_rotate`: a place in the middle of a closed loop can be taken as its starting point;
* `norm_run_le`: the bound by one power of the momentum for each line.
-/

@[expose] public section

open Filter Topology Matrix
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### Insertions in lists -/

/-- All pairs of lists with `p.1 ++ p.2 = w`. -/
def splits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | y :: w => ([], y :: w) :: (splits w).map fun p => (y :: p.1, p.2)

/-- All lists which arise from `w` by one more entry `x`. -/
def ins {α : Type*} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: w => (x :: y :: w) :: (ins x w).map (y :: ·)

/-- All lists which arise from `w` by two more entries `r` and `x`, with `r` before `x`. -/
def pairs {α : Type*} (r x : α) : List α → List (List α)
  | [] => [[r, x]]
  | y :: w => (ins x (y :: w)).map (r :: ·) ++ (pairs r x w).map (y :: ·)

theorem ins_eq {α : Type*} (x : α) (w : List α) :
    ins x w = (splits w).map fun p => p.1 ++ x :: p.2 := by
  induction w with
  | nil => rfl
  | cons y w ih => simp [ins, splits, ih, Function.comp_def]

theorem map_ins {α β : Type*} (f : α → β) (x : α) (w : List α) :
    ins (f x) (w.map f) = (ins x w).map (List.map f) := by
  induction w with
  | nil => rfl
  | cons y w ih => simp [ins, ih, Function.comp_def]

theorem map_pairs {α β : Type*} (f : α → β) (r x : α) (w : List α) :
    pairs (f r) (f x) (w.map f) = (pairs r x w).map (List.map f) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    have h := map_ins f x (y :: w)
    rw [List.map_cons] at h
    simp [pairs, ih, h, Function.comp_def]

theorem map_splits {α β : Type*} (f : α → β) (w : List α) :
    splits (w.map f) = (splits w).map fun p => (p.1.map f, p.2.map f) := by
  induction w with
  | nil => rfl
  | cons y w ih => simp [splits, ih, Function.comp_def]

/-! ### The product along a loop -/

/-- A vertex matrix and the momentum which the vertex brings to the line. -/
abbrev Site := Mat × E4

/-- The sum of the momenta of a list of vertices. -/
def total (w : List Site) : E4 := (w.map Prod.snd).sum

theorem total_cons (s : Site) (w : List Site) : total (s :: w) = s.2 + total w := by simp [total]

theorem total_append (v w : List Site) : total (v ++ w) = total v + total w := by simp [total]

/-- The product of propagators and vertices along the list of sites, ending with a propagator of
momentum `q`. -/
noncomputable def run (q : E4) : List Site → Mat
  | [] => propE q
  | s :: w => propE (q + total (s :: w)) * s.1 * run q w

theorem run_append (q : E4) (v : List Site) (s : Site) (w : List Site) :
    run q (v ++ s :: w) = run (q + total (s :: w)) v * s.1 * run q w := by
  induction v with
  | nil => rfl
  | cons y v ih =>
    have e : q + total (y :: (v ++ s :: w)) = q + total (s :: w) + total (y :: v) := by
      simp only [total_cons, total_append]
      abel
    rw [List.cons_append, run, ih, run, e]
    simp only [mul_assoc]

theorem total_ins (x : Site) (w : List Site) : ∀ z ∈ ins x w, total z = x.2 + total w := by
  induction w with
  | nil => simp [ins, total]
  | cons y w ih =>
    intro z hz
    simp only [ins, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨z, hz, rfl⟩
    · simp [total_cons]
    · rw [total_cons, ih z hz, total_cons]
      abel

theorem total_pairs (r x : Site) (w : List Site) :
    ∀ z ∈ pairs r x w, total z = r.2 + x.2 + total w := by
  induction w with
  | nil => simp [pairs, total]
  | cons y w ih =>
    intro z hz
    simp only [pairs, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [total_cons, total_ins x _ z hz]
      abel
    · rw [total_cons, ih z hz, total_cons]
      abel

/-- A common first site can be taken out of a sum. -/
private theorem sum_cons (q c : E4) (y : Site) (Z : List (List Site)) (h : ∀ z ∈ Z, total z = c) :
    ((Z.map (y :: ·)).map (run q)).sum = propE (q + (y.2 + c)) * y.1 * (Z.map (run q)).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
  simp only [Function.comp_apply, run, total_cons, h z hz]

/-! ### The Ward identities -/

private theorem den_ne (p : E4) : ((sqE p + 1 : ℝ) : ℂ) ≠ 0 := by
  have : 0 ≤ sqE p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private theorem slash_sq (p : E4) :
    slashE (castE p) * slashE (castE p) = -((sqE p : ℝ) : ℂ) • (1 : Mat) := by
  rw [Word.slashE_sq]
  congr 2
  simp [castE, sqE]

private theorem prop_mul (p : E4) : propE p * (1 + slashE (castE p)) = 1 := by
  have h : numE 1 (castE p) * (1 + slashE (castE p)) = ((sqE p + 1 : ℝ) : ℂ) • (1 : Mat) := by
    have h1 : numE 1 (castE p) * (1 + slashE (castE p)) =
        1 - slashE (castE p) * slashE (castE p) := by
      simp only [numE, Complex.ofReal_one, one_smul]
      noncomm_ring
    rw [h1, slash_sq]
    push_cast
    module
  rw [propE, smul_mul_assoc, h, smul_smul, inv_mul_cancel₀ (den_ne p), one_smul]

private theorem mul_prop (p : E4) : (1 + slashE (castE p)) * propE p = 1 := by
  have h : (1 + slashE (castE p)) * numE 1 (castE p) = ((sqE p + 1 : ℝ) : ℂ) • (1 : Mat) := by
    have h1 : (1 + slashE (castE p)) * numE 1 (castE p) =
        1 - slashE (castE p) * slashE (castE p) := by
      simp only [numE, Complex.ofReal_one, one_smul]
      noncomm_ring
    rw [h1, slash_sq]
    push_cast
    module
  rw [propE, mul_smul_comm, h, smul_smul, inv_mul_cancel₀ (den_ne p), one_smul]

/-- The Ward identity of the propagator. -/
theorem prop_ward (p k : E4) :
    propE p * slashE (castE k) * propE (p + k) = propE p - propE (p + k) := by
  have hk : slashE (castE k) = (1 + slashE (castE (p + k))) - (1 + slashE (castE p)) := by
    simp only [slashE, castE, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
    abel
  rw [hk, mul_sub, sub_mul, prop_mul, mul_assoc, mul_prop, mul_one, one_mul]

/-- **The sum over all places of the vertex `k̸`.** -/
theorem run_ward (q k : E4) (w : List Site) :
    ((ins (slashE (castE k), -k) w).map (run q)).sum = run (q - k) w - run q w := by
  have key (T : E4) : propE (q + (-k + T)) * slashE (castE k) * propE (q + T) =
      propE (q - k + T) - propE (q + T) := by
    have h := prop_ward (q - k + T) k
    rw [show q - k + T + k = q + T by abel] at h
    rw [show q + (-k + T) = q - k + T by abel, h]
  induction w with
  | nil =>
    have h := key 0
    simp only [add_zero] at h
    simp only [ins, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, run, total,
      h]
  | cons y w ih =>
    have h1 : run q ((slashE (castE k), -k) :: y :: w) =
        (propE (q - k + total (y :: w)) - propE (q + total (y :: w))) * y.1 * run q w := by
      rw [← key, run, run, total_cons (slashE (castE k), -k)]
      simp only [mul_assoc]
    rw [ins, List.map_cons, List.sum_cons, h1, sum_cons q _ y _ (total_ins _ w), ih,
      show q + (y.2 + (-k + total w)) = q - k + total (y :: w) by rw [total_cons]; abel, run, run]
    simp only [mul_sub, sub_mul]
    abel

/-- **The sum over all places of `k̸` after a vertex `N` at zero momentum**, which itself runs over
all places. The last sum has the vertex `N` in place of `k̸`. -/
theorem run_ward_pair (q k : E4) (N : Mat) (w : List Site) :
    ((pairs (N, 0) (slashE (castE k), -k) w).map (run q)).sum =
      ((ins (N, 0) w).map (run (q - k))).sum - ((ins (N, -k) w).map (run q)).sum := by
  induction w with
  | nil =>
    have h := run_ward q k []
    simp only [ins, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    simp only [pairs, ins, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [run, h, run, run]
    simp [total, run, mul_add, sub_eq_add_neg]
  | cons y w ih =>
    have e1 : run (q - k) ((N, 0) :: y :: w) =
        propE (q - k + total (y :: w)) * N * run (q - k) (y :: w) := by
      rw [run, total_cons, zero_add]
    have e2 : run q ((N, -k) :: y :: w) = propE (q - k + total (y :: w)) * N * run q (y :: w) := by
      rw [run, total_cons, show q + (-k + total (y :: w)) = q - k + total (y :: w) by abel]
    rw [pairs, List.map_append, List.sum_append, sum_cons q _ (N, 0) _ (total_ins _ (y :: w)),
      run_ward, sum_cons q _ y _ (total_pairs _ _ w), ih]
    simp only [ins, List.map_cons, List.sum_cons]
    rw [sum_cons (q - k) _ y _ (total_ins _ w), sum_cons q _ y _ (total_ins _ w), e1, e2]
    simp only [show q + (0 + (-k + total (y :: w))) = q - k + total (y :: w) by abel,
      show q + (y.2 + (0 + -k + total w)) = q - k + total (y :: w) by rw [total_cons]; abel,
      show q - k + (y.2 + (0 + total w)) = q - k + total (y :: w) by rw [total_cons]; abel,
      show q + (y.2 + (-k + total w)) = q - k + total (y :: w) by rw [total_cons]; abel, mul_sub]
    abel

/-! ### The derivative -/

/-- The unit vector of an axis. -/
def axis (ρ : Fin 4) : E4 := Pi.single ρ 1

private theorem prop_deriv_matrix (p : E4) (ρ : Fin 4) :
    -(propE p * gammaE ρ * propE p) = (-(2 * (p ρ : ℂ)) / ((sqE p + 1 : ℝ) : ℂ) ^ 2) •
      numE 1 (castE p) - (((sqE p + 1 : ℝ) : ℂ))⁻¹ • gammaE ρ := by
  have hg : gammaE ρ * slashE (castE p) + slashE (castE p) * gammaE ρ =
      (-2 * (p ρ : ℂ)) • (1 : Mat) := by
    have h := Word.gammaE_slashE ρ (castE p)
    rw [h]
    rfl
  have h : numE 1 (castE p) * gammaE ρ * numE 1 (castE p) =
      ((sqE p + 1 : ℝ) : ℂ) • gammaE ρ + (2 * (p ρ : ℂ)) • numE 1 (castE p) := by
    have h1 : numE 1 (castE p) * gammaE ρ * numE 1 (castE p) =
        gammaE ρ - gammaE ρ * (slashE (castE p) * slashE (castE p)) -
          (gammaE ρ * slashE (castE p) + slashE (castE p) * gammaE ρ) * numE 1 (castE p) := by
      simp only [numE, Complex.ofReal_one, one_smul]
      noncomm_ring
    rw [h1, hg, slash_sq, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
    push_cast
    module
  have hd := den_ne p
  simp only [propE, smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_add]
  rw [neg_add, sub_eq_add_neg, add_comm, ← neg_smul, ← neg_smul, ← neg_smul]
  congr 2 <;> field_simp

private theorem hasDerivAt_prop (p : E4) (ρ : Fin 4) (t : ℝ) (i j : Fin 4) :
    HasDerivAt (fun u : ℝ => propE (p + u • axis ρ) i j)
      ((-(propE (p + t • axis ρ) * gammaE ρ * propE (p + t • axis ρ))) i j) t := by
  have hc (μ : Fin 4) : HasDerivAt (fun u : ℝ => (((p + u • axis ρ) μ : ℝ) : ℂ))
      ((axis ρ μ : ℝ) : ℂ) t := by
    have h : HasDerivAt (fun u : ℝ => p μ + u * axis ρ μ) (axis ρ μ) t := by
      simpa using ((hasDerivAt_id t).mul_const (axis ρ μ)).const_add (p μ)
    exact h.ofReal_comp
  have hs (f : Fin 4 → ℂ) : ∑ μ, ((axis ρ μ : ℝ) : ℂ) * f μ = f ρ := by
    rw [Finset.sum_eq_single ρ (fun b _ hb => by simp [axis, hb]) (by simp)]
    simp [axis]
  have hD : HasDerivAt (fun u : ℝ => ((sqE (p + u • axis ρ) + 1 : ℝ) : ℂ))
      (2 * (((p + t • axis ρ) ρ : ℝ) : ℂ)) t := by
    have h := (HasDerivAt.fun_sum fun μ (_ : μ ∈ Finset.univ) => (hc μ).fun_pow 2).add_const 1
    refine (h.congr_of_eventuallyEq (.of_forall fun u => ?_)).congr_deriv ?_
    · simp [sqE]
    · rw [← hs fun μ => 2 * (((p + t • axis ρ) μ : ℝ) : ℂ)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      push_cast
      ring
  have hN : HasDerivAt (fun u : ℝ => numE 1 (castE (p + u • axis ρ)) i j)
      (-gammaE ρ i j) t := by
    have h := (HasDerivAt.fun_sum fun μ (_ : μ ∈ Finset.univ) =>
      (hc μ).mul_const (gammaE μ i j)).const_sub ((1 : Mat) i j)
    rw [hs fun μ => gammaE μ i j] at h
    refine h.congr_of_eventuallyEq (.of_forall fun u => ?_)
    simp [numE, slashE, castE, Matrix.sum_apply]
  have h := (hD.fun_inv (den_ne _)).fun_mul hN
  rw [prop_deriv_matrix]
  simp only [propE, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine h.congr_deriv ?_
  ring

private theorem hasDerivAt_mul {A B : ℝ → Mat} {A' B' : Mat} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun u => A u i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun u => B u i j) (B' i j) t) (i j : Fin 4) :
    HasDerivAt (fun u => (A u * B u) i j) ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hA i l).fun_mul (hB l j)

/-- **The derivative of a product of propagators** in the common momentum. -/
theorem hasDerivAt_run (ρ : Fin 4) (w : List Site) (q : E4) (t : ℝ) (i j : Fin 4) :
    HasDerivAt (fun u : ℝ => run (q + u • axis ρ) w i j)
      ((-((ins (gammaE ρ, 0) w).map (run (q + t • axis ρ))).sum) i j) t := by
  induction w generalizing i j with
  | nil =>
    simpa [ins, run, total] using hasDerivAt_prop q ρ t i j
  | cons y w ih =>
    have hp (i j : Fin 4) : HasDerivAt (fun u : ℝ =>
        propE (q + u • axis ρ + total (y :: w)) i j)
        ((-(propE (q + t • axis ρ + total (y :: w)) * gammaE ρ *
          propE (q + t • axis ρ + total (y :: w)))) i j) t := by
      have h := hasDerivAt_prop (q + total (y :: w)) ρ t i j
      simpa only [add_right_comm] using h
    have h := hasDerivAt_mul (hasDerivAt_mul hp (B := fun _ => y.1) (B' := 0)
      fun i j => by simpa using hasDerivAt_const t (y.1 i j)) ih i j
    refine h.congr_deriv (congrFun (congrFun ?_ i) j)
    rw [ins, List.map_cons, List.sum_cons, sum_cons _ _ y _ (total_ins _ w), run, run,
      total_cons (gammaE ρ, 0)]
    simp only [zero_add, total_cons y, mul_zero, add_zero, neg_mul, mul_neg, neg_add, mul_assoc]
    rfl

/-! ### Rotations of a closed loop -/

/-- **Another starting point of the closed loop.** The sum over all places of a vertex `U` at zero
momentum in a loop which starts at the site `x` is the sum over the rotations of the loop, each
starting at `U`. -/
theorem trace_rotate (U : Mat) (x : Site) (w : List Site) (h : total (x :: w) = 0) (q : E4) :
    trace (x.1 * ((ins (U, 0) w).map (run q)).sum) =
      ((splits w).map fun p => trace (U * run (q + total p.2) (p.2 ++ x :: p.1))).sum := by
  have ht : ∀ p ∈ splits w, total p.1 + total p.2 = total w := by
    clear h
    induction w with
    | nil => simp [splits, total]
    | cons y w ih =>
      intro p hp
      simp only [splits, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨p, hp, rfl⟩
      · simp [total]
      · simp only [total_cons, ← ih p hp]
        abel
  rw [ins_eq, List.map_map, ← List.sum_map_mul_left,
    show ∀ l : List Mat, trace l.sum = (l.map trace).sum from fun l =>
      map_list_sum (Matrix.traceAddMonoidHom (Fin 4) ℂ) l, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have e : q + total p.2 + total (x :: p.1) = q := by
    rw [total_cons, ← ht p hp] at h
    rw [total_cons, show q + total p.2 + (x.2 + total p.1) =
      q + (x.2 + (total p.1 + total p.2)) by abel, h, add_zero]
  simp only [Function.comp_apply]
  rw [run_append, run_append, e, total_cons, zero_add]
  calc trace (x.1 * (run (q + total p.2) p.1 * U * run q p.2)) =
      trace ((x.1 * run (q + total p.2) p.1) * (U * run q p.2)) := by simp only [mul_assoc]
    _ = trace ((U * run q p.2) * (x.1 * run (q + total p.2) p.1)) := trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

/-! ### Continuity and bounds -/

theorem continuous_propE : Continuous propE := by
  unfold propE
  refine Continuous.smul (Continuous.inv₀ ?_ den_ne) ?_
  · exact Complex.continuous_ofReal.comp (lblLoop_continuous_sqE.add continuous_const)
  · simp only [numE, slashE, castE]
    fun_prop

end QED.FourLoop.LoopB

end
