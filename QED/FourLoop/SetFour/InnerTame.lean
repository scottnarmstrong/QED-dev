/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerIntegral

/-!
# Group IV(d): the complex momenta of the loop

The Feynman denominator of the loop is `1 + ∑_{i < j} x_i x_j (w_i - w_j)²`, where the differences
of the line momenta are sums of one or two photon momenta. Its real part is therefore positive as
long as the imaginary parts of these energies are not too large.

* `tame_path`: the momenta on the shifted path are tame;
* `tame_real`: the real parts of tame momenta are tame;
* `ringDen_re`: the lower bound of the denominator for tame momenta;
* `Wide`: a larger, convex set of momenta, closed under moving one photon momentum to another
  photon, with the bound `Wide.ringDen_re`.
-/

@[expose] public section

open Complex MeasureTheory

namespace QED.FourLoop.InnerLight

/-! ### The shifted path -/

private theorem spaceNorm_eq (a : Fin 4 → ℝ) :
    spaceNorm a = ‖WithLp.toLp 2 fun k : Fin 3 => a k.succ‖ := by
  simp [spaceNorm, EuclideanSpace.norm_eq]

theorem spaceNorm_nonneg (a : Fin 4 → ℝ) : 0 ≤ spaceNorm a := Real.sqrt_nonneg _

private theorem abs_spaceNorm_sub (a b : Fin 4 → ℝ) :
    |spaceNorm a - spaceNorm b| ≤ √(∑ l : Fin 3, (a l.succ - b l.succ) ^ 2) := by
  rw [spaceNorm_eq, spaceNorm_eq]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  simp [EuclideanSpace.norm_eq]

/-- The shift of the energy as a function of the spatial length. -/
private noncomputable def shift (r : ℝ) : ℝ := r / (2 * (1 + r))

private theorem shift_mem {r : ℝ} (hr : 0 ≤ r) : 0 ≤ shift r ∧ shift r ≤ 1 / 2 := by
  refine ⟨by unfold shift; positivity, ?_⟩
  rw [shift, div_le_iff₀ (by positivity)]
  linarith

private theorem shift_le {r : ℝ} (hr : 0 ≤ r) : shift r ≤ 1 / 2 * r := by
  rw [shift, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hr hr]

private theorem shift_sub {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |shift r - shift s| ≤ 1 / 2 * |r - s| := by
  have h : shift r - shift s = (r - s) * (1 / (2 * ((1 + r) * (1 + s)))) := by
    unfold shift
    field_simp
    ring
  rw [h, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * ((1 + r) * (1 + s))))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact one_div_le_one_div_of_le two_pos (by nlinarith [mul_nonneg hr hs])

private theorem path_im (a : Fin 4 → ℝ) : (path a 0).im = -shift (spaceNorm a) := by
  simp only [path, Fin.cons_zero, sub_im, ofReal_im, I_mul_im, ofReal_re, shift, zero_sub]

private theorem path_succ (a : Fin 4 → ℝ) (l : Fin 3) : path a l.succ = (a l.succ : ℂ) := by
  simp [path]

/-- The momenta on the shifted path are tame. -/
theorem tame_path (a : Fin 3 → Fin 4 → ℝ) : Tame (photon fun j => path (a j)) := by
  have h0 := shift_mem (spaceNorm_nonneg (a 0))
  have h1 := shift_mem (spaceNorm_nonneg (a 1))
  have h2 := shift_mem (spaceNorm_nonneg (a 2))
  refine ⟨by simp [photon, Fin.sum_univ_four], fun j l => ?_, fun j => ?_, fun i j hij => ?_⟩
  · fin_cases j <;> simp [photon, path_succ]
  · fin_cases j
    · have := (abs_of_nonneg h0.1).trans_le (shift_le (spaceNorm_nonneg (a 0)))
      simpa [photon, path_im, path_succ, spaceNorm] using this
    · have := (shift_sub (spaceNorm_nonneg (a 1)) (spaceNorm_nonneg (a 0))).trans
        (mul_le_mul_of_nonneg_left (abs_spaceNorm_sub (a 1) (a 0)) (by norm_num))
      rw [abs_sub_comm] at this
      simpa [photon, path_im, path_succ, neg_add_eq_sub] using this
    · have := (shift_sub (spaceNorm_nonneg (a 2)) (spaceNorm_nonneg (a 1))).trans
        (mul_le_mul_of_nonneg_left (abs_spaceNorm_sub (a 2) (a 1)) (by norm_num))
      rw [abs_sub_comm] at this
      simpa [photon, path_im, path_succ, neg_add_eq_sub] using this
    · have := (abs_of_nonneg h2.1).trans_le (shift_le (spaceNorm_nonneg (a 2)))
      simpa [photon, path_im, path_succ, spaceNorm] using this
  · rw [abs_le]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp only [photon, add_im, sub_im, neg_im, path_im, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Matrix.cons_val, Pi.sub_apply, Pi.neg_apply]
         constructor <;> linarith)

/-- The real parts of tame momenta are tame. -/
theorem tame_real {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) : Tame (realPart k) := by
  refine ⟨?_, fun j l => by simp [realPart], fun j => ?_, fun i j _ => by simp [realPart]⟩
  · funext μ
    have := congrArg (fun v => ((v μ).re : ℂ)) h.1
    simpa [realPart] using this
  · simp only [realPart, ofReal_im, abs_zero]
    positivity

/-! ### The larger set -/

/-- Momenta with sum zero and real spatial parts, for which the imaginary parts of the energies of
one or two photons are at most `3 / 2`. This is enough for the bounds of the loop. -/
def Wide (k : Fin 4 → Fin 4 → ℂ) : Prop :=
  ∑ j, k j = 0 ∧ (∀ j, ∀ l : Fin 3, (k j l.succ).im = 0) ∧
    (∀ j, |(k j 0).im| ≤ 3 / 2) ∧ ∀ i j, i ≠ j → |(k i 0 + k j 0).im| ≤ 3 / 2

theorem Tame.wide {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) : Wide k := by
  refine ⟨h.1, h.2.1, fun j => ?_, fun i j hij => (h.2.2.2 i j hij).trans (by norm_num)⟩
  have h01 := abs_le.1 (h.2.2.2 0 1 (by decide))
  have h02 := abs_le.1 (h.2.2.2 0 2 (by decide))
  have h03 := abs_le.1 (h.2.2.2 0 3 (by decide))
  have h12 := abs_le.1 (h.2.2.2 1 2 (by decide))
  have h13 := abs_le.1 (h.2.2.2 1 3 (by decide))
  have h23 := abs_le.1 (h.2.2.2 2 3 (by decide))
  simp only [add_im] at h01 h02 h03 h12 h13 h23
  rw [abs_le]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    constructor <;> linarith

theorem Wide.realPart {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) : Wide (realPart k) := by
  refine ⟨?_, fun j l => by simp [InnerLight.realPart],
    fun j => by simp [InnerLight.realPart]; norm_num,
    fun i j _ => by simp [InnerLight.realPart]; norm_num⟩
  funext μ
  have := congrArg (fun v => ((v μ).re : ℂ)) h.1
  simpa [InnerLight.realPart] using this

theorem Wide.smul {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Wide ((t : ℂ) • k) := by
  have key {y : ℝ} (hy : |y| ≤ 3 / 2) : |t * y| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg y]
  refine ⟨by simp [← Finset.smul_sum, h.1], fun j l => by simp [h.2.1 j l], fun j => ?_,
    fun i j hij => ?_⟩
  · simpa using key (h.2.2.1 j)
  · simpa [mul_add] using key (h.2.2.2 i j hij)

theorem wide_zero : Wide 0 := by
  refine ⟨by simp, by simp, fun j => ?_, fun i j _ => ?_⟩ <;> simp <;> norm_num

/-- The momentum of the photon `j` is moved to the photon `l`. -/
def merge (j l : Fin 4) (k : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  Function.update (Function.update k l (k l + k j)) j 0

theorem merge_self (j l : Fin 4) (k : Fin 4 → Fin 4 → ℂ) : merge j l k j = 0 := by simp [merge]

private theorem merge_im (j l : Fin 4) (k : Fin 4 → Fin 4 → ℂ) (i : Fin 4) :
    (merge j l k i 0).im =
      if i = j then 0 else if i = l then (k l 0).im + (k j 0).im else (k i 0).im := by
  by_cases hij : i = j
  · simp [merge, hij]
  · by_cases hil : i = l
    · subst hil
      simp [merge, hij]
    · simp [merge, hij, hil]

private theorem fourth (c : Fin 4 → ℝ) (h : c 0 + c 1 + c 2 + c 3 = 0) {j l m : Fin 4}
    (hjl : j ≠ l) (hmj : m ≠ j) (hml : m ≠ l) : ∃ n, c l + c j + c m = -c n := by
  have h' : ∃ n, n ≠ j ∧ n ≠ l ∧ n ≠ m := by revert j l m; decide
  obtain ⟨n, h1, h2, h3⟩ := h'
  refine ⟨n, ?_⟩
  have hs : ∑ i ∈ {l, j, m, n}, c i = 0 := by
    rw [Finset.eq_univ_of_card {l, j, m, n} (by
      rw [Finset.card_insert_of_notMem (by simp [hjl.symm, hml.symm, h2.symm]),
        Finset.card_insert_of_notMem (by simp [hmj.symm, h1.symm]),
        Finset.card_insert_of_notMem (by simpa using h3.symm), Finset.card_singleton]; rfl),
      Fin.sum_univ_four, h]
  rw [Finset.sum_insert (by simp [hjl.symm, hml.symm, h2.symm]),
    Finset.sum_insert (by simp [hmj.symm, h1.symm]),
    Finset.sum_insert (by simpa using h3.symm), Finset.sum_singleton] at hs
  linarith

theorem Wide.merge {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) {j l : Fin 4} (hjl : j ≠ l) :
    Wide (merge j l k) := by
  obtain ⟨hs, hr, h1, h2⟩ := h
  have hs' : k 0 + k 1 + k 2 + k 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  have him : (k 0 0).im + (k 1 0).im + (k 2 0).im + (k 3 0).im = 0 := by
    simpa using congrArg (fun v : Fin 4 → ℂ => (v 0).im) hs'
  refine ⟨?_, fun i m => ?_, fun i => ?_, fun i m him' => ?_⟩
  · rw [← hs]
    fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hjl
      | (simp [InnerLight.merge, Fin.sum_univ_four, Function.update]; try abel)
  · by_cases hij : i = j
    · simp [InnerLight.merge, hij]
    · by_cases hil : i = l
      · subst hil
        simp [InnerLight.merge, hij, hr]
      · simp [InnerLight.merge, hij, hil, hr]
  · rw [merge_im]
    split_ifs with h3 h4
    · norm_num
    · exact h2 l j (Ne.symm hjl)
    · exact h1 i
  · rw [add_im, merge_im, merge_im]
    by_cases ij : i = j
    · have mj : m ≠ j := fun e => him' (ij.trans e.symm)
      rw [ite_eq_left ij, ite_eq_right mj, zero_add]
      split_ifs
      · exact h2 l j hjl.symm
      · exact h1 m
    by_cases mj : m = j
    · rw [ite_eq_left mj, ite_eq_right ij, add_zero]
      split_ifs
      · exact h2 l j hjl.symm
      · exact h1 i
    rw [ite_eq_right ij, ite_eq_right mj]
    by_cases il : i = l
    · have ml : m ≠ l := fun e => him' (il.trans e.symm)
      rw [ite_eq_left il, ite_eq_right ml]
      obtain ⟨n, hn⟩ := fourth (fun i => (k i 0).im) him hjl mj ml
      rw [hn, abs_neg]
      exact h1 n
    by_cases ml : m = l
    · rw [ite_eq_left ml, ite_eq_right il]
      obtain ⟨n, hn⟩ := fourth (fun i => (k i 0).im) him hjl ij il
      rw [add_comm, hn, abs_neg]
      exact h1 n
    · rw [ite_eq_right ml, ite_eq_right il]
      exact h2 i m him'

/-! ### The Feynman denominator -/

/-- The Feynman denominator in terms of the differences of the line momenta. -/
theorem ringDen_eq (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) {x : Fin 4 → ℝ}
    (hx : ∑ j, x j = 1) :
    ringDen o k x = 1 + 1 / 2 * ∑ i, ∑ j, ((x i * x j : ℝ) : ℂ) *
      sqC (ringMom o k i - ringMom o k j) := by
  have hx' : (x 0 : ℂ) = 1 - x 1 - x 2 - x 3 := by
    rw [Fin.sum_univ_four] at hx
    have : x 0 = 1 - x 1 - x 2 - x 3 := by linarith
    rw [this]; push_cast; ring
  simp only [ringDen, ringMean, sqC]
  generalize ringMom o k = w
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ofReal_mul,
    hx']
  ring

/-- The line momenta differ by the momenta of one or two photons. -/
theorem ringMom_sub (σ : Equiv.Perm (Fin 3)) {k : Fin 4 → Fin 4 → ℂ} (h : ∑ j, k j = 0) :
    ringMom (order σ) k 0 - ringMom (order σ) k 1 = -k (order σ 1) ∧
    ringMom (order σ) k 1 - ringMom (order σ) k 2 = -k (order σ 2) ∧
    ringMom (order σ) k 2 - ringMom (order σ) k 3 = -k (order σ 3) ∧
    ringMom (order σ) k 0 - ringMom (order σ) k 3 = k (order σ 0) ∧
    ringMom (order σ) k 0 - ringMom (order σ) k 2 = -(k (order σ 1) + k (order σ 2)) ∧
    ringMom (order σ) k 1 - ringMom (order σ) k 3 = -(k (order σ 2) + k (order σ 3)) := by
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  have hs : k (order σ 0) + (k (order σ 1) + (k (order σ 2) + k (order σ 3))) = 0 := by
    rw [← h, Fin.sum_univ_succ, ← Equiv.sum_comp σ, Fin.sum_univ_three, add_assoc (k _) (k _) (k _)]
    rfl
  simp only [ringMom, h0, h1, h2, h3, Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty,
    Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  refine ⟨by abel, by abel, by abel, ?_, by abel, by abel⟩
  rw [eq_neg_of_add_eq_zero_left hs]
  abel

private theorem sqC_re {v : Fin 4 → ℂ} (h : ∀ l : Fin 3, (v l.succ).im = 0) :
    (sqC v).re = ∑ μ, (v μ).re ^ 2 - (v 0).im ^ 2 := by
  simp only [sqC, re_sum, sq, mul_re]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun μ => (v μ).re * (v μ).re)]
  simp only [h]
  ring_nf

private theorem half_sum (x : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → ℝ) (h0 : ∀ i, g i i = 0)
    (hg : ∀ i j, g i j = g j i) :
    1 / 2 * ∑ i, ∑ j, x i * x j * g i j = x 0 * x 1 * g 0 1 + x 1 * x 2 * g 1 2 +
      x 2 * x 3 * g 2 3 + x 0 * x 3 * g 0 3 + x 0 * x 2 * g 0 2 + x 1 * x 3 * g 1 3 := by
  simp only [Fin.sum_univ_four, h0]
  rw [hg 1 0, hg 2 0, hg 3 0, hg 2 1, hg 3 1, hg 3 2]
  ring

theorem weights_sum (x : Fin 3 → ℝ) : ∑ j, weights x j = 1 := by
  rw [Fin.sum_univ_succ]
  simp [weights]

theorem weights_nonneg {x : Fin 3 → ℝ} (hx : x ∈ simplex) (j : Fin 4) : 0 ≤ weights x j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [weights] using hx.2
  · simpa [weights] using hx.1 i

theorem ringMom_im {k : Fin 4 → Fin 4 → ℂ} (h : ∀ j, ∀ l : Fin 3, (k j l.succ).im = 0)
    (o : Fin 4 → Fin 4) (j : Fin 4) (l : Fin 3) : (ringMom o k j l.succ).im = 0 := by
  simp [ringMom, h]

/-- The real part of the denominator: the squares of the real parts of the six differences, minus
the squares of the imaginary parts. -/
private theorem ringDen_re_eq (o : Fin 4 → Fin 4) {k : Fin 4 → Fin 4 → ℂ}
    (h : ∀ j, ∀ l : Fin 3, (k j l.succ).im = 0) {x : Fin 4 → ℝ} (hx : ∑ j, x j = 1) :
    (ringDen o k x).re = 1 + 1 / 2 * ∑ i, ∑ j, x i * x j *
        ∑ μ, (ringMom o k i μ - ringMom o k j μ).re ^ 2 -
      1 / 2 * ∑ i, ∑ j, x i * x j * (ringMom o k i 0 - ringMom o k j 0).im ^ 2 := by
  have e (i j : Fin 4) : (((x i * x j : ℝ) : ℂ) * sqC (ringMom o k i - ringMom o k j)).re =
      x i * x j * ∑ μ, (ringMom o k i μ - ringMom o k j μ).re ^ 2 -
        x i * x j * (ringMom o k i 0 - ringMom o k j 0).im ^ 2 := by
    rw [re_ofReal_mul, sqC_re (fun l => by simp [ringMom_im h]), mul_sub]
    rfl
  have e2 (z : ℂ) : (1 / 2 * z).re = 1 / 2 * z.re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
  rw [ringDen_eq o k hx, add_re, one_re, e2]
  simp only [re_sum, e, Finset.sum_sub_distrib]
  ring

/-- The imaginary parts of the six differences. -/
private theorem im_sum (σ : Equiv.Perm (Fin 3)) {k : Fin 4 → Fin 4 → ℂ} (h : ∑ j, k j = 0)
    (x : Fin 4 → ℝ) :
    1 / 2 * ∑ i, ∑ j, x i * x j *
        (ringMom (order σ) k i 0 - ringMom (order σ) k j 0).im ^ 2 =
      x 0 * x 1 * (k (order σ 1) 0).im ^ 2 + x 1 * x 2 * (k (order σ 2) 0).im ^ 2 +
      x 2 * x 3 * (k (order σ 3) 0).im ^ 2 + x 0 * x 3 * (k (order σ 0) 0).im ^ 2 +
      x 0 * x 2 * (k (order σ 1) 0 + k (order σ 2) 0).im ^ 2 +
      x 1 * x 3 * (k (order σ 2) 0 + k (order σ 3) 0).im ^ 2 := by
  rw [half_sum x (fun i j => (ringMom (order σ) k i 0 - ringMom (order σ) k j 0).im ^ 2)
    (fun i => by simp) (fun i j => by simp only [sub_im]; ring)]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ringMom_sub σ h
  simp only [← Pi.sub_apply, h1, h2, h3, h4, h5, h6]
  simp only [Pi.neg_apply, Pi.add_apply, neg_im, neg_sq]

/-- The real parts of the six differences. -/
private theorem re_sum' (σ : Equiv.Perm (Fin 3)) {k : Fin 4 → Fin 4 → ℂ} (h : ∑ j, k j = 0)
    (x : Fin 4 → ℝ) :
    1 / 2 * ∑ i, ∑ j, x i * x j *
        ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 =
      x 0 * x 1 * ∑ μ, (k (order σ 1) μ).re ^ 2 + x 1 * x 2 * ∑ μ, (k (order σ 2) μ).re ^ 2 +
      x 2 * x 3 * ∑ μ, (k (order σ 3) μ).re ^ 2 + x 0 * x 3 * ∑ μ, (k (order σ 0) μ).re ^ 2 +
      x 0 * x 2 * ∑ μ, (k (order σ 1) μ + k (order σ 2) μ).re ^ 2 +
      x 1 * x 3 * ∑ μ, (k (order σ 2) μ + k (order σ 3) μ).re ^ 2 := by
  rw [half_sum x (fun i j => ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2)
    (fun i => by simp) (fun i j => Finset.sum_congr rfl fun μ _ => by simp only [sub_re]; ring)]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ringMom_sub σ h
  simp only [← Pi.sub_apply, h1, h2, h3, h4, h5, h6]
  simp only [Pi.neg_apply, Pi.add_apply, neg_re, neg_sq]

/-- **The lower bound of the denominator** for tame momenta. -/
theorem ringDen_re {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (σ : Equiv.Perm (Fin 3))
    {x : Fin 3 → ℝ} (hx : x ∈ simplex) :
    3 / 4 + 1 / 2 * ∑ i, ∑ j, weights x i * weights x j *
      ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 * (3 / 4) ≤
      (ringDen (order σ) k (weights x)).re := by
  have hs := weights_sum x
  have h0 := weights_nonneg hx
  rw [ringDen_re_eq _ h.2.1 hs, im_sum σ h.1]
  have e : 1 / 2 * ∑ i, ∑ j, weights x i * weights x j *
      ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 * (3 / 4) =
      3 / 4 * (1 / 2 * ∑ i, ∑ j, weights x i * weights x j *
        ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2) := by
    simp only [← Finset.sum_mul, ← mul_assoc]
    ring
  rw [e, re_sum' σ h.1]
  generalize weights x = x at *
  have single (j : Fin 4) : (k j 0).im ^ 2 ≤ 1 / 4 * ∑ μ, (k j μ).re ^ 2 := by
    have h1 := h.2.2.1 j
    have h2 : 0 ≤ ∑ l : Fin 3, (k j l.succ).re ^ 2 := by positivity
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, Real.sq_sqrt h2] at h3
    rw [Fin.sum_univ_succ]
    nlinarith [sq_nonneg (k j 0).re]
  have pair {i j : Fin 4} (hij : i ≠ j) : (k i 0 + k j 0).im ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (h.2.2.2 i j hij) 2
    rwa [sq_abs, one_pow] at h1
  have inj : Function.Injective (order σ) := by
    refine Fin.cons_injective_iff.2 ⟨by simp [Fin.succ_ne_zero], ?_⟩
    exact (Fin.succ_injective 3).comp σ.injective
  have p12 := pair (inj.ne (by decide : (1 : Fin 4) ≠ 2))
  have p23 := pair (inj.ne (by decide : (2 : Fin 4) ≠ 3))
  have q12 : 0 ≤ ∑ μ, (k (order σ 1) μ + k (order σ 2) μ).re ^ 2 := by positivity
  have q23 : 0 ≤ ∑ μ, (k (order σ 2) μ + k (order σ 3) μ).re ^ 2 := by positivity
  rw [Fin.sum_univ_four] at hs
  have m01 := mul_le_mul_of_nonneg_left (single (order σ 1)) (mul_nonneg (h0 0) (h0 1))
  have m12 := mul_le_mul_of_nonneg_left (single (order σ 2)) (mul_nonneg (h0 1) (h0 2))
  have m23 := mul_le_mul_of_nonneg_left (single (order σ 3)) (mul_nonneg (h0 2) (h0 3))
  have m03 := mul_le_mul_of_nonneg_left (single (order σ 0)) (mul_nonneg (h0 0) (h0 3))
  have m02 := mul_le_mul_of_nonneg_left p12 (mul_nonneg (h0 0) (h0 2))
  have m13 := mul_le_mul_of_nonneg_left p23 (mul_nonneg (h0 1) (h0 3))
  have n02 := mul_nonneg (mul_nonneg (h0 0) (h0 2)) q12
  have n13 := mul_nonneg (mul_nonneg (h0 1) (h0 3)) q23
  have quarter : x 0 * x 2 + x 1 * x 3 ≤ 1 / 4 := by
    have : x 3 = 1 - x 0 - x 1 - x 2 := by linarith
    have a := h0 0; have b := h0 1; have c := h0 2; have d := h0 3
    have u : (x 0 + x 2) + (x 1 + x 3) = 1 := by linarith
    nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 3),
      mul_nonneg (add_nonneg a c) (add_nonneg b d)]
  linarith

/-- The lower bound of the denominator on the larger set. -/
theorem Wide.ringDen_re {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (σ : Equiv.Perm (Fin 3))
    {x : Fin 3 → ℝ} (hx : x ∈ simplex) :
    5 / 32 + 1 / 2 * ∑ i, ∑ j, weights x i * weights x j *
      ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 ≤
      (ringDen (order σ) k (weights x)).re := by
  have hs := weights_sum x
  have h0 := weights_nonneg hx
  rw [ringDen_re_eq _ h.2.1 hs, im_sum σ h.1]
  generalize weights x = x at *
  have sq {y : ℝ} (hy : |y| ≤ 3 / 2) : y ^ 2 ≤ 9 / 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at h1
    linarith
  have inj : Function.Injective (order σ) := by
    refine Fin.cons_injective_iff.2 ⟨by simp [Fin.succ_ne_zero], ?_⟩
    exact (Fin.succ_injective 3).comp σ.injective
  rw [Fin.sum_univ_four] at hs
  have m01 := mul_le_mul_of_nonneg_left (sq (h.2.2.1 (order σ 1))) (mul_nonneg (h0 0) (h0 1))
  have m12 := mul_le_mul_of_nonneg_left (sq (h.2.2.1 (order σ 2))) (mul_nonneg (h0 1) (h0 2))
  have m23 := mul_le_mul_of_nonneg_left (sq (h.2.2.1 (order σ 3))) (mul_nonneg (h0 2) (h0 3))
  have m03 := mul_le_mul_of_nonneg_left (sq (h.2.2.1 (order σ 0))) (mul_nonneg (h0 0) (h0 3))
  have m02 := mul_le_mul_of_nonneg_left
    (sq (h.2.2.2 _ _ (inj.ne (by decide : (1 : Fin 4) ≠ 2)))) (mul_nonneg (h0 0) (h0 2))
  have m13 := mul_le_mul_of_nonneg_left
    (sq (h.2.2.2 _ _ (inj.ne (by decide : (2 : Fin 4) ≠ 3)))) (mul_nonneg (h0 1) (h0 3))
  have pairs : x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 0 * x 3 + x 0 * x 2 + x 1 * x 3 ≤ 3 / 8 := by
    have u : (x 0 + x 1 + x 2 + x 3) ^ 2 = 1 := by rw [hs, one_pow]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 0 - x 3),
      sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3), sq_nonneg (x 2 - x 3)]
  linarith

theorem Wide.ringDen_pos {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (σ : Equiv.Perm (Fin 3))
    {x : Fin 3 → ℝ} (hx : x ∈ simplex) : 0 < (ringDen (order σ) k (weights x)).re := by
  refine lt_of_lt_of_le ?_ (h.ringDen_re σ hx)
  have h0 := weights_nonneg hx
  have : 0 ≤ ∑ i, ∑ j, weights x i * weights x j *
      ∑ μ, (ringMom (order σ) k i μ - ringMom (order σ) k j μ).re ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (h0 i) (h0 j)) (by positivity)
  linarith

end QED.FourLoop.InnerLight

end
