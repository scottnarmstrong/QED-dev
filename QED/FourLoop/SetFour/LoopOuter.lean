/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopCount
public import QED.FourLoop.SetFour.LoopRadB
public import QED.FourLoop.SetFour.LoopWords

/-!
# The bound of the integrand of the loop momentum

All loops with five sites `γ (m 0), …, γ (m 4)` and the line momenta `P 0, …, P 4` have the same
majorant `maj P`: the propagator weights of four lines and the power `1 / 24` of the fifth, summed
over the place of the fifth line. The total power is `4 + 1 / 24`, so the integral over the loop
momentum converges, and a power is left for the decay at hard photons.

* `integral_maj`: the integral of the majorant, with the decay at a site with a hard photon;
* `Near`: two elements of a normed ring with the same bound `c` and the difference `e * c`;
* `PieceBounds`: the bounds of the pieces with the inner photon that are used here;
* `near_mass`, `near_rad`: the mass insertions and the renormalized loop at two nearby sets of
  momenta.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### The majorant -/

/-- The powers of the five weights. -/
noncomputable def slack (j i : Fin 5) : ℝ := if i = j then 1 / 24 else 1

/-- **The common majorant** of the loops with five sites. -/
noncomputable def maj (P : Fin 5 → E4) : ℝ := ∑ j, ∏ i, wt (P i) ^ slack j i

theorem maj_nonneg (P : Fin 5 → E4) : 0 ≤ maj P :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (wt_pos _).le _

/-- The power that is taken from the two lines at the site `m`. -/
private noncomputable def cut (m i : Fin 5) : ℝ := if i = m ∨ i = m - 1 then 1 / 96 else 0

private theorem sum_slack (j : Fin 5) : ∑ i, slack j i = 4 + 1 / 24 := by
  fin_cases j <;> simp [slack, Fin.sum_univ_five] <;> norm_num

private theorem sum_cut (m : Fin 5) : ∑ i, cut m i = 1 / 48 := by
  fin_cases m <;> simp [cut, Fin.sum_univ_five, show (-1 : Fin 5) = 4 from rfl] <;> norm_num

private theorem cut_le (j m i : Fin 5) : 0 ≤ slack j i - cut m i := by
  unfold slack cut
  split_ifs <;> norm_num

private theorem prod_cut (m : Fin 5) (x : Fin 5 → ℝ) :
    ∏ i, x i ^ cut m i = x m ^ (1 / 96 : ℝ) * x (m - 1) ^ (1 / 96 : ℝ) := by
  have h : m ≠ m - 1 := by revert m; decide
  rw [← Finset.prod_pair (f := fun i => x i ^ (1 / 96 : ℝ)) h,
    ← Finset.prod_subset (Finset.subset_univ {m, m - 1})]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have : i = m ∨ i = m - 1 := by simpa using hi
    simp only [cut, ite_eq_left this]
  · intro i _ hi
    have : ¬(i = m ∨ i = m - 1) := by simpa using hi
    simp only [cut, ite_eq_right this, Real.rpow_zero]

/-- **The integral of the majorant** over the loop momentum. It is bounded uniformly in the momenta
of the lines, and it decays if the photon at one of the sites is hard. -/
theorem integral_maj : ∃ C, 0 ≤ C ∧ ∀ q : Fin 5 → E4, Integrable (fun L => maj fun i => L + q i) ∧
    ∀ m, ∫ L, maj (fun i => L + q i) ≤ C * wt (q m - q (m - 1)) ^ (1 / 96 : ℝ) := by
  have h1 (j m : Fin 5) := one_loop (n := 4) (fun i => slack j i - cut m i) (cut_le j m) (by
    rw [Finset.sum_sub_distrib]
    erw [sum_slack, sum_cut]
    norm_num)
  have h2 (j : Fin 5) := one_loop (n := 4) (slack j)
    (fun i => by unfold slack; split_ifs <;> norm_num)
    (by erw [sum_slack]; norm_num)
  choose C hC hb using h1
  choose D _ hd using h2
  refine ⟨∑ j, ∑ m, C j m, Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun m _ => hC j m,
    fun q => ?_⟩
  have hi (j : Fin 5) : Integrable fun L => ∏ i, wt (L + q i) ^ slack j i := (hd j q).1
  refine ⟨integrable_finsetSum _ fun j _ => hi j, fun m => ?_⟩
  have hw : 0 ≤ wt (q m - q (m - 1)) ^ (1 / 96 : ℝ) := Real.rpow_nonneg (wt_pos _).le _
  have hle (j : Fin 5) (L : E4) : ∏ i, wt (L + q i) ^ slack j i ≤
      (∏ i, wt (L + q i) ^ (slack j i - cut m i)) * wt (q m - q (m - 1)) ^ (1 / 96 : ℝ) := by
    calc ∏ i, wt (L + q i) ^ slack j i
        = (∏ i, wt (L + q i) ^ (slack j i - cut m i)) * ∏ i, wt (L + q i) ^ cut m i := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_add (wt_pos _), sub_add_cancel]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (wt_pos _).le _)
          rw [prod_cut m fun i => wt (L + q i), ← Real.mul_rpow (wt_pos _).le (wt_pos _).le]
          refine Real.rpow_le_rpow (mul_pos (wt_pos _) (wt_pos _)).le ?_ (by norm_num)
          simpa using wt_mul_le (L + q m) (L + q (m - 1))
  calc ∫ L, maj (fun i => L + q i) = ∑ j, ∫ L, ∏ i, wt (L + q i) ^ slack j i :=
        integral_finsetSum _ fun j _ => hi j
    _ ≤ ∑ j, C j m * wt (q m - q (m - 1)) ^ (1 / 96 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (integral_mono (hi j) ((hb j m q).1.mul_const _) (hle j)).trans ?_
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hb j m q).2 hw
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) hw
        exact Finset.single_le_sum (f := fun m => C j m) (fun m _ => hC j m) (Finset.mem_univ m)

/-! ### Nearby elements -/

/-- Two elements with the bound `c`, whose difference has the bound `e * c`. -/
def Near {R : Type*} [SeminormedAddCommGroup R] (e c : ℝ) (x y : R) : Prop :=
  ‖x‖ ≤ c ∧ ‖y‖ ≤ c ∧ ‖x - y‖ ≤ e * c

namespace Near

variable {R : Type*} {e c d : ℝ}

theorem const [SeminormedAddCommGroup R] {x : R} (he : 0 ≤ e) (h : ‖x‖ ≤ c) : Near e c x x :=
  ⟨h, h, by rw [sub_self, norm_zero]; exact mul_nonneg he ((norm_nonneg x).trans h)⟩

theorem mono [SeminormedAddCommGroup R] {x y : R} (he : 0 ≤ e) (h : Near e c x y) (hc : c ≤ d) :
    Near e d x y :=
  ⟨h.1.trans hc, h.2.1.trans hc, h.2.2.trans (mul_le_mul_of_nonneg_left hc he)⟩

theorem add [SeminormedAddCommGroup R] {x y x' y' : R} (h : Near e c x y) (h' : Near e d x' y') :
    Near e (c + d) (x + x') (y + y') := by
  refine ⟨norm_add_le_of_le h.1 h'.1, norm_add_le_of_le h.2.1 h'.2.1, ?_⟩
  rw [add_sub_add_comm, mul_add]
  exact norm_add_le_of_le h.2.2 h'.2.2

theorem sum [SeminormedAddCommGroup R] {ι : Type*} (s : Finset ι) {c : ι → ℝ} {x y : ι → R}
    (h : ∀ i ∈ s, Near e (c i) (x i) (y i)) :
    Near e (∑ i ∈ s, c i) (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  refine ⟨norm_sum_le_of_le _ fun i hi => (h i hi).1,
    norm_sum_le_of_le _ fun i hi => (h i hi).2.1, ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i hi => (h i hi).2.2

theorem mul [NonUnitalSeminormedRing R] {x y x' y' : R} (h : Near e c x y) (h' : Near e d x' y') :
    Near e (2 * (c * d)) (x * x') (y * y') := by
  have hc : 0 ≤ c := (norm_nonneg _).trans h.1
  have hd : 0 ≤ d := (norm_nonneg _).trans h'.1
  have hcd : 0 ≤ c * d := mul_nonneg hc hd
  refine ⟨(norm_mul_le_of_le h.1 h'.1).trans (by linarith),
    (norm_mul_le_of_le h.2.1 h'.2.1).trans (by linarith), ?_⟩
  rw [show x * x' - y * y' = (x - y) * x' + y * (x' - y') by
    rw [sub_mul, mul_sub]; abel]
  refine (norm_add_le_of_le (norm_mul_le_of_le h.2.2 h'.1)
    (norm_mul_le_of_le h.2.1 h'.2.2)).trans_eq ?_
  ring

end Near

private theorem entry_le (A : Mat) (i j : Fin 4) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def, ← coe_nnnorm, NNReal.coe_le_coe]
  exact (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))

theorem norm_trace_le (A : Mat) : ‖A.trace‖ ≤ 4 * ‖A‖ := by
  calc ‖A.trace‖ ≤ ∑ _i : Fin 4, ‖A‖ := norm_sum_le_of_le _ fun i _ => entry_le A i i
    _ = 4 * ‖A‖ := by simp

theorem Near.trace {e c : ℝ} {A B : Mat} (h : Near e c A B) : Near e (4 * c) A.trace B.trace := by
  refine ⟨(norm_trace_le A).trans (by linarith [h.1]),
    (norm_trace_le B).trans (by linarith [h.2.1]), ?_⟩
  rw [← Matrix.trace_sub]
  exact (norm_trace_le _).trans (by linarith [h.2.2])

theorem five_eq (N S : Fin 5 → Mat) : five N S =
    (N 0 * S 0 * (N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4))))).trace := by
  simp [five, ringProd, List.ofFn_succ, Fin.succ]

theorem near_five {e : ℝ} {c : Fin 5 → ℝ} {N S N' S' : Fin 5 → Mat}
    (h : ∀ i, Near e (c i) (N i * S i) (N' i * S' i)) :
    Near e (64 * ∏ i, c i) (five N S) (five N' S') := by
  rw [five_eq, five_eq]
  have := ((h 0).mul ((h 1).mul ((h 2).mul ((h 3).mul (h 4))))).trace
  rw [Fin.prod_univ_five]
  convert this using 1
  ring

/-! ### Propagators at nearby momenta -/

theorem wt_eq (p : E4) : wt p = (1 + ‖p‖)⁻¹ := rfl

theorem one_add_near {p p' : E4} (h : ‖p - p'‖ ≤ 1) : 1 + ‖p'‖ ≤ 2 * (1 + ‖p‖) := by
  have := norm_sub_norm_le p' p
  rw [norm_sub_rev] at this
  linarith [norm_nonneg p]

theorem wt_near {p p' : E4} (h : ‖p - p'‖ ≤ 1) : wt p' ≤ 2 * wt p := by
  rw [wt_eq, wt_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  have := one_add_near (p := p') (p' := p) (by rwa [norm_sub_rev])
  linarith

/-- The bounds of the Dirac matrices and of the propagator. -/
theorem exists_prop_bound : ∃ B : ℝ, 1 ≤ B ∧ (∀ μ, ‖gammaE μ‖ ≤ B) ∧
    (∀ p, ‖propE p‖ ≤ B * wt p) ∧ ∀ p p', ‖propE p - propE p'‖ ≤ B * (‖p - p'‖ * wt p) := by
  set G : ℝ := ∑ μ, ‖gammaE μ‖ with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs (k : E4) : ‖slashE (castE k)‖ ≤ G * ‖k‖ := by
    rw [hG, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ _ => ?_
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [castE, Complex.norm_real]
    exact norm_le_pi_norm k μ
  have hp (p : E4) : ‖propE p‖ ≤ 2 * (1 + G) * wt p := by
    have hn := norm_nonneg p
    have hq := norm_sq_le_sqE p
    have hq0 : 0 < sqE p + 1 := by linarith [sq_nonneg ‖p‖]
    have h1 : ‖numE 1 (castE p)‖ ≤ (1 + G) * (1 + ‖p‖) := by
      rw [numE]
      refine (norm_sub_le _ _).trans ?_
      have : ‖((1 : ℝ) : ℂ) • (1 : Mat)‖ = 1 := by simp
      rw [this]
      nlinarith [hs p]
    have h2 : (sqE p + 1)⁻¹ ≤ 2 * (wt p * wt p) := by
      rw [wt_eq, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        inv_mul_le_iff₀ hq0]
      nlinarith [sq_nonneg (‖p‖ - 1)]
    have h3 : wt p * (1 + ‖p‖) = 1 := inv_mul_cancel₀ (by positivity)
    rw [propE, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    calc (sqE p + 1)⁻¹ * ‖numE 1 (castE p)‖
        ≤ 2 * (wt p * wt p) * ((1 + G) * (1 + ‖p‖)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by have := wt_pos p; positivity)
      _ = 2 * (1 + G) * wt p * (wt p * (1 + ‖p‖)) := by ring
      _ = _ := by rw [h3, mul_one]
  refine ⟨4 * (1 + G) ^ 3, ?_, fun μ => ?_, fun p => (hp p).trans ?_, fun p p' => ?_⟩
  · nlinarith [pow_le_pow_left₀ zero_le_one (by linarith : (1 : ℝ) ≤ 1 + G) 3]
  · have : ‖gammaE μ‖ ≤ G := Finset.single_le_sum (f := fun μ => ‖gammaE μ‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ μ)
    nlinarith [pow_nonneg hG0 3, pow_nonneg hG0 2]
  · refine mul_le_mul_of_nonneg_right ?_ (wt_pos p).le
    nlinarith [pow_nonneg hG0 3, pow_nonneg hG0 2]
  · have h := prop_ward p (p' - p)
    rw [add_sub_cancel] at h
    rw [← h]
    have h1 := norm_mul_le_of_le (norm_mul_le_of_le (hp p) (hs (p' - p))) (hp p')
    refine h1.trans ?_
    have hw := wt_pos p
    have hw' := wt_pos p'
    have hw1 := wt_le_one p'
    rw [norm_sub_rev p' p]
    calc 2 * (1 + G) * wt p * (G * ‖p - p'‖) * (2 * (1 + G) * wt p')
        = (4 * (1 + G) ^ 2 * (‖p - p'‖ * wt p)) * (G * wt p') := by ring
      _ ≤ (4 * (1 + G) ^ 2 * (‖p - p'‖ * wt p)) * (1 + G) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = _ := by ring

theorem near_prop {B η e : ℝ} (hB : 1 ≤ B) (h1 : ∀ p, ‖propE p‖ ≤ B * wt p)
    (h2 : ∀ p p', ‖propE p - propE p'‖ ≤ B * (‖p - p'‖ * wt p)) (hη : η ≤ 1) (he : η ≤ e)
    {p p' : E4} (h : ‖p - p'‖ ≤ η) : Near e (2 * B * wt p) (propE p) (propE p') := by
  have hw := wt_pos p
  have hBw : 0 ≤ B * wt p := by positivity
  refine ⟨(h1 p).trans (by linarith), (h1 p').trans ?_, (h2 p p').trans ?_⟩
  · nlinarith [wt_near (h.trans hη)]
  · have h0 := norm_nonneg (p - p')
    calc B * (‖p - p'‖ * wt p) = ‖p - p'‖ * (B * wt p) := by ring
      _ ≤ e * (B * wt p) := mul_le_mul_of_nonneg_right (h.trans he) hBw
      _ ≤ e * (2 * B * wt p) := mul_le_mul_of_nonneg_left (by linarith) (h0.trans (h.trans he))

/-! ### One insertion in a loop with five sites -/

/-- The power of the momenta next to the site `j` which an insertion may cost. -/
noncomputable def cost (P : Fin 5 → E4) (j : Fin 5) : ℝ :=
  (1 + ‖P (j - 1)‖) ^ (23 / 24 : ℝ) + (1 + ‖P j‖) ^ (23 / 24 : ℝ)

theorem one_le_cost (P : Fin 5 → E4) (j : Fin 5) : 1 ≤ cost P j := by
  have h (p : E4) : 1 ≤ (1 + ‖p‖) ^ (23 / 24 : ℝ) :=
    Real.one_le_rpow (by linarith [norm_nonneg p]) (by norm_num)
  have := h (P (j - 1))
  have := h (P j)
  unfold cost
  linarith

/-- A power up to `23 / 24` is allowed. -/
theorem pow_le_cost (P : Fin 5 → E4) (j : Fin 5) {r : ℝ} (hr : r ≤ 23 / 24) :
    (1 + ‖P (j - 1)‖) ^ r + (1 + ‖P j‖) ^ r ≤ cost P j :=
  add_le_add (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (P (j - 1))]) hr)
    (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (P j)]) hr)

private theorem prod_slack (P : Fin 5 → E4) (m : Fin 5) :
    ∏ i, wt (P i) ^ slack m i = (1 + ‖P m‖) ^ (23 / 24 : ℝ) * ∏ i, wt (P i) := by
  have h (i : Fin 5) : wt (P i) ^ slack m i =
      (if i = m then (1 + ‖P i‖) ^ (23 / 24 : ℝ) else 1) * wt (P i) := by
    unfold slack
    split_ifs
    · have : (1 + ‖P i‖) ^ (23 / 24 : ℝ) = wt (P i) ^ (-(23 / 24) : ℝ) := by
        rw [wt_eq, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv]
      rw [this, ← Real.rpow_add_one (wt_pos _).ne']
      norm_num
    · rw [Real.rpow_one, one_mul]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The bound of one factor of the loop. -/
noncomputable def factor (K w : ℝ) (P : Fin 5 → E4) (j i : Fin 5) : ℝ :=
  K * ((if i = j then w * cost P j else 1) * wt (P i))

theorem prod_factor_le {K w : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) (P : Fin 5 → E4) (j : Fin 5) :
    ∏ i, factor K w P j i ≤ K ^ 5 * (w * maj P) := by
  have h : ∏ i, factor K w P j i = K ^ 5 * (w * (cost P j * ∏ i, wt (P i))) := by
    simp only [factor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [h]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hw) (pow_nonneg hK 5)
  rw [cost, add_mul, ← prod_slack, ← prod_slack]
  have hj : j - 1 ≠ j := (by decide : ∀ j : Fin 5, j - 1 ≠ j) j
  rw [← Finset.sum_pair (f := fun m => ∏ i, wt (P i) ^ slack m i) hj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ =>
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (wt_pos _).le _

theorem near_word {K w e : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) (he : 0 ≤ e) (P : Fin 5 → E4) (j : Fin 5)
    {N S N' S' : Fin 5 → Mat} (h : ∀ i, Near e (factor K w P j i) (N i * S i) (N' i * S' i)) :
    Near e (64 * K ^ 5 * (w * maj P)) (five N S) (five N' S') :=
  (near_five h).mono he (by linarith [prod_factor_le hK hw P j])

/-! ### The pieces with the inner photon -/

/-- The bounds of the pieces with the inner photon at the parameter `s`. -/
structure PieceBounds (C w s : ℝ) : Prop where
  vert_zero : ∀ μ, vertRen s μ 0 0 = 0
  vert_sub : ∀ μ p q p' q', ‖vertRen s μ p q - vertRen s μ p' q'‖ ≤
    C * w * (‖p - p'‖ ^ (1 / 2 : ℝ) + ‖q - q'‖ ^ (1 / 2 : ℝ))
  self_zero : selfRen s 0 = 0
  self_sub : ∀ p p', ‖selfRen s p - selfRen s p'‖ ≤
    C * w * (‖p - p'‖ * (1 + ‖p‖ + ‖p'‖) ^ (1 / 2 : ℝ))
  pair_le : ∀ μ σ p q r, ‖pairE s μ σ p q r‖ ≤
    C * w * ((1 + ‖p‖) * (1 + ‖q‖) * (1 + ‖r‖)) ^ (-(1 / 12) : ℝ)
  pair_sub : ∀ μ σ p q r p' q' r', ‖pairE s μ σ p q r - pairE s μ σ p' q' r'‖ ≤
    C * w * (‖p - p'‖ + ‖q - q'‖ + ‖r - r'‖)
  mass_le : |massRen s| ≤ C * w

section Pieces

variable {C w s η : ℝ}

private theorem two_rpow_le {r : ℝ} (hr : r ≤ 1) : (2 : ℝ) ^ r ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hr

private theorem le_half {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : η ≤ η ^ (1 / 2 : ℝ) := by
  simpa using Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)

theorem PieceBounds.near_self (hC : 0 ≤ C) (hw : 0 ≤ w) (h : PieceBounds C w s) (h1 : η ≤ 1)
    {p p' : E4} (hp : ‖p - p'‖ ≤ η) :
    Near (η ^ (1 / 2 : ℝ)) (4 * C * w * (1 + ‖p‖) ^ (3 / 2 : ℝ)) (selfRen s p) (selfRen s p') := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hp
  have hCw : 0 ≤ C * w := mul_nonneg hC hw
  have X1 : 1 ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
  have size (p : E4) : ‖selfRen s p‖ ≤ C * w * (1 + ‖p‖) ^ (3 / 2 : ℝ) := by
    have := h.self_sub p 0
    rw [h.self_zero, sub_zero, sub_zero, norm_zero, add_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hCw)
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpos : 0 ≤ C * w * (1 + ‖p‖) ^ (3 / 2 : ℝ) := by positivity
  refine ⟨(size p).trans (by linarith), (size p').trans ?_, (h.self_sub p p').trans ?_⟩
  · have e : (1 + ‖p'‖) ^ (3 / 2 : ℝ) ≤ 4 * (1 + ‖p‖) ^ (3 / 2 : ℝ) := by
      calc (1 + ‖p'‖) ^ (3 / 2 : ℝ) ≤ (2 * (1 + ‖p‖)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (one_add_near (hp.trans h1)) (by norm_num)
        _ = 2 ^ (3 / 2 : ℝ) * (1 + ‖p‖) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * (1 + ‖p‖) ^ (3 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 4 := by norm_num
    calc _ ≤ C * w * (4 * (1 + ‖p‖) ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left e hCw
      _ = _ := by ring
  · have e : (1 + ‖p‖ + ‖p'‖) ^ (1 / 2 : ℝ) ≤ 2 * (1 + ‖p‖) ^ (3 / 2 : ℝ) := by
      calc (1 + ‖p‖ + ‖p'‖) ^ (1 / 2 : ℝ) ≤ (2 * (1 + ‖p‖)) ^ (1 / 2 : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            have := norm_sub_norm_le p' p
            rw [norm_sub_rev] at this
            linarith [norm_nonneg p]
        _ = 2 ^ (1 / 2 : ℝ) * (1 + ‖p‖) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (1 + ‖p‖) ^ (3 / 2 : ℝ) :=
            mul_le_mul (two_rpow_le (by norm_num))
              (Real.rpow_le_rpow_of_exponent_le X1 (by norm_num)) (by positivity) (by norm_num)
    calc C * w * (‖p - p'‖ * (1 + ‖p‖ + ‖p'‖) ^ (1 / 2 : ℝ))
        ≤ C * w * (η ^ (1 / 2 : ℝ) * (2 * (1 + ‖p‖) ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hp.trans (le_half hη h1)) e (by positivity)
            (by positivity)) hCw
      _ = η ^ (1 / 2 : ℝ) * (2 * (C * w * (1 + ‖p‖) ^ (3 / 2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem PieceBounds.near_vert (hC : 0 ≤ C) (hw : 0 ≤ w) (h : PieceBounds C w s) (h1 : η ≤ 1)
    (μ : Fin 4) {p q p' q' : E4} (hp : ‖p - p'‖ ≤ η) (hq : ‖q - q'‖ ≤ η) :
    Near (η ^ (1 / 2 : ℝ)) (2 * C * w * ((1 + ‖p‖) ^ (1 / 2 : ℝ) + (1 + ‖q‖) ^ (1 / 2 : ℝ)))
      (vertRen s μ p q) (vertRen s μ p' q') := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hp
  have hCw : 0 ≤ C * w := mul_nonneg hC hw
  have one (p : E4) : 1 ≤ (1 + ‖p‖) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [norm_nonneg p]) (by norm_num)
  have size (p q : E4) : ‖vertRen s μ p q‖ ≤
      C * w * ((1 + ‖p‖) ^ (1 / 2 : ℝ) + (1 + ‖q‖) ^ (1 / 2 : ℝ)) := by
    have := h.vert_sub μ p q 0 0
    rw [h.vert_zero, sub_zero, sub_zero, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hCw)
    exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num))
      (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num))
  have near {p p' : E4} (hp : ‖p - p'‖ ≤ η) :
      (1 + ‖p'‖) ^ (1 / 2 : ℝ) ≤ 2 * (1 + ‖p‖) ^ (1 / 2 : ℝ) := by
    calc (1 + ‖p'‖) ^ (1 / 2 : ℝ) ≤ (2 * (1 + ‖p‖)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (one_add_near (hp.trans h1)) (by norm_num)
      _ = 2 ^ (1 / 2 : ℝ) * (1 + ‖p‖) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (two_rpow_le (by norm_num)) (by positivity)
  have hpos : 0 ≤ C * w * ((1 + ‖p‖) ^ (1 / 2 : ℝ) + (1 + ‖q‖) ^ (1 / 2 : ℝ)) := by positivity
  refine ⟨(size p q).trans (by linarith), (size p' q').trans ?_, (h.vert_sub μ p q p' q').trans ?_⟩
  · calc _ ≤ C * w * (2 * (1 + ‖p‖) ^ (1 / 2 : ℝ) + 2 * (1 + ‖q‖) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (near hp) (near hq)) hCw
      _ = _ := by ring
  · have r {p p' : E4} (hp : ‖p - p'‖ ≤ η) : ‖p - p'‖ ^ (1 / 2 : ℝ) ≤ η ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hp (by norm_num)
    have he : 0 ≤ η ^ (1 / 2 : ℝ) := by positivity
    calc _ ≤ C * w * (η ^ (1 / 2 : ℝ) + η ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (r hp) (r hq)) hCw
      _ = η ^ (1 / 2 : ℝ) * (C * w * (1 + 1)) := by ring
      _ ≤ η ^ (1 / 2 : ℝ) * (C * w * ((1 + ‖p‖) ^ (1 / 2 : ℝ) + (1 + ‖q‖) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add (one p) (one q)) hCw) he
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) he

theorem PieceBounds.near_pair (hC : 0 ≤ C) (hw : 0 ≤ w) (h : PieceBounds C w s) (h1 : η ≤ 1)
    (μ σ : Fin 4) {p q r p' q' r' : E4} (hp : ‖p - p'‖ ≤ η) (hq : ‖q - q'‖ ≤ η)
    (hr : ‖r - r'‖ ≤ η) :
    Near (η ^ (1 / 2 : ℝ)) (4 * C * w * wt q ^ (1 / 24 : ℝ))
      (pairE s μ σ p q r) (pairE s μ σ p' q' r') := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hp
  have hCw : 0 ≤ C * w := mul_nonneg hC hw
  have hq0 := wt_pos q
  have size (p q r : E4) : ‖pairE s μ σ p q r‖ ≤ C * w * wt q ^ (1 / 12 : ℝ) := by
    refine (h.pair_le μ σ p q r).trans (mul_le_mul_of_nonneg_left ?_ hCw)
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), wt_eq]
    refine Real.rpow_le_rpow (by positivity) (inv_anti₀ (by positivity) ?_) (by norm_num)
    have := norm_nonneg q
    have h2 : 1 ≤ (1 + ‖p‖) * (1 + ‖r‖) := one_le_mul_of_one_le_of_one_le
      (by linarith [norm_nonneg p]) (by linarith [norm_nonneg r])
    calc 1 + ‖q‖ ≤ (1 + ‖q‖) * ((1 + ‖p‖) * (1 + ‖r‖)) := le_mul_of_one_le_right (by positivity) h2
      _ = _ := by ring
  have near : wt q' ^ (1 / 12 : ℝ) ≤ 2 * wt q ^ (1 / 12 : ℝ) := by
    calc wt q' ^ (1 / 12 : ℝ) ≤ (2 * wt q) ^ (1 / 12 : ℝ) :=
          Real.rpow_le_rpow (wt_pos _).le (wt_near (hq.trans h1)) (by norm_num)
      _ = 2 ^ (1 / 12 : ℝ) * wt q ^ (1 / 12 : ℝ) := Real.mul_rpow (by norm_num) hq0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (two_rpow_le (by norm_num)) (by positivity)
  set x := wt q ^ (1 / 24 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := wt_rpow_le_one q (by norm_num)
  have hxx : wt q ^ (1 / 12 : ℝ) = x * x := by
    rw [hx, ← Real.rpow_add hq0]; norm_num
  have hxle : x * x ≤ x := mul_le_of_le_one_left hx0 hx1
  rw [hxx] at near
  have a1 : ‖pairE s μ σ p q r‖ ≤ C * w * (x * x) := by rw [← hxx]; exact size p q r
  have a2 : ‖pairE s μ σ p' q' r'‖ ≤ C * w * (2 * (x * x)) :=
    (size p' q' r').trans (mul_le_mul_of_nonneg_left near hCw)
  have b := mul_le_mul_of_nonneg_left hxle hCw
  have b0 : 0 ≤ C * w * x := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  set D := ‖pairE s μ σ p q r - pairE s μ σ p' q' r'‖ with hD
  have d1 : D ≤ 4 * (C * w) * η := (h.pair_sub ..).trans (by nlinarith)
  have d2 : D ≤ 4 * (C * w) * (x * x) := (norm_sub_le _ _).trans (by nlinarith)
  set e := η ^ (1 / 2 : ℝ) with he
  have he0 : 0 ≤ e := by positivity
  have hee : η = e * e := by
    rw [he, ← Real.rpow_add_of_nonneg hη (by norm_num) (by norm_num)]; norm_num
  have D0 : 0 ≤ D := norm_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  calc D ^ 2 = D * D := sq D
    _ ≤ (4 * (C * w) * η) * (4 * (C * w) * (x * x)) := mul_le_mul d1 d2 D0 (by positivity)
    _ = _ := by rw [hee]; ring

end Pieces

/-! ### The loops at nearby momenta -/

section Loops

variable {B C w s η : ℝ}

/-- The bounds of `exists_prop_bound`. -/
structure PropBounds (B : ℝ) : Prop where
  one_le : 1 ≤ B
  gamma : ∀ μ, ‖gammaE μ‖ ≤ B
  size : ∀ p, ‖propE p‖ ≤ B * wt p
  sub : ∀ p p', ‖propE p - propE p'‖ ≤ B * (‖p - p'‖ * wt p)

private theorem PropBounds.near (hB : PropBounds B) (h0 : 0 ≤ η) (h1 : η ≤ 1) {p p' : E4}
    (h : ‖p - p'‖ ≤ η) : Near (η ^ (1 / 2 : ℝ)) (2 * B * wt p) (propE p) (propE p') :=
  near_prop hB.one_le hB.size hB.sub h1 (le_half h0 h1) h

private theorem PropBounds.plain (hB : PropBounds B) (hC : 0 ≤ C) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    {P P' : Fin 5 → E4} (h : ∀ i, ‖P i - P' i‖ ≤ η) (μ : Fin 4) {i j : Fin 5} (hij : i ≠ j) :
    Near (η ^ (1 / 2 : ℝ)) (factor (200 * B ^ 3 * (1 + C)) w P j i) (gammaE μ * propE (P i))
      (gammaE μ * propE (P' i)) := by
  have he : 0 ≤ η ^ (1 / 2 : ℝ) := by positivity
  refine ((Near.const he (hB.gamma μ)).mul (hB.near h0 h1 (h i))).mono he ?_
  have ht := wt_pos (P i)
  have hb := hB.one_le
  rw [factor, ite_eq_right hij, one_mul]
  calc 2 * (B * (2 * B * wt (P i))) = 4 * B ^ 2 * 1 * wt (P i) := by ring
    _ ≤ 200 * B ^ 3 * (1 + C) * wt (P i) := by
        have h2 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hb (by norm_num)
        have : 0 ≤ B ^ 2 := by positivity
        refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) zero_le_one
          (by positivity)) ht.le

private theorem wt_mul_rpow (p : E4) (r : ℝ) : wt p * (1 + ‖p‖) ^ (r + 1) = (1 + ‖p‖) ^ r := by
  rw [Real.rpow_add_one (by positivity), wt_eq]
  field_simp

private theorem rpow_le_cost (P : Fin 5 → E4) (j : Fin 5) {r : ℝ} (hr : r ≤ 23 / 24) :
    (1 + ‖P j‖) ^ r ≤ cost P j :=
  (le_add_of_nonneg_left (by positivity)).trans (pow_le_cost P j hr)

private theorem const_nonneg (hB : PropBounds B) (hC : 0 ≤ C) : 0 ≤ 200 * B ^ 3 * (1 + C) := by
  have := hB.one_le
  positivity

private theorem near_massTerm (hB : PropBounds B) (hC : 0 ≤ C) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    {P P' : Fin 5 → E4} (h : ∀ i, ‖P i - P' i‖ ≤ η) (m : Fin 5 → Fin 4) (j : Fin 5) :
    Near (η ^ (1 / 2 : ℝ)) (64 * (200 * B ^ 3 * (1 + C)) ^ 5 * (1 * maj P))
      (five (fun i => gammaE (m i)) (Function.update (props P) j (propE (P j) * propE (P j))))
      (five (fun i => gammaE (m i))
        (Function.update (props P') j (propE (P' j) * propE (P' j)))) := by
  have he : 0 ≤ η ^ (1 / 2 : ℝ) := by positivity
  refine near_word (const_nonneg hB hC) zero_le_one he P j fun i => ?_
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self, Function.update_self, factor, ite_eq_left rfl, one_mul]
    have n := hB.near h0 h1 (h i)
    refine ((Near.const he (hB.gamma (m i))).mul (n.mul n)).mono he ?_
    have ht := wt_pos (P i)
    have hb := hB.one_le
    calc 2 * (B * (2 * (2 * B * wt (P i) * (2 * B * wt (P i)))))
        = 16 * B ^ 3 * 1 * (wt (P i) * wt (P i)) := by ring
      _ ≤ 200 * B ^ 3 * (1 + C) * (cost P i * wt (P i)) := by
          have : 0 ≤ B ^ 3 := by positivity
          refine mul_le_mul (mul_le_mul (by linarith) (by linarith) zero_le_one (by positivity))
            (mul_le_mul_of_nonneg_right ((wt_le_one _).trans (one_le_cost P i)) ht.le)
            (by positivity) (by positivity)
  · rw [Function.update_of_ne hij, Function.update_of_ne hij]
    exact hB.plain hC h0 h1 h (m i) hij

private theorem near_selfTerm (hB : PropBounds B) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hs : PieceBounds C w s) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    {P P' : Fin 5 → E4} (h : ∀ i, ‖P i - P' i‖ ≤ η) (m : Fin 5 → Fin 4) (j : Fin 5) :
    Near (η ^ (1 / 2 : ℝ)) (64 * (200 * B ^ 3 * (1 + C)) ^ 5 * (w * maj P))
      (selfRad s m P j) (selfRad s m P' j) := by
  have he : 0 ≤ η ^ (1 / 2 : ℝ) := by positivity
  refine near_word (const_nonneg hB hC) hw he P j fun i => ?_
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self, Function.update_self, factor, ite_eq_left rfl]
    have n := hB.near h0 h1 (h i)
    refine ((Near.const he (hB.gamma (m i))).mul
      ((n.mul (hs.near_self hC hw h1 (h i))).mul n)).mono he ?_
    have ht := wt_pos (P i)
    have hb := hB.one_le
    have hx : wt (P i) * (1 + ‖P i‖) ^ (3 / 2 : ℝ) = (1 + ‖P i‖) ^ (1 / 2 : ℝ) := by
      rw [← wt_mul_rpow (P i) (1 / 2)]; norm_num
    calc _ = 128 * B ^ 3 * C * (w * (wt (P i) * (1 + ‖P i‖) ^ (3 / 2 : ℝ)) * wt (P i)) := by ring
      _ ≤ 200 * B ^ 3 * (1 + C) * (w * cost P i * wt (P i)) := by
          have : 0 ≤ B ^ 3 := by positivity
          rw [hx]
          refine mul_le_mul (mul_le_mul (by linarith) (by linarith) hC (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (rpow_le_cost P i (by norm_num)) hw) ht.le) (by positivity) (by positivity)
  · rw [Function.update_of_ne hij, Function.update_of_ne hij]
    exact hB.plain hC h0 h1 h (m i) hij

private theorem near_vertTerm (hB : PropBounds B) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hs : PieceBounds C w s) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    {P P' : Fin 5 → E4} (h : ∀ i, ‖P i - P' i‖ ≤ η) (m : Fin 5 → Fin 4) (j : Fin 5) :
    Near (η ^ (1 / 2 : ℝ)) (64 * (200 * B ^ 3 * (1 + C)) ^ 5 * (w * maj P))
      (vertRad s m P j) (vertRad s m P' j) := by
  have he : 0 ≤ η ^ (1 / 2 : ℝ) := by positivity
  refine near_word (const_nonneg hB hC) hw he P j fun i => ?_
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self, Function.update_self, factor, ite_eq_left rfl]
    refine ((hs.near_vert hC hw h1 (m i) (h (i - 1)) (h i)).mul (hB.near h0 h1 (h i))).mono he ?_
    have ht := wt_pos (P i)
    have hb := hB.one_le
    have h3 : B ≤ B ^ 3 := le_self_pow₀ hb (by norm_num)
    calc _ = 8 * B * C * (w * ((1 + ‖P (i - 1)‖) ^ (1 / 2 : ℝ) + (1 + ‖P i‖) ^ (1 / 2 : ℝ)) *
            wt (P i)) := by ring
      _ ≤ 200 * B ^ 3 * (1 + C) * (w * cost P i * wt (P i)) := by
          have : 0 ≤ B ^ 3 := by positivity
          refine mul_le_mul (mul_le_mul (by linarith) (by linarith) hC (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_cost P i (by norm_num)) hw) ht.le) (by positivity) (by positivity)
  · rw [Function.update_of_ne hij, Function.update_of_ne hij]
    exact hB.plain hC h0 h1 h (m i) hij

private theorem near_pairTerm (hB : PropBounds B) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hs : PieceBounds C w s) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    {P P' : Fin 5 → E4} (h : ∀ i, ‖P i - P' i‖ ≤ η) (m : Fin 5 → Fin 4) (j : Fin 5) :
    Near (η ^ (1 / 2 : ℝ)) (64 * (200 * B ^ 3 * (1 + C)) ^ 5 * (w * maj P))
      (pairRad s m P j) (pairRad s m P' j) := by
  have he : 0 ≤ η ^ (1 / 2 : ℝ) := by positivity
  have hb := hB.one_le
  have h3 : 1 ≤ B ^ 3 := one_le_pow₀ hb
  have hj : j ≠ j + 1 := (by decide : ∀ j : Fin 5, j ≠ j + 1) j
  refine near_word (const_nonneg hB hC) hw he P j fun i => ?_
  have ht := wt_pos (P i)
  by_cases hij : i = j
  · subst hij
    rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_self,
      Function.update_self, Function.update_self, Function.update_self, mul_one, mul_one, factor,
      ite_eq_left rfl]
    refine (hs.near_pair hC hw h1 (m i) (m (i + 1)) (h (i - 1)) (h i) (h (i + 1))).mono he ?_
    have hx : wt (P i) ^ (1 / 24 : ℝ) = (1 + ‖P i‖) ^ (23 / 24 : ℝ) * wt (P i) := by
      rw [mul_comm, ← sub_add_cancel (23 / 24 : ℝ) 1, wt_mul_rpow, wt_eq,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      norm_num
    calc _ = 4 * C * (w * (1 + ‖P i‖) ^ (23 / 24 : ℝ) * wt (P i)) := by rw [hx]; ring
      _ ≤ 200 * B ^ 3 * (1 + C) * (w * cost P i * wt (P i)) := by
          refine mul_le_mul (mul_le_mul (by linarith) (by linarith) hC (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (rpow_le_cost P i le_rfl) hw) ht.le) (by positivity) (by positivity)
  · by_cases hi : i = j + 1
    · subst hi
      rw [Function.update_self, Function.update_self, Function.update_of_ne hij,
        Function.update_of_ne hij, one_mul, one_mul, factor, ite_eq_right hij, one_mul]
      refine (hB.near h0 h1 (h (j + 1))).mono he ?_
      have h3 : B ≤ B ^ 3 := le_self_pow₀ hb (by norm_num)
      calc 2 * B * wt (P (j + 1)) = 2 * B * 1 * wt (P (j + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) zero_le_one
          (by positivity)) ht.le
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hij,
        Function.update_of_ne hij, Function.update_of_ne hij, Function.update_of_ne hij]
      exact hB.plain hC h0 h1 h (m i) hij

/-- **The mass insertions at nearby momenta.** -/
theorem near_mass : ∃ K, 0 ≤ K ∧ ∀ (m : Fin 5 → Fin 4) (P P' : Fin 5 → E4) (η : ℝ), 0 ≤ η →
    η ≤ 1 → (∀ i, ‖P i - P' i‖ ≤ η) → Near (η ^ (1 / 2 : ℝ)) (K * maj P)
      (massFive (fun i => gammaE (m i)) P) (massFive (fun i => gammaE (m i)) P') := by
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_prop_bound
  have hB : PropBounds B := ⟨h1, h2, h3, h4⟩
  have hK := const_nonneg hB le_rfl
  refine ⟨5 * (64 * (200 * B ^ 3 * (1 + 0)) ^ 5), by positivity,
    fun m P P' η h0 h1 h => ?_⟩
  have := Near.sum Finset.univ fun j _ => near_massTerm hB le_rfl h0 h1 h m j
  refine this.mono (by positivity) (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The renormalized loop at nearby momenta.** -/
theorem near_rad (hC : 0 ≤ C) : ∃ K, 0 ≤ K ∧ ∀ (w s : ℝ), 0 ≤ w → PieceBounds C w s →
    ∀ (m : Fin 5 → Fin 4) (P P' : Fin 5 → E4) (η : ℝ), 0 ≤ η → η ≤ 1 →
      (∀ i, ‖P i - P' i‖ ≤ η) → Near (η ^ (1 / 2 : ℝ)) (K * w * maj P)
        (radFive s m P) (radFive s m P') := by
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_prop_bound
  have hB : PropBounds B := ⟨h1, h2, h3, h4⟩
  obtain ⟨M, hM, hm⟩ := near_mass
  have hK := const_nonneg hB hC
  refine ⟨15 * (64 * (200 * B ^ 3 * (1 + C)) ^ 5) + 2 * C * M, by positivity,
    fun w s hw hs m P P' η h0 h1 h => ?_⟩
  have he : 0 ≤ η ^ (1 / 2 : ℝ) := by positivity
  have a := Near.sum Finset.univ fun j _ => ((near_selfTerm hB hC hw hs h0 h1 h m j).add
    (near_vertTerm hB hC hw hs h0 h1 h m j)).add (near_pairTerm hB hC hw hs h0 h1 h m j)
  have b : Near (η ^ (1 / 2 : ℝ)) (C * w) (massRen s : ℂ) (massRen s : ℂ) :=
    Near.const he (by rw [Complex.norm_real]; exact hs.mass_le)
  refine (a.add (b.mul (hm m P P' η h0 h1 h))).mono he (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Loops

end QED.FourLoop.LoopB

end
