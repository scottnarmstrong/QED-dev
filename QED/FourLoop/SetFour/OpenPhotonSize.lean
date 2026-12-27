/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonGauss
public import Mathlib.Analysis.Matrix.Normed

/-!
# Group IV(c): size and integrability of the open line at a fixed photon parameter

`propSize k = |D|^(-1/2) + |D|^(-1)` bounds the electron propagator, in the infrared and in the
ultraviolet. The denominators satisfy a triangle inequality, so of two propagators whose momenta
differ by `k` one is bounded by the propagator at `k` (`propSize_mul`). Hence each of the six places
of the inner photon that are not self-energies is bounded by the product of the two propagators
at `k₁, k₃` and squares of `propSize` (`chordSize_le`).

* `integrable_chord`: the integrand of `chordLine` is integrable in `l`, for all `s > 0`;
* `chordLine_le`: the places which are not self-energies are at most
  `C (1 + 1/s) lineSize k₁ k₃`, with one constant for all momenta.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open scoped Matrix.Norms.Operator
open QED.TotalProof.Lbl (gammaE slashE numE castE sqE restE pauliE electronDen sqE_nonneg
  continuous_sqE norm_sq_le_sqE)

namespace QED.FourLoop.OpenPhoton

/-- The size of the open line without an inner photon. -/
noncomputable def lineSize (k₁ k₃ : E4) : ℝ :=
  (1 + ‖k₁‖) * (1 + ‖k₃‖) / (‖electronDen 1 k₁‖ * ‖electronDen 1 k₃‖)

/-- The size of the electron propagator. -/
noncomputable def propSize (k : E4) : ℝ := lineRoot k + lineRoot k ^ 2

theorem propSize_nonneg (k : E4) : 0 ≤ propSize k :=
  add_nonneg (lineRoot_nonneg k) (sq_nonneg _)

theorem measurable_propSize : Measurable propSize :=
  measurable_lineRoot.add (measurable_lineRoot.pow_const 2)

/-! ### The triangle inequality -/

theorem den_sub_le (z w : E4) :
    ‖electronDen 1 (z - w)‖ ≤ 3 * ‖electronDen 1 z‖ + 3 * ‖electronDen 1 w‖ := by
  have h1 : sqE (z - w) ≤ 2 * sqE z + 2 * sqE w := by
    simp only [sqE, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (z i + w i)]
  have h2 : |(z - w) 0| ≤ |z 0| + |w 0| := abs_sub _ _
  linarith [den_le (z - w), sqE_le_den z, sqE_le_den w, energy_le_den z, energy_le_den w]

theorem lineRoot_min {z w : E4} (hz : z ≠ 0) (hw : w ≠ 0) (h : z ≠ w) :
    lineRoot z ≤ 3 * lineRoot (z - w) ∨ lineRoot w ≤ 3 * lineRoot (z - w) := by
  have key : ∀ x : E4, x ≠ 0 → ‖electronDen 1 (z - w)‖ ≤ 6 * ‖electronDen 1 x‖ →
      lineRoot x ≤ 3 * lineRoot (z - w) := fun x hx hd => by
    have p1 := den_pos hx
    have p2 := den_pos (sub_ne_zero.2 h)
    have hs : √‖electronDen 1 (z - w)‖ ≤ 3 * √‖electronDen 1 x‖ := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt p1.le]
      linarith
    rw [lineRoot, lineRoot, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.sqrt_pos.2 p1) (Real.sqrt_pos.2 p2)]
    linarith
  have hd := den_sub_le z w
  rcases le_total ‖electronDen 1 z‖ ‖electronDen 1 w‖ with hh | hh
  · exact Or.inr (key w hw (by linarith))
  · exact Or.inl (key z hz (by linarith))

theorem propSize_mul {z w : E4} (hz : z ≠ 0) (hw : w ≠ 0) (h : z ≠ w) :
    propSize z * propSize w ≤ 9 * propSize (z - w) * (propSize z + propSize w) := by
  have key : ∀ x : E4, lineRoot x ≤ 3 * lineRoot (z - w) → propSize x ≤ 9 * propSize (z - w) :=
    fun x hx => by
      have a := lineRoot_nonneg x
      have b := lineRoot_nonneg (z - w)
      unfold propSize
      nlinarith
  have a := propSize_nonneg z
  have b := propSize_nonneg w
  have c := propSize_nonneg (z - w)
  rcases lineRoot_min hz hw h with hh | hh
  · nlinarith [mul_le_mul_of_nonneg_right (key z hh) b, mul_nonneg c a]
  · nlinarith [mul_le_mul_of_nonneg_left (key w hh) a, mul_nonneg c b]

theorem one_le_lineRoot {k : E4} (hk : k ≠ 0) : 1 ≤ 2 * (1 + ‖k‖) * lineRoot k := by
  have h0 := norm_nonneg k
  have p := den_pos hk
  have h1 : sqE k ≤ 4 * ‖k‖ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (‖k‖ ^ 2) fun i _ => ?_).trans (by simp)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm k i) 2
  have h2 : |k 0| ≤ ‖k‖ := norm_le_pi_norm k 0
  have hs : √‖electronDen 1 k‖ ≤ 2 * (1 + ‖k‖) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [den_le k]
  rw [lineRoot, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 p)]
  linarith

theorem propSize_le {k : E4} (hk : k ≠ 0) :
    propSize k ≤ 3 * ((1 + ‖k‖) / ‖electronDen 1 k‖) := by
  have h := one_le_lineRoot hk
  have h0 := norm_nonneg k
  have hu := lineRoot_nonneg k
  rw [div_eq_mul_inv, ← lineRoot_sq, propSize]
  nlinarith [mul_le_mul_of_nonneg_right h hu, mul_nonneg h0 (sq_nonneg (lineRoot k))]

theorem propSize_mul_le_lineSize {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) :
    propSize k₁ * propSize k₃ ≤ 9 * lineSize k₁ k₃ := by
  refine (mul_le_mul (propSize_le h₁) (propSize_le h₃) (propSize_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  rw [lineSize, mul_div_mul_comm]; ring

/-! ### Norms of spin matrices -/

theorem mat_norm_le {A : Mat} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  lift c to NNReal using hc
  rw [Matrix.linfty_opNorm_def]
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun i _ => ?_)
  have := h i
  rw [← NNReal.coe_le_coe]
  simpa using this

theorem mat_entry_le (A : Mat) (i j : Fin 4) : ‖A i j‖ ≤ ‖A‖ := by
  have h : ∑ j, ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  have h1 := (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans h
  exact_mod_cast h1

theorem mat_trace_le (A : Mat) : ‖trace A‖ ≤ 4 * ‖A‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => mat_entry_le A i i).trans ?_)
  simp

theorem norm_gammaE (μ : Fin 4) : ‖gammaE μ‖ ≤ 1 := by
  refine mat_norm_le zero_le_one fun i => ?_
  fin_cases μ <;> fin_cases i <;> simp [gammaE, QED.Dirac.gamma, Fin.sum_univ_four]

theorem norm_slashE (v : Fin 4 → ℂ) : ‖slashE v‖ ≤ 4 * ‖v‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖v‖ fun μ _ => ?_).trans (by simp))
  rw [norm_smul]
  exact (mul_le_mul (norm_le_pi_norm v μ) (norm_gammaE μ) (norm_nonneg _)
    (norm_nonneg _)).trans_eq (mul_one _)

theorem norm_castE (k : E4) : ‖castE k‖ ≤ ‖k‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [castE, Complex.norm_real]; exact norm_le_pi_norm k i

theorem norm_restE : ‖restE 1‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by fin_cases i <;> simp [restE]

theorem norm_num_le (k : E4) : ‖numE 1 (restE 1 - castE k)‖ ≤ 5 + 4 * ‖k‖ := by
  have h1 : ‖restE 1 - castE k‖ ≤ 1 + ‖k‖ :=
    (norm_sub_le _ _).trans (add_le_add norm_restE (norm_castE k))
  have h2 := norm_slashE (restE 1 - castE k)
  have h3 : ‖((1 : ℝ) : ℂ) • (1 : Mat)‖ ≤ 1 := by
    rw [Complex.ofReal_one, one_smul, norm_one]
  have := norm_sub_le (((1 : ℝ) : ℂ) • (1 : Mat)) (slashE (restE 1 - castE k))
  unfold numE
  linarith

theorem norm_le_sqrt_den (k : E4) : ‖k‖ ≤ √‖electronDen 1 k‖ :=
  Real.le_sqrt_of_sq_le ((norm_sq_le_sqE k).trans (sqE_le_den k))

theorem norm_lineProp (k : E4) : ‖lineProp k‖ ≤ 5 * propSize k := by
  have h := norm_num_le k
  have hr := lineRoot_nonneg k
  have hk : ‖k‖ * lineRoot k ≤ 1 := by
    rw [lineRoot, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (norm_le_sqrt_den k) (Real.sqrt_nonneg _)
  rw [lineProp, norm_smul, norm_inv, ← lineRoot_sq, propSize]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (lineRoot k)),
    mul_le_mul_of_nonneg_right hk hr]

theorem exists_pauli_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ρ, ‖pauliE 1 u ρ‖ ≤ C :=
  ⟨∑ u, ∑ ρ, ‖pauliE 1 u ρ‖, by positivity, fun u ρ =>
    (Finset.single_le_sum (f := fun ρ => ‖pauliE 1 u ρ‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ρ)).trans (Finset.single_le_sum (f := fun u => ∑ ρ, ‖pauliE 1 u ρ‖)
        (fun _ _ => by positivity) (Finset.mem_univ u))⟩

theorem norm_mul_gamma_le (A : Mat) (μ : Fin 4) : ‖A * gammaE μ‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_gammaE μ))

theorem norm_gamma_mul_le (A : Mat) (μ : Fin 4) : ‖gammaE μ * A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_gammaE μ))

theorem lineWord_le {C : ℝ} (hC : ∀ u ρ, ‖pauliE 1 u ρ‖ ≤ C) (S : Fin 4 → Mat)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ‖lineWord S a u ρ‖ ≤ 4 * C * ∏ r, ‖S r‖ := by
  have e : ∀ A B : Mat, ∀ μ, ∀ b, ‖A‖ ≤ b → ‖A * gammaE μ * B‖ ≤ b * ‖B‖ := fun A B μ b h =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_gamma_le A μ).trans h) (norm_nonneg _))
  refine (mat_trace_le _).trans ?_
  have h := e _ (S 3) (a 2) _ (e _ (S 2) (a 1) _ (e _ (S 1) (a 0) _ (le_refl ‖S 0‖)))
  have h' := (norm_mul_le _ (pauliE 1 u ρ)).trans
    (mul_le_mul h (hC u ρ) (norm_nonneg _) (by positivity))
  rw [Fin.prod_univ_four]
  linarith

/-! ### The eight places -/

private noncomputable def bareSize (κ : Fin 4 → E4) (r : Fin 4) : ℝ :=
  if r = 0 ∨ r = 3 then 1 else 5 * propSize (κ r)

private noncomputable def dressedSize (κ : Fin 4 → E4) (l : E4) (i j r : Fin 4) : ℝ :=
  if r < i ∨ j < r then bareSize κ r else
    (if r = i then bareSize κ r else 1) * (5 * propSize (κ r + l)) *
      (if r = j then bareSize κ r else 1)

private theorem norm_bare (κ : Fin 4 → E4) (r : Fin 4) : ‖bare κ r‖ ≤ bareSize κ r := by
  unfold bare bareSize
  split_ifs
  · exact norm_one.le
  · exact norm_lineProp _

private theorem norm_dressed (κ : Fin 4 → E4) (l : E4) (ν i j r : Fin 4) :
    ‖dressed κ l ν i j r‖ ≤ dressedSize κ l i j r := by
  have hb := norm_bare κ r
  have h0 := (norm_nonneg _).trans hb
  have hp := propSize_nonneg (κ r + l)
  unfold dressed dressedSize
  by_cases h : r < i ∨ j < r
  · rw [ite_eq_left h, ite_eq_left h]; exact hb
  rw [ite_eq_right h, ite_eq_right h]
  have h1 : ‖if r = i then bare κ r * gammaE ν else 1‖ ≤ if r = i then bareSize κ r else 1 := by
    split_ifs
    · exact (norm_mul_gamma_le _ _).trans hb
    · exact norm_one.le
  have h2 : ‖if r = j then gammaE ν * bare κ r else 1‖ ≤ if r = j then bareSize κ r else 1 := by
    split_ifs
    · exact (norm_gamma_mul_le _ _).trans hb
    · exact norm_one.le
  have h1' : 0 ≤ if r = i then bareSize κ r else 1 := (norm_nonneg _).trans h1
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul h1 (norm_lineProp _) (norm_nonneg _) h1')) h2 (norm_nonneg _) (by positivity))

/-- The sum of the squares of the three propagators that carry the inner photon. -/
noncomputable def innerSquare (k₁ k₃ l : E4) : ℝ :=
  propSize (0 + l) ^ 2 + propSize (k₁ + l) ^ 2 + propSize (k₃ + l) ^ 2

/-- The places of the inner photon that are not self-energies. -/
def spans : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

theorem chords_eq : chords = insert (1, 1) (insert (2, 2) spans) := by decide

private theorem span_le {g₁ g₃ x y z : ℝ} (h₁ : 0 ≤ g₁) (h₃ : 0 ≤ g₃) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hxy : y * x ≤ 9 * g₁ * (y + x)) (hxz : z * x ≤ 9 * g₃ * (z + x)) :
    g₁ * g₃ * (x * y) ≤ 162 * (g₁ * g₃) * (x ^ 2 + y ^ 2 + z ^ 2) ∧
    x * y * z * g₃ ≤ 162 * (g₁ * g₃) * (x ^ 2 + y ^ 2 + z ^ 2) ∧
    x * y * z * x ≤ 162 * (g₁ * g₃) * (x ^ 2 + y ^ 2 + z ^ 2) ∧
    g₁ * g₃ * (y * z) ≤ 162 * (g₁ * g₃) * (x ^ 2 + y ^ 2 + z ^ 2) ∧
    g₁ * y * z * x ≤ 162 * (g₁ * g₃) * (x ^ 2 + y ^ 2 + z ^ 2) ∧
    g₁ * g₃ * (z * x) ≤ 162 * (g₁ * g₃) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hG := mul_nonneg h₁ h₃
  have q : ∀ t : ℝ, t ≤ 162 * (x ^ 2 + y ^ 2 + z ^ 2) →
      g₁ * g₃ * t ≤ 162 * (g₁ * g₃) * (x ^ 2 + y ^ 2 + z ^ 2) := fun t ht =>
    (mul_le_mul_of_nonneg_left ht hG).trans_eq (by ring)
  have sx := sq_nonneg x; have sy := sq_nonneg y; have sz := sq_nonneg z
  have dxy := sq_nonneg (x - y); have dxz := sq_nonneg (x - z); have dyz := sq_nonneg (y - z)
  refine ⟨q _ (by nlinarith), ?_, ?_, q _ (by nlinarith), ?_, q _ (by nlinarith)⟩
  · calc x * y * z * g₃ = y * x * (z * g₃) := by ring
      _ ≤ 9 * g₁ * (y + x) * (z * g₃) := mul_le_mul_of_nonneg_right hxy (by positivity)
      _ = g₁ * g₃ * (9 * (y + x) * z) := by ring
      _ ≤ _ := q _ (by nlinarith)
  · calc x * y * z * x = y * x * (z * x) := by ring
      _ ≤ 9 * g₁ * (y + x) * (9 * g₃ * (z + x)) :=
          mul_le_mul hxy hxz (by positivity) (by positivity)
      _ = g₁ * g₃ * (81 * (y + x) * (z + x)) := by ring
      _ ≤ _ := q _ (by nlinarith)
  · calc g₁ * y * z * x = z * x * (g₁ * y) := by ring
      _ ≤ 9 * g₃ * (z + x) * (g₁ * y) := mul_le_mul_of_nonneg_right hxz (by positivity)
      _ = g₁ * g₃ * (9 * (z + x) * y) := by ring
      _ ≤ _ := q _ (by nlinarith)

theorem span_word_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₃ l : E4, k₁ ≠ 0 → k₃ ≠ 0 → 0 + l ≠ 0 →
    k₁ + l ≠ 0 → k₃ + l ≠ 0 → ∀ c ∈ spans, ∀ ν a u ρ,
      ‖lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ‖ ≤
        C * (propSize k₁ * propSize k₃) * innerSquare k₁ k₃ l := by
  obtain ⟨P, hP, hp⟩ := exists_pauli_bound
  refine ⟨4 * P * (625 * 162), by positivity, ?_⟩
  intro k₁ k₃ l h₁ h₃ hl hl1 hl3 c hc ν a u ρ
  have hxy := propSize_mul hl1 hl (by simpa using h₁)
  have hxz := propSize_mul hl3 hl (by simpa using h₃)
  rw [show k₁ + l - (0 + l) = k₁ by abel] at hxy
  rw [show k₃ + l - (0 + l) = k₃ by abel] at hxz
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := span_le (propSize_nonneg k₁) (propSize_nonneg k₃)
    (propSize_nonneg _) (propSize_nonneg _) (propSize_nonneg _) hxy hxz
  refine (lineWord_le hp _ a u ρ).trans ?_
  have hprod : ∏ r, ‖dressed (segment k₁ k₃) l ν c.1 c.2 r‖ ≤
      ∏ r, dressedSize (segment k₁ k₃) l c.1 c.2 r :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => norm_dressed _ _ _ _ _ _
  have hfin : ∏ r, dressedSize (segment k₁ k₃) l c.1 c.2 r ≤
      625 * (162 * (propSize k₁ * propSize k₃) * innerSquare k₁ k₃ l) := by
    simp only [spans, Finset.mem_insert, Finset.mem_singleton] at hc
    unfold innerSquare
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Fin.prod_univ_four, dressedSize, bareSize, segment] at e1 e2 e3 e4 e5 e6 ⊢ <;>
      linarith
  calc _ ≤ 4 * P * (625 * (162 * (propSize k₁ * propSize k₃) * innerSquare k₁ k₃ l)) :=
        mul_le_mul_of_nonneg_left (hprod.trans hfin) (by positivity)
    _ = _ := by ring

theorem self_word_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₃ l : E4, ∀ ν a u ρ,
    ‖lineWord (dressed (segment k₁ k₃) l ν 1 1) a u ρ‖ ≤
        C * (propSize k₁ ^ 2 * propSize k₃) * propSize (k₁ + l) ∧
    ‖lineWord (dressed (segment k₁ k₃) l ν 2 2) a u ρ‖ ≤
        C * (propSize k₁ * propSize k₃ ^ 2) * propSize (k₃ + l) := by
  obtain ⟨P, hP, hp⟩ := exists_pauli_bound
  refine ⟨4 * P * 625, by positivity, fun k₁ k₃ l ν a u ρ => ⟨?_, ?_⟩⟩
  all_goals
    refine (lineWord_le hp _ a u ρ).trans ?_
    rw [mul_assoc (4 * P * 625), mul_assoc (4 * P)]
    refine mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun r _ => norm_dressed _ _ _ _ _ _).trans (le_of_eq ?_)) (by positivity)
    simp [Fin.prod_univ_four, dressedSize, bareSize, segment]
    ring

/-- The three places where the photon passes over more than one vertex. -/
theorem long_word_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₃ l : E4, ∀ ν a u ρ,
    ‖lineWord (dressed (segment k₁ k₃) l ν 0 2) a u ρ‖ ≤
        C * (propSize (0 + l) * propSize (k₁ + l) * propSize (k₃ + l) * propSize k₃) ∧
    ‖lineWord (dressed (segment k₁ k₃) l ν 0 3) a u ρ‖ ≤
        C * (propSize (0 + l) * propSize (k₁ + l) * propSize (k₃ + l) * propSize (0 + l)) ∧
    ‖lineWord (dressed (segment k₁ k₃) l ν 1 3) a u ρ‖ ≤
        C * (propSize (0 + l) * propSize (k₁ + l) * propSize (k₃ + l) * propSize k₁) := by
  obtain ⟨P, hP, hp⟩ := exists_pauli_bound
  refine ⟨4 * P * 625, by positivity, fun k₁ k₃ l ν a u ρ => ⟨?_, ?_, ?_⟩⟩
  all_goals
    refine (lineWord_le hp _ a u ρ).trans ?_
    rw [mul_assoc (4 * P)]
    refine mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun r _ => norm_dressed _ _ _ _ _ _).trans (le_of_eq ?_)) (by positivity)
    simp [Fin.prod_univ_four, dressedSize, bareSize, segment]
    ring

/-! ### Measurability in the inner momentum -/

private noncomputable def denFactor (κ : Fin 4 → E4) (i j r : Fin 4) (l : E4) : ℂ :=
  if r < i ∨ j < r then 1 else (electronDen 1 (κ r + l))⁻¹

private noncomputable def numFactor (κ : Fin 4 → E4) (ν i j r : Fin 4) (l : E4) : Mat :=
  if r < i ∨ j < r then bare κ r else
    (if r = i then bare κ r * gammaE ν else 1) * numE 1 (restE 1 - castE (κ r + l)) *
      (if r = j then gammaE ν * bare κ r else 1)

private theorem dressed_eq (κ : Fin 4 → E4) (l : E4) (ν i j r : Fin 4) :
    dressed κ l ν i j r = denFactor κ i j r l • numFactor κ ν i j r l := by
  unfold dressed denFactor numFactor lineProp
  by_cases h : r < i ∨ j < r
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, one_smul]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, mul_smul_comm, smul_mul_assoc]

theorem continuous_numE (κ : E4) : Continuous fun l : E4 => numE 1 (restE 1 - castE (κ + l)) := by
  unfold numE slashE castE
  refine continuous_const.sub (continuous_finsetSum _ fun μ _ => ?_)
  have h : Continuous fun l : E4 => restE 1 μ - (((κ + l) μ : ℝ) : ℂ) := by
    simp only [Pi.add_apply]
    fun_prop
  exact h.smul continuous_const

theorem lineWord_smul (c : Fin 4 → ℂ) (S : Fin 4 → Mat) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    lineWord (fun r => c r • S r) a u ρ = (∏ r, c r) * lineWord S a u ρ := by
  simp only [lineWord, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, Fin.prod_univ_four]
  ring

theorem measurable_word (k₁ k₃ : E4) (c : Fin 4 × Fin 4) (ν : Fin 4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    Measurable fun l : E4 => lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ := by
  have e : (fun l : E4 => lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) = fun l =>
      (∏ r, denFactor (segment k₁ k₃) c.1 c.2 r l) *
        lineWord (fun r => numFactor (segment k₁ k₃) ν c.1 c.2 r l) a u ρ := by
    funext l
    rw [← lineWord_smul]
    exact congrArg (lineWord · a u ρ) (funext fun r => dressed_eq _ _ _ _ _ _)
  rw [e]
  refine (Finset.measurable_fun_prod _ fun r _ => ?_).mul (Continuous.measurable ?_)
  · unfold denFactor
    split_ifs
    · exact measurable_const
    · exact (continuous_electronDen.measurable.comp (measurable_const_add _)).inv
  · have h : ∀ r, Continuous fun l => numFactor (segment k₁ k₃) ν c.1 c.2 r l := fun r => by
      unfold numFactor
      split_ifs <;>
        first
        | exact continuous_const
        | exact (continuous_const.mul (continuous_numE _)).mul continuous_const
    unfold lineWord
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    exact ((((((((h0.mul continuous_const).mul h1).mul continuous_const).mul h2).mul
      continuous_const).mul h3).mul continuous_const)).matrix_trace

/-! ### Integrability -/

/-- A pointwise bound under a Gaussian gives a bound of the integral. -/
theorem gauss_norm {s B : ℝ} {F : E4 → ℂ} {G : E4 → ℝ} (hF : Measurable F)
    (hle : ∀ᵐ l, ‖F l‖ ≤ G l) (hG : Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * G l) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * G l ≤ B) :
    Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) * F l) ∧
      ∫ l : E4, ‖(Real.exp (-(s * sqE l)) : ℂ) * F l‖ ≤ B := by
  have h := gauss_mono hF.norm (fun _ => norm_nonneg _) hle hG
  have e : (fun l : E4 => ‖(Real.exp (-(s * sqE l)) : ℂ) * F l‖) =
      fun l => Real.exp (-(s * sqE l)) * ‖F l‖ := by
    funext l
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hm : Measurable fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) * F l :=
    (Complex.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_sqE.const_mul s).neg).measurable).mul hF
  exact ⟨(integrable_norm_iff hm.aestronglyMeasurable).1 (e ▸ h.1), by rw [e]; exact h.2⟩

theorem gauss_add {s B B' : ℝ} {F G : E4 → ℝ}
    (hF : Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * F l) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * F l ≤ B)
    (hG : Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * G l) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * G l ≤ B') :
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * (F l + G l)) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * (F l + G l) ≤ B + B' := by
  simp only [mul_add]
  exact ⟨hF.1.add hG.1, by rw [integral_add hF.1 hG.1]; exact add_le_add hF.2 hG.2⟩

theorem gauss_const_mul {s B : ℝ} {F : E4 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * F l) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * F l ≤ B) :
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * (c * F l)) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * (c * F l) ≤ c * B := by
  simp only [mul_left_comm _ c]
  exact ⟨hF.1.const_mul c, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hF.2 hc⟩

/-- The square of the propagator under a Gaussian, uniformly in its momentum. -/
theorem gauss_propSize : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ k : E4,
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * propSize (k + l) ^ 2) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * propSize (k + l) ^ 2 ≤ C * (1 + 1 / s) := by
  obtain ⟨A, hA, h2⟩ := gauss_lineRoot (q := 2) (by norm_num)
  obtain ⟨B, hB, h4⟩ := gauss_lineRoot_four
  refine ⟨2 * (A + B), by positivity, fun s hs k => ?_⟩
  have h := gauss_const_mul zero_le_two (gauss_add (h2 s hs k) (h4 s hs k))
  have h' := gauss_mono (F := fun l => propSize (k + l) ^ 2)
    ((measurable_propSize.comp (measurable_const_add k)).pow_const 2) (fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun l => by
      unfold propSize
      nlinarith [sq_nonneg (lineRoot (k + l) - lineRoot (k + l) ^ 2)]) h
  refine ⟨h'.1, h'.2.trans ?_⟩
  have i1 : s ^ (((2 : ℕ) : ℝ) / 2 - 2) = 1 / s := by
    norm_num [Real.rpow_neg_one]
  have i2 : s ^ (-(3 / 8) : ℝ) ≤ 1 + 1 / s := by
    have hp : 0 < 1 / s := by positivity
    rcases le_total 1 s with h1 | h1
    · linarith [Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-(3 / 8) : ℝ) ≤ 0)]
    · have := Real.rpow_le_rpow_of_exponent_ge hs h1 (by norm_num : (-1 : ℝ) ≤ -(3 / 8))
      rw [Real.rpow_neg_one, ← one_div] at this
      linarith
  rw [i1]
  have hp : 0 < 1 / s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left i2 hB]

theorem gauss_innerSquare : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ k₁ k₃ : E4,
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * innerSquare k₁ k₃ l) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * innerSquare k₁ k₃ l ≤ C * (1 + 1 / s) := by
  obtain ⟨C, hC, h⟩ := gauss_propSize
  refine ⟨3 * C, by positivity, fun s hs k₁ k₃ => ?_⟩
  have := gauss_add (gauss_add (h s hs 0) (h s hs k₁)) (h s hs k₃)
  exact ⟨this.1, this.2.trans_eq (by ring)⟩

/-- Three points are avoided by almost every inner momentum. -/
theorem ae_generic (k₁ k₃ : E4) : ∀ᵐ l : E4, 0 + l ≠ 0 ∧ k₁ + l ≠ 0 ∧ k₃ + l ≠ 0 := by
  filter_upwards [ae_add_ne 0, ae_add_ne k₁, ae_add_ne k₃] with l a b c using ⟨a, b, c⟩

/-- The places that are not self-energies, with a constant independent of the momenta. -/
theorem span_integral : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 →
    ∀ c ∈ spans, ∀ a u ρ,
      Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) *
        ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) ∧
      ∫ l : E4, ‖(Real.exp (-(s * sqE l)) : ℂ) *
        ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ‖ ≤
          C * lineSize k₁ k₃ * (1 + 1 / s) := by
  obtain ⟨A, hA, hw⟩ := span_word_le
  obtain ⟨B, hB, hi⟩ := gauss_innerSquare
  refine ⟨36 * A * B, by positivity, fun s hs k₁ k₃ h₁ h₃ c hc a u ρ => ?_⟩
  have hp := propSize_mul_le_lineSize h₁ h₃
  have hp0 := mul_nonneg (propSize_nonneg k₁) (propSize_nonneg k₃)
  have h := gauss_norm (F := fun l => ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ)
    (Finset.measurable_fun_sum _ fun ν _ => measurable_word k₁ k₃ c ν a u ρ)
    ((ae_generic k₁ k₃).mono fun l hl => (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun ν _ =>
        hw k₁ k₃ l h₁ h₃ hl.1 hl.2.1 hl.2.2 c hc ν a u ρ).trans_eq (by
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc])))
    (gauss_const_mul (by positivity) (hi s hs k₁ k₃))
  refine ⟨h.1, h.2.trans ?_⟩
  have hs' : 0 < 1 / s := by positivity
  calc _ = 4 * A * B * (1 + 1 / s) * (propSize k₁ * propSize k₃) := by push_cast; ring
    _ ≤ 4 * A * B * (1 + 1 / s) * (9 * lineSize k₁ k₃) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

/-- A self-energy place at fixed momenta. -/
theorem self_integral (k₁ k₃ : E4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
    ∀ c ∈ ({(1, 1), (2, 2)} : Finset (Fin 4 × Fin 4)), ∀ a u ρ,
      Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) *
        ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ) ∧
      ∫ l : E4, ‖(Real.exp (-(s * sqE l)) : ℂ) *
        ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ‖ ≤
          C * (s ^ (-(3 / 2) : ℝ) + 1 / s) := by
  obtain ⟨A, hA, hw⟩ := self_word_le
  obtain ⟨B1, hB1, h1⟩ := gauss_lineRoot (q := 1) (by norm_num)
  obtain ⟨B2, hB2, h2⟩ := gauss_lineRoot (q := 2) (by norm_num)
  set Q := propSize k₁ ^ 2 * propSize k₃ + propSize k₁ * propSize k₃ ^ 2 with hQ
  have g1 := propSize_nonneg k₁
  have g3 := propSize_nonneg k₃
  refine ⟨4 * A * Q * (B1 + B2), by positivity, fun s hs c hc a u ρ => ?_⟩
  have key : ∃ k : E4, ∀ l ν, ‖lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ‖ ≤
      A * Q * propSize (k + l) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨k₁, fun l ν => ((hw k₁ k₃ l ν a u ρ).1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by rw [hQ]; linarith [mul_nonneg g1 (sq_nonneg (propSize k₃))])
          hA) (propSize_nonneg _))⟩
    · exact ⟨k₃, fun l ν => ((hw k₁ k₃ l ν a u ρ).2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by rw [hQ]; linarith [mul_nonneg (sq_nonneg (propSize k₁)) g3])
          hA) (propSize_nonneg _))⟩
  obtain ⟨k, hk⟩ := key
  have h := gauss_norm (F := fun l => ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ)
    (G := fun l => 4 * A * Q * (lineRoot (k + l) ^ 1 + lineRoot (k + l) ^ 2))
    (Finset.measurable_fun_sum _ fun ν _ => measurable_word k₁ k₃ c ν a u ρ)
    (Filter.Eventually.of_forall fun l => (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun ν _ => hk l ν).trans_eq (by
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, propSize]; push_cast; ring)))
    (gauss_const_mul (by positivity) (gauss_add (h1 s hs k) (h2 s hs k)))
  refine ⟨h.1, h.2.trans ?_⟩
  have i1 : s ^ (((2 : ℕ) : ℝ) / 2 - 2) = 1 / s := by norm_num [Real.rpow_neg_one]
  have i2 : s ^ (((1 : ℕ) : ℝ) / 2 - 2) = s ^ (-(3 / 2) : ℝ) := by norm_num
  rw [i1, i2, mul_assoc (4 * A * Q)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have p1 : 0 < 1 / s := by positivity
  have p2 : 0 < s ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hs _
  nlinarith

/-- **The integrand of the open line with an inner photon is integrable** in the momentum of that
photon, at every photon parameter and every place. -/
theorem integrable_chord {s : ℝ} (hs : 0 < s) {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0)
    {c : Fin 4 × Fin 4} (hc : c ∈ chords) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ := by
  rw [chords_eq] at hc
  obtain ⟨_, _, hS⟩ := self_integral k₁ k₃
  obtain ⟨_, _, hP⟩ := span_integral
  rcases Finset.mem_insert.1 hc with rfl | hc
  · exact (hS s hs (1, 1) (by simp) a u ρ).1
  rcases Finset.mem_insert.1 hc with rfl | hc
  · exact (hS s hs (2, 2) (by simp) a u ρ).1
  · exact (hP s hs k₁ k₃ h₁ h₃ c hc a u ρ).1

private theorem norm_quarter_le : ‖(4 * (Real.pi : ℂ) ^ 2)⁻¹‖ ≤ 1 := by
  have e : ‖(4 * (Real.pi : ℂ) ^ 2)‖ = 4 * Real.pi ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  rw [norm_inv, e]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])

theorem norm_quarter_mul (z : ℂ) : ‖(4 * (Real.pi : ℂ) ^ 2)⁻¹ * z‖ ≤ ‖z‖ := by
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) norm_quarter_le

/-- The places that are not self-energies, for all momenta and all photon parameters. -/
theorem chordLine_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 →
    ∀ c ∈ spans, ∀ a u ρ, ‖chordLine s c k₁ k₃ a u ρ‖ ≤ C * lineSize k₁ k₃ * (1 + 1 / s) := by
  obtain ⟨C, hC, h⟩ := span_integral
  exact ⟨C, hC, fun s hs k₁ k₃ h₁ h₃ c hc a u ρ => (norm_quarter_mul _).trans
    ((norm_integral_le_integral_norm _).trans (h s hs k₁ k₃ h₁ h₃ c hc a u ρ).2)⟩

end QED.FourLoop.OpenPhoton

end
