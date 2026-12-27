/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLineBound

/-!
# Group IV(d): the bounds of the projected open line

* `lineProj_bound`: the Pauli projection of the line on the shifted path has the size
  `1 / (‖a₀‖ ‖a₁‖ ‖a₂‖)` times the sum of the `1 / ‖a_j‖`;
* `lineLead_bound`: the same for its leading part;
* `lineProj_sub_lead`: their difference has one factor `min 1 (∑ 1 / ‖a_j‖)` more. The part of the
  projector without `γ⁰` has the trace of an odd number of gamma matrices in the leading order.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl (gammaE slashE numE castE restE)

namespace QED.FourLoop.InnerLight

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-! ### Words -/

theorem norm_lineWord_le (ν : Fin 4 → Fin 4) (X : Fin 3 → Spin) :
    ‖lineWord ν X‖ ≤ ‖X 0‖ * ‖X 1‖ * ‖X 2‖ := by
  have h0 := norm_mul_gammaE_mul_le (X 0) (X 1) (ν 1) le_rfl le_rfl
  have h1 := norm_mul_gammaE_mul_le _ (X 2) (ν 2) h0 le_rfl
  have e : lineWord ν X = gammaE (ν 0) * (X 0 * gammaE (ν 1) * X 1 * gammaE (ν 2) * X 2) *
      gammaE (ν 3) := by simp only [lineWord, Matrix.mul_assoc]
  rw [e]
  calc _ ≤ ‖gammaE (ν 0)‖ * ‖X 0 * gammaE (ν 1) * X 1 * gammaE (ν 2) * X 2‖ * ‖gammaE (ν 3)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖X 0‖ * ‖X 1‖ * ‖X 2‖) * 1 := by
        gcongr
        exacts [norm_gammaE_le _, norm_gammaE_le _]
    _ = _ := by ring

theorem norm_word_le (ν : Fin 4 → Fin 4) {X Y Z : Spin} {p q r : ℝ} (hX : ‖X‖ ≤ p) (hY : ‖Y‖ ≤ q)
    (hZ : ‖Z‖ ≤ r) : ‖lineWord ν ![X, Y, Z]‖ ≤ p * q * r := by
  have hp := (norm_nonneg X).trans hX
  have hq := (norm_nonneg Y).trans hY
  refine (norm_lineWord_le ν _).trans ?_
  change ‖X‖ * ‖Y‖ * ‖Z‖ ≤ _
  gcongr

/-- The difference of two words. -/
theorem norm_word_sub_le (ν : Fin 4 → Fin 4) {X Y Z X' Y' Z' : Spin} {p q r p' q' r' : ℝ}
    (hY : ‖Y‖ ≤ q) (hZ : ‖Z‖ ≤ r) (hX' : ‖X'‖ ≤ p) (hY' : ‖Y'‖ ≤ q)
    (dX : ‖X - X'‖ ≤ p') (dY : ‖Y - Y'‖ ≤ q') (dZ : ‖Z - Z'‖ ≤ r') :
    ‖lineWord ν ![X, Y, Z] - lineWord ν ![X', Y', Z']‖ ≤ p' * q * r + p * q' * r + p * q * r' := by
  have e : lineWord ν ![X, Y, Z] - lineWord ν ![X', Y', Z'] =
      lineWord ν ![X - X', Y, Z] + lineWord ν ![X', Y - Y', Z] + lineWord ν ![X', Y', Z - Z'] := by
    change _ * X * _ * Y * _ * Z * _ - _ * X' * _ * Y' * _ * Z' * _ =
      _ * (X - X') * _ * Y * _ * Z * _ + _ * X' * _ * (Y - Y') * _ * Z * _ +
        _ * X' * _ * Y' * _ * (Z - Z') * _
    simp only [mul_sub, sub_mul]
    abel
  rw [e]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_word_le ν dX hY hZ) (norm_word_le ν hX' dY hZ))
    (norm_word_le ν hX' hY' dZ)

theorem lineOne_eq (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (μ : Fin 4) : lineOne S ν μ =
    lineWord ν ![S 0 * gammaE μ * S 0, S 1, S 2] + lineWord ν ![S 0, S 1 * gammaE μ * S 1, S 2] +
      lineWord ν ![S 0, S 1, S 2 * gammaE μ * S 2] := by
  simp [lineOne, Fin.sum_univ_three, lineWord, Function.update]

theorem lineTwo_eq (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (μ κ : Fin 4) : lineTwo S ν μ κ =
    lineWord ν ![S 0 * gammaE μ * S 0 * gammaE κ * S 0, S 1, S 2] +
      lineWord ν ![S 0, S 1 * gammaE μ * S 1 * gammaE κ * S 1, S 2] +
      lineWord ν ![S 0, S 1, S 2 * gammaE μ * S 2 * gammaE κ * S 2] +
      (lineWord ν ![S 0 * gammaE μ * S 0, S 1 * gammaE κ * S 1, S 2] +
        lineWord ν ![S 0 * gammaE μ * S 0, S 1, S 2 * gammaE κ * S 2] +
        lineWord ν ![S 0, S 1 * gammaE μ * S 1, S 2 * gammaE κ * S 2]) := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  simp [lineTwo, Fin.sum_univ_three, lineWord, Function.update, h0, h1, h2]

/-- The size of the projected line without its constant. -/
noncomputable def lineSize (x : Fin 3 → ℝ) : ℝ := x 0 * x 1 * x 2 * ∑ j, x j

theorem norm_lineOne_le {S : Fin 3 → Spin} {x : Fin 3 → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : ∀ j, ‖S j‖ ≤ 64 * x j) (ν : Fin 4 → Fin 4) (μ : Fin 4) :
    ‖lineOne S ν μ‖ ≤ 2 ^ 25 * lineSize x := by
  have hD (j : Fin 3) : ‖S j * gammaE μ * S j‖ ≤ 64 * x j * (64 * x j) :=
    norm_mul_gammaE_mul_le _ _ μ (h j) (h j)
  rw [lineOne_eq]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_word_le ν (hD 0) (h 1) (h 2))
    (norm_word_le ν (h 0) (hD 1) (h 2))) (norm_word_le ν (h 0) (h 1) (hD 2))).trans ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rw [lineSize, Fin.sum_univ_three, ← sub_nonneg]
  ring_nf
  positivity

theorem norm_lineOne_sub_le {S S' : Fin 3 → Spin} {x : Fin 3 → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : ∀ j, ‖S j‖ ≤ 64 * x j) (h' : ∀ j, ‖S' j‖ ≤ 64 * x j)
    (hd : ∀ j, ‖S j - S' j‖ ≤ 512 * x j ^ 2) (ν : Fin 4 → Fin 4) (μ : Fin 4) :
    ‖lineOne S ν μ - lineOne S' ν μ‖ ≤ 2 ^ 28 * (lineSize x * ∑ j, x j) := by
  have hD (j : Fin 3) : ‖S j * gammaE μ * S j‖ ≤ 64 * x j * (64 * x j) :=
    norm_mul_gammaE_mul_le _ _ μ (h j) (h j)
  have hD' (j : Fin 3) : ‖S' j * gammaE μ * S' j‖ ≤ 64 * x j * (64 * x j) :=
    norm_mul_gammaE_mul_le _ _ μ (h' j) (h' j)
  have hE (j : Fin 3) : ‖S j * gammaE μ * S j - S' j * gammaE μ * S' j‖ ≤
      512 * x j ^ 2 * (64 * x j) + 64 * x j * (512 * x j ^ 2) := by
    have e : S j * gammaE μ * S j - S' j * gammaE μ * S' j =
        (S j - S' j) * gammaE μ * S j + S' j * gammaE μ * (S j - S' j) := by
      simp only [mul_sub, sub_mul]; abel
    rw [e]
    exact norm_add_le_of_le (norm_mul_gammaE_mul_le _ _ μ (hd j) (h j))
      (norm_mul_gammaE_mul_le _ _ μ (h' j) (hd j))
  have e : lineOne S ν μ - lineOne S' ν μ =
      (lineWord ν ![S 0 * gammaE μ * S 0, S 1, S 2] -
        lineWord ν ![S' 0 * gammaE μ * S' 0, S' 1, S' 2]) +
      (lineWord ν ![S 0, S 1 * gammaE μ * S 1, S 2] -
        lineWord ν ![S' 0, S' 1 * gammaE μ * S' 1, S' 2]) +
      (lineWord ν ![S 0, S 1, S 2 * gammaE μ * S 2] -
        lineWord ν ![S' 0, S' 1, S' 2 * gammaE μ * S' 2]) := by
    rw [lineOne_eq, lineOne_eq]; abel
  rw [e]
  refine (norm_add_le_of_le (norm_add_le_of_le
    (norm_word_sub_le ν (h 1) (h 2) (hD' 0) (h' 1) (hE 0) (hd 1) (hd 2))
    (norm_word_sub_le ν (hD 1) (h 2) (h' 0) (hD' 1) (hd 0) (hE 1) (hd 2)))
    (norm_word_sub_le ν (h 1) (hD 2) (h' 0) (h' 1) (hd 0) (hd 1) (hE 2))).trans ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rw [lineSize, Fin.sum_univ_three, ← sub_nonneg]
  ring_nf
  positivity

/-- Two spatial insertions, at soft momenta. -/
theorem norm_lineTwo_le {S : Fin 3 → Spin} {x : Fin 3 → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : ∀ j, LineSmall (S j) (x j)) (ν : Fin 4 → Fin 4) (k l : Fin 3) :
    ‖lineTwo S ν k.succ l.succ‖ ≤ 2 ^ 34 * lineSize x := by
  rw [lineTwo_eq]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_word_le ν ((h 0).two k l) (h 1).one (h 2).one)
    (norm_word_le ν (h 0).one ((h 1).two k l) (h 2).one))
    (norm_word_le ν (h 0).one (h 1).one ((h 2).two k l)))
    (norm_add_le_of_le (norm_add_le_of_le
      (norm_word_le ν ((h 0).any k.succ) ((h 1).space l) (h 2).one)
      (norm_word_le ν ((h 0).any k.succ) (h 1).one ((h 2).space l)))
      (norm_word_le ν (h 0).one ((h 1).any k.succ) ((h 2).space l)))).trans ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rw [lineSize, Fin.sum_univ_three, ← sub_nonneg]
  ring_nf
  positivity

/-- Two spatial insertions, at large momenta. -/
theorem norm_lineTwo_le' {S : Fin 3 → Spin} {x : Fin 3 → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : ∀ j, LineSmall (S j) (x j)) (ν : Fin 4 → Fin 4) (k l : Fin 3) :
    ‖lineTwo S ν k.succ l.succ‖ ≤ 2 ^ 34 * (lineSize x * ∑ j, x j) := by
  rw [lineTwo_eq]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_word_le ν ((h 0).two' k l) (h 1).one (h 2).one)
    (norm_word_le ν (h 0).one ((h 1).two' k l) (h 2).one))
    (norm_word_le ν (h 0).one (h 1).one ((h 2).two' k l)))
    (norm_add_le_of_le (norm_add_le_of_le
      (norm_word_le ν ((h 0).any k.succ) ((h 1).any l.succ) (h 2).one)
      (norm_word_le ν ((h 0).any k.succ) (h 1).one ((h 2).any l.succ)))
      (norm_word_le ν (h 0).one ((h 1).any k.succ) ((h 2).any l.succ)))).trans ?_
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rw [lineSize, Fin.sum_univ_three, ← sub_nonneg]
  ring_nf
  positivity

/-! ### Odd words -/

/-- The chirality matrix. -/
def chiral : Spin := diagonal ![1, 1, -1, -1]

/-- `X` commutes with the chirality up to the sign `s`. -/
def Flip (s : ℂ) (X : Spin) : Prop := X * chiral = s • (chiral * X)

theorem Flip.mul {s t : ℂ} {X Y : Spin} (hX : Flip s X) (hY : Flip t Y) : Flip (s * t) (X * Y) := by
  unfold Flip at *
  rw [Matrix.mul_assoc, hY, Matrix.mul_smul, ← Matrix.mul_assoc, hX, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc, mul_comm]

theorem flip_gammaE (μ : Fin 4) : Flip (-1) (gammaE μ) := by
  unfold Flip
  ext i j
  rw [chiral, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gammaE, Dirac.gamma]

theorem flip_leadS (a : Fin 4 → ℝ) : Flip (-1) (leadS a) := by
  have h (μ : Fin 4) : gammaE μ * chiral = -(chiral * gammaE μ) := by
    simpa [Flip] using flip_gammaE μ
  unfold Flip
  rw [leadS, slashE]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, h, smul_neg,
    Finset.sum_neg_distrib, neg_smul, one_smul]

theorem trace_eq_zero_of_flip {X : Spin} (h : Flip (-1) X) : trace X = 0 := by
  have hc : chiral * chiral = 1 := by
    rw [chiral, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp
  have h1 : trace X = -trace X := by
    calc trace X = trace (X * chiral * chiral) := by rw [Matrix.mul_assoc, hc, Matrix.mul_one]
      _ = -trace (chiral * X * chiral) := by rw [h]; simp
      _ = -trace X := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hc, Matrix.one_mul]
  exact self_eq_neg.1 h1

theorem flip_lineWord (ν : Fin 4 → Fin 4) {X Y Z : Spin} (hX : Flip (-1) X) (hY : Flip (-1) Y)
    (hZ : Flip (-1) Z) : Flip (-1) (lineWord ν ![X, Y, Z]) := by
  have h := (((((((flip_gammaE (ν 0)).mul hX).mul (flip_gammaE (ν 1))).mul hY).mul
    (flip_gammaE (ν 2))).mul hZ).mul (flip_gammaE (ν 3)))
  norm_num at h
  exact h

theorem trace_lineOne_lead (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) (μ : Fin 4) :
    trace (lineOne (fun j => leadS (a j)) ν μ) = 0 := by
  have h (j : Fin 3) := flip_leadS (a j)
  have h2 (j : Fin 3) : Flip (-1) (leadS (a j) * gammaE μ * leadS (a j)) := by
    have := ((h j).mul (flip_gammaE μ)).mul (h j)
    norm_num at this
    exact this
  rw [lineOne_eq, trace_add, trace_add,
    trace_eq_zero_of_flip (flip_lineWord ν (h2 0) (h 1) (h 2)),
    trace_eq_zero_of_flip (flip_lineWord ν (h 0) (h2 1) (h 2)),
    trace_eq_zero_of_flip (flip_lineWord ν (h 0) (h 1) (h2 2))]
  simp

/-! ### The bounds -/

theorem norm_trace_mul_le {X Y : Spin} {p q : ℝ} (hX : ‖X‖ ≤ p) (hY : ‖Y‖ ≤ q) :
    ‖trace (X * Y)‖ ≤ 4 * (p * q) := by
  have hp := (norm_nonneg X).trans hX
  refine (norm_trace_le _).trans ?_
  gcongr
  exact (norm_mul_le _ _).trans (by gcongr)

/-- The part of the projection with two insertions. -/
noncomputable def pairPart (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) : ℂ :=
  ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k,
    trace (rest * gammaE k.succ * gammaE l.succ * lineTwo S ν k.succ l.succ)

theorem norm_pairPart_le {S : Fin 3 → Spin} {ν : Fin 4 → Fin 4} {t : ℝ}
    (h : ∀ k l : Fin 3, ‖lineTwo S ν k.succ l.succ‖ ≤ t) : ‖pairPart S ν‖ ≤ 48 * t := by
  have hw (k l : Fin 3) : ‖rest * gammaE k.succ * gammaE l.succ‖ ≤ 2 := by
    calc _ ≤ ‖rest‖ * ‖gammaE k.succ‖ * ‖gammaE l.succ‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * 1 * 1 := by
          gcongr
          exacts [norm_rest_le, norm_gammaE_le _, norm_gammaE_le _]
      _ = 2 := by norm_num
  calc _ ≤ ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, 4 * (2 * t) :=
        norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l _ =>
          norm_trace_mul_le (hw k l) (h k l)
    _ = _ := by simp; ring

theorem lineProj_eq (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) : lineProj z ν =
    trace (lineOne (fun j => electron (z j)) ν 0) * (-I / 4) +
      (1 / 4 * trace (gammaE 0 * lineOne (fun j => electron (z j)) ν 0) -
        1 / 12 * ∑ k : Fin 3, trace (gammaE k.succ * lineOne (fun j => electron (z j)) ν k.succ)) -
      1 / 12 * pairPart (fun j => electron (z j)) ν := by
  have h : trace ((1 + Dirac.gamma 0) * lineOne (fun j => electron (z j)) ν 0) * (-I / 4) =
      trace (lineOne (fun j => electron (z j)) ν 0) * (-I / 4) +
        1 / 4 * trace (gammaE 0 * lineOne (fun j => electron (z j)) ν 0) := by
    rw [add_mul, one_mul, trace_add, gamma_zero_eq, Matrix.smul_mul, trace_smul, smul_eq_mul]
    linear_combination (-(1 / 4) * trace (gammaE 0 * lineOne (fun j => electron (z j)) ν 0)) *
      I_mul_I
  change trace ((1 + Dirac.gamma 0) * lineOne (fun j => electron (z j)) ν 0) * (-I / 4) -
    1 / 12 * _ - 1 / 12 * pairPart (fun j => electron (z j)) ν = _
  rw [h]
  ring

/-- The projection with one insertion. -/
theorem norm_onePart_le {E : Fin 4 → Spin} {e : ℝ} (h : ∀ μ, ‖E μ‖ ≤ e) :
    ‖1 / 4 * trace (gammaE 0 * E 0) - 1 / 12 * ∑ k : Fin 3, trace (gammaE k.succ * E k.succ)‖ ≤
      2 * e := by
  have h1 (μ : Fin 4) : ‖trace (gammaE μ * E μ)‖ ≤ 4 * (1 * e) :=
    norm_trace_mul_le (norm_gammaE_le μ) (h μ)
  have h2 : ‖∑ k : Fin 3, trace (gammaE k.succ * E k.succ)‖ ≤ 3 * (4 * (1 * e)) :=
    (norm_sum_le_of_le _ fun k _ => h1 (Fin.succ k)).trans_eq (by simp)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  norm_num
  linarith [h1 0]

theorem lineSize_inv (a : Fin 3 → Fin 4 → ℝ) : lineSize (fun j => ‖a j‖⁻¹) =
    (‖a 0‖ * ‖a 1‖ * ‖a 2‖)⁻¹ * ∑ j, ‖a j‖⁻¹ := by
  simp only [lineSize, mul_inv]

theorem small_line {a : Fin 3 → Fin 4 → ℝ} (ha : ∀ j, a j ≠ 0) (j : Fin 3) :
    LineSmall (electron (path (a j))) ‖a j‖⁻¹ := small_electron (ha j)

/-- **The projected line.** -/
theorem lineProj_bound : ∃ C : ℝ, ∀ a : Fin 3 → Fin 4 → ℝ, (∀ j, a j ≠ 0) → ∀ ν,
    ‖lineProj (fun j => path (a j)) ν‖ ≤ C * ((‖a 0‖ * ‖a 1‖ * ‖a 2‖)⁻¹ * ∑ j, ‖a j‖⁻¹) := by
  refine ⟨2 ^ 37, fun a ha ν => ?_⟩
  rw [← lineSize_inv, lineProj_eq]
  have hx : ∀ j, 0 ≤ ‖a j‖⁻¹ := fun j => by positivity
  have h1 := norm_lineOne_le hx (fun j => (small_line ha j).one) ν
  have h2 := norm_pairPart_le (norm_lineTwo_le hx (small_line ha) ν)
  have hs : 0 ≤ lineSize fun j => ‖a j‖⁻¹ := by unfold lineSize; positivity
  refine (norm_sub_le_of_le (norm_add_le_of_le (r₁ := 2 ^ 25 * lineSize fun j => ‖a j‖⁻¹) ?_
    (norm_onePart_le h1)) (r₂ := 2 ^ 36 * lineSize fun j => ‖a j‖⁻¹) ?_).trans ?_
  · rw [norm_mul]
    have := (norm_trace_le (lineOne (fun j => electron (path (a j))) ν 0))
    norm_num
    linarith [h1 0]
  · rw [norm_mul]
    norm_num
    linarith
  · linarith

/-- The leading part has the same size. -/
theorem lineLead_bound : ∃ C : ℝ, ∀ a : Fin 3 → Fin 4 → ℝ, (∀ j, a j ≠ 0) → ∀ ν,
    ‖1 / 4 * lineLead a ν 0 - 1 / 12 * ∑ l : Fin 3, lineLead a ν l.succ‖ ≤
      C * ((‖a 0‖ * ‖a 1‖ * ‖a 2‖)⁻¹ * ∑ j, ‖a j‖⁻¹) := by
  refine ⟨2 ^ 26, fun a ha ν => ?_⟩
  rw [← lineSize_inv]
  have hx : ∀ j, 0 ≤ ‖a j‖⁻¹ := fun j => by positivity
  refine (norm_onePart_le (norm_lineOne_le hx (fun j => norm_leadS_le (ha j)) ν)).trans ?_
  linarith

/-- **The projected line without its leading part.** -/
theorem lineProj_sub_lead : ∃ C : ℝ, ∀ a : Fin 3 → Fin 4 → ℝ, (∀ j, a j ≠ 0) → ∀ ν,
    ‖lineProj (fun j => path (a j)) ν -
        (1 / 4 * lineLead a ν 0 - 1 / 12 * ∑ l : Fin 3, lineLead a ν l.succ)‖ ≤
      C * ((‖a 0‖ * ‖a 1‖ * ‖a 2‖)⁻¹ * ∑ j, ‖a j‖⁻¹) * min 1 (∑ j, ‖a j‖⁻¹) := by
  obtain ⟨C₁, h₁⟩ := lineProj_bound
  obtain ⟨C₂, h₂⟩ := lineLead_bound
  refine ⟨max (C₁ + C₂) (2 ^ 37), fun a ha ν => ?_⟩
  have hs : 0 ≤ (‖a 0‖ * ‖a 1‖ * ‖a 2‖)⁻¹ * ∑ j, ‖a j‖⁻¹ := by positivity
  have hσ : 0 ≤ ∑ j, ‖a j‖⁻¹ := by positivity
  rcases min_cases (1 : ℝ) (∑ j, ‖a j‖⁻¹) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · rw [mul_one]
    refine ((norm_sub_le_of_le (h₁ a ha ν) (h₂ a ha ν)).trans_eq (add_mul _ _ _).symm).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hs hσ))
    rw [← lineSize_inv, lineProj_eq]
    have hx : ∀ j, 0 ≤ ‖a j‖⁻¹ := fun j => by positivity
    have h1 := norm_lineOne_sub_le hx (fun j => (small_line ha j).one)
      (fun j => norm_leadS_le (ha j)) (fun j => norm_electron_sub_le (ha j)) ν
    have h2 := norm_pairPart_le (norm_lineTwo_le' hx (small_line ha) ν)
    set E := lineOne (fun j => electron (path (a j))) ν with hE
    set F := lineOne (fun j => leadS (a j)) ν with hF
    set s := (lineSize fun j => ‖a j‖⁻¹) * ∑ j, ‖a j‖⁻¹ with hs'
    have hs0 : 0 ≤ s := by rw [hs', lineSize_inv]; positivity
    have h0 : trace (F 0) = 0 := trace_lineOne_lead a ν 0
    have e : trace (E 0) * (-I / 4) + (1 / 4 * trace (gammaE 0 * E 0) -
        1 / 12 * ∑ k : Fin 3, trace (gammaE k.succ * E k.succ)) -
        1 / 12 * pairPart (fun j => electron (path (a j))) ν -
        (1 / 4 * lineLead a ν 0 - 1 / 12 * ∑ l : Fin 3, lineLead a ν l.succ) =
        trace (E 0 - F 0) * (-I / 4) + (1 / 4 * trace (gammaE 0 * (E 0 - F 0)) -
          1 / 12 * ∑ k : Fin 3, trace (gammaE k.succ * (E k.succ - F k.succ))) -
          1 / 12 * pairPart (fun j => electron (path (a j))) ν := by
      have hl (μ : Fin 4) : lineLead a ν μ = trace (gammaE μ * F μ) := rfl
      simp only [hl, mul_sub, trace_sub, Finset.sum_sub_distrib, h0]
      ring
    rw [e]
    refine (norm_sub_le_of_le (norm_add_le_of_le (r₁ := 2 ^ 28 * s) ?_
      (norm_onePart_le (E := fun μ => E μ - F μ) h1)) (r₂ := 2 ^ 36 * s) ?_).trans ?_
    · rw [norm_mul]
      have := norm_trace_le (E 0 - F 0)
      rw [trace_sub] at this ⊢
      norm_num
      linarith [h1 0]
    · rw [norm_mul]
      norm_num
      linarith
    · linarith

end QED.FourLoop.InnerLight

end
