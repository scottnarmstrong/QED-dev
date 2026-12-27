/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerBoxPlain
public import QED.FourLoop.SetFour.InnerRegulators

/-!
# Group IV(d): the integrand at a positive photon mass

The momenta are `constPath κ a`: the energies of the real momenta `a` are moved by `-i κ`. The
shifts are admissible (`Adm`) if `0 ≤ κ j ≤ 1 / 2` and if the shift of each photon energy is small
against the photon mass and the spatial photon momentum.

* `kernelReg_plain`: the bound of the integrand by the function `plain` and by bounds of the three
  electron propagators;
* `electron_const`, `electron_path`: the bounds of the electron propagators for shifts with a
  positive lower bound and on the shifted path;
* `differentiableAt_kernelReg`, `measurable_kernelReg`: the integrand as a function of the complex
  momenta.

The bounds depend on the regulators. They count powers only and do not use that the
light-by-light tensor vanishes with a photon momentum.
-/

public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl (gammaE slashE numE castE restE)

namespace QED.FourLoop.InnerLight

/-! ### Admissible shifts -/

/-- The real momenta of the four photons. -/
@[expose] def realPhoton (a : Fin 3 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![a 0, a 1 - a 0, a 2 - a 1, -a 2]

/-- The shifts of the energies of the four photons. -/
@[expose] def photonShift (κ : Fin 3 → ℝ) : Fin 4 → ℝ := ![κ 0, κ 1 - κ 0, κ 2 - κ 1, -κ 2]

/-- The admissible shifts of the energies at the photon mass `μ`. -/
structure Adm (μ : ℝ) (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ κ j
  le_half : ∀ j, κ j ≤ 1 / 2
  photon_sq : ∀ j, photonShift κ j ^ 2 ≤ μ ^ 2 / 4 + 1 / 4 * ∑ l : Fin 3, realPhoton a j l.succ ^ 2

theorem photon_zero (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    photon (constPath κ a) j 0 = realPhoton a j 0 - I * photonShift κ j := by
  fin_cases j <;> simp [photon, constPath, realPhoton, photonShift] <;> ring

theorem photon_succ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ) (j : Fin 4) (l : Fin 3) :
    photon (constPath κ a) j l.succ = realPhoton a j l.succ := by
  fin_cases j <;> simp [photon, constPath, realPhoton]

theorem Adm.wide {μ : ℝ} {κ : Fin 3 → ℝ} {a : Fin 3 → Fin 4 → ℝ} (h : Adm μ κ a) :
    Wide (photon (constPath κ a)) := by
  have h0 := h.nonneg 0
  have h1 := h.nonneg 1
  have h2 := h.nonneg 2
  have g0 := h.le_half 0
  have g1 := h.le_half 1
  have g2 := h.le_half 2
  refine ⟨by simp [photon, Fin.sum_univ_four], fun j l => by simp [photon_succ], fun j => ?_,
    fun i j hij => ?_⟩
  · rw [photon_zero, abs_le]
    fin_cases j <;> simp [photonShift] <;> constructor <;> linarith
  · rw [photon_zero, photon_zero, abs_le]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [photonShift]; constructor <;> linarith)

/-! ### Photons -/

theorem sum_sq_ge (v : Fin 4 → ℝ) : ‖v‖ ^ 2 ≤ ∑ μ, v μ ^ 2 := by
  obtain ⟨μ, hμ⟩ := Finite.exists_max fun μ => ‖v μ‖
  have h : ‖v‖ ≤ ‖v μ‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hμ
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun μ => v μ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)

private theorem sqC_shift (v : Fin 4 → ℝ) (p : ℝ) {w : Fin 4 → ℂ} (h0 : w 0 = v 0 - I * p)
    (hs : ∀ l : Fin 3, w l.succ = v l.succ) :
    (sqC w).re = ∑ μ, v μ ^ 2 - p ^ 2 ∧ (sqC w).im = -(2 * v 0 * p) := by
  have e : sqC w = ((∑ μ, v μ ^ 2 - p ^ 2 : ℝ) : ℂ) + ((-(2 * v 0 * p) : ℝ) : ℂ) * I := by
    rw [sqC, Fin.sum_univ_succ, h0, Fin.sum_univ_succ (fun μ => v μ ^ 2)]
    simp only [hs]
    push_cast
    linear_combination (p : ℂ) ^ 2 * I_sq
  rw [e]
  constructor <;> simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul,
    I_re, I_im] <;> ring

/-- The real part of a photon denominator. -/
theorem Adm.photon_re {μ : ℝ} {κ : Fin 3 → ℝ} {a : Fin 3 → Fin 4 → ℝ} (h : Adm μ κ a)
    {s : ℝ} (hs : μ ^ 2 ≤ s ^ 2) (j : Fin 4) :
    3 / 4 * (μ ^ 2 + ‖realPhoton a j‖ ^ 2) ≤
      (sqC (photon (constPath κ a) j) + (s : ℂ) ^ 2).re := by
  have e := (sqC_shift _ _ (photon_zero κ a j) (photon_succ κ a j)).1
  have h1 := h.photon_sq j
  have h2 := sum_sq_ge (realPhoton a j)
  rw [Fin.sum_univ_succ] at h2 e
  have e2 : ((s : ℂ) ^ 2).re = s ^ 2 := by rw [← ofReal_pow, ofReal_re]
  rw [add_re, e, e2]
  nlinarith [sq_nonneg (realPhoton a j 0), sq_nonneg μ]

private theorem inv_bound {c x R : ℝ} {D : ℂ} (hc : 0 < c) (hx : 0 ≤ x) (hR : c * (1 + x) ^ 2 ≤ R)
    (h : R ≤ ‖D‖) : ‖D⁻¹‖ ≤ c⁻¹ * ((1 + x) ^ 2)⁻¹ := by
  rw [norm_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) (hR.trans h)

/-- The bound of the regulated photon propagators. -/
theorem photonReg_plain {μ Λ : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ a, Adm μ κ a → ∀ j,
      ‖photonReg μ Λ (sqC (photon (constPath κ a) j))‖ ≤ C * ((1 + ‖realPhoton a j‖) ^ 4)⁻¹ := by
  set c : ℝ := 3 / 8 * min 1 (μ ^ 2) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨(Λ ^ 2 - μ ^ 2) * (c⁻¹ * c⁻¹), ?_, fun κ a h j => ?_⟩
  · have := pow_le_pow_left₀ hμ.le hΛ 2
    exact mul_nonneg (by linarith) (by positivity)
  set x := ‖realPhoton a j‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have low : c * (1 + x) ^ 2 ≤ 3 / 4 * (μ ^ 2 + x ^ 2) := by
    have m1 := min_le_left 1 (μ ^ 2)
    have m2 := min_le_right 1 (μ ^ 2)
    have m0 : 0 < min 1 (μ ^ 2) := by positivity
    rw [hc]
    nlinarith [sq_nonneg (1 - x), mul_nonneg m0.le (sq_nonneg (1 - x)),
      mul_le_mul_of_nonneg_right m1 (sq_nonneg x)]
  have hΛ2 : μ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hμ.le hΛ 2
  have d1 := (h.photon_re le_rfl j).trans (re_le_norm _)
  have d2 := (h.photon_re hΛ2 j).trans (re_le_norm _)
  have p3 : 0 < 3 / 4 * (μ ^ 2 + x ^ 2) := by positivity
  have n1 := norm_pos_iff.1 (p3.trans_le d1)
  have n2 := norm_pos_iff.1 (p3.trans_le d2)
  have e : photonReg μ Λ (sqC (photon (constPath κ a) j)) = ((Λ ^ 2 - μ ^ 2 : ℝ) : ℂ) *
      ((sqC (photon (constPath κ a) j) + (μ : ℂ) ^ 2)⁻¹ *
        (sqC (photon (constPath κ a) j) + (Λ : ℂ) ^ 2)⁻¹) := by
    rw [photonReg]
    field_simp
    push_cast
    ring
  rw [e, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ Λ ^ 2 - μ ^ 2),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine (mul_le_mul (inv_bound hc0 hx0 low d1) (inv_bound hc0 hx0 low d2) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [show (1 + x) ^ 4 = (1 + x) ^ 2 * (1 + x) ^ 2 by ring,
    mul_inv ((1 + x) ^ 2) ((1 + x) ^ 2)]
  generalize ((1 + x) ^ 2)⁻¹ = y
  ring

/-! ### Electrons -/

/-- The electron denominator with the energy moved by `-i κ`. -/
theorem electronDen_shift (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) :
    (sqC (constPath κ a j) + 2 * I * constPath κ a j 0).re =
      ∑ μ, a j μ ^ 2 + κ j * (2 - κ j) ∧
    (sqC (constPath κ a j) + 2 * I * constPath κ a j 0).im = 2 * a j 0 * (1 - κ j) := by
  have h0 : constPath κ a j 0 = a j 0 - I * κ j := by simp [constPath]
  have e := sqC_shift (a j) (κ j) h0 (fun l => by simp [constPath])
  rw [add_re, add_im, e.1, e.2, h0]
  constructor <;> simp <;> ring

theorem electronDen_ne {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (h0 : 0 < κ j)
    (h1 : κ j ≤ 1 / 2) : sqC (constPath κ a j) + 2 * I * constPath κ a j 0 ≠ 0 := by
  intro e
  have h := (electronDen_shift κ a j).1
  rw [e, zero_re] at h
  have : 0 ≤ ∑ μ, a j μ ^ 2 := Finset.sum_nonneg fun μ _ => sq_nonneg _
  nlinarith

section Norms

open scoped Matrix.Norms.Operator

private theorem electron_num {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (h0 : 0 ≤ κ j)
    (h1 : κ j ≤ 1 / 2) : ‖numE 1 (restE 1 - constPath κ a j)‖ ≤ 7 * (1 + ‖a j‖) := by
  have h : ‖restE 1 - constPath κ a j‖ ≤ 3 / 2 + ‖a j‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
    refine Fin.cases ?_ (fun l => ?_) μ
    · have e : (restE 1 - constPath κ a j) 0 = -((a j 0 : ℝ) : ℂ) + ((κ j - 1 : ℝ) : ℂ) * I := by
        simp [constPath, restE]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_real, norm_mul, norm_I, norm_real, mul_one, Real.norm_eq_abs (κ j - 1),
        abs_of_nonpos (by linarith)]
      have := norm_le_pi_norm (a j) 0
      linarith
    · have e : (restE 1 - constPath κ a j) l.succ = -((a j l.succ : ℝ) : ℂ) := by
        simp only [Pi.sub_apply, constPath, Fin.cons_succ]
        fin_cases l <;> simp [restE]
      rw [e, norm_neg, norm_real]
      have := norm_le_pi_norm (a j) l.succ
      linarith
  have := norm_nonneg (a j)
  linarith [numE_norm_le (restE 1 - constPath κ a j)]

/-- A lower bound of the denominator bounds the propagator. -/
private theorem electron_of_den {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (h0 : 0 ≤ κ j)
    (h1 : κ j ≤ 1 / 2) {H : ℝ} (hH : 0 < H) (h : (1 + ‖a j‖) ^ 2 ≤ H *
      ‖sqC (constPath κ a j) + 2 * I * constPath κ a j 0‖) :
    ‖electron (constPath κ a j)‖ ≤ 7 * H * (1 + ‖a j‖)⁻¹ := by
  have hp : 0 < 1 + ‖a j‖ := by positivity
  rw [electron, norm_smul, norm_inv]
  set D := ‖sqC (constPath κ a j) + 2 * I * constPath κ a j 0‖ with hD
  have hD0 : 0 < D := by
    by_contra hn
    have : H * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH.le (not_lt.1 hn)
    nlinarith [pow_pos hp 2]
  have hi : D⁻¹ ≤ H * ((1 + ‖a j‖) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hD0]
    linarith
  refine (mul_le_mul hi (electron_num a h0 h1) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

/-- The propagator for a shift with the lower bound `m`. -/
theorem electron_const {κ : Fin 3 → ℝ} (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} {m : ℝ} (hm : 0 < m)
    (h0 : m ≤ κ j) (h1 : κ j ≤ 1 / 2) :
    ‖electron (constPath κ a j)‖ ≤ 7 * (2 / m) * (1 + ‖a j‖)⁻¹ := by
  refine electron_of_den a (hm.le.trans h0) h1 (by positivity) ?_
  have h := (electronDen_shift κ a j).1
  have h2 := re_le_norm (sqC (constPath κ a j) + 2 * I * constPath κ a j 0)
  have h3 := sum_sq_ge (a j)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have h4 : ‖a j‖ ^ 2 + m ≤ ‖sqC (constPath κ a j) + 2 * I * constPath κ a j 0‖ := by
    nlinarith
  nlinarith [sq_nonneg (1 - ‖a j‖), sq_nonneg ‖a j‖, mul_nonneg hm.le (sq_nonneg (1 - ‖a j‖)),
    mul_nonneg (sub_nonneg.2 (h0.trans (h1.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))))
      (sq_nonneg ‖a j‖)]

/-- The shifts on the path of the integral. -/
@[expose] noncomputable def pathShift (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) : ℝ :=
  spaceNorm (a j) / (2 * (1 + spaceNorm (a j)))

theorem path_eq (a : Fin 3 → Fin 4 → ℝ) :
    (fun j => path (a j)) = constPath (pathShift a) a := rfl

theorem pathShift_nonneg (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) : 0 ≤ pathShift a j := by
  have := spaceNorm_nonneg (a j)
  unfold pathShift; positivity

theorem pathShift_le (a : Fin 3 → Fin 4 → ℝ) (j : Fin 3) : pathShift a j ≤ 1 / 2 := by
  have := spaceNorm_nonneg (a j)
  rw [pathShift, div_le_iff₀ (by positivity)]
  linarith

/-- The propagator on the shifted path. -/
theorem electron_path (a : Fin 3 → Fin 4 → ℝ) {j : Fin 3} (ha : a j ≠ 0) :
    ‖electron (path (a j))‖ ≤ 7 * (16 * (1 + ‖a j‖⁻¹)) * (1 + ‖a j‖)⁻¹ := by
  have hx : 0 < ‖a j‖ := norm_pos_iff.2 ha
  have k0 := pathShift_nonneg a j
  have k1 := pathShift_le a j
  refine electron_of_den (κ := pathShift a) a k0 k1 (by positivity) ?_
  obtain ⟨hr, hi⟩ := electronDen_shift (pathShift a) a j
  set D := sqC (constPath (pathShift a) a j) + 2 * I * constPath (pathShift a) a j 0
  have h2 := (le_abs_self _).trans (abs_re_le_norm D)
  have h3 := abs_im_le_norm D
  have h4 := sum_sq_ge (a j)
  have h5 : |a j 0| ≤ |D.im| := by
    rw [hi, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - pathShift a j),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (a j 0)]
  set r := spaceNorm (a j) with hrr
  have r0 : 0 ≤ r := spaceNorm_nonneg _
  have hsp (l : Fin 3) : |a j l.succ| ≤ r := by
    rw [hrr, spaceNorm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l : Fin 3 => a j l.succ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ l))
  -- the denominator is at least `‖a‖ (1 + ‖a‖) / 16`
  have key : ‖a j‖ * (1 + ‖a j‖) ≤ 16 * ‖D‖ := by
    have h6 : ‖a j‖ ^ 2 + pathShift a j ≤ ‖D‖ := by nlinarith
    rcases le_total 1 ‖a j‖ with h | h
    · nlinarith
    · have h7 : ‖a j‖ ≤ 8 * ‖D‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
        refine Fin.cases ?_ (fun l => ?_) μ
        · rw [Real.norm_eq_abs]
          linarith [norm_nonneg D]
        · have hr2 : r ≤ 2 := by
            rw [hrr, spaceNorm, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
            have b (μ : Fin 4) : a j μ ^ 2 ≤ 1 := by
              have := (norm_le_pi_norm (a j) μ).trans h
              rw [Real.norm_eq_abs] at this
              rw [← sq_abs]
              exact pow_le_one₀ (abs_nonneg _) this
            linarith [b (Fin.succ 0), b (Fin.succ 1), b (Fin.succ 2)]
          have hk : r / 6 ≤ pathShift a j := by
            rw [pathShift, ← hrr, div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          rw [Real.norm_eq_abs]
          nlinarith [hsp l, sq_nonneg ‖a j‖]
      nlinarith
  have e : 16 * (1 + ‖a j‖⁻¹) * ‖D‖ = (1 + ‖a j‖) * ‖a j‖⁻¹ * (16 * ‖D‖) := by
    field_simp
    ring
  rw [e]
  calc (1 + ‖a j‖) ^ 2 = (1 + ‖a j‖) * ‖a j‖⁻¹ * (‖a j‖ * (1 + ‖a j‖)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-! ### The open line -/

private theorem lineWord_norm (ν : Fin 4 → Fin 4) {X : Fin 3 → Spin} {b : Fin 3 → ℝ}
    (h : ∀ j, ‖X j‖ ≤ b j) : ‖lineWord ν X‖ ≤ b 0 * b 1 * b 2 := by
  have g := gammaE_norm_le
  have b0 (j) : 0 ≤ b j := (norm_nonneg _).trans (h j)
  have step {A : Spin} {c d : ℝ} {B : Spin} (hc : 0 ≤ c) (hA : ‖A‖ ≤ c) (hB : ‖B‖ ≤ d) :
      ‖A * B‖ ≤ c * d := (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) hc)
  have h1 := step zero_le_one (g (ν 0)) (h 0)
  have h2 := step (by simpa using b0 0) (step (by simpa using b0 0) h1 (g (ν 1))) (h 1)
  have h3 := step (by have := b0 0; have := b0 1; positivity)
    (step (by have := b0 0; have := b0 1; positivity) h2 (g (ν 2))) (h 2)
  have h4 := step (by have := b0 0; have := b0 1; have := b0 2; positivity) h3 (g (ν 3))
  exact h4.trans_eq (by ring)

/-- The projected line, for propagators with one, two or three factors bounded by `b`. -/
private theorem lineProj_norm (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) {b : Fin 3 → ℝ}
    (h1 : ∀ j, ‖electron (z j)‖ ≤ b j) (h2 : ∀ j, ‖electron (z j)‖ ^ 2 ≤ b j)
    (h3 : ∀ j, ‖electron (z j)‖ ^ 3 ≤ b j) : ‖lineProj z ν‖ ≤ 40 * (b 0 * b 1 * b 2) := by
  have g := gammaE_norm_le
  set S := fun j => electron (z j) with hS
  set B := b 0 * b 1 * b 2 with hB
  have s2 (j : Fin 3) (μ : Fin 4) : ‖S j * gammaE μ * S j‖ ≤ b j := by
    refine le_trans ?_ (h2 j)
    refine (norm_mul_le _ _).trans ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (g μ))
  have s3 (j : Fin 3) (μ κ : Fin 4) : ‖S j * gammaE μ * S j * gammaE κ * S j‖ ≤ b j := by
    refine le_trans ?_ (h3 j)
    refine (norm_mul_le _ _).trans ?_
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (g κ))).trans ?_
    refine (norm_mul_le _ _).trans ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (g μ))
  have one (μ : Fin 4) : ‖lineOne S ν μ‖ ≤ 3 * B := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B) fun j _ => ?_).trans_eq
      (by simp))
    refine lineWord_norm ν fun i => ?_
    simp only [Function.update_apply]
    split_ifs with e
    · subst e; exact s2 i μ
    · exact h1 i
  have two (μ κ : Fin 4) : ‖lineTwo S ν μ κ‖ ≤ 6 * B := by
    have t1 : ‖∑ j, lineWord ν (Function.update S j (S j * gammaE μ * S j * gammaE κ * S j))‖ ≤
        3 * B := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B)
        fun j _ => ?_).trans_eq (by simp))
      refine lineWord_norm ν fun i => ?_
      simp only [Function.update_apply]
      split_ifs with e
      · subst e; exact s3 i μ κ
      · exact h1 i
    have t (i j : Fin 3) : ‖lineWord ν (Function.update (Function.update S i
        (S i * gammaE μ * S i)) j (S j * gammaE κ * S j))‖ ≤ B := by
      refine lineWord_norm ν fun l => ?_
      simp only [Function.update_apply]
      split_ifs with e e'
      · subst e; exact s2 l κ
      · subst e'; exact s2 l μ
      · exact h1 l
    have i0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    have i1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have i2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    rw [lineTwo]
    refine (norm_add_le _ _).trans ?_
    have t2 : ‖∑ i, ∑ j ∈ Finset.Ioi i, lineWord ν (Function.update (Function.update S i
        (S i * gammaE μ * S i)) j (S j * gammaE κ * S j))‖ ≤ 3 * B := by
      rw [Fin.sum_univ_three, i0, i1, i2, Finset.sum_empty, Finset.sum_singleton,
        Finset.sum_pair (by decide), add_zero]
      exact (norm_add₃_le).trans (by linarith [t 0 1, t 0 2, t 1 2])
    linarith
  have hL : ‖(1 + Dirac.gamma 0 : Spin)‖ ≤ 2 := by
    refine spin_norm_le zero_le_two fun i => ?_
    fin_cases i <;> simp [QED.Dirac.gamma, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num
  have hB0 : 0 ≤ B := by
    have b0 (j) : 0 ≤ b j := (norm_nonneg _).trans (h1 j)
    exact mul_nonneg (mul_nonneg (b0 0) (b0 1)) (b0 2)
  have a1 : ‖trace ((1 + Dirac.gamma 0) * lineOne S ν 0) * (-I / 4)‖ ≤ 6 * B := by
    have e : ‖(-I / 4 : ℂ)‖ = 1 / 4 := by simp
    rw [norm_mul, e]
    have := (spin_trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul hL (one 0) (norm_nonneg _) zero_le_two)) (by norm_num : (0 : ℝ) ≤ 4))
    linarith
  have a2 : ‖(1 / 12 : ℂ) * ∑ k : Fin 3, trace (gammaE k.succ * lineOne S ν k.succ)‖ ≤ 3 * B := by
    have e : ‖(1 / 12 : ℂ)‖ = 1 / 12 := by simp
    rw [norm_mul, e]
    have : ‖∑ k : Fin 3, trace (gammaE k.succ * lineOne S ν k.succ)‖ ≤ 36 * B := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 12 * B)
        fun k _ => ?_).trans_eq (by simp; ring))
      have := (spin_trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul (g k.succ) (one k.succ) (norm_nonneg _) zero_le_one))
        (by norm_num : (0 : ℝ) ≤ 4))
      linarith
    linarith
  have a3 : ‖(1 / 12 : ℂ) * ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, trace ((1 + Dirac.gamma 0) *
      gammaE k.succ * gammaE l.succ * lineTwo S ν k.succ l.succ)‖ ≤ 24 * B := by
    have e : ‖(1 / 12 : ℂ)‖ = 1 / 12 := by simp
    rw [norm_mul, e]
    have : ‖∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, trace ((1 + Dirac.gamma 0) *
        gammaE k.succ * gammaE l.succ * lineTwo S ν k.succ l.succ)‖ ≤ 288 * B := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 96 * B)
        fun k _ => ?_).trans_eq (by simp; ring))
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 48 * B)
        fun l _ => ?_).trans_eq ?_)
      · have p : ‖(1 + Dirac.gamma 0) * gammaE k.succ * gammaE l.succ‖ ≤ 2 := by
          refine ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (g _))).trans ?_
          exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (g _))).trans hL
        have := (spin_trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul p (two k.succ l.succ) (norm_nonneg _) zero_le_two))
          (by norm_num : (0 : ℝ) ≤ 4))
        linarith
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    linarith
  rw [lineProj]
  refine (norm_sub_le _ _).trans ?_
  have := norm_sub_le (trace ((1 + Dirac.gamma 0) * lineOne S ν 0) * (-I / 4))
    ((1 / 12 : ℂ) * ∑ k : Fin 3, trace (gammaE k.succ * lineOne S ν k.succ))
  linarith

/-! ### The integrand -/

/-- The counting function of the integrand: the four regulated photons, the loop and the three
electrons. -/
@[expose] noncomputable def plain (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  (∏ j, ((1 + ‖realPhoton a j‖) ^ 4)⁻¹) * (1 + ‖realPhoton a‖) ^ 4 * ∏ j, (1 + ‖a j‖)⁻¹

/-- The bound of the loop of mass `M` at admissible shifts. -/
theorem box_photon_plain : ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : ℝ) (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ)
    (M : ℝ), Adm μ κ a → 1 ≤ M → ∀ ν, ‖box (((M⁻¹ : ℝ) : ℂ) • photon (constPath κ a)) ν‖ ≤
      C * (1 + ‖realPhoton a‖) ^ 4 := by
  obtain ⟨C₂, hC₂, H₂⟩ := box_plain
  refine ⟨C₂ * 16, by positivity, fun μ κ a M hA hM => ?_⟩
  have hM0 : 0 < M := one_pos.trans_le hM
  have hw : Wide (((M⁻¹ : ℝ) : ℂ) • photon (constPath κ a)) :=
    hA.wide.smul (by positivity) (inv_le_one_of_one_le₀ hM)
  have ph : ‖photon (constPath κ a)‖ ≤ 1 + ‖realPhoton a‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ => ?_
    have r (ρ : Fin 4) : ‖realPhoton a j ρ‖ ≤ ‖realPhoton a‖ :=
      (norm_le_pi_norm _ ρ).trans (norm_le_pi_norm (realPhoton a) j)
    refine Fin.cases ?_ (fun l => ?_) ρ
    · rw [photon_zero]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real]
      have : ‖photonShift κ j‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        have := hA.nonneg 0; have := hA.nonneg 1; have := hA.nonneg 2
        have := hA.le_half 0; have := hA.le_half 1; have := hA.le_half 2
        fin_cases j <;> simp [photonShift] <;> constructor <;> linarith
      linarith [r 0]
    · rw [photon_succ, norm_real]
      linarith [r l.succ]
  have hbox (ν : Fin 4 → Fin 4) : ‖box (((M⁻¹ : ℝ) : ℂ) • photon (constPath κ a)) ν‖ ≤
      C₂ * 16 * (1 + ‖realPhoton a‖) ^ 4 := by
    refine (H₂ _ hw ν).trans ?_
    have h1 : ‖((M⁻¹ : ℝ) : ℂ) • photon (constPath κ a)‖ ≤ 1 + ‖realPhoton a‖ := by
      rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hM)).trans ph
    have h2 := pow_le_pow_left₀ (by positivity)
      (show 1 + ‖((M⁻¹ : ℝ) : ℂ) • photon (constPath κ a)‖ ≤ 2 * (1 + ‖realPhoton a‖) by
        linarith [norm_nonneg (realPhoton a)]) 4
    refine (mul_le_mul_of_nonneg_left h2 hC₂).trans_eq (by ring)
  exact hbox

/-- **The plain bound of the integrand** at a positive photon mass. -/
theorem kernelReg_plain {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ) (h : Fin 3 → ℝ), Adm μ κ a →
      (∀ j, 1 ≤ h j) → (∀ j, ‖electron (constPath κ a j)‖ ≤ h j * (1 + ‖a j‖)⁻¹) →
        ‖kernelReg μ Λ M (constPath κ a)‖ ≤ C * (∏ j, h j ^ 3) * plain a := by
  obtain ⟨C₁, hC₁, H₁⟩ := photonReg_plain hμ hΛ
  obtain ⟨C₂, hC₂, H₂⟩ := box_photon_plain
  refine ⟨C₁ ^ 4 * (256 * (40 * C₂)), by positivity, fun κ a h hA hh hS => ?_⟩
  have hbox := H₂ μ κ a M hA hM
  have hline (ν : Fin 4 → Fin 4) : ‖lineProj (constPath κ a) ν‖ ≤
      40 * ((∏ j, h j ^ 3) * ∏ j, (1 + ‖a j‖)⁻¹) := by
    have y0 (j : Fin 3) : 0 < (1 + ‖a j‖)⁻¹ := by positivity
    have y1 (j : Fin 3) : (1 + ‖a j‖)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [norm_nonneg (a j)])
    have p (j : Fin 3) (n : ℕ) (hn : n ≤ 2) : ‖electron (constPath κ a j)‖ ^ (n + 1) ≤
        h j ^ 3 * (1 + ‖a j‖)⁻¹ := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hS j) (n + 1)).trans ?_
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_right₀ (hh j) (by omega)) ?_ (by have := y0 j; positivity)
        (by have := (zero_le_one.trans (hh j)); positivity)
      rw [pow_succ]
      exact mul_le_of_le_one_left (y0 j).le (pow_le_one₀ (y0 j).le (y1 j))
    refine (lineProj_norm (constPath κ a) ν (b := fun j => h j ^ 3 * (1 + ‖a j‖)⁻¹)
      (fun j => by simpa using p j 0 (by norm_num)) (fun j => p j 1 (by norm_num))
      fun j => p j 2 le_rfl).trans_eq ?_
    simp only [Fin.prod_univ_three]
    ring
  have hP0 : 0 ≤ ∏ j, h j ^ 3 := Finset.prod_nonneg fun j _ =>
    pow_nonneg (zero_le_one.trans (hh j)) 3
  have hY0 : 0 ≤ ∏ j, (1 + ‖a j‖)⁻¹ := Finset.prod_nonneg fun j _ => by positivity
  rw [kernelReg, norm_mul]
  have q1 : ‖∏ j, photonReg μ Λ (sqC (photon (constPath κ a) j))‖ ≤
      C₁ ^ 4 * ∏ j, ((1 + ‖realPhoton a j‖) ^ 4)⁻¹ := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => H₁ κ a hA j).trans_eq ?_
    rw [Finset.prod_mul_distrib]
    simp
  have q2 : ‖∑ ν : Fin 4 → Fin 4, lineProj (constPath κ a) ν *
      box (((M⁻¹ : ℝ) : ℂ) • photon (constPath κ a)) ν‖ ≤ 256 *
        (40 * ((∏ j, h j ^ 3) * ∏ j, (1 + ‖a j‖)⁻¹) * (C₂ * (1 + ‖realPhoton a‖) ^ 4)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => (norm_mul_le _ _).trans
      (mul_le_mul (hline ν) (hbox ν) (norm_nonneg _) (by positivity))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine (mul_le_mul q1 q2 (norm_nonneg _) (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun j _ => by positivity))).trans_eq ?_
  rw [plain]
  ring

end Norms

/-! ### Holomorphy and measurability -/

/-- The projected line as a polynomial in the entries of the propagators. -/
private noncomputable def lineForm (ν : Fin 4 → Fin 4) (S : Fin 3 → Fin 4 → Fin 4 → ℂ) : ℂ :=
  let L : Spin := 1 + Dirac.gamma 0
  trace (L * lineOne S ν 0) * (-I / 4)
    - (1 / 12) * ∑ k : Fin 3, trace (gammaE k.succ * lineOne S ν k.succ)
    - (1 / 12) * ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k,
        trace (L * gammaE k.succ * gammaE l.succ * lineTwo S ν k.succ l.succ)

private theorem lineProj_form (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) :
    lineProj z ν = lineForm ν fun j => electron (z j) := rfl

private abbrev Entry := Fin 3 → Fin 4 → Fin 4 → ℂ

private theorem diff_mul {A B : Entry → Spin} (hA : ∀ a b, Differentiable ℂ fun S => A S a b)
    (hB : ∀ a b, Differentiable ℂ fun S => B S a b) (a b : Fin 4) :
    Differentiable ℂ fun S => (A S * B S) a b := by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (hA a i).mul (hB i b)

private theorem diff_const (A : Spin) (a b : Fin 4) : Differentiable ℂ fun _ : Entry => A a b :=
  differentiable_const _

private theorem diff_word (ν : Fin 4 → Fin 4) {X : Entry → Fin 3 → Spin}
    (h : ∀ j a b, Differentiable ℂ fun S => X S j a b) (a b : Fin 4) :
    Differentiable ℂ fun S => lineWord ν (X S) a b :=
  diff_mul (diff_mul (diff_mul (diff_mul (diff_mul (diff_mul (diff_const _) (h 0)) (diff_const _))
    (h 1)) (diff_const _)) (h 2)) (diff_const _) a b

private theorem diff_update {X : Entry → Fin 3 → Spin} {A : Entry → Spin}
    (h : ∀ j a b, Differentiable ℂ fun S => X S j a b)
    (hA : ∀ a b, Differentiable ℂ fun S => A S a b) (i j : Fin 3) (a b : Fin 4) :
    Differentiable ℂ fun S => Function.update (X S) i (A S) j a b := by
  simp only [Function.update_apply]
  split_ifs
  · exact hA a b
  · exact h j a b

private theorem diff_id (j : Fin 3) (a b : Fin 4) : Differentiable ℂ fun S : Entry => S j a b := by
  fun_prop

private theorem diff_two (j : Fin 3) (μ a b : Fin 4) : Differentiable ℂ fun S : Entry =>
    ((show Spin from S j) * gammaE μ * (show Spin from S j)) a b :=
  diff_mul (diff_mul (diff_id j) (diff_const _)) (diff_id j) a b

private theorem diff_one (ν : Fin 4 → Fin 4) (μ a b : Fin 4) :
    Differentiable ℂ fun S : Entry => lineOne S ν μ a b := by
  simp only [lineOne, Matrix.sum_apply]
  exact Differentiable.fun_sum fun j _ =>
    diff_word ν (diff_update diff_id (diff_two j μ) j) a b

private theorem diff_lineTwo (ν : Fin 4 → Fin 4) (μ κ a b : Fin 4) :
    Differentiable ℂ fun S : Entry => lineTwo S ν μ κ a b := by
  simp only [lineTwo, Matrix.add_apply, Matrix.sum_apply]
  refine Differentiable.fun_add (Differentiable.fun_sum fun j _ => ?_)
    (Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_)
  · exact diff_word ν (diff_update diff_id
      (diff_mul (diff_mul (diff_two j μ) (diff_const _)) (diff_id j)) j) a b
  · exact diff_word ν (diff_update (diff_update diff_id (diff_two i μ) i) (diff_two j κ) j) a b

private theorem diff_trace {A : Entry → Spin} (hA : ∀ a b, Differentiable ℂ fun S => A S a b) :
    Differentiable ℂ fun S => trace (A S) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Differentiable.fun_sum fun i _ => hA i i

private theorem differentiable_lineForm (ν : Fin 4 → Fin 4) : Differentiable ℂ (lineForm ν) := by
  unfold lineForm
  refine Differentiable.fun_sub (Differentiable.fun_sub ?_ ?_) ?_
  · exact (diff_trace (diff_mul (diff_const _) (diff_one ν 0))).mul_const _
  · exact (Differentiable.fun_sum fun k _ =>
      diff_trace (diff_mul (diff_const _) (diff_one ν k.succ))).const_mul _
  · exact (Differentiable.fun_sum fun k _ => Differentiable.fun_sum fun l _ =>
      diff_trace (diff_mul (diff_const _) (diff_lineTwo ν k.succ l.succ))).const_mul _

private theorem electron_entry (z : Fin 4 → ℂ) (a b : Fin 4) : electron z a b =
    (∑ μ, z μ ^ 2 + 2 * I * z 0)⁻¹ * ((1 : Spin) a b - ∑ μ, (restE 1 μ - z μ) * gammaE μ a b) := by
  simp [electron, numE, slashE, sqC, Matrix.sum_apply]

/-- The projected line is holomorphic where the electron denominators do not vanish. -/
theorem differentiableAt_lineProj {z : Fin 3 → Fin 4 → ℂ}
    (h : ∀ j, sqC (z j) + 2 * I * z j 0 ≠ 0) (ν : Fin 4 → Fin 4) :
    DifferentiableAt ℂ (fun z => lineProj z ν) z := by
  simp only [lineProj_form]
  refine DifferentiableAt.comp z (g := lineForm ν)
    (f := fun (z : Fin 3 → Fin 4 → ℂ) j a b => electron (z j) a b)
    (differentiable_lineForm ν _) ?_
  refine differentiableAt_pi.2 fun j => differentiableAt_pi.2 fun a =>
    differentiableAt_pi.2 fun b => ?_
  simp only [electron_entry]
  refine DifferentiableAt.fun_mul (DifferentiableAt.inv (by fun_prop) (h j)) (by fun_prop)

theorem measurable_lineProj (ν : Fin 4 → Fin 4) : Measurable fun z => lineProj z ν := by
  simp only [lineProj_form]
  refine (differentiable_lineForm ν).continuous.measurable.comp
    (f := fun (z : Fin 3 → Fin 4 → ℂ) j a b => electron (z j) a b) ?_
  refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  simp only [electron_entry]
  fun_prop

/-- The integrand is measurable on all complex momenta. -/
theorem measurable_kernelReg (μ Λ M : ℝ) : Measurable (kernelReg μ Λ M) := by
  unfold kernelReg photonReg sqC
  refine Measurable.mul (Finset.measurable_fun_prod _ fun j _ => ?_)
    (Finset.measurable_fun_sum _ fun ν _ => (measurable_lineProj ν).mul
      ((measurable_box ν).comp (f := fun z => ((M⁻¹ : ℝ) : ℂ) • photon z)
        (measurable_photon.const_smul ((M⁻¹ : ℝ) : ℂ))))
  have h (ρ : Fin 4) : Measurable fun z : Fin 3 → Fin 4 → ℂ => photon z j ρ :=
    (measurable_pi_apply ρ).comp ((measurable_pi_apply j).comp measurable_photon)
  fun_prop

private theorem differentiable_photon : Differentiable ℂ photon := by
  refine differentiable_pi.2 fun j => ?_
  fin_cases j <;> simp only [photon] <;> dsimp <;> fun_prop

/-- The integrand is holomorphic at admissible shifts with positive electron shifts. -/
theorem differentiableAt_kernelReg {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M)
    {κ : Fin 3 → ℝ} {a : Fin 3 → Fin 4 → ℝ} (h : Adm μ κ a) (h0 : ∀ j, 0 < κ j) :
    DifferentiableAt ℂ (kernelReg μ Λ M) (constPath κ a) := by
  have hw : Wide (((M⁻¹ : ℝ) : ℂ) • photon (constPath κ a)) :=
    h.wide.smul (by positivity) (inv_le_one_of_one_le₀ hM)
  have hne {s : ℝ} (hs : μ ^ 2 ≤ s ^ 2) (j : Fin 4) :
      sqC (photon (constPath κ a) j) + (s : ℂ) ^ 2 ≠ 0 := by
    intro e
    have := h.photon_re hs j
    rw [e, zero_re] at this
    nlinarith [sq_nonneg ‖realPhoton a j‖, pow_pos hμ 2]
  have hp (j ρ : Fin 4) : Differentiable ℂ fun z : Fin 3 → Fin 4 → ℂ => photon z j ρ :=
    differentiable_pi.1 (differentiable_pi.1 differentiable_photon j) ρ
  have hsq (j : Fin 4) : Differentiable ℂ fun z : Fin 3 → Fin 4 → ℂ => sqC (photon z j) := by
    unfold sqC
    fun_prop
  unfold kernelReg
  have hph (j : Fin 4) : DifferentiableAt ℂ
      (fun z => photonReg μ Λ (sqC (photon z j))) (constPath κ a) := by
    unfold photonReg
    exact (DifferentiableAt.inv ((hsq j _).add_const _) (hne le_rfl j)).sub
      (DifferentiableAt.inv ((hsq j _).add_const _) (hne (pow_le_pow_left₀ hμ.le hΛ 2) j))
  simp only [Fin.prod_univ_four]
  refine DifferentiableAt.fun_mul (((hph 0).fun_mul (hph 1)).fun_mul (hph 2) |>.fun_mul (hph 3))
    (DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_mul
      (differentiableAt_lineProj (fun j => electronDen_ne a (h0 j) (h.le_half j)) ν) ?_)
  exact DifferentiableAt.comp (constPath κ a) (g := fun k => box k ν)
    (f := fun z => ((M⁻¹ : ℝ) : ℂ) • photon z) (differentiableAt_box hw ν)
    ((differentiable_photon _).const_smul ((M⁻¹ : ℝ) : ℂ))

end QED.FourLoop.InnerLight

end
