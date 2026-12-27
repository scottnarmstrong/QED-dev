/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkForms
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Group IV(b): the lines on the path

The energies of the two outer momenta are moved by `pathShift`. The momentum of a line is a
combination of the four loop momenta and the external momentum.

* `lineCoef E h a`: the coefficients; `lineMom E h k`: the real momentum of a line, without the
  external momentum; `lineVal σ E h x`: the five components of the momentum of a line, for
  energies moved by `σ`;
* `lineAt_eq`: a line is the sum of the squares of its components and a constant; `re_lineAt`: its
  real part for any `σ`; `real_nonneg`: it is not negative for real momenta;
* `le_re_photon`, `le_re_electron`, `le_re_loop`: **lower bounds of the real parts on the path**;
* `norm_photon_le`, `norm_loop_le`: upper bounds of the components.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.LoopB.Link

variable {E : Fin 3} {M : ℝ}

/-- The coefficients of a line in the four loop momenta and the external momentum. -/
def lineCoef (E : Fin 3) (h : Fin 12) (a : Fin 5) : ℤ := ((secX E).var h).u.getD a 0

/-- The momentum of a line without the external momentum. -/
noncomputable def lineMom (E : Fin 3) (h : Fin 12) (k : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ∑ i : Fin 4, (lineCoef E h i.castSucc : ℝ) • k i

/-- The five components of the momentum of a line. -/
noncomputable def lineVal (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (E : Fin 3) (h : Fin 12)
    (x : Point) (μ : Fin 5) : ℂ := ∑ a, (lineCoef E h a : ℂ) * momAt σ 2 x a μ

/-- The shift of the energy of a line. -/
noncomputable def lineShift (E : Fin 3) (h : Fin 12) (s : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (lineCoef E h i.castSucc : ℝ) * s i + lineCoef E h 4

section General

variable (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (h : Fin 12) (x : Point)

theorem lineVal_zero : lineVal σ E h x 0 =
    (lineMom E h x.1 0 : ℂ) - Complex.I * lineShift E h (σ (spatial x.1)) := by
  simp only [lineVal, momAt, lineMom, lineShift, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc,
    Fin.snoc_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (0 : Fin 5) = (0 : Fin 4).castSucc from rfl]
  simp only [Fin.snoc_castSucc, Fin.cons_zero]
  push_cast
  simp only [Fin.sum_univ_four]
  simp
  ring

theorem lineVal_succ (b : Fin 3) :
    lineVal σ E h x b.succ.castSucc = (lineMom E h x.1 b.succ : ℂ) := by
  simp only [lineVal, momAt, lineMom, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc,
    Fin.snoc_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
  fin_cases b <;> simp

theorem lineVal_last : lineVal σ E h x (Fin.last 4) = ((lineCoef E h 2 * x.2 : ℝ) : ℂ) := by
  simp only [lineVal, momAt, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc, Fin.snoc_last]
  simp

theorem isLine_secX : ∀ (E : Fin 3) (h : Fin 12), ((secX E).var h).isLine 4 = true := by decide

/-- **A line is the sum of the squares of its components** and a constant. -/
theorem lineAt_eq : (formX E M).lineAt (gramAt σ 2 x) (linesX h) =
    ∑ μ, lineVal σ E h x μ ^ 2 + ((formX E M).m (linesX h) : ℝ) := by
  have hB (a b : Fin 5) : (formX E M).B (linesX h) a b = lineCoef E h a * lineCoef E h b := by
    have h1 := congrFun (congrFun (Sec.form_line (S := secX E) (L := 4) (t := M ^ 2)
      (h := linesX h) (isLine_secX E h)) a) b
    exact h1
  rw [GaussForm.lineAt]
  congr 1
  simp only [hB, gramAt, lineVal, sq, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  push_cast
  ring

/-- **The real part of a line**, for any shift of the energies. -/
theorem re_lineAt : ((formX E M).lineAt (gramAt σ 2 x) (linesX h)).re =
    ∑ μ, lineMom E h x.1 μ ^ 2 + (lineCoef E h 2 * x.2) ^ 2 -
      lineShift E h (σ (spatial x.1)) ^ 2 + (formX E M).m (linesX h) := by
  rw [lineAt_eq, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := 3), lineVal_last,
    show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, lineVal_zero]
  simp only [lineVal_succ, Fin.sum_univ_succ (n := 3) (f := fun μ => lineMom E h x.1 μ ^ 2),
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.add_re, Complex.ofReal_re]
  simp [sq]
  ring

/-- The coefficient of the external momentum and the mass of a line. -/
theorem mass_coef : ∀ (E : Fin 3) (h : Fin 12), (lineCoef E h 4 = 0 ∧ 0 ≤ ((secX E).var h).a ∨
    lineCoef E h 4 = 1 ∧ ((secX E).var h).a = 1) ∧ 0 ≤ ((secX E).var h).b := by decide

/-- **For real momenta the real parts of the lines are not negative.** -/
theorem real_nonneg (E : Fin 3) (M : ℝ) (x : Point) (h : Fin 12) :
    0 ≤ ((formX E M).lineAt (gramAt 0 2 x) (linesX h)).re := by
  have h1 : lineShift E h ((0 : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (spatial x.1)) =
      lineCoef E h 4 := by simp [lineShift]
  have h2 : (formX E M).m (linesX h) = ((secX E).var h).a + ((secX E).var h).b * M ^ 2 := rfl
  have h3 : 0 ≤ ∑ μ, lineMom E h x.1 μ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨h4, h5⟩ := mass_coef E h
  have h6 : (0 : ℝ) ≤ ((secX E).var h).b * M ^ 2 :=
    mul_nonneg (by exact_mod_cast h5) (sq_nonneg _)
  have h7 : (lineCoef E h 4 : ℝ) ^ 2 ≤ ((secX E).var h).a := by
    rcases h4 with ⟨h8, h9⟩ | ⟨h8, h9⟩
    · rw [h8]
      simpa using h9
    · simp [h8, h9]
  rw [re_lineAt, h1, h2]
  linarith [sq_nonneg (lineCoef E h 2 * x.2)]

end General

/-! ### The shift -/

/-- The length of a spatial part. -/
noncomputable def len (q : Fin 3 → ℝ) : ℝ := √(∑ b, q b ^ 2)

theorem len_nonneg (q : Fin 3 → ℝ) : 0 ≤ len q := Real.sqrt_nonneg _

theorem len_div_nonneg (q : Fin 3 → ℝ) : 0 ≤ len q / (1 + len q) := by
  have := len_nonneg q
  positivity

theorem len_sq (q : Fin 3 → ℝ) : len q ^ 2 = ∑ b, q b ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pathShift_eq (q : Fin 4 → Fin 3 → ℝ) : pathShift q =
    ![-(len (q 0) / (2 * (1 + len (q 0)))), -(len (q 1) / (2 * (1 + len (q 1)))), 0, 0] := by
  funext i
  fin_cases i <;> simp [pathShift, pathShiftOn, len]

theorem abs_len_sub_le (p q : Fin 3 → ℝ) : |len p - len q| ≤ len (p - q) := by
  have e (u : Fin 3 → ℝ) : len u = ‖WithLp.toLp 2 u‖ := by
    simp [len, EuclideanSpace.norm_eq]
  rw [e, e, e, WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

theorem shift_mem (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ r / (2 * (1 + r)) ∧ r / (2 * (1 + r)) ≤ 1 / 2 ∧ r / (2 * (1 + r)) ≤ r / 2 := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · exact div_le_div_of_nonneg_left hr (by norm_num) (by linarith)

/-- The shift changes at most half as fast as the length. -/
theorem abs_shift_sub_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |r / (2 * (1 + r)) - s / (2 * (1 + s))| ≤ |r - s| / 2 := by
  have e : r / (2 * (1 + r)) - s / (2 * (1 + s)) = (r - s) / (2 * ((1 + r) * (1 + s))) := by
    field_simp
    ring
  have h1 : 1 ≤ (1 + r) * (1 + s) := by nlinarith [mul_nonneg hr hs]
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((1 + r) * (1 + s)))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)

/-! ### The bounds -/

/-- The coefficients of the massless lines. -/
theorem photon_coef : ∀ (E : Fin 3) (h : Fin 12), h.val < 4 →
    ((secX E).var h).u = ((secX 0).var h).u ∧ ((secX E).var h).a = 0 ∧ ((secX E).var h).b = 0 := by
  decide

/-- The shift of a massless line is at most half its spatial part. -/
theorem shift_photon_le (h : Fin 12) (hh : h.val < 4) (k : Fin 4 → Fin 4 → ℝ) :
    lineShift E h (pathShift (spatial k)) ^ 2 ≤ (∑ b : Fin 3, lineMom E h k b.succ ^ 2) / 4 := by
  have key (u : Fin 3 → ℝ) (c : ℝ) (hu : |c| ≤ len u / 2) : c ^ 2 ≤ (∑ b, u b ^ 2) / 4 := by
    rw [← len_sq]
    have := sq_le_sq' (by linarith [neg_abs_le c]) ((le_abs_self c).trans hu)
    linarith
  have hc (a) : lineCoef E h a = lineCoef 0 h a := by
    rw [lineCoef, lineCoef, (photon_coef E h hh).1]
  have h0 (i) := shift_mem _ (len_nonneg (spatial k i))
  refine key (fun b => lineMom E h k b.succ) _ ?_
  have hl : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  simp only [lineShift, lineMom, hc, pathShift_eq, Fin.sum_univ_four]
  rcases hl with rfl | rfl | rfl | rfl
  · have e : (fun b : Fin 3 => k 0 b.succ) = spatial k 0 := rfl
    simp [lineCoef, secX, outerVars, Sec.var, e, abs_of_nonneg (h0 0).1, (h0 0).2.2]
  · have e : (fun b : Fin 3 => k 0 b.succ + -k 1 b.succ) = spatial k 0 - spatial k 1 := by
      funext b
      simp [spatial, sub_eq_add_neg]
    simp [lineCoef, secX, outerVars, Sec.var, e]
    rw [neg_add_eq_sub, abs_sub_comm]
    exact (abs_shift_sub_le (len_nonneg _) (len_nonneg _)).trans
      (div_le_div_of_nonneg_right (abs_len_sub_le _ _) zero_le_two)
  · have e : (fun b : Fin 3 => k 1 b.succ) = spatial k 1 := rfl
    simp [lineCoef, secX, outerVars, Sec.var, e, abs_of_nonneg (h0 1).1, (h0 1).2.2]
  · simp [lineCoef, secX, outerVars, Sec.var]
    exact div_nonneg (len_nonneg _) zero_le_two

theorem mass_photon (h : Fin 12) (hh : h.val < 4) : (formX E M).m (linesX h) = 0 := by
  change (((secX E).var h).a : ℝ) + ((secX E).var h).b * M ^ 2 = 0
  rw [(photon_coef E h hh).2.1, (photon_coef E h hh).2.2]
  simp

/-- **The massless lines on the path.** -/
theorem le_re_photon (h : Fin 12) (hh : h.val < 4) (x : Point) :
    3 / 4 * ∑ μ, lineMom E h x.1 μ ^ 2 + (lineCoef E h 2 * x.2) ^ 2 ≤
      ((formX E M).lineAt (gramAt pathShift 2 x) (linesX h)).re := by
  rw [re_lineAt, mass_photon h hh]
  have h1 := shift_photon_le (E := E) h hh x.1
  rw [Fin.sum_univ_succ (n := 3)]
  nlinarith [sq_nonneg (lineMom E h x.1 0)]

/-- The coefficients of the lines of the closed loop. -/
theorem loop_coef : ∀ (E : Fin 3) (h : Fin 12), 6 ≤ h.val →
    (lineCoef E h 0 = 0 ∧ lineCoef E h 1 = 0 ∨ lineCoef E h 0 = 1 ∧ lineCoef E h 1 = 0 ∨
      lineCoef E h 0 = 0 ∧ lineCoef E h 1 = 1) ∧ lineCoef E h 4 = 0 ∧
        ((secX E).var h).a = 0 ∧ ((secX E).var h).b = 1 := by decide

theorem shift_loop_le (h : Fin 12) (hh : 6 ≤ h.val) (k : Fin 4 → Fin 4 → ℝ) :
    lineShift E h (pathShift (spatial k)) ^ 2 ≤ 1 / 4 := by
  obtain ⟨h1, h2, -⟩ := loop_coef E h hh
  have h0 := shift_mem _ (len_nonneg (spatial k 0))
  have h0' := shift_mem _ (len_nonneg (spatial k 1))
  simp only [lineShift, pathShift_eq, Fin.sum_univ_four, h2]
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b] <;> nlinarith

theorem mass_loop (h : Fin 12) (hh : 6 ≤ h.val) : (formX E M).m (linesX h) = M ^ 2 := by
  obtain ⟨-, -, h1, h2⟩ := loop_coef E h hh
  change (((secX E).var h).a : ℝ) + ((secX E).var h).b * M ^ 2 = _
  simp [h1, h2]

/-- **The lines of the closed loop on the path.** -/
theorem le_re_loop (h : Fin 12) (hh : 6 ≤ h.val) (x : Point) :
    ∑ μ, lineMom E h x.1 μ ^ 2 + (lineCoef E h 2 * x.2) ^ 2 + (M ^ 2 - 1 / 4) ≤
      ((formX E M).lineAt (gramAt pathShift 2 x) (linesX h)).re := by
  rw [re_lineAt, mass_loop h hh]
  linarith [shift_loop_le (E := E) h hh x.1]

/-- **The electron lines on the path**, with the momentum `k i`, `i = 0, 1`. -/
theorem le_re_electron (i : Fin 2) (x : Point) :
    3 / 4 * ∑ μ, x.1 (i.castLE (by norm_num)) μ ^ 2 +
      len (spatial x.1 (i.castLE (by norm_num))) / (1 + len (spatial x.1 (i.castLE (by
        norm_num)))) ≤
      ((formX E M).lineAt (gramAt pathShift 2 x) (linesX (![4, 5] i))).re := by
  have key (v r : ℝ) (hr : 0 ≤ r) : 3 / 4 * (v ^ 2 + r ^ 2) + r / (1 + r) ≤
      v ^ 2 + r ^ 2 - (-(r / (2 * (1 + r))) + 1) ^ 2 + 1 := by
    obtain ⟨h1, -, h3⟩ := shift_mem r hr
    have e : r / (1 + r) = 2 * (r / (2 * (1 + r))) := by field_simp
    rw [e]
    nlinarith [sq_nonneg v]
  rw [re_lineAt]
  have hs (j : Fin 4) : ∑ μ, x.1 j μ ^ 2 = x.1 j 0 ^ 2 + len (spatial x.1 j) ^ 2 := by
    rw [len_sq, Fin.sum_univ_succ (n := 3)]
    rfl
  fin_cases i
  · refine (le_of_eq ?_).trans ((key (x.1 0 0) _ (len_nonneg (spatial x.1 0))).trans (le_of_eq ?_))
    · exact congrArg (fun u => 3 / 4 * u + _) (hs 0)
    · have e : lineMom E 4 x.1 = x.1 0 := by
        fin_cases E <;> simp [lineMom, lineCoef, secX, outerVars, Sec.var, Fin.sum_univ_four]
      have e' : lineCoef E 4 2 = 0 := by clear * -; revert E; decide
      have e2 : lineShift E 4 (pathShift (spatial x.1)) =
          -(len (spatial x.1 0) / (2 * (1 + len (spatial x.1 0)))) + 1 := by
        fin_cases E <;> simp [lineShift, lineCoef, secX, outerVars, Sec.var, Fin.sum_univ_four,
          pathShift_eq]
      have e3 : (formX E M).m (linesX 4) = 1 := by
        change (((secX E).var 4).a : ℝ) + ((secX E).var 4).b * M ^ 2 = 1
        fin_cases E <;> simp [secX, outerVars, Sec.var]
      change _ = ∑ μ, lineMom E 4 x.1 μ ^ 2 + (lineCoef E 4 2 * x.2) ^ 2 -
        lineShift E 4 (pathShift (spatial x.1)) ^ 2 + (formX E M).m (linesX 4)
      rw [e, e', e2, e3, hs 0]
      simp
  · refine (le_of_eq ?_).trans ((key (x.1 1 0) _ (len_nonneg (spatial x.1 1))).trans (le_of_eq ?_))
    · exact congrArg (fun u => 3 / 4 * u + _) (hs 1)
    · have e : lineMom E 5 x.1 = x.1 1 := by
        fin_cases E <;> simp [lineMom, lineCoef, secX, outerVars, Sec.var, Fin.sum_univ_four]
      have e' : lineCoef E 5 2 = 0 := by clear * -; revert E; decide
      have e2 : lineShift E 5 (pathShift (spatial x.1)) =
          -(len (spatial x.1 1) / (2 * (1 + len (spatial x.1 1)))) + 1 := by
        fin_cases E <;> simp [lineShift, lineCoef, secX, outerVars, Sec.var, Fin.sum_univ_four,
          pathShift_eq]
      have e3 : (formX E M).m (linesX 5) = 1 := by
        change (((secX E).var 5).a : ℝ) + ((secX E).var 5).b * M ^ 2 = 1
        fin_cases E <;> simp [secX, outerVars, Sec.var]
      change _ = ∑ μ, lineMom E 5 x.1 μ ^ 2 + (lineCoef E 5 2 * x.2) ^ 2 -
        lineShift E 5 (pathShift (spatial x.1)) ^ 2 + (formX E M).m (linesX 5)
      rw [e, e', e2, e3, hs 1]
      simp

/-! ### The sizes of the momenta -/

theorem sum_norm_lineVal (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (h : Fin 12) (x : Point) :
    ∑ μ, ‖lineVal σ E h x μ‖ ^ 2 = ∑ μ, lineMom E h x.1 μ ^ 2 + (lineCoef E h 2 * x.2) ^ 2 +
      lineShift E h (σ (spatial x.1)) ^ 2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := 3), lineVal_last,
    show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, lineVal_zero,
    Fin.sum_univ_succ (n := 3) (f := fun μ => lineMom E h x.1 μ ^ 2)]
  simp only [lineVal_succ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- **The momentum of a massless line on the path is at most the root of the line.** -/
theorem norm_photon_le (h : Fin 12) (hh : h.val < 4) (x : Point) :
    ∑ μ, ‖lineVal pathShift E h x μ‖ ^ 2 ≤
      2 * ((formX E M).lineAt (gramAt pathShift 2 x) (linesX h)).re := by
  have h1 := shift_photon_le (E := E) h hh x.1
  have h2 := le_re_photon (E := E) (M := M) h hh x
  rw [sum_norm_lineVal]
  rw [Fin.sum_univ_succ (n := 3)] at h2 ⊢
  nlinarith [sq_nonneg (lineMom E h x.1 0), sq_nonneg (lineCoef E h 2 * x.2)]

theorem norm_loop_le (h : Fin 12) (hh : 6 ≤ h.val) (x : Point) :
    ∑ μ, ‖lineVal pathShift E h x μ‖ ^ 2 ≤
      ∑ μ, lineMom E h x.1 μ ^ 2 + (lineCoef E h 2 * x.2) ^ 2 + 1 / 4 := by
  rw [sum_norm_lineVal]
  linarith [shift_loop_le (E := E) h hh x.1]

end QED.FourLoop.LoopB.Link

end
