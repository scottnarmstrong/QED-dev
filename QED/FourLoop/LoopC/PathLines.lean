/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkSize
public import QED.FourLoop.LoopB.PathPos
public import QED.FourLoop.LoopC.Words

/-!
# Group IV(c): the lines on the path

The energies of the momenta `k₁`, `k₃` and `r` are moved by `pathC`, the momentum `l` of the closed
loop is not moved and carries the additional component `t`.

* `coefC h`: the coefficients of the line `h`; `momOf v k`: the real momentum of a combination
  `v` of the momenta, without the external momentum; `shiftOf v s`: the shift of its energy;
* `lenAt_sq_eq`: the square of the length of a combination, for any shift; `re_line`: the real part
  of a line, for any shift;
* `le_re_photon`, `le_re_electron`, `le_re_pair`, `le_re_low`, `le_re_loop`: **lower bounds of the
  real parts on the path**;
* `len_photon_le`, `len_electron_le`, `len_loop_le`: upper bounds of the lengths;
* `inv_re_pair_le`: the inverse of the real part of an electron line with two momenta is at most
  twice the weight `pathElec` at the sum of the momenta.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB
open QED.FourLoop.LoopB.Link (compAt lenAt lenAt_nonneg lenAt_sq len len_nonneg len_sq
  len_div_nonneg shift_mem abs_shift_sub_le abs_len_sub_le pathElec)

/-- The shift of the energies on the path. -/
noncomputable abbrev pathC : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ := pathShiftOn {0, 1, 3}

/-- The coefficients of a line. -/
def coefC (h : Fin 13) : Mom := fun a => (Unions.secC.var h).u.getD a 0

/-- The momentum of a combination without the external momentum. -/
noncomputable def momOf (v : Mom) (k : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ∑ i : Fin 4, (v i.castSucc : ℝ) • k i

/-- The shift of the energy of a combination. -/
noncomputable def shiftOf (v : Mom) (s : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (v i.castSucc : ℝ) * s i + v 4

section General

variable (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (v : Mom) (x : Point)

theorem compAt_zero : compAt σ x v 0 =
    (momOf v x.1 0 : ℂ) - Complex.I * shiftOf v (σ (spatial x.1)) := by
  simp only [compAt, momAt, momOf, shiftOf, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc,
    Fin.snoc_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (0 : Fin 5) = (0 : Fin 4).castSucc from rfl]
  simp only [Fin.snoc_castSucc, Fin.cons_zero]
  push_cast
  simp only [Fin.sum_univ_four]
  simp
  ring

theorem compAt_succ (b : Fin 3) :
    compAt σ x v b.succ.castSucc = (momOf v x.1 b.succ : ℂ) := by
  simp only [compAt, momAt, momOf, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc,
    Fin.snoc_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
  fin_cases b <;> simp

theorem compAt_last : compAt σ x v (Fin.last 4) = ((v 2 * x.2 : ℝ) : ℂ) := by
  simp only [compAt, momAt, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc, Fin.snoc_last]
  simp

/-- **The square of the length of a combination**, for any shift of the energies. -/
theorem lenAt_sq_eq : lenAt σ x v ^ 2 =
    ∑ μ, momOf v x.1 μ ^ 2 + (v 2 * x.2) ^ 2 + shiftOf v (σ (spatial x.1)) ^ 2 := by
  rw [lenAt_sq, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := 3), compAt_last,
    show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, compAt_zero,
    Fin.sum_univ_succ (n := 3) (f := fun μ => momOf v x.1 μ ^ 2)]
  simp only [compAt_succ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The constant of a line. -/
noncomputable def massC (M : ℝ) (h : Fin 13) : ℝ := (formU M).m (linesU h)

theorem isLine_secC : ∀ h : Fin 13, (Unions.secC.var h).isLine 4 = true := by decide

/-- **A line is the sum of the squares of its components** and a constant. -/
theorem lineAt_path (M : ℝ) (h : Fin 13) : (formU M).lineAt (gramAt σ 2 x) (linesU h) =
    ∑ μ, compAt σ x (coefC h) μ ^ 2 + (massC M h : ℝ) := by
  have hB (a b : Fin 5) : (formU M).B (linesU h) a b = coefC h a * coefC h b := by
    have h1 := congrFun (congrFun (Sec.form_line (S := Unions.secC) (L := 4) (t := M ^ 2)
      (h := linesU h) (isLine_secC h)) a) b
    exact h1
  rw [GaussForm.lineAt]
  congr 1
  simp only [hB, gramAt, compAt, sq, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  push_cast
  ring

/-- **The real part of a line**, for any shift of the energies. -/
theorem re_line (M : ℝ) (h : Fin 13) : ((formU M).lineAt (gramAt σ 2 x) (linesU h)).re =
    ∑ μ, momOf (coefC h) x.1 μ ^ 2 + (coefC h 2 * x.2) ^ 2 -
      shiftOf (coefC h) (σ (spatial x.1)) ^ 2 + massC M h := by
  rw [lineAt_path, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := 3), compAt_last,
    show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, compAt_zero]
  simp only [compAt_succ, Fin.sum_univ_succ (n := 3) (f := fun μ => momOf (coefC h) x.1 μ ^ 2),
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.add_re, Complex.ofReal_re]
  simp [sq]
  ring

end General

/-! ### The shift -/

/-- The size of the shift. -/
noncomputable def half (r : ℝ) : ℝ := r / (2 * (1 + r))

theorem half_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ half r := (shift_mem r hr).1
theorem half_le {r : ℝ} (hr : 0 ≤ r) : half r ≤ 1 / 2 := (shift_mem r hr).2.1
theorem half_le_half {r : ℝ} (hr : 0 ≤ r) : half r ≤ r / 2 := (shift_mem r hr).2.2

theorem two_mul_half {r : ℝ} (hr : 0 ≤ r) : 2 * half r = r / (1 + r) := by
  unfold half
  field_simp

theorem half_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : half r ≤ half s := by
  have hs : 0 ≤ s := hr.trans h
  unfold half
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem half_add_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : half (r + s) ≤ half r + half s := by
  have h1 : r / (2 * (1 + (r + s))) ≤ half r :=
    div_le_div_of_nonneg_left hr (by positivity) (by linarith)
  have h2 : s / (2 * (1 + (r + s))) ≤ half s :=
    div_le_div_of_nonneg_left hs (by positivity) (by linarith)
  unfold half at h1 h2 ⊢
  rw [add_div]
  exact add_le_add h1 h2

theorem len_add_le (p q : Fin 3 → ℝ) : len (p + q) ≤ len p + len q := by
  have h := (le_abs_self _).trans (abs_len_sub_le (p + q) q)
  rw [add_sub_cancel_right] at h
  linarith

theorem pathC_eq (q : Fin 4 → Fin 3 → ℝ) :
    pathC q = ![-half (len (q 0)), -half (len (q 1)), 0, -half (len (q 3))] := by
  funext i
  fin_cases i <;> simp [pathShiftOn, len, half]

/-! ### The lines -/

theorem coefC_eq (h : Fin 13) : coefC h = (![![1, 0, 0, 0, 0], ![-1, 1, 0, 0, 0], ![0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0], ![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![0, 0, 0, 1, 1], ![1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 1], ![0, 0, 1, 0, 0], ![1, 0, 1, 0, 0], ![0, 1, 1, 0, 0], ![0, 0, 0, 1, 0]] :
      Fin 13 → Mom) h := by
  revert h
  decide

theorem massC_eq (M : ℝ) (h : Fin 13) :
    massC M h = (![0, 0, 0, 0, 1, 1, 1, 1, 1, M ^ 2, M ^ 2, M ^ 2, 1] : Fin 13 → ℝ) h := by
  change ((Unions.secC.var h).a : ℝ) + (Unions.secC.var h).b * M ^ 2 = _
  fin_cases h <;> simp [Unions.secC, Sec.var]

/-- The momenta of the lines. -/
theorem momOf_coefC (h : Fin 13) (k : Fin 4 → Fin 4 → ℝ) : momOf (coefC h) k =
    (![k 0, k 1 - k 0, k 1, k 3, k 0, k 1, k 3, k 0 + k 3, k 1 + k 3, k 2, k 0 + k 2, k 1 + k 2,
      k 3] : Fin 13 → Fin 4 → ℝ) h := by
  rw [coefC_eq]
  fin_cases h <;> funext μ <;> simp [momOf, Fin.sum_univ_four]
  ring

/-- The coefficient of `t`. -/
theorem coefC_two (h : Fin 13) :
    coefC h 2 = (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0] : Fin 13 → ℤ) h := by
  revert h
  decide

/-- The shifts of the lines on the path. -/
theorem shiftOf_coefC (h : Fin 13) (q : Fin 4 → Fin 3 → ℝ) : shiftOf (coefC h) (pathC q) =
    (![-half (len (q 0)), half (len (q 0)) - half (len (q 1)), -half (len (q 1)),
      -half (len (q 3)), 1 - half (len (q 0)), 1 - half (len (q 1)), 1 - half (len (q 3)),
      1 - half (len (q 0)) - half (len (q 3)), 1 - half (len (q 1)) - half (len (q 3)), 0,
      -half (len (q 0)), -half (len (q 1)), -half (len (q 3))] : Fin 13 → ℝ) h := by
  rw [coefC_eq, pathC_eq]
  fin_cases h <;> simp [shiftOf, Fin.sum_univ_four] <;> ring

/-- The spatial length of a momentum, and the sum of all squares. -/
theorem sum_sq_eq (v : Fin 4 → ℝ) : ∑ μ, v μ ^ 2 = v 0 ^ 2 + len (fun b => v b.succ) ^ 2 := by
  rw [len_sq, Fin.sum_univ_succ (n := 3)]

/-- The shift of a massless line is at most half its spatial part. -/
theorem shift_photon_le (h : Fin 13) (hh : h.val < 4) (k : Fin 4 → Fin 4 → ℝ) :
    shiftOf (coefC h) (pathC (spatial k)) ^ 2 ≤ (∑ μ, momOf (coefC h) k μ ^ 2) / 4 := by
  have key (u : Fin 4 → ℝ) (c : ℝ) (hu : |c| ≤ len (fun b => u b.succ) / 2) :
      c ^ 2 ≤ (∑ μ, u μ ^ 2) / 4 := by
    have := sq_le_sq' (by linarith [neg_abs_le c]) ((le_abs_self c).trans hu)
    rw [sum_sq_eq]
    nlinarith [sq_nonneg (u 0)]
  refine key _ _ ?_
  rw [momOf_coefC, shiftOf_coefC]
  have h0 (i) := half_nonneg (len_nonneg (spatial k i))
  have h1 (i) := half_le_half (len_nonneg (spatial k i))
  have hl : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · change |-half (len (spatial k 0))| ≤ len (spatial k 0) / 2
    rw [abs_neg, abs_of_nonneg (h0 0)]
    exact h1 0
  · change |half (len (spatial k 0)) - half (len (spatial k 1))| ≤
      len (spatial k 1 - spatial k 0) / 2
    rw [abs_sub_comm]
    exact (abs_shift_sub_le (len_nonneg _) (len_nonneg _)).trans
      (div_le_div_of_nonneg_right (abs_len_sub_le _ _) zero_le_two)
  · change |-half (len (spatial k 1))| ≤ len (spatial k 1) / 2
    rw [abs_neg, abs_of_nonneg (h0 1)]
    exact h1 1
  · change |-half (len (spatial k 3))| ≤ len (spatial k 3) / 2
    rw [abs_neg, abs_of_nonneg (h0 3)]
    exact h1 3

variable {M : ℝ}

/-- **The massless lines on the path.** -/
theorem le_re_photon (h : Fin 13) (hh : h.val < 4) (x : Point) :
    3 / 4 * ∑ μ, momOf (coefC h) x.1 μ ^ 2 ≤
      ((formU M).lineAt (gramAt pathC 2 x) (linesU h)).re := by
  have h1 := shift_photon_le h hh x.1
  have h2 : massC M h = 0 := by
    rw [massC_eq]
    have hl : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hl with rfl | rfl | rfl | rfl <;> rfl
  rw [re_line, h2]
  nlinarith [sq_nonneg ((coefC h 2 : ℝ) * x.2)]

/-- **The length of a massless line on the path is at most the root of the line.** -/
theorem len_photon_le (h : Fin 13) (hh : h.val < 4) (x : Point) :
    lenAt pathC x (coefC h) ^ 2 ≤ 2 * ((formU M).lineAt (gramAt pathC 2 x) (linesU h)).re := by
  have h1 := shift_photon_le h hh x.1
  have h2 := le_re_photon (M := M) h hh x
  have h3 : (coefC h 2 : ℝ) = 0 := by
    rw [coefC_two]
    have hl : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hl with rfl | rfl | rfl | rfl <;> simp
  rw [lenAt_sq_eq, h3]
  nlinarith

/-- The index of the momentum of an electron line with one momentum. -/
def elecIx : Fin 3 → Fin 4 := ![0, 1, 3]

/-- The number of an electron line with one momentum. -/
def elecLine : Fin 3 → Fin 13 := ![4, 5, 6]

/-- **The electron lines with one momentum on the path.** -/
theorem le_re_electron (i : Fin 3) (x : Point) :
    ∑ μ, x.1 (elecIx i) μ ^ 2 + half (len (spatial x.1 (elecIx i))) ≤
      ((formU M).lineAt (gramAt pathC 2 x) (linesU (elecLine i))).re := by
  have key (P s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) : P + s ≤ P + 0 - (1 - s) ^ 2 + 1 := by
    nlinarith
  have h0 := key (∑ μ, x.1 (elecIx i) μ ^ 2) _ (half_nonneg (len_nonneg (spatial x.1 (elecIx i))))
    (half_le (len_nonneg _))
  refine h0.trans (le_of_eq ?_)
  rw [re_line, momOf_coefC, shiftOf_coefC, coefC_two, massC_eq]
  fin_cases i <;> simp [elecIx, elecLine]

/-- The index of the first momentum of an electron line with two momenta. -/
def pairIx : Fin 2 → Fin 4 := ![0, 1]

/-- The number of an electron line with two momenta. -/
def pairLine : Fin 2 → Fin 13 := ![7, 8]

/-- **The electron lines with two momenta on the path.** Both shifts are gained. -/
theorem le_re_pair (i : Fin 2) (x : Point) :
    ∑ μ, (x.1 (pairIx i) + x.1 3) μ ^ 2 + (half (len (spatial x.1 (pairIx i))) +
      half (len (spatial x.1 3))) ≤
      ((formU M).lineAt (gramAt pathC 2 x) (linesU (pairLine i))).re := by
  have key (P s r : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
      P + (s + r) ≤ P + 0 - (1 - s - r) ^ 2 + 1 := by nlinarith
  have h0 := key (∑ μ, (x.1 (pairIx i) + x.1 3) μ ^ 2) _ _
    (half_nonneg (len_nonneg (spatial x.1 (pairIx i)))) (half_le (len_nonneg _))
    (half_nonneg (len_nonneg (spatial x.1 3))) (half_le (len_nonneg _))
  refine h0.trans (le_of_eq ?_)
  rw [re_line, momOf_coefC, shiftOf_coefC, coefC_two, massC_eq]
  fin_cases i <;> simp [pairIx, pairLine]

/-- **The line of the inner photon with the constant `1`.** -/
theorem le_re_low (x : Point) : ∑ μ, x.1 3 μ ^ 2 + 3 / 4 ≤
    ((formU M).lineAt (gramAt pathC 2 x) (linesU 12)).re := by
  have h0 := half_nonneg (len_nonneg (spatial x.1 3))
  have h1 := half_le (len_nonneg (spatial x.1 3))
  rw [re_line, momOf_coefC, shiftOf_coefC, coefC_two, massC_eq]
  simp
  nlinarith

/-- The shift of a line of the closed loop is at most `1 / 2`. -/
theorem shift_loop_le (h : Fin 13) (hh : h = 9 ∨ h = 10 ∨ h = 11) (q : Fin 4 → Fin 3 → ℝ) :
    shiftOf (coefC h) (pathC q) ^ 2 ≤ 1 / 4 := by
  have h0 (i) := half_nonneg (len_nonneg (q i))
  have h1 (i) := half_le (len_nonneg (q i))
  rw [shiftOf_coefC]
  rcases hh with rfl | rfl | rfl <;> simp
  · nlinarith [h0 0, h1 0]
  · nlinarith [h0 1, h1 1]

/-- **The lines of the closed loop on the path.** -/
theorem le_re_loop (h : Fin 13) (hh : h = 9 ∨ h = 10 ∨ h = 11) (x : Point) :
    ∑ μ, momOf (coefC h) x.1 μ ^ 2 + x.2 ^ 2 + (M ^ 2 - 1 / 4) ≤
      ((formU M).lineAt (gramAt pathC 2 x) (linesU h)).re := by
  have h1 := shift_loop_le h hh (spatial x.1)
  have h2 : massC M h = M ^ 2 := by
    rw [massC_eq]
    rcases hh with rfl | rfl | rfl <;> rfl
  have h3 : (coefC h 2 : ℝ) = 1 := by
    rw [coefC_two]
    rcases hh with rfl | rfl | rfl <;> simp
  rw [re_line, h2, h3, one_mul]
  linarith

/-- The length of a line of the closed loop on the path. -/
theorem len_loop_le (h : Fin 13) (hh : h = 9 ∨ h = 10 ∨ h = 11) (x : Point) :
    lenAt pathC x (coefC h) ^ 2 ≤ ∑ μ, momOf (coefC h) x.1 μ ^ 2 + x.2 ^ 2 + 1 / 4 := by
  have h1 := shift_loop_le h hh (spatial x.1)
  have h3 : (coefC h 2 : ℝ) = 1 := by
    rw [coefC_two]
    rcases hh with rfl | rfl | rfl <;> simp
  rw [lenAt_sq_eq, h3, one_mul]
  linarith

/-- The length of an electron line on the path. -/
theorem len_electron_le (h : Fin 13) (h4 : 4 ≤ h.val) (h8 : h.val ≤ 8) (x : Point) :
    lenAt pathC x (coefC h) ^ 2 ≤ ∑ μ, momOf (coefC h) x.1 μ ^ 2 + 1 := by
  have h0 (i) := half_nonneg (len_nonneg (spatial x.1 i))
  have h1 (i) := half_le (len_nonneg (spatial x.1 i))
  have h3 : (coefC h 2 : ℝ) = 0 := by
    rw [coefC_two]
    have hl : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp
  have h5 : shiftOf (coefC h) (pathC (spatial x.1)) ^ 2 ≤ 1 := by
    rw [shiftOf_coefC]
    have hl : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp <;>
      rw [abs_le] <;> constructor <;> linarith [h0 0, h1 0, h0 1, h1 1, h0 3, h1 3]
  rw [lenAt_sq_eq, h3]
  linarith

/-! ### The weight of an electron line -/

theorem inv_pathElec (v : Fin 4 → ℝ) : (pathElec v)⁻¹ =
    3 / 4 * ∑ μ, v μ ^ 2 + 2 * half (len fun b => v b.succ) := by
  rw [pathElec, inv_inv, two_mul_half (len_nonneg _)]

theorem inv_re_le_pathElec {v : Fin 4 → ℝ} (hv : v ≠ 0) {R : ℝ}
    (h : ∑ μ, v μ ^ 2 + half (len fun b => v b.succ) ≤ R) : R⁻¹ ≤ 2 * pathElec v := by
  have h1 := QED.FourLoop.LoopB.Link.sum_sq_pos hv
  have h2 := half_nonneg (len_nonneg fun b => v b.succ)
  have h3 : pathElec v = (3 / 4 * ∑ μ, v μ ^ 2 + 2 * half (len fun b => v b.succ))⁻¹ := by
    rw [← inv_pathElec, inv_inv]
  rw [h3, show (2 : ℝ) = (1 / 2)⁻¹ by norm_num, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  norm_num
  linarith

/-- The inverse of the real part of an electron line with one momentum. -/
theorem inv_re_electron_le (i : Fin 3) (x : Point) (hx : x.1 (elecIx i) ≠ 0) :
    (((formU M).lineAt (gramAt pathC 2 x) (linesU (elecLine i))).re)⁻¹ ≤
      2 * pathElec (x.1 (elecIx i)) := inv_re_le_pathElec hx (le_re_electron i x)

/-- **The inverse of the real part of an electron line with two momenta** is at most twice the
weight at the sum of the momenta. -/
theorem inv_re_pair_le (i : Fin 2) (x : Point) (hx : x.1 (pairIx i) + x.1 3 ≠ 0) :
    (((formU M).lineAt (gramAt pathC 2 x) (linesU (pairLine i))).re)⁻¹ ≤
      2 * pathElec (x.1 (pairIx i) + x.1 3) := by
  refine inv_re_le_pathElec hx (le_trans ?_ (le_re_pair i x))
  have h1 := half_mono (len_nonneg _) (len_add_le (spatial x.1 (pairIx i)) (spatial x.1 3))
  have h2 := half_add_le (len_nonneg (spatial x.1 (pairIx i))) (len_nonneg (spatial x.1 3))
  exact add_le_add le_rfl (h1.trans h2)

end QED.FourLoop.LoopC

end
