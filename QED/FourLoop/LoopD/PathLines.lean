/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.PathLines
public import QED.FourLoop.LoopD.Values

/-!
# Group IV(d): the lines on the path

The energies of `k₀, k₁, k₂` are moved by `r / (4 (1 + r))`, with the length `r` of the spatial
part. This is half of the shift `r / (2 (1 + r))` which is used for the groups IV(b) and IV(c). The
loop momentum `l` stays real and has the additional component.

* `gramD`: the scalar products on this path; `sizeSq`: the square of the real part of a line;
  `lineRest`: what a line has in addition to the square;
* `compD`, `lenD`: the components and the length of a combination of the momenta;
* `re_lineD`: the real part of a line;
* `lineBound`: **each line has the real part at least `1 / 2 * (sizeSq + lineRest)`**;
* `lenD_photon_le`, `lenD_electron_le`, `lenD_loop_le`: the lengths of the momenta.
-/

@[expose] public section

noncomputable section

open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LoopB.Link (len len_nonneg len_sq abs_shift_sub_le abs_len_sub_le)
open QED.FourLoop.LoopC (Mom momOf shiftOf)

namespace QED.FourLoop.LoopD

/-- The scalar products on the path with the shift `r / (4 (1 + r))` of the energies. -/
def gramD (x : Point) : Fin 5 → Fin 5 → ℂ := gramAt pathD 3 x

/-- The square of the real part of the momentum of the line `n`. -/
def sizeSq (F : Fin 3) (n : ℕ) (x : Point) : ℝ :=
  (∑ μ, (∑ i : Fin 4, (rowU F n i.castSucc : ℝ) * x.1 i μ) ^ 2) + (rowU F n 3 * x.2) ^ 2

/-- What a line has in addition to the square: the mass, or for an electron on the path the length
of the spatial part. -/
def lineRest (n : ℕ) (x : Point) : ℝ :=
  let r (i : Fin 4) : ℝ := lengthS (QED.DimReg.spatial x.1 i)
  if n < 4 then 0 else if n = 4 then r 0 / (1 + r 0) else if n = 5 then r 1 / (1 + r 1) else
    if n = 6 then r 2 / (1 + r 2) else 1

/-! ### Components -/

/-- The component of a combination of the momenta. -/
def compD (x : Point) (v : Mom) (μ : Fin 5) : ℂ := ∑ a, (v a : ℂ) * momAt pathD 3 x a μ

/-- The length of a combination of the momenta. -/
def lenD (x : Point) (v : Mom) : ℝ := √(∑ μ, ‖compD x v μ‖ ^ 2)

theorem lenD_nonneg (x : Point) (v : Mom) : 0 ≤ lenD x v := Real.sqrt_nonneg _

theorem dotOf_gramD (x : Point) (v w : Mom) :
    LoopC.dotOf (gramD x) v w = ∑ μ, compD x v μ * compD x w μ := by
  simp only [LoopC.dotOf, gramD, gramAt, compD, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem norm_dotOf_le (x : Point) (v w : Mom) :
    ‖LoopC.dotOf (gramD x) v w‖ ≤ lenD x v * lenD x w := by
  rw [dotOf_gramD]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem compD_zero (x : Point) (v : Mom) : compD x v 0 =
    (momOf v x.1 0 : ℂ) - Complex.I * shiftOf v (pathD (QED.DimReg.spatial x.1)) := by
  simp only [compD, momAt, momOf, shiftOf, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc,
    Fin.snoc_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (0 : Fin 5) = (0 : Fin 4).castSucc from rfl]
  simp only [Fin.snoc_castSucc, Fin.cons_zero]
  push_cast
  simp only [Fin.sum_univ_four]
  simp
  ring

theorem compD_succ (x : Point) (v : Mom) (b : Fin 3) :
    compD x v b.succ.castSucc = (momOf v x.1 b.succ : ℂ) := by
  simp only [compD, momAt, momOf, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc,
    Fin.snoc_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
  fin_cases b <;> simp

theorem compD_last (x : Point) (v : Mom) :
    compD x v (Fin.last 4) = ((v 3 * x.2 : ℝ) : ℂ) := by
  simp only [compD, momAt, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc, Fin.snoc_last]
  simp

/-- The square of the length of a combination. -/
theorem lenD_sq (x : Point) (v : Mom) : lenD x v ^ 2 = ∑ μ, momOf v x.1 μ ^ 2 +
    (v 3 * x.2) ^ 2 + shiftOf v (pathD (QED.DimReg.spatial x.1)) ^ 2 := by
  rw [lenD, Real.sq_sqrt (by positivity), Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := 3),
    compD_last, show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, compD_zero,
    Fin.sum_univ_succ (n := 3) (f := fun μ => momOf v x.1 μ ^ 2)]
  simp only [compD_succ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem sizeSq_eq (F : Fin 3) (n : ℕ) (x : Point) : sizeSq F n x =
    ∑ μ, momOf (rowU F n) x.1 μ ^ 2 + (rowU F n 3 * x.2) ^ 2 := by
  simp only [sizeSq, momOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- A line is the sum of the squares of its components and a constant. -/
theorem lineAt_pathD (F : Fin 3) (n : Fin 14) (x : Point) :
    (formU F).lineAt (gramD x) (linesU n) =
      ∑ μ, compD x (rowU F n) μ ^ 2 + (massU n : ℂ) := by
  rw [GaussForm.lineAt, form_line, mass_eq]
  congr 1
  have h := dotOf_gramD x (rowU F n) (rowU F n)
  simp only [LoopC.dotOf] at h
  simp only [sq, ← h, Matrix.vecMulVec_apply, lineU]
  push_cast
  rfl

/-- **The real part of a line.** -/
theorem re_lineD (F : Fin 3) (n : Fin 14) (x : Point) :
    ((formU F).lineAt (gramD x) (linesU n)).re =
      sizeSq F n x - shiftOf (rowU F n) (pathD (QED.DimReg.spatial x.1)) ^ 2 + massU n := by
  rw [lineAt_pathD, sizeSq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := 3), compD_last,
    show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, compD_zero]
  simp only [compD_succ, Fin.sum_univ_succ (n := 3) (f := fun μ => momOf (rowU F n) x.1 μ ^ 2),
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.add_re, Complex.ofReal_re]
  simp [sq]
  ring

/-! ### The shift -/

theorem lengthS_eq (q : Fin 3 → ℝ) : lengthS q = len q := rfl

theorem shiftS_nonneg (q : Fin 3 → ℝ) : 0 ≤ shiftS q := by
  have := len_nonneg q
  rw [shiftS, lengthS_eq]
  positivity

theorem shiftS_le (q : Fin 3 → ℝ) : shiftS q ≤ 1 / 4 := by
  have := len_nonneg q
  rw [shiftS, lengthS_eq, div_le_iff₀ (by positivity)]
  linarith

theorem shiftS_eq (q : Fin 3 → ℝ) : shiftS q = 1 / 4 * (len q / (1 + len q)) := by
  have := len_nonneg q
  rw [shiftS, lengthS_eq]
  field_simp

theorem shiftS_le_len (q : Fin 3 → ℝ) : shiftS q ≤ len q / 4 := by
  have := len_nonneg q
  rw [shiftS, lengthS_eq]
  exact div_le_div_of_nonneg_left this (by norm_num) (by linarith)

/-- The shift changes at most a quarter as fast as the momentum. -/
theorem abs_shiftS_sub_le (p q : Fin 3 → ℝ) : |shiftS p - shiftS q| ≤ len (p - q) / 4 := by
  have h1 := abs_shift_sub_le (len_nonneg p) (len_nonneg q)
  have h2 := abs_len_sub_le p q
  have e (q : Fin 3 → ℝ) : shiftS q = len q / (2 * (1 + len q)) / 2 := by
    have := len_nonneg q
    rw [shiftS, lengthS_eq]
    field_simp
    ring
  rw [e, e, ← sub_div, abs_div, abs_two]
  linarith

/-! ### The kinds of lines -/

theorem rowU_eq_k (F : Fin 3) (j : Fin 3) : rowU F (11 + j.val) = k j := by
  fin_cases j <;> rfl

theorem rowU_eq_el (F : Fin 3) (j : Fin 3) : rowU F (4 + j.val) = LoopC.ext + k j := by
  fin_cases j <;> rfl

/-- The shift of the momentum `k j`. -/
theorem shiftOf_k (j : Fin 3) (q : Fin 4 → Fin 3 → ℝ) :
    shiftOf (k j) (pathD q) = -shiftS (q j.castSucc) := by
  fin_cases j <;> simp [shiftOf, k, Fin.sum_univ_four, pathD]

theorem shiftOf_el (j : Fin 3) (q : Fin 4 → Fin 3 → ℝ) :
    shiftOf (LoopC.ext + k j) (pathD q) = 1 - shiftS (q j.castSucc) := by
  fin_cases j <;> simp [shiftOf, k, LoopC.ext, Fin.sum_univ_four, pathD] <;> ring

theorem momOf_k (j : Fin 3) (q : Fin 4 → Fin 4 → ℝ) : momOf (k j) q = q j.castSucc := by
  fin_cases j <;> simp [momOf, k, Fin.sum_univ_four]

theorem momOf_el (j : Fin 3) (q : Fin 4 → Fin 4 → ℝ) :
    momOf (LoopC.ext + k j) q = q j.castSucc := by
  fin_cases j <;> simp [momOf, k, LoopC.ext, Fin.sum_univ_four]

/-- The shift of a photon is at most a quarter of its spatial part. -/
theorem shift_photon_le (F : Fin 3) (n : Fin 14) (hn : n.val < 4) (q : Fin 4 → Fin 4 → ℝ) :
    shiftOf (rowU F n) (pathD (QED.DimReg.spatial q)) ^ 2 ≤
      (∑ μ, momOf (rowU F n) q μ ^ 2) / 16 := by
  have key (u : Fin 4 → ℝ) (c : ℝ) (hu : |c| ≤ len (fun b => u b.succ) / 4) :
      c ^ 2 ≤ (∑ μ, u μ ^ 2) / 16 := by
    have := sq_le_sq' (by linarith [neg_abs_le c]) ((le_abs_self c).trans hu)
    rw [LoopC.sum_sq_eq]
    nlinarith [sq_nonneg (u 0)]
  refine key _ _ ?_
  have hl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have two (i j : Fin 3) : |shiftOf (k i - k j) (pathD (QED.DimReg.spatial q))| ≤
      len (fun b => momOf (k i - k j) q b.succ) / 4 := by
    have e1 : shiftOf (k i - k j) (pathD (QED.DimReg.spatial q)) =
        shiftS (QED.DimReg.spatial q j.castSucc) - shiftS (QED.DimReg.spatial q i.castSucc) := by
      have : shiftOf (k i - k j) (pathD (QED.DimReg.spatial q)) =
          shiftOf (k i) (pathD (QED.DimReg.spatial q)) -
            shiftOf (k j) (pathD (QED.DimReg.spatial q)) := by
        simp [shiftOf, Fin.sum_univ_four]
        ring
      rw [this, shiftOf_k, shiftOf_k]
      ring
    have e2 : (fun b : Fin 3 => momOf (k i - k j) q b.succ) =
        QED.DimReg.spatial q i.castSucc - QED.DimReg.spatial q j.castSucc := by
      have : momOf (k i - k j) q = momOf (k i) q - momOf (k j) q := by
        funext μ
        simp [momOf, Fin.sum_univ_four]
        ring
      rw [this, momOf_k, momOf_k]
      rfl
    rw [e1, e2, abs_sub_comm]
    exact abs_shiftS_sub_le _ _
  have one (j : Fin 3) : |shiftOf (k j) (pathD (QED.DimReg.spatial q))| ≤
      len (fun b => momOf (k j) q b.succ) / 4 := by
    rw [shiftOf_k, momOf_k, abs_neg, abs_of_nonneg (shiftS_nonneg _)]
    exact shiftS_le_len _
  rcases hl with rfl | rfl | rfl | rfl
  · exact one 0
  · exact two 1 0
  · exact two 2 1
  · exact one 2

/-- The shift of a line of the closed loop is at most `1 / 2`. -/
theorem shift_loop_le (F : Fin 3) (n : Fin 14) (h7 : 7 ≤ n.val) (h10 : n.val ≤ 10)
    (q : Fin 4 → Fin 3 → ℝ) : shiftOf (rowU F n) (pathD q) ^ 2 ≤ 1 / 4 := by
  have h0 (i : Fin 4) := shiftS_nonneg (q i)
  have h1 (i : Fin 4) := shiftS_le (q i)
  have key {c : ℝ} (h : |c| ≤ 1 / 2) : c ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (by linarith [neg_abs_le c]) ((le_abs_self c).trans h)
    linarith
  refine key ?_
  have hl : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hl with rfl | rfl | rfl | rfl <;> fin_cases F <;>
    simp [shiftOf, rowU, ring, k, l, Fin.sum_univ_four, pathD] <;>
    rw [abs_le] <;> constructor <;>
    linarith [h0 0, h0 1, h0 2, h1 0, h1 1, h1 2]

/-! ### The bound -/

/-- **The lines on the path.** -/
theorem lineBound (F : Fin 3) (n : Fin 14) (x : Point) :
    1 / 2 * (sizeSq F n x + lineRest n x) ≤ ((formU F).lineAt (gramD x) (linesU n)).re := by
  have hS : 0 ≤ sizeSq F n x := by unfold sizeSq; positivity
  rw [re_lineD]
  have hn : n.val < 4 ∨ (∃ j : Fin 3, n.val = 4 + j.val) ∨ (7 ≤ n.val ∧ n.val ≤ 10) ∨
      ∃ j : Fin 3, n.val = 11 + j.val := by
    have := n.2
    rcases Nat.lt_or_ge n.val 4 with h | h
    · exact .inl h
    rcases Nat.lt_or_ge n.val 7 with h | h
    · exact .inr (.inl ⟨⟨n.val - 4, by omega⟩, by simp only; omega⟩)
    rcases Nat.lt_or_ge n.val 11 with h | h
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · exact .inr (.inr (.inr ⟨⟨n.val - 11, by omega⟩, by simp only; omega⟩))
  have hm (h : 4 ≤ n.val) : massU n = 1 := by
    rw [massU, ite_eq_right (by rw [Fin.lt_def]; exact not_lt.2 h)]
  rcases hn with h | ⟨j, h⟩ | h | ⟨j, h⟩
  · have h1 := shift_photon_le F n h x.1
    have h2 : massU n = 0 := ite_eq_left (by rw [Fin.lt_def]; exact h)
    have h3 : lineRest n x = 0 := by simp only [lineRest, h, ite_true]
    have h4 : ∑ μ, momOf (rowU F n) x.1 μ ^ 2 ≤ sizeSq F n x := by
      rw [sizeSq_eq]
      linarith [sq_nonneg ((rowU F n 3 : ℝ) * x.2)]
    rw [h2, h3]
    linarith
  · have h1 : lineRest n x = 4 * shiftS (QED.DimReg.spatial x.1 j.castSucc) := by
      rw [shiftS_eq, h]
      fin_cases j <;> simp [lineRest, lengthS_eq]
    have h2 := shiftS_nonneg (QED.DimReg.spatial x.1 j.castSucc)
    have h3 := shiftS_le_len (QED.DimReg.spatial x.1 j.castSucc)
    have h4 : len (QED.DimReg.spatial x.1 j.castSucc) ^ 2 ≤ sizeSq F n x := by
      rw [sizeSq_eq, h, rowU_eq_el, momOf_el, LoopC.sum_sq_eq]
      change _ ≤ _ + len (QED.DimReg.spatial x.1 j.castSucc) ^ 2 + _
      nlinarith [sq_nonneg (x.1 j.castSucc 0),
        sq_nonneg (((LoopC.ext + k j) 3 : ℝ) * x.2)]
    rw [hm (by omega), h1, h, rowU_eq_el, shiftOf_el, ← h]
    nlinarith [len_nonneg (QED.DimReg.spatial x.1 j.castSucc)]
  · have h1 := shift_loop_le F n h.1 h.2 (QED.DimReg.spatial x.1)
    have h2 : lineRest n x = 1 := by
      have a : ¬ n.val < 4 := by omega
      have b : n.val ≠ 4 := by omega
      have c : n.val ≠ 5 := by omega
      have d : n.val ≠ 6 := by omega
      simp only [lineRest, a, b, c, d, ite_false]
    rw [hm (by omega), h2]
    linarith
  · have h1 := shiftS_nonneg (QED.DimReg.spatial x.1 j.castSucc)
    have h3 := shiftS_le (QED.DimReg.spatial x.1 j.castSucc)
    have h2 : lineRest n x = 1 := by
      have a : ¬ n.val < 4 := by omega
      have b : n.val ≠ 4 := by omega
      have c : n.val ≠ 5 := by omega
      have d : n.val ≠ 6 := by omega
      simp only [lineRest, a, b, c, d, ite_false]
    rw [hm (by omega), h2, h, rowU_eq_k, shiftOf_k, ← h]
    nlinarith

/-! ### The lengths -/

theorem sum_sq_le (v : Fin 4 → ℝ) : ∑ μ, v μ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  have h (μ : Fin 4) : v μ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v μ) 2
  rw [Fin.sum_univ_four]
  linarith [h 0, h 1, h 2, h 3]

/-- The length of `k j` on the path. -/
theorem lenD_photon_le (j : Fin 3) (x : Point) : lenD x (k j) ≤ 3 * ‖x.1 j.castSucc‖ := by
  have h1 := lenD_sq x (k j)
  have h2 : (k j 3 : ℝ) = 0 := by fin_cases j <;> simp [k]
  have h3 := sum_sq_le (x.1 j.castSucc)
  have h5 := shiftS_nonneg (QED.DimReg.spatial x.1 j.castSucc)
  have h6 := shiftS_le_len (QED.DimReg.spatial x.1 j.castSucc)
  have h7 : len (QED.DimReg.spatial x.1 j.castSucc) ^ 2 ≤ ∑ μ, x.1 j.castSucc μ ^ 2 := by
    rw [LoopC.sum_sq_eq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [momOf_k, shiftOf_k, h2] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [len_nonneg (QED.DimReg.spatial x.1 j.castSucc)]

/-- The length of the momentum of an electron on the path. -/
theorem lenD_electron_le (j : Fin 3) (x : Point) :
    lenD x (LoopC.ext + k j) ≤ 2 * (1 + ‖x.1 j.castSucc‖) := by
  have h1 := lenD_sq x (LoopC.ext + k j)
  have h2 : ((LoopC.ext + k j) 3 : ℝ) = 0 := by fin_cases j <;> simp [k, LoopC.ext]
  have h3 := sum_sq_le (x.1 j.castSucc)
  have h5 := shiftS_nonneg (QED.DimReg.spatial x.1 j.castSucc)
  have h6 := shiftS_le (QED.DimReg.spatial x.1 j.castSucc)
  rw [momOf_el, shiftOf_el, h2] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [norm_nonneg (x.1 j.castSucc)]

/-- The length of the external momentum. -/
theorem lenD_ext (x : Point) : lenD x LoopC.ext = 1 := by
  have h : momAt pathD 3 x 4 = ![-Complex.I, 0, 0, 0, 0] :=
    Fin.snoc_last (α := fun _ => Fin 5 → ℂ) _ _
  simp [lenD, compD, LoopC.ext, Fin.sum_univ_five, h]

/-- The third component of a momentum of the closed loop. -/
theorem rowU_loop (F : Fin 3) (n : Fin 14) (h7 : 7 ≤ n.val) (h10 : n.val ≤ 10) :
    rowU F n 3 = 1 := by
  revert F n
  decide

/-- The length of a momentum of the closed loop on the path. -/
theorem lenD_loop_le (F : Fin 3) (n : Fin 14) (h7 : 7 ≤ n.val) (h10 : n.val ≤ 10) (x : Point) :
    lenD x (rowU F n) ≤ 2 * (1 + ‖momOf (rowU F n) x.1‖ + |x.2|) := by
  have h1 := lenD_sq x (rowU F n)
  have h2 := shift_loop_le F n h7 h10 (QED.DimReg.spatial x.1)
  have h3 := sum_sq_le (momOf (rowU F n) x.1)
  rw [rowU_loop F n h7 h10, Int.cast_one, one_mul, ← sq_abs x.2] at h1
  have a := norm_nonneg (momOf (rowU F n) x.1)
  have b := abs_nonneg x.2
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [mul_nonneg a b]

end QED.FourLoop.LoopD

end

end
