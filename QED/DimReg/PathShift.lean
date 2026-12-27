/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimMeasure

/-!
# The real part of a line if the energies are moved

* `re_comb`: the real part of the square of a combination of the momenta, for any shift of the
  energies;
* `pathShiftOn_mem`: the shift `pathShiftOn` is between `-1 / 2` and `0`;
* `electron_re_ge`: **a line on the mass shell** with at most two moved momenta: its real part is
  at least the square of the real momentum plus the sizes of the shifts;
* `loop_re_ge`: **a line of a closed loop** of mass `M` with at most one moved momentum or the
  difference of two.
-/

@[expose] public section

namespace QED.DimReg

/-- **The real part of the square** of a combination of the momenta with the coefficients `c`, and
`e` for the external momentum. -/
theorem re_comb (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (j : Fin 4) (x : Point) (c : Fin 4 → ℝ)
    (e : ℝ) :
    let v : Fin 5 → ℂ := Fin.snoc (α := fun _ => ℂ) (fun i => (c i : ℂ)) e
    (∑ a, ∑ b, v a * v b * gramAt σ j x a b).re =
      (∑ i, c i * x.1 i 0) ^ 2 + ∑ b : Fin 3, (∑ i, c i * x.1 i b.succ) ^ 2 + (c j * x.2) ^ 2 -
        (∑ i, c i * σ (spatial x.1) i + e) ^ 2 := by
  intro v
  let P (μ : Fin 5) : ℂ := ∑ a, v a * momAt σ j x a μ
  have h : ∑ a, ∑ b, v a * v b * gramAt σ j x a b = ∑ μ, P μ ^ 2 := by
    simp only [P, gramAt, sq, Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have h0 : P (0 : Fin 4).castSucc =
      ((∑ i, c i * x.1 i 0 : ℝ) : ℂ) -
        Complex.I * ((∑ i, c i * σ (spatial x.1) i + e : ℝ) : ℂ) := by
    simp only [P, v, momAt, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc, Fin.snoc_last,
      Fin.cons_zero, Fin.sum_univ_four]
    simp
    ring
  have h1 (b : Fin 3) : P b.succ.castSucc = ((∑ i, c i * x.1 i b.succ : ℝ) : ℂ) := by
    simp only [P, v, momAt, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc, Fin.snoc_last,
      Fin.cons_succ]
    fin_cases b <;> simp
  have h2 : P (Fin.last 4) = ((c j * x.2 : ℝ) : ℂ) := by
    simp only [P, v, momAt, Fin.sum_univ_castSucc (n := 4), Fin.snoc_castSucc, Fin.snoc_last]
    simp
  rw [h, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := 3), h0, h2]
  simp only [h1, ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.add_re, Complex.ofReal_re]
  simp [sq]
  ring

theorem pathShiftOn_mem (S : Finset (Fin 4)) (q : Fin 4 → Fin 3 → ℝ) (i : Fin 4) :
    -(1 / 2) ≤ pathShiftOn S q i ∧ pathShiftOn S q i ≤ 0 := by
  simp only [pathShiftOn]
  have hr : 0 ≤ √(∑ b, q i b ^ 2) := Real.sqrt_nonneg _
  have h1 : √(∑ b, q i b ^ 2) / (2 * (1 + √(∑ b, q i b ^ 2))) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : 0 ≤ √(∑ b, q i b ^ 2) / (2 * (1 + √(∑ b, q i b ^ 2))) := by positivity
  split_ifs
  · exact ⟨by linarith, by linarith⟩
  · norm_num

/-- **A line on the mass shell** with the momenta of `T`, at most two of them. -/
theorem electron_re_ge (S T : Finset (Fin 4)) (h2 : T.card ≤ 2) (j : Fin 4) (hj : j ∉ T)
    (x : Point) : let G := gramAt (pathShiftOn S) j x
    let v : Fin 5 → ℂ := Fin.snoc (α := fun _ => ℂ) (fun i => if i ∈ T then 1 else 0) 1
    (∑ i ∈ T, x.1 i 0) ^ 2 + ∑ b : Fin 3, (∑ i ∈ T, x.1 i b.succ) ^ 2 -
        ∑ i ∈ T, pathShiftOn S (spatial x.1) i ≤
      (∑ a, ∑ b, v a * v b * G a b + 1).re := by
  intro G v
  have hv : v = Fin.snoc (α := fun _ => ℂ) (fun i => ((if i ∈ T then 1 else 0 : ℝ) : ℂ))
      ((1 : ℝ) : ℂ) := by
    simp only [v]
    congr 1
    funext i
    split_ifs <;> simp
  have h := re_comb (pathShiftOn S) j x (fun i => if i ∈ T then 1 else 0) 1
  simp only [← hv] at h
  rw [Complex.add_re, h, Complex.one_re]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, hj, ite_false]
  set s := ∑ i ∈ T, pathShiftOn S (spatial x.1) i with hs
  have h3 : s ≤ 0 := Finset.sum_nonpos fun i _ => (pathShiftOn_mem S _ i).2
  have h4 : -1 ≤ s := by
    have h5 := Finset.card_nsmul_le_sum T (pathShiftOn S (spatial x.1)) (-(1 / 2))
      fun i _ => (pathShiftOn_mem S _ i).1
    rw [nsmul_eq_mul] at h5
    have h6 : (T.card : ℝ) ≤ 2 := by exact_mod_cast h2
    linarith
  nlinarith

/-- The shift of a line that contains no moved momentum, one moved momentum, or the difference of
two moved momenta is at most `1 / 2`. For `i = l` there is none, for `l ∉ S` there is one. -/
theorem abs_shift_le_half {S : Finset (Fin 4)} {c : Fin 4 → ℝ} {i l : Fin 4}
    (hc : ∀ a ∈ S, c a = (if a = i then 1 else 0) - if a = l then 1 else 0)
    (q : Fin 4 → Fin 3 → ℝ) : |∑ a, c a * pathShiftOn S q a| ≤ 1 / 2 := by
  have h : ∑ a, c a * pathShiftOn S q a = pathShiftOn S q i - pathShiftOn S q l := by
    have h1 (a : Fin 4) : c a * pathShiftOn S q a =
        (if a = i then pathShiftOn S q a else 0) - if a = l then pathShiftOn S q a else 0 := by
      by_cases ha : a ∈ S
      · rw [hc a ha]
        split_ifs <;> ring
      · have h2 : pathShiftOn S q a = 0 := by simp [pathShiftOn, ha]
        simp [h2]
    simp [h1, Finset.sum_sub_distrib]
  obtain ⟨h1, h2⟩ := pathShiftOn_mem S q i
  obtain ⟨h3, h4⟩ := pathShiftOn_mem S q l
  rw [h, abs_le]
  constructor <;> linarith

/-- **A line of a closed loop** with the mass `M`, whose momentum contains at most one moved
momentum or the difference of two moved momenta. -/
theorem loop_re_ge {S : Finset (Fin 4)} {c : Fin 4 → ℝ} {i l : Fin 4}
    (hc : ∀ a ∈ S, c a = (if a = i then 1 else 0) - if a = l then 1 else 0) (j : Fin 4)
    (M : ℝ) (x : Point) :
    let v : Fin 5 → ℂ := Fin.snoc (α := fun _ => ℂ) (fun a => (c a : ℂ)) 0
    (∑ a, c a * x.1 a 0) ^ 2 + ∑ b : Fin 3, (∑ a, c a * x.1 a b.succ) ^ 2 + (c j * x.2) ^ 2 +
        (M ^ 2 - 1 / 4) ≤
      (∑ a, ∑ b, v a * v b * gramAt (pathShiftOn S) j x a b + ((M ^ 2 : ℝ) : ℂ)).re := by
  intro v
  have h := re_comb (pathShiftOn S) j x c 0
  have h1 : (∑ a, c a * pathShiftOn S (spatial x.1) a) ^ 2 ≤ (1 / 2) ^ 2 :=
    sq_le_sq' (abs_le.1 (abs_shift_le_half hc _)).1 (abs_le.1 (abs_shift_le_half hc _)).2
  simp only [Complex.ofReal_zero, add_zero] at h
  rw [Complex.add_re, h, Complex.ofReal_re]
  linarith

end QED.DimReg

end
