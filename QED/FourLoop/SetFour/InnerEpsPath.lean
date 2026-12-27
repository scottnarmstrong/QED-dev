/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerEpsBound
public import QED.FourLoop.SetFour.LinkTilt

/-!
# Group IV(d): the denominator of the closed loop on the path of the rotation

On the path of the energies `z τ + c`, with `z` in the first quadrant and constant shifts `c`, the
line momenta of the closed loop relative to their mean have the energies `z t_j + o_j` and the
spatial parts `u_j`. The Feynman denominator is
`M² - i ε - z² A - 2 z B - C + U` with the second moments `A` of `t`, `C` of `o`, `U` of `u` and
the mixed moment `B`. If the shifts are positive with a sum below `2 M`, then `C < M²`, and the
denominator stays away from the negative real axis (`gap_slit`), also at `z = I` and `ε = 0`.

* `ringRow`, `centered`: the line momenta and their distances from the mean;
* `denAt_path`: the denominator on the path;
* `variance_le`, `ringRow_shift_le`: the second moment of the shifts is at most `(∑ c)² / 4`;
* `exists_rect`, `exists_flat`: the lower bounds of the denominator and the bounds of the momenta,
  along the path at a positive prescription and after the full rotation.
-/

@[expose] public section

open Complex MeasureTheory
open QED.ChainProof
open QED.ChainProof.RepsIntBB (sq3 sq3_nonneg)
open QED.GradedProof.X0
open QED.FourLoop.Link (tl quarter)

namespace QED.FourLoop.InnerLight

/-! ### The line momenta -/

section Row

variable {E : Type*} [AddCommGroup E]

/-- The four photon momenta. -/
def photonRow (y : Fin 3 → E) : Fin 4 → E := ![y 0, y 1 - y 0, y 2 - y 1, -y 2]

/-- The line momenta of the loop. -/
def ringRow (σ : Equiv.Perm (Fin 3)) (y : Fin 3 → E) (j : Fin 4) : E :=
  -∑ s ∈ Finset.Ioi j, photonRow y (order σ s)

variable [Module ℝ E]

/-- The distance from the mean with the weights `p`. -/
def centered (p : Fin 4 → ℝ) (y : Fin 4 → E) (j : Fin 4) : E := y j - ∑ i, p i • y i

end Row

private theorem photon_tl (c τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (z : ℂ) (i : Fin 4) :
    photon (fun s => toE (tl c 0 z τ v s)) i =
      RepsIntBB.mk (-I * (z * (photonRow τ i : ℝ) + (photonRow c i : ℝ))) (photonRow v i) := by
  funext μ
  refine Fin.cases ?_ (fun l => ?_) μ
  · fin_cases i <;> simp [photon, toE, tl, RepsIntBB.mk, Link.lift, photonRow] <;> ring
  · fin_cases i <;> simp [photon, toE, tl, RepsIntBB.mk, Link.lift, photonRow]

theorem ringMom_tl (σ : Equiv.Perm (Fin 3)) (c τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (z : ℂ)
    (j : Fin 4) : ringMom (order σ) (photon fun s => toE (tl c 0 z τ v s)) j =
      RepsIntBB.mk (-I * (z * (ringRow σ τ j : ℝ) + (ringRow σ c j : ℝ))) (ringRow σ v j) := by
  funext μ
  simp only [ringMom, photon_tl, Pi.neg_apply, Finset.sum_apply, ringRow]
  refine Fin.cases ?_ (fun l => ?_) μ
  · simp only [RepsIntBB.mk, Fin.cons_zero, ofReal_neg, ofReal_sum, Finset.mul_sum, mul_add,
      mul_neg, Finset.sum_add_distrib]
    ring
  · simp only [RepsIntBB.mk, Fin.cons_succ, Pi.neg_apply, Finset.sum_apply, ofReal_neg, ofReal_sum]

/-- The line momenta on the path relative to their mean. -/
theorem ringMom_sub_tl (σ : Equiv.Perm (Fin 3)) (c τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (z : ℂ)
    (p : Fin 4 → ℝ) (j : Fin 4) :
    let k := photon fun s => toE (tl c 0 z τ v s)
    ringMom (order σ) k j - ringMean (order σ) k p =
      RepsIntBB.mk (-I * (z * (centered p (ringRow σ τ) j : ℝ) + (centered p (ringRow σ c) j : ℝ)))
        (centered p (ringRow σ v) j) := by
  intro k
  funext μ
  simp only [k, ringMean, ringMom_tl, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, centered,
    smul_eq_mul]
  refine Fin.cases ?_ (fun l => ?_) μ
  · simp only [RepsIntBB.mk, Fin.cons_zero, Fin.sum_univ_four]
    push_cast
    ring
  · simp only [RepsIntBB.mk, Fin.cons_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, ofReal_sub, ofReal_sum, ofReal_mul]

/-- The denominator as a second moment. -/
theorem ringDen_mean (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) {p : Fin 4 → ℝ}
    (hp : ∑ j, p j = 1) :
    ringDen o k p = 1 + ∑ j, (p j : ℂ) * sqC (ringMom o k j - ringMean o k p) := by
  have h : ∑ j, (p j : ℂ) = 1 := by exact_mod_cast hp
  have e (μ : Fin 4) : ringMean o k p μ = ∑ j, (p j : ℂ) * ringMom o k j μ := by
    simp [ringMean, Finset.sum_apply]
  have key (a : Fin 4 → ℂ) (m : ℂ) (hm : m = ∑ j, (p j : ℂ) * a j) :
      ∑ j, (p j : ℂ) * (a j - m) ^ 2 = ∑ j, (p j : ℂ) * a j ^ 2 - m ^ 2 := by
    have : ∑ j, (p j : ℂ) * (a j - m) ^ 2 = ∑ j, (p j : ℂ) * a j ^ 2 -
        2 * m * ∑ j, (p j : ℂ) * a j + m ^ 2 * ∑ j, (p j : ℂ) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, h, ← hm]
    ring
  simp only [ringDen, sqC, Finset.mul_sum, Pi.sub_apply]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j μ => (p j : ℂ) * (_ - _) ^ 2), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun μ _ => (key _ _ (e μ)).symm

/-! ### The denominator on the path -/

/-- The mixed second moment. -/
def moment (p a b : Fin 4 → ℝ) : ℝ := ∑ j, p j * (a j * b j)

/-- The second moment of vectors. -/
def spread (p : Fin 4 → ℝ) (u : Fin 4 → Fin 3 → ℝ) : ℝ := ∑ j, p j * sq3 (u j)

theorem denAt_path (σ : Equiv.Perm (Fin 3)) (c τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (z : ℂ)
    {p : Fin 4 → ℝ} (hp : ∑ j, p j = 1) (M ε : ℝ) :
    let t := centered p (ringRow σ τ)
    let o := centered p (ringRow σ c)
    denAt ((M ^ 2 : ℝ) - (ε : ℂ) * I) (order σ) (photon fun s => toE (tl c 0 z τ v s)) p =
      -z ^ 2 * (moment p t t : ℝ) - 2 * z * (moment p t o : ℝ) +
        (M ^ 2 - moment p o o + spread p (centered p (ringRow σ v)) : ℝ) - ε * I := by
  intro t o
  have e (X : ℂ) (y : Fin 3 → ℝ) : sqC (RepsIntBB.mk (-I * X) y) = -X ^ 2 + (sq3 y : ℝ) := by
    simp only [sqC, Fin.sum_univ_succ (n := 3), RepsIntBB.mk, Fin.cons_zero, Fin.cons_succ, sq3]
    push_cast
    linear_combination (X ^ 2) * I_sq
  rw [denAt, ringDen_mean _ _ hp]
  simp only [ringMom_sub_tl, e]
  simp only [moment, spread, Fin.sum_univ_four, t, o]
  push_cast
  ring

/-! ### The shifts -/

/-- The second moment of numbers in an interval of the length `r`. -/
theorem variance_le {p y : Fin 4 → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) {r : ℝ}
    (h : ∀ i j, |y i - y j| ≤ r) :
    moment p (centered p y) (centered p y) ≤ r ^ 2 / 4 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  set s := fun j => y j - y i
  set m := ∑ j, p j * s j with hm
  have h0 (j : Fin 4) : 0 ≤ s j := sub_nonneg.2 (hi j (Finset.mem_univ j))
  have h1 (j : Fin 4) : s j ≤ r := (le_abs_self _).trans (h j i)
  have e (j : Fin 4) : centered p y j = s j - m := by
    have : m = ∑ j, p j * y j - (∑ j, p j) * y i := by
      simp only [hm, s, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    simp only [centered, smul_eq_mul, this, hp, s]
    ring
  have h2 : ∑ j, p j * (s j * s j) ≤ r * m := by
    rw [hm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1 j) (h0 j)) (hp0 j)
    linarith
  have h3 : moment p (centered p y) (centered p y) = ∑ j, p j * (s j * s j) - m ^ 2 := by
    have : ∑ j, p j * ((s j - m) * (s j - m)) = ∑ j, p j * (s j * s j) -
        2 * m * ∑ j, p j * s j + m ^ 2 * ∑ j, p j := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [moment, e]
    rw [this, hp, ← hm]
    ring
  rw [h3]
  nlinarith [sq_nonneg (m - r / 2)]

private theorem perm_cases (σ : Equiv.Perm (Fin 3)) : (σ 0, σ 1, σ 2) ∈
    ([(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] :
      List (Fin 3 × Fin 3 × Fin 3)) := by
  revert σ; decide

private theorem ringRow_values {E : Type*} [AddCommGroup E] (σ : Equiv.Perm (Fin 3))
    (y : Fin 3 → E) :
    ringRow σ y 3 = 0 ∧ ringRow σ y 2 = -photonRow y (σ 2).succ ∧
    ringRow σ y 1 = -(photonRow y (σ 1).succ + photonRow y (σ 2).succ) ∧
    ringRow σ y 0 = -(photonRow y (σ 0).succ + photonRow y (σ 1).succ +
      photonRow y (σ 2).succ) := by
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  have o1 : order σ 1 = (σ 0).succ := rfl
  have o2 : order σ 2 = (σ 1).succ := rfl
  have o3 : order σ 3 = (σ 2).succ := rfl
  refine ⟨by simp [ringRow, h3], by simp [ringRow, h2, o3], ?_, ?_⟩
  · rw [ringRow, h1, Finset.sum_insert (by decide), Finset.sum_singleton, o2, o3]
  · rw [ringRow, h0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, o1, o2, o3, add_assoc]

/-- The shifts of two lines of the loop differ by at most the sum of the shifts. -/
theorem ringRow_shift_le (σ : Equiv.Perm (Fin 3)) {c : Fin 3 → ℝ} (hc : ∀ s, 0 < c s)
    (i j : Fin 4) : |ringRow σ c i - ringRow σ c j| ≤ ∑ s, c s := by
  obtain ⟨e3, e2, e1, e0⟩ := ringRow_values σ c
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have p1 : photonRow c (Fin.succ 0) = c 1 - c 0 := rfl
  have p2 : photonRow c (Fin.succ 1) = c 2 - c 1 := rfl
  have p3 : photonRow c (Fin.succ 2) = -c 2 := rfl
  have key : ∀ i j : Fin 4, i < j → |ringRow σ c i - ringRow σ c j| ≤ ∑ s, c s := by
    have hσ := perm_cases σ
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hσ
    rw [Fin.sum_univ_three]
    intro i j hij
    rcases hσ with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;>
    · rw [a, b, d, p1, p2, p3] at e0
      rw [b, d] at e1
      rw [d] at e2
      simp only [p1, p2, p3] at e1 e2
      rw [abs_le]
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3]
           constructor <;> linarith)
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · subst h
    rw [sub_self, abs_zero]
    exact Finset.sum_nonneg fun s _ => (hc s).le
  · rw [abs_sub_comm]
    exact key j i h

/-! ### The lower bounds -/

section Gap

variable {A B V η ε : ℝ} {z : ℂ}

/-- The denominator in terms of the moments. -/
noncomputable def gap (z : ℂ) (A B V ε : ℝ) : ℂ := -z ^ 2 * A - 2 * z * B + V - ε * I

private theorem gap_im (z : ℂ) (A B V ε : ℝ) :
    (gap z A B V ε).im = -(2 * z.im * (z.re * A + B)) - ε := by
  simp [gap, pow_two]
  ring

private theorem gap_re (z : ℂ) (A B V ε : ℝ) :
    (gap z A B V ε).re = (z.im ^ 2 - z.re ^ 2) * A - 2 * z.re * B + V := by
  simp [gap, pow_two]
  ring

theorem gap_cases (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) (hA : 0 ≤ A) (hV : η ≤ V) :
    (gap z A B V ε).im ≤ -ε ∨ η ≤ (gap z A B V ε).re := by
  rw [gap_im, gap_re]
  rcases le_or_gt 0 (z.re * A + B) with h | h
  · left
    have := mul_nonneg hi h
    linarith
  · right
    have h1 : z.re * B ≤ z.re * (-(z.re * A)) := mul_le_mul_of_nonneg_left (by linarith) hr
    have h2 := mul_nonneg (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)) hA
    nlinarith

theorem gap_slit (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) (hA : 0 ≤ A) (hη : 0 < η) (hV : η ≤ V)
    (hε : 0 < ε) : gap z A B V ε ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases gap_cases (B := B) (ε := ε) hr hi hA hV with h | h
  · right; linarith
  · left; linarith

theorem gap_flat (A B V ε : ℝ) : (gap I A B V ε).re = A + V := by
  rw [gap_re]
  simp

private theorem gap_ge (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) (hA : 0 ≤ A) (hV : η ≤ V)
    (hε : 0 < ε) : min ε η ≤ ‖gap z A B V ε‖ := by
  rcases gap_cases (B := B) (ε := ε) hr hi hA hV with h | h
  · refine (min_le_left _ _).trans (le_trans ?_ (abs_im_le_norm _))
    rw [abs_of_nonpos (by linarith)]
    linarith
  · exact (min_le_right _ _).trans (h.trans (re_le_norm _))

/-- At a positive prescription the denominator grows with the second moment of the energies. -/
theorem gap_growth (hη : 0 < η) (hε : 0 < ε) {V₁ C : ℝ} (hC : 0 ≤ C) (hV₁ : 0 ≤ V₁) :
    ∃ κ, 0 < κ ∧ ∀ (z : ℂ) (A B V : ℝ), 0 ≤ z.re → 0 ≤ z.im → 1 / 2 ≤ ‖z‖ → 0 ≤ A → η ≤ V →
      V ≤ V₁ → B ^ 2 ≤ A * C → κ * (1 + A) ≤ ‖gap z A B V ε‖ := by
  set N := V₁ + ε + 2 * C + 1 with hN
  have hN1 : 1 ≤ N := by simp only [hN]; linarith
  have hm : 0 < min ε η := lt_min hε hη
  refine ⟨min (min ε η / (1 + 16 * N)) (1 / 32), by positivity, ?_⟩
  intro z A B V hr hi hz hA hV hV' hB
  rcases le_or_gt A (16 * N) with h | h
  · refine le_trans ?_ (gap_ge (B := B) hr hi hA hV hε)
    calc _ ≤ min ε η / (1 + 16 * N) * (1 + 16 * N) := by
          gcongr
          exact min_le_left _ _
      _ = _ := by field_simp
  · have h1 : 2 * ‖z‖ * |B| ≤ ‖z‖ ^ 2 * A / 2 + 2 * C := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : (2 * ‖z‖ * |B|) ^ 2 ≤ 4 * ‖z‖ ^ 2 * (A * C) := by
        rw [mul_pow, sq_abs]
        have := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 4 * ‖z‖ ^ 2)
        linarith [show (2 * ‖z‖) ^ 2 * B ^ 2 = 4 * ‖z‖ ^ 2 * B ^ 2 by ring]
      nlinarith [sq_nonneg (‖z‖ ^ 2 * A / 2 - 2 * C)]
    have h2 : 1 / 4 * A ≤ ‖z‖ ^ 2 * A := by
      refine mul_le_mul_of_nonneg_right ?_ hA
      nlinarith
    have e : gap z A B V ε = -(z ^ 2 * A) - (2 * z * B - V + ε * I) := by
      simp only [gap]; ring
    have h3 : ‖2 * z * (B : ℂ) - V + ε * I‖ ≤ 2 * ‖z‖ * |B| + V₁ + ε := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · simp
      · rw [norm_real, Real.norm_of_nonneg (hη.le.trans hV)]; exact hV'
      · simp [abs_of_pos hε]
    have h4 := norm_sub_norm_le (-(z ^ 2 * (A : ℂ))) (2 * z * (B : ℂ) - V + ε * I)
    rw [norm_neg, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hA, ← e] at h4
    have h5 : min (min ε η / (1 + 16 * N)) (1 / 32) * (1 + A) ≤ 1 / 32 * (1 + A) := by
      gcongr
      exact min_le_right _ _
    linarith

end Gap

/-! ### The bounds of the momenta and of the denominator -/

theorem moment_self_nonneg {p : Fin 4 → ℝ} (hp : ∀ j, 0 ≤ p j) (a : Fin 4 → ℝ) :
    0 ≤ moment p a a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (mul_self_nonneg _)

theorem spread_nonneg {p : Fin 4 → ℝ} (hp : ∀ j, 0 ≤ p j) (u : Fin 4 → Fin 3 → ℝ) :
    0 ≤ spread p u := Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (sq3_nonneg _)

theorem moment_sq_le {p : Fin 4 → ℝ} (hp : ∀ j, 0 ≤ p j) (a b : Fin 4 → ℝ) :
    moment p a b ^ 2 ≤ moment p a a * moment p b b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(p j) * a j)
    fun j => √(p j) * b j
  have e (a b : Fin 4 → ℝ) (j : Fin 4) : √(p j) * a j * (√(p j) * b j) = p j * (a j * b j) := by
    linear_combination (a j * b j) * Real.mul_self_sqrt (hp j)
  simp only [e, sq (√(p _) * _)] at h
  exact h

private theorem abs_le_moment {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j) {y Y : ℝ} (j : Fin 4)
    (h : p j * y ^ 2 ≤ Y) : |y| ≤ √Y * (√(p j))⁻¹ := by
  rw [← div_eq_mul_inv, ← Real.sqrt_div' _ (hp j).le]
  refine Real.abs_le_sqrt ?_
  rw [le_div_iff₀ (hp j)]
  linarith

theorem centered_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Fin 4 → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) (y : Fin 4 → E) (j : Fin 4) :
    ‖centered p y j‖ ≤ 2 * ∑ i, ‖y i‖ := by
  have h1 (i : Fin 4) : ‖y i‖ ≤ ∑ i, ‖y i‖ :=
    Finset.single_le_sum (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have h2 (i : Fin 4) : p i ≤ 1 := hp ▸ Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ i)
  have h3 : ‖∑ i, p i • y i‖ ≤ ∑ i, ‖y i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hp0 i)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h2 i)
  refine (norm_sub_le _ _).trans ?_
  linarith [h1 j]

variable {c : Fin 3 → ℝ} {m : ℝ}

/-- The masses keep a margin above the second moment of the shifts. -/
private theorem margin (hc : ∀ s, 0 < c s) (hm : ∑ s, c s < 2 * m) :
    0 < m ^ 2 - (∑ s, c s) ^ 2 / 4 := by
  have : 0 ≤ ∑ s, c s := Finset.sum_nonneg fun s _ => (hc s).le
  nlinarith

private theorem shift_moment (hc : ∀ s, 0 < c s) (σ : Equiv.Perm (Fin 3)) {p : Fin 4 → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) :
    moment p (centered p (ringRow σ c)) (centered p (ringRow σ c)) ≤ (∑ s, c s) ^ 2 / 4 :=
  variance_le hp0 hp (ringRow_shift_le σ hc)

/-- On the path the denominator is off the cut of the logarithm, at every point of the simplex. -/
theorem denAt_slit (hc : ∀ s, 0 < c s) (hm : ∑ s, c s < 2 * m) {M ε : ℝ} (hM : m ≤ M) {z : ℂ}
    (hz : 0 ≤ z.re ∧ 0 ≤ z.im ∧ 0 < ε ∨ z = I) (σ : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ)
    (v : Fin 3 → Fin 3 → ℝ) {x : Fin 3 → ℝ} (hx : x ∈ simplex) :
    denAt ((M ^ 2 : ℝ) - (ε : ℂ) * I) (order σ) (photon fun s => toE (tl c 0 z τ v s))
      (weights x) ∈ slitPlane := by
  have hp0 := weights_nonneg hx
  have hp := weights_sum x
  have hs : 0 ≤ ∑ s, c s := Finset.sum_nonneg fun s _ => (hc s).le
  have h3 : m ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) hM 2
  have hA := moment_self_nonneg hp0 (centered (weights x) (ringRow σ τ))
  have hV : m ^ 2 - (∑ s, c s) ^ 2 / 4 ≤ M ^ 2 -
      moment (weights x) (centered (weights x) (ringRow σ c)) (centered (weights x) (ringRow σ c)) +
        spread (weights x) (centered (weights x) (ringRow σ v)) := by
    linarith [shift_moment hc σ hp0 hp,
      spread_nonneg hp0 (centered (weights x) (ringRow σ v))]
  have hη := margin hc hm
  rw [denAt_path _ _ _ _ _ hp]
  rcases hz with ⟨hr, hi, hε⟩ | rfl
  · exact gap_slit hr hi hA hη hV hε
  · refine mem_slitPlane_iff.2 (.inl ?_)
    change 0 < (gap I _ _ _ ε).re
    rw [gap_flat]
    linarith

/-- **Along the path at a positive prescription.** The denominator is off the cut of the logarithm;
it is bounded below by the second moment `A` of the energies, which bounds the momenta. -/
theorem exists_rect (hc : ∀ s, 0 < c s) (hm : ∑ s, c s < 2 * m) {ε : ℝ} (hε : 0 < ε)
    {M₁ : ℝ} (h : ℝ) (v : Fin 3 → Fin 3 → ℝ) : ∃ κ B : ℝ, 0 < κ ∧ 0 ≤ B ∧
      ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (τ : Fin 3 → ℝ), ∀ z ∈ quarter h,
        (∀ j, 0 < weights x j) → ∃ A, 0 ≤ A ∧
          let k := photon fun s => toE (tl c 0 z τ v s)
          (∀ M, m ≤ M → M ≤ M₁ → κ * (1 + A) ≤
            ‖denAt ((M ^ 2 : ℝ) - (ε : ℂ) * I) (order σ) k (weights x)‖) ∧
          ∀ j, ‖ringMom (order σ) k j - ringMean (order σ) k (weights x)‖ ≤
            B * (1 + √A) * (√(weights x j))⁻¹ := by
  have hs : 0 ≤ ∑ s, c s := Finset.sum_nonneg fun s _ => (hc s).le
  have hm0 : 0 < m := by linarith
  set S := ∑ σ : Equiv.Perm (Fin 3), ∑ i, ‖ringRow σ v i‖
  set T := ∑ σ : Equiv.Perm (Fin 3), ∑ i, ‖ringRow σ c i‖
  have hS (σ : Equiv.Perm (Fin 3)) : ∑ i, ‖ringRow σ v i‖ ≤ S :=
    Finset.single_le_sum (f := fun σ => ∑ i, ‖ringRow σ v i‖) (fun _ _ => by positivity)
      (Finset.mem_univ σ)
  have hT (σ : Equiv.Perm (Fin 3)) : ∑ i, ‖ringRow σ c i‖ ≤ T :=
    Finset.single_le_sum (f := fun σ => ∑ i, ‖ringRow σ c i‖) (fun _ _ => by positivity)
      (Finset.mem_univ σ)
  have hS0 : 0 ≤ S := by positivity
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨κ, hκ, hg⟩ := gap_growth (margin hc hm) hε (V₁ := M₁ ^ 2 + 3 * (2 * S) ^ 2)
    (C := (∑ s, c s) ^ 2 / 4) (by positivity) (by positivity)
  refine ⟨κ, |h| + 2 * T + 2 * S, hκ, by positivity, fun σ x τ z hz hx => ?_⟩
  have hp0 (j : Fin 4) := (hx j).le
  have hp := weights_sum x
  have hu (j : Fin 4) : ‖centered (weights x) (ringRow σ v) j‖ ≤ 2 * S :=
    (centered_norm_le hp0 hp _ j).trans (by linarith [hS σ])
  have hC := shift_moment hc σ hp0 hp
  refine ⟨_, moment_self_nonneg hp0 (centered (weights x) (ringRow σ τ)), fun M h1 h2 => ?_,
    fun j => ?_⟩
  · rw [denAt_path _ _ _ _ _ hp]
    refine hg z _ _ _ hz.1 hz.2.1 hz.2.2.1 (moment_self_nonneg hp0 _) ?_ ?_
      ((moment_sq_le hp0 _ _).trans
        (mul_le_mul_of_nonneg_left hC (moment_self_nonneg hp0 _)))
    · have h3 : m ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hm0.le h1 2
      linarith [spread_nonneg hp0 (centered (weights x) (ringRow σ v))]
    · have h3 : M ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ (hm0.le.trans h1) h2 2
      have h4 : spread (weights x) (centered (weights x) (ringRow σ v)) ≤ 3 * (2 * S) ^ 2 := by
        rw [← one_mul (3 * (2 * S) ^ 2), ← hp, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp0 j)
        have h5 (l : Fin 3) : centered (weights x) (ringRow σ v) j l ^ 2 ≤ (2 * S) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((norm_le_pi_norm (centered (weights x) (ringRow σ v) j) l).trans (hu j)) 2
        exact (Finset.sum_le_sum (s := Finset.univ) fun l _ => h5 l).trans_eq (by simp)
      linarith [moment_self_nonneg hp0 (centered (weights x) (ringRow σ c))]
  · rw [ringMom_sub_tl]
    set t := centered (weights x) (ringRow σ τ)
    set A := moment (weights x) t t
    have hA := moment_self_nonneg hp0 t
    have ht : |t j| ≤ √A * (√(weights x j))⁻¹ := by
      refine abs_le_moment hx j ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun j => weights x j * (t j * t j))
        (fun j _ => mul_nonneg (hp0 j) (mul_self_nonneg _)) (Finset.mem_univ j)
    have ho : ‖centered (weights x) (ringRow σ c) j‖ ≤ 2 * T :=
      (centered_norm_le hp0 hp _ j).trans (by linarith [hT σ])
    rw [Real.norm_eq_abs] at ho
    refine (Link.norm_mk_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_I, one_mul]
    have h1 := norm_add_le (z * (t j : ℂ)) (centered (weights x) (ringRow σ c) j : ℝ)
    rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have hz' : ‖z‖ ≤ |h| := hz.2.2.2.trans (le_abs_self h)
    have h2 : ‖z‖ * |t j| ≤ |h| * (√A * (√(weights x j))⁻¹) :=
      mul_le_mul hz' ht (abs_nonneg _) (abs_nonneg _)
    have hl := one_le_side hx j
    have hq := Real.sqrt_nonneg A
    have h3 : 1 ≤ (1 + √A) * (√(weights x j))⁻¹ :=
      one_le_mul_of_one_le_of_one_le (by linarith) hl
    have h4 : (2 * T + 2 * S) * 1 ≤ (2 * T + 2 * S) * ((1 + √A) * (√(weights x j))⁻¹) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : |h| * (√A * (√(weights x j))⁻¹) ≤ |h| * ((1 + √A) * (√(weights x j))⁻¹) := by
      gcongr
      linarith
    have h6 := hu j
    calc _ ≤ |h| * ((1 + √A) * (√(weights x j))⁻¹) +
          (2 * T + 2 * S) * ((1 + √A) * (√(weights x j))⁻¹) := by linarith
      _ = _ := by ring

/-- **After the full rotation**, uniformly in the prescription and in the momenta. -/
theorem exists_flat (hc : ∀ s, 0 < c s) (hm : ∑ s, c s < 2 * m) : ∃ κ B : ℝ, 0 < κ ∧ 0 ≤ B ∧
      ∀ (σ : Equiv.Perm (Fin 3)) (x τ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ),
        (∀ j, 0 < weights x j) → ∃ A, 0 ≤ A ∧
          let k := photon fun s => toE (tl c 0 I τ v s)
          (∀ M, m ≤ M → ∀ ε : ℝ, κ * (1 + A) ≤
            ‖denAt ((M ^ 2 : ℝ) - (ε : ℂ) * I) (order σ) k (weights x)‖) ∧
          ∀ j, ‖ringMom (order σ) k j - ringMean (order σ) k (weights x)‖ ≤
            B * (1 + √A) * (√(weights x j))⁻¹ := by
  have hs : 0 ≤ ∑ s, c s := Finset.sum_nonneg fun s _ => (hc s).le
  have hm0 : 0 < m := by linarith
  have hη := margin hc hm
  set η := m ^ 2 - (∑ s, c s) ^ 2 / 4 with hηdef
  set T := ∑ σ : Equiv.Perm (Fin 3), ∑ i, ‖ringRow σ c i‖
  have hT (σ : Equiv.Perm (Fin 3)) : ∑ i, ‖ringRow σ c i‖ ≤ T :=
    Finset.single_le_sum (f := fun σ => ∑ i, ‖ringRow σ c i‖) (fun _ _ => by positivity)
      (Finset.mem_univ σ)
  have hT0 : 0 ≤ T := by positivity
  refine ⟨min η 1, 2 * T + 2, by positivity, by positivity, fun σ x τ v hx => ?_⟩
  have hp0 (j : Fin 4) := (hx j).le
  have hp := weights_sum x
  set t := centered (weights x) (ringRow σ τ)
  set u := centered (weights x) (ringRow σ v)
  have hA := moment_self_nonneg hp0 t
  have hU := spread_nonneg hp0 u
  have hC := shift_moment hc σ hp0 hp
  refine ⟨moment (weights x) t t + spread (weights x) u, by positivity, fun M h1 ε => ?_,
    fun j => ?_⟩
  · rw [denAt_path _ _ _ _ _ hp]
    refine le_trans ?_ (re_le_norm _)
    have h3 : m ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hm0.le h1 2
    change _ ≤ (gap I _ _ _ ε).re
    rw [gap_flat]
    have h4 : min η 1 * (1 + (moment (weights x) t t + spread (weights x) u)) ≤
        η + (moment (weights x) t t + spread (weights x) u) := by
      have h5 := min_le_left η 1
      have h6 := mul_le_mul_of_nonneg_right (min_le_right η 1) (add_nonneg hA hU)
      linarith
    refine h4.trans ?_
    change _ ≤ _ + (M ^ 2 - _ + spread (weights x) u)
    linarith
  · rw [ringMom_sub_tl]
    set Y := moment (weights x) t t + spread (weights x) u
    have ht : |t j| ≤ √Y * (√(weights x j))⁻¹ := by
      refine abs_le_moment hx j ?_
      have : weights x j * (t j * t j) ≤ moment (weights x) t t :=
        Finset.single_le_sum (f := fun j => weights x j * (t j * t j))
        (fun j _ => mul_nonneg (hp0 j) (mul_self_nonneg _)) (Finset.mem_univ j)
      rw [sq]
      simp only [Y]
      linarith
    have hu : ‖u j‖ ≤ √Y * (√(weights x j))⁻¹ := by
      rw [← abs_norm]
      refine abs_le_moment hx j ?_
      have h1 : weights x j * sq3 (u j) ≤ spread (weights x) u :=
        Finset.single_le_sum (f := fun j => weights x j * sq3 (u j))
        (fun j _ => mul_nonneg (hp0 j) (sq3_nonneg _)) (Finset.mem_univ j)
      have h2 := mul_le_mul_of_nonneg_left (Link.norm_le_sq3 (u j)) (hp0 j)
      simp only [Y]
      linarith
    have ho : ‖centered (weights x) (ringRow σ c) j‖ ≤ 2 * T :=
      (centered_norm_le hp0 hp _ j).trans (by linarith [hT σ])
    rw [Real.norm_eq_abs] at ho
    refine (Link.norm_mk_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_I, one_mul]
    have h1 := norm_add_le (I * (t j : ℂ)) (centered (weights x) (ringRow σ c) j : ℝ)
    rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have hl := one_le_side hx j
    have hq := Real.sqrt_nonneg Y
    have h3 : 1 ≤ (1 + √Y) * (√(weights x j))⁻¹ :=
      one_le_mul_of_one_le_of_one_le (by linarith) hl
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * T)
    have h5 : √Y * (√(weights x j))⁻¹ ≤ (1 + √Y) * (√(weights x j))⁻¹ := by
      gcongr
      linarith
    change _ + ‖u j‖ ≤ _
    linarith [show (2 * T + 2) * (1 + √Y) * (√(weights x j))⁻¹ =
      2 * T * ((1 + √Y) * (√(weights x j))⁻¹) + 2 * ((1 + √Y) * (√(weights x j))⁻¹) by ring]

end QED.FourLoop.InnerLight

end
