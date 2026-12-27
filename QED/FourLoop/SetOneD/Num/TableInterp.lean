/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential sums are controlled by finitely many values

A sum of `n` terms `c * exp (-X * r)` with rates `r ≥ 0` is bounded at a complex point `X` by
a constant times the sum of its absolute values at `n` real points to the left of `X`. The bound is
uniform: the factor does not depend on the coefficients `c` or on the rates `r` (`exp_control`).

`poly_control` is the consequence for sums of terms
`c * x ^ a * y ^ b * exp (-x * M - y * R)` with `0 ≤ R ≤ M`: the values at `x = 1` and complex `y`
with `‖y‖ ≤ 1 / 4` are controlled by the values at finitely many points with positive real `x`
and `y`. The constant depends only on the number of terms and on a bound for the exponents.
-/

@[expose] public section

open Set Filter Topology

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-! ### Linear combinations of the values of a smooth function -/

/-- The functions `φ 0, …, φ n` are bounded by `B` on `(0, 1]`, and each is the derivative of the
one before it. -/
structure Tower (n : ℕ) (B : ℝ) (φ : ℕ → ℝ → ℂ) : Prop where
  bound : ∀ i ≤ n, ∀ w ∈ Ioc (0 : ℝ) 1, ‖φ i w‖ ≤ B
  deriv : ∀ i < n, ∀ w ∈ Ioc (0 : ℝ) 1, HasDerivAt (φ i) (φ (i + 1) w) w

/-- The sum of the terms `c * f w` of a list of pairs `(c, w)`. -/
def pairSum (l : List (ℂ × ℝ)) (f : ℝ → ℂ) : ℂ := (l.map fun p => p.1 * f p.2).sum

/-- The sum of the absolute values of the first moments. -/
def moments (n : ℕ) (l : List (ℂ × ℝ)) : ℝ :=
  ∑ j ∈ Finset.range n, ‖pairSum l fun w => (w : ℂ) ^ j‖

theorem segment_mem {v w t : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) (hw : w ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : v + t * (w - v) ∈ Ioc (0 : ℝ) 1 := by
  have e : v + t * (w - v) = (1 - t) * v + t * w := by ring
  obtain ⟨v0, v1⟩ := hv
  obtain ⟨w0, w1⟩ := hw
  obtain ⟨t0, t1⟩ := ht
  constructor
  · rcases t1.lt_or_eq with h | rfl
    · have := mul_pos (sub_pos.2 h) v0
      have := mul_nonneg t0 w0.le
      linarith
    · simpa using w0
  · rw [e]
    nlinarith [mul_le_mul_of_nonneg_left v1 (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left w1 t0]

/-- The derivatives of a tower along a segment. -/
theorem Tower.segment {n : ℕ} {B : ℝ} {φ : ℕ → ℝ → ℂ} (h : Tower (n + 1) B φ) {v t : ℝ}
    (hv : v ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Tower n B fun i w => (t : ℂ) ^ i * φ (i + 1) (v + t * (w - v)) where
  bound i hi w hw := by
    have h1 := h.bound (i + 1) (by omega) _ (segment_mem hv hw ht)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans h1
  deriv i hi w hw := by
    have h1 := h.deriv (i + 1) (by omega) _ (segment_mem hv hw ht)
    have h2 : HasDerivAt (fun w : ℝ => v + t * (w - v)) t w := by
      simpa using (((hasDerivAt_id w).sub_const v).const_mul t).const_add v
    have h3 := (h1.scomp w h2).const_mul ((t : ℂ) ^ i)
    refine h3.congr_deriv ?_
    rw [Complex.real_smul]
    ring

/-- **Interpolation**: a linear combination of `n` values of a smooth function is bounded by the
first `n` moments, uniformly in the points. -/
theorem moment_bound (n : ℕ) : ∀ (l : List (ℂ × ℝ)), l.length ≤ n →
    (∀ p ∈ l, p.2 ∈ Ioc (0 : ℝ) 1) →
    ∀ {B : ℝ} {φ : ℕ → ℝ → ℂ}, 0 ≤ B → Tower n B φ →
      ‖pairSum l (φ 0)‖ ≤ 3 ^ n * B * moments n l := by
  induction n with
  | zero =>
    intro l hl _ B φ _ _
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    simp [pairSum, moments]
  | succ n ih =>
    intro l hl hw B φ hB h
    have hm0 : 0 ≤ moments (n + 1) l := Finset.sum_nonneg fun _ _ => norm_nonneg _
    cases l with
    | nil =>
      simp only [pairSum, List.map_nil, List.sum_nil, norm_zero]
      positivity
    | cons p l =>
      obtain ⟨c, v⟩ := p
      have hv : v ∈ Ioc (0 : ℝ) 1 := hw _ List.mem_cons_self
      have hl' : l.length ≤ n := by simpa using hl
      have hw' : ∀ p ∈ l, p.2 ∈ Ioc (0 : ℝ) 1 := fun p hp => hw p (List.mem_cons_of_mem _ hp)
      set l' : List (ℂ × ℝ) := l.map fun p => (p.1 * ((p.2 : ℂ) - v), p.2) with hl'def
      have mem' : ∀ p ∈ l', p.2 ∈ Ioc (0 : ℝ) 1 := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact hw' q hq
      -- the moments of the shorter list
      have mom (j : ℕ) : pairSum l' (fun w => (w : ℂ) ^ j) =
          pairSum ((c, v) :: l) (fun w => (w : ℂ) ^ (j + 1)) -
            v * pairSum ((c, v) :: l) fun w => (w : ℂ) ^ j := by
        have e : pairSum l' (fun w => (w : ℂ) ^ j) = pairSum l (fun w => (w : ℂ) ^ (j + 1)) -
            v * pairSum l fun w => (w : ℂ) ^ j := by
          have k : ∀ m : List (ℂ × ℝ), pairSum (m.map fun p => (p.1 * ((p.2 : ℂ) - v), p.2))
              (fun w => (w : ℂ) ^ j) = pairSum m (fun w => (w : ℂ) ^ (j + 1)) -
                v * pairSum m fun w => (w : ℂ) ^ j := by
            intro m
            induction m with
            | nil => simp [pairSum]
            | cons q m im =>
              simp only [pairSum, List.map_cons, List.sum_cons] at im ⊢
              rw [im]
              ring
          exact k l
        rw [e]
        simp only [pairSum, List.map_cons, List.sum_cons]
        ring
      have mom' : moments n l' ≤ 2 * moments (n + 1) ((c, v) :: l) := by
        have a1 : ∑ j ∈ Finset.range n, ‖pairSum ((c, v) :: l) fun w => (w : ℂ) ^ (j + 1)‖ ≤
            moments (n + 1) ((c, v) :: l) := by
          rw [moments, Finset.sum_range_succ']
          exact le_add_of_nonneg_right (norm_nonneg _)
        have a2 : ∑ j ∈ Finset.range n, ‖pairSum ((c, v) :: l) fun w => (w : ℂ) ^ j‖ ≤
            moments (n + 1) ((c, v) :: l) := by
          rw [moments, Finset.sum_range_succ]
          exact le_add_of_nonneg_right (norm_nonneg _)
        refine le_trans ?_ ((add_le_add a1 a2).trans_eq (two_mul _).symm)
        rw [moments, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mom]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hv.2
      -- the function on the segments
      let g : ℝ → ℂ := fun t => pairSum l fun w => φ 0 (v + t * (w - v))
      let g' : ℝ → ℂ := fun t => pairSum l' fun w => (t : ℂ) ^ 0 * φ (0 + 1) (v + t * (w - v))
      have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := by
        intro t ht
        have k : ∀ m : List (ℂ × ℝ), (∀ p ∈ m, p.2 ∈ Ioc (0 : ℝ) 1) →
            HasDerivAt (fun t : ℝ => pairSum m fun w => φ 0 (v + t * (w - v)))
              (pairSum (m.map fun p => (p.1 * ((p.2 : ℂ) - v), p.2))
                fun w => (t : ℂ) ^ 0 * φ (0 + 1) (v + t * (w - v))) t := by
          intro m
          induction m with
          | nil =>
            intro _
            simpa [pairSum] using hasDerivAt_const t (0 : ℂ)
          | cons q m im =>
            intro hq
            have h1 := h.deriv 0 (by omega) _ (segment_mem hv (hq q List.mem_cons_self) ht)
            have h2 : HasDerivAt (fun t : ℝ => v + t * (q.2 - v)) (q.2 - v) t := by
              simpa using ((hasDerivAt_id t).mul_const (q.2 - v)).const_add v
            have h3 := ((h1.scomp t h2).const_mul q.1).add
              (im fun p hp => hq p (List.mem_cons_of_mem _ hp))
            simp only [pairSum, List.map_cons, List.sum_cons] at h3 ⊢
            refine h3.congr_deriv ?_
            rw [Complex.real_smul]
            push_cast
            ring
        exact (k l hw').hasDerivWithinAt
      have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ 3 ^ n * B * moments n l' := fun t ht =>
        ih l' (by simpa [hl'def] using hl') mem' hB (h.segment hv ⟨ht.1, ht.2.le⟩)
      have hd := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hb
      have e : pairSum ((c, v) :: l) (φ 0) =
          φ 0 v * pairSum ((c, v) :: l) (fun w => (w : ℂ) ^ 0) + (g 1 - g 0) := by
        have e1 : g 1 = pairSum l (φ 0) := by simp [g]
        have e0 : g 0 = φ 0 v * pairSum l fun w => (w : ℂ) ^ 0 := by
          simp only [g, pairSum, zero_mul, add_zero, pow_zero, mul_one, ← List.sum_map_mul_left]
          congr 1
          exact List.map_congr_left fun p _ => mul_comm _ _
        rw [e1, e0]
        simp only [pairSum, List.map_cons, List.sum_cons]
        ring
      have hz : ‖pairSum ((c, v) :: l) fun w => (w : ℂ) ^ 0‖ ≤ moments (n + 1) ((c, v) :: l) :=
        Finset.single_le_sum (f := fun j => ‖pairSum ((c, v) :: l) fun w => (w : ℂ) ^ j‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.succ_pos n))
      set m := moments (n + 1) ((c, v) :: l) with hm
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have b1 : ‖φ 0 v * pairSum ((c, v) :: l) fun w => (w : ℂ) ^ 0‖ ≤ B * m := by
        rw [norm_mul]
        exact mul_le_mul (h.bound 0 (Nat.zero_le _) v hv) hz (norm_nonneg _) hB
      have b2 : ‖g 1 - g 0‖ ≤ 3 ^ n * B * (2 * m) :=
        hd.trans (mul_le_mul_of_nonneg_left mom' (by positivity))
      have b3 : B * m ≤ 3 ^ n * (B * m) :=
        le_mul_of_one_le_left (mul_nonneg hB hm0) (one_le_pow₀ (by norm_num))
      calc _ ≤ B * m + 3 ^ n * B * (2 * m) := add_le_add b1 b2
        _ ≤ 3 ^ n * (B * m) + 3 ^ n * B * (2 * m) := by linarith
        _ = _ := by ring

/-! ### Powers with complex exponent -/

/-- The derivatives of `w ^ X`. -/
def powTower (X : ℂ) (i : ℕ) (w : ℝ) : ℂ :=
  (∏ j ∈ Finset.range i, (X - j)) * Complex.exp ((X - i) * Real.log w)

theorem powTower_tower {n : ℕ} {ρ : ℝ} {X : ℂ} (h1 : n ≤ X.re) (h2 : ‖X‖ ≤ ρ) :
    Tower n ((ρ + n + 1) ^ n) (powTower X) where
  bound i hi w hw := by
    have h0 : 0 ≤ ρ := (norm_nonneg X).trans h2
    have hi' : (i : ℝ) ≤ n := Nat.cast_le.2 hi
    have a1 : ‖Complex.exp ((X - i) * Real.log w)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_mul_ofReal]
      refine mul_nonpos_of_nonneg_of_nonpos ?_ (Real.log_nonpos hw.1.le hw.2)
      simp only [Complex.sub_re, Complex.natCast_re]
      linarith
    have a2 : ‖∏ j ∈ Finset.range i, (X - j)‖ ≤ (ρ + n + 1) ^ i := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun _ => ρ + n + 1) (fun _ _ => norm_nonneg _)
        fun j hj => ?_).trans_eq (by simp)
      have hj' : (j : ℝ) ≤ n := Nat.cast_le.2 ((Finset.mem_range.1 hj).le.trans hi)
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast]
      linarith
    rw [powTower, norm_mul]
    refine (mul_le_mul a2 a1 (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_one]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hi
  deriv i _ w hw := by
    have h := (((Real.hasDerivAt_log hw.1.ne').ofReal_comp.const_mul (X - i)).cexp).const_mul
      (∏ j ∈ Finset.range i, (X - j))
    refine h.congr_deriv ?_
    have e : Complex.exp ((X - (i + 1 : ℕ)) * Real.log w) =
        Complex.exp ((X - i) * Real.log w) * ((w⁻¹ : ℝ) : ℂ) := by
      have e1 : ((w⁻¹ : ℝ) : ℂ) = Complex.exp (-(Real.log w : ℂ)) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hw.1]
      rw [e1, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [powTower, e, Finset.prod_range_succ]
    ring

/-- **Exponential sums in one variable.** -/
theorem exp_control (n : ℕ) {ρ η : ℝ} (hη : 0 < η) : ∃ C, 0 ≤ C ∧ ∀ (x : ℝ) (X : ℂ),
    n * η ≤ X.re - x → ‖X - x‖ ≤ ρ * η → ∀ l : List (ℂ × ℝ), l.length ≤ n → (∀ p ∈ l, 0 ≤ p.2) →
      ‖pairSum l fun r => Complex.exp (-(X * r))‖ ≤ C * ∑ j ∈ Finset.range n,
        ‖pairSum l fun r => Complex.exp (-((x + j * η : ℝ) * r))‖ := by
  refine ⟨3 ^ n * |(|ρ| + n + 1) ^ n|, by positivity, fun x X h1 h2 l hl hr => ?_⟩
  set Y : ℂ := (X - x) / η with hY
  have hη' : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have y1 : (n : ℝ) ≤ Y.re := by
    rw [hY, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, le_div_iff₀ hη]
    exact h1
  have y2 : ‖Y‖ ≤ |ρ| := by
    rw [hY, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le, div_le_iff₀ hη]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self ρ) hη.le)
  let l' : List (ℂ × ℝ) := l.map fun p => (p.1 * Complex.exp (-(x * p.2)), Real.exp (-(η * p.2)))
  have hm := moment_bound n l' (by simpa [l'] using hl) (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hη.le (hr q hq)))⟩)
    (by positivity) (powTower_tower y1 y2)
  have e1 : pairSum l' (powTower Y 0) = pairSum l fun r => Complex.exp (-(X * r)) := by
    simp only [pairSum, l', List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, powTower, Finset.range_zero, Finset.prod_empty, one_mul,
      Nat.cast_zero, sub_zero, Real.log_exp]
    rw [mul_assoc, ← Complex.exp_add, hY]
    congr 2
    push_cast
    field_simp
    ring
  have e2 (j : ℕ) : pairSum l' (fun w => (w : ℂ) ^ j) =
      pairSum l fun r => Complex.exp (-((x + j * η : ℝ) * r)) := by
    simp only [pairSum, l', List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp]
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e1] at hm
  simp only [moments, e2] at hm
  rwa [abs_of_nonneg (by positivity)]

/-! ### Two variables -/

/-- The sum of the terms `c * exp (-x A - τ B)` of a list of `(c, A, B)`. -/
def planeSum (l : List (ℂ × ℝ × ℝ)) (x τ : ℂ) : ℂ :=
  (l.map fun p => p.1 * Complex.exp (-(x * p.2.1) - τ * p.2.2)).sum

/-- The function is a sum of at most `n` exponentials with nonnegative rates. -/
def IsPlane (n : ℕ) (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ l : List (ℂ × ℝ × ℝ), l.length ≤ n ∧ (∀ p ∈ l, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) ∧
    ∀ x τ, f x τ = planeSum l x τ

/-- The step of the grid. -/
def gridStep (n : ℕ) : ℝ := 1 / (8 * (n + 1))

/-- The sum over the grid: `x` lies between `1 / 4` and `3 / 8`, and `τ` between `5 / 8` and
`3 / 4`. -/
def gridSum (n : ℕ) (f : ℂ → ℂ → ℂ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
    ‖f ((1 / 4 + j * gridStep n : ℝ) : ℂ) ((5 / 8 + k * gridStep n : ℝ) : ℂ)‖

theorem gridStep_pos (n : ℕ) : 0 < gridStep n := by
  unfold gridStep
  positivity

theorem gridStep_le {n j : ℕ} (h : j ≤ n) : j * gridStep n ≤ 1 / 8 := by
  have hj : (j : ℝ) ≤ n + 1 := by exact_mod_cast h.trans (Nat.le_succ n)
  rw [gridStep, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem plane_control (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f, IsPlane n f → ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
    ‖f 1 (1 + z)‖ ≤ C * gridSum n f := by
  have hη := gridStep_pos n
  have hn := gridStep_le (le_refl n)
  obtain ⟨C, hC, H⟩ := exp_control n (ρ := 1 / gridStep n) hη
  have hρ : 1 / gridStep n * gridStep n = 1 := one_div_mul_cancel hη.ne'
  refine ⟨C * C, mul_nonneg hC hC, ?_⟩
  rintro f ⟨l, hl, hp, hf⟩ z hz
  have hz' : |z.re| ≤ 1 / 4 := (Complex.abs_re_le_norm z).trans hz
  have r1 (τ : ℂ) (x : ℂ) : f x τ =
      pairSum (l.map fun p => (p.1 * Complex.exp (-(τ * p.2.2)), p.2.1))
        fun r => Complex.exp (-(x * r)) := by
    rw [hf, planeSum, pairSum, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have r2 (x : ℂ) (τ : ℂ) : f x τ =
      pairSum (l.map fun p => (p.1 * Complex.exp (-(x * p.2.1)), p.2.2))
        fun r => Complex.exp (-(τ * r)) := by
    rw [hf, planeSum, pairSum, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
  have s1 (τ : ℂ) : ‖f 1 τ‖ ≤ C * ∑ j ∈ Finset.range n,
      ‖f ((1 / 4 + j * gridStep n : ℝ) : ℂ) τ‖ := by
    have h := H (1 / 4) 1 (by simp only [Complex.one_re]; linarith) (by
      rw [hρ, show (1 : ℂ) - ((1 / 4 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real]
      norm_num) (l.map fun p => (p.1 * Complex.exp (-(τ * p.2.2)), p.2.1)) (by simpa using hl)
        (fun p hm => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
          exact (hp q hq).1)
    simpa only [← r1] using h
  have s2 (x : ℂ) : ‖f x (1 + z)‖ ≤ C * ∑ k ∈ Finset.range n,
      ‖f x ((5 / 8 + k * gridStep n : ℝ) : ℂ)‖ := by
    have h := H (5 / 8) (1 + z) (by
      simp only [Complex.add_re, Complex.one_re]
      linarith [(abs_le.1 hz').1]) (by
      rw [hρ, show 1 + z - ((5 / 8 : ℝ) : ℂ) = ((3 / 8 : ℝ) : ℂ) + z by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith) (l.map fun p => (p.1 * Complex.exp (-(x * p.2.1)), p.2.2)) (by simpa using hl)
        (fun p hm => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
          exact (hp q hq).2)
    simpa only [← r2] using h
  refine (s1 _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => s2 _).trans_eq ?_) hC
  rw [← Finset.mul_sum, Finset.sum_comm, gridSum]

/-! ### Polynomials times exponentials -/

theorem IsPlane.add {n m : ℕ} {f g : ℂ → ℂ → ℂ} (hf : IsPlane n f) (hg : IsPlane m g) :
    IsPlane (n + m) fun x τ => f x τ + g x τ := by
  obtain ⟨l, a1, a2, a3⟩ := hf
  obtain ⟨k, b1, b2, b3⟩ := hg
  refine ⟨l ++ k, by simpa using add_le_add a1 b1, fun p hp => ?_, fun x τ => ?_⟩
  · rcases List.mem_append.1 hp with h | h
    exacts [a2 p h, b2 p h]
  · simp only [a3, b3, planeSum, List.map_append, List.sum_append]

theorem IsPlane.mul_exp {n : ℕ} {f : ℂ → ℂ → ℂ} (hf : IsPlane n f) (c : ℂ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) : IsPlane n fun x τ => c * Complex.exp (-(x * A) - τ * B) * f x τ := by
  obtain ⟨l, a1, a2, a3⟩ := hf
  refine ⟨l.map fun p => (c * p.1, A + p.2.1, B + p.2.2), by simpa using a1, fun p hp => ?_,
    fun x τ => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨add_nonneg hA (a2 q hq).1, add_nonneg hB (a2 q hq).2⟩
  · simp only [a3, planeSum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem IsPlane.mono {n m : ℕ} (h : n ≤ m) {f : ℂ → ℂ → ℂ} (hf : IsPlane n f) : IsPlane m f := by
  obtain ⟨l, a1, a2⟩ := hf
  exact ⟨l, a1.trans h, a2⟩

/-- An approximation of `x`. -/
def nearX (ε : ℝ) (x : ℂ) : ℂ := (1 - Complex.exp (-(ε * x))) / ε

/-- An approximation of `y` for `τ = x + y`. -/
def nearY (ε : ℝ) (x τ : ℂ) : ℂ := (Complex.exp (-(ε * x)) - Complex.exp (-(ε * τ))) / ε

theorem nearX_tendsto (x : ℂ) : Tendsto (fun ε : ℝ => nearX ε x) (𝓝[>] 0) (𝓝 x) := by
  have h : HasDerivAt (fun ε : ℝ => 1 - Complex.exp (-(ε * x))) x 0 := by
    have h1 := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const x).neg.cexp).const_sub 1
    refine h1.congr_deriv ?_
    simp
  have h2 := h.tendsto_slope_zero_right
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp only [nearX, zero_add, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, sub_self,
    sub_zero, Complex.real_smul]
  rw [Complex.ofReal_inv, div_eq_inv_mul]

theorem nearY_tendsto (x y : ℂ) : Tendsto (fun ε : ℝ => nearY ε x (x + y)) (𝓝[>] 0) (𝓝 y) := by
  have h := (nearX_tendsto (x + y)).sub (nearX_tendsto x)
  rw [add_sub_cancel_left] at h
  refine h.congr fun ε => ?_
  simp only [nearX, nearY]
  ring

theorem IsPlane.congr {n : ℕ} {f g : ℂ → ℂ → ℂ} (hf : IsPlane n f) (h : ∀ x τ, f x τ = g x τ) :
    IsPlane n g := by
  obtain ⟨l, a1, a2, a3⟩ := hf
  exact ⟨l, a1, a2, fun x τ => (h x τ).symm.trans (a3 x τ)⟩

theorem IsPlane.nearX_pow {n : ℕ} {f : ℂ → ℂ → ℂ} (hf : IsPlane n f) {ε : ℝ} (hε : 0 ≤ ε) (a : ℕ) :
    IsPlane (2 ^ a * n) fun x τ => nearX ε x ^ a * f x τ := by
  induction a with
  | zero => simpa using hf
  | succ a ih =>
    have h := (ih.mul_exp (1 / ε) le_rfl le_rfl).add (ih.mul_exp (-1 / ε) hε le_rfl)
    refine (h.mono (m := 2 ^ (a + 1) * n) (le_of_eq (by ring))).congr fun x τ => ?_
    simp only [nearX, Complex.ofReal_zero, mul_zero, neg_zero, sub_zero, Complex.exp_zero]
    rw [mul_comm x]
    ring

theorem IsPlane.nearY_pow {n : ℕ} {f : ℂ → ℂ → ℂ} (hf : IsPlane n f) {ε : ℝ} (hε : 0 ≤ ε) (b : ℕ) :
    IsPlane (2 ^ b * n) fun x τ => nearY ε x τ ^ b * f x τ := by
  induction b with
  | zero => simpa using hf
  | succ b ih =>
    have h := (ih.mul_exp (1 / ε) hε le_rfl).add (ih.mul_exp (-1 / ε) le_rfl hε)
    refine (h.mono (m := 2 ^ (b + 1) * n) (le_of_eq (by ring))).congr fun x τ => ?_
    simp only [nearY, Complex.ofReal_zero, mul_zero, neg_zero, sub_zero, zero_sub]
    rw [mul_comm x, mul_comm τ]
    ring

/-- One term `c * x ^ a * y ^ b * exp (-x M - y R)`. -/
structure Mono where
  c : ℂ
  a : ℕ
  b : ℕ
  M : ℝ
  R : ℝ

/-- The value of a term. -/
def Mono.val (p : Mono) (x y : ℂ) : ℂ :=
  p.c * x ^ p.a * y ^ p.b * Complex.exp (-(x * p.M) - y * p.R)

/-- The sum of a list of terms. -/
def monoSum (l : List Mono) (x y : ℂ) : ℂ := (l.map fun p => p.val x y).sum

/-- The exponents are at most `D`, and the rates satisfy `0 ≤ R ≤ M`. -/
def Mono.OK (D : ℕ) (p : Mono) : Prop := p.a ≤ D ∧ p.b ≤ D ∧ 0 ≤ p.R ∧ p.R ≤ p.M

/-- The approximation of a term by exponentials. -/
def Mono.near (p : Mono) (ε : ℝ) (x τ : ℂ) : ℂ :=
  nearX ε x ^ p.a * (nearY ε x τ ^ p.b *
    (p.c * Complex.exp (-(x * (p.M - p.R : ℝ)) - τ * p.R)))

theorem Mono.near_plane {D : ℕ} {p : Mono} (h : p.OK D) {ε : ℝ} (hε : 0 ≤ ε) :
    IsPlane (2 ^ D * 2 ^ D) (p.near ε) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h0 : IsPlane 1 fun x τ => p.c * Complex.exp (-(x * (p.M - p.R : ℝ)) - τ * p.R) :=
    ⟨[(p.c, p.M - p.R, p.R)], le_rfl, by simpa using ⟨h4, h3⟩, fun x τ => by simp [planeSum]⟩
  refine ((h0.nearY_pow hε p.b).nearX_pow hε p.a).mono ?_
  rw [mul_one]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h1) (Nat.pow_le_pow_right two_pos h2)

theorem Mono.near_tendsto (p : Mono) (x y : ℂ) :
    Tendsto (fun ε => p.near ε x (x + y)) (𝓝[>] 0) (𝓝 (p.val x y)) := by
  have h := ((nearX_tendsto x).pow p.a).mul (((nearY_tendsto x y).pow p.b).mul_const
    (p.c * Complex.exp (-(x * (p.M - p.R : ℝ)) - (x + y) * p.R)))
  refine h.trans_eq (congrArg 𝓝 ?_)
  have e : -(x * ((p.M - p.R : ℝ) : ℂ)) - (x + y) * p.R = -(x * p.M) - y * p.R := by
    push_cast
    ring
  rw [Mono.val, e]
  ring

/-- **Sums of polynomials times exponentials**: the values at `x = 1` and small complex `y` are
controlled by finitely many values at positive real `x` and `y`. -/
theorem poly_control (n D : ℕ) : ∃ N C, 0 ≤ C ∧ ∀ l : List Mono, l.length ≤ n → (∀ p ∈ l, p.OK D) →
    ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖monoSum l 1 z‖ ≤ C * ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ‖monoSum l ((1 / 4 + j * gridStep N : ℝ) : ℂ)
        ((5 / 8 + k * gridStep N - (1 / 4 + j * gridStep N) : ℝ) : ℂ)‖ := by
  set N := n * (2 ^ D * 2 ^ D) with hN
  obtain ⟨C, hC, H⟩ := plane_control N
  refine ⟨N, C, hC, fun l hl hp z hz => ?_⟩
  let f : ℝ → ℂ → ℂ → ℂ := fun ε x τ => (l.map fun p => p.near ε x τ).sum
  have hf {ε : ℝ} (hε : 0 ≤ ε) : IsPlane N (f ε) := by
    have k : ∀ m : List Mono, (∀ p ∈ m, p.OK D) →
        IsPlane (m.length * (2 ^ D * 2 ^ D)) fun x τ => (m.map fun p => p.near ε x τ).sum := by
      intro m
      induction m with
      | nil => exact fun _ => ⟨[], by simp, by simp, fun x τ => by simp [planeSum]⟩
      | cons q m im =>
        intro hq
        have h := (Mono.near_plane (hq q List.mem_cons_self) hε).add
          (im fun p hp => hq p (List.mem_cons_of_mem _ hp))
        refine (h.mono (le_of_eq ?_)).congr fun x τ => ?_
        · rw [List.length_cons]
          ring
        · simp only [List.map_cons, List.sum_cons]
    exact (k l hp).mono (Nat.mul_le_mul_right _ hl)
  have lim (x y : ℂ) : Tendsto (fun ε => f ε x (x + y)) (𝓝[>] 0) (𝓝 (monoSum l x y)) :=
    tendsto_list_sum l fun p _ => p.near_tendsto x y
  have h1 := (lim 1 z).norm
  have h2 : Tendsto (fun ε => C * gridSum N (f ε)) (𝓝[>] 0) (𝓝 (C * ∑ k ∈ Finset.range N,
      ∑ j ∈ Finset.range N, ‖monoSum l ((1 / 4 + j * gridStep N : ℝ) : ℂ)
        ((5 / 8 + k * gridStep N - (1 / 4 + j * gridStep N) : ℝ) : ℂ)‖)) := by
    refine (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun j _ => ?_).const_mul C
    have h := (lim ((1 / 4 + j * gridStep N : ℝ) : ℂ)
      ((5 / 8 + k * gridStep N - (1 / 4 + j * gridStep N) : ℝ) : ℂ)).norm
    rwa [← Complex.ofReal_add, add_sub_cancel] at h
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact H _ (hf (le_of_lt hε)) z hz

end

end QED.FourLoop.QuenchedLoop.Num
end
