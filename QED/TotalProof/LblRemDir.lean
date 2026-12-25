/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemParts
import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Common tools for the loop functions: Dirichlet integrals and Lipschitz bounds

* `partDirichlet : PartDirichlet`;
* `triMono a b c`, the monomial `√x^a √y^b √z^c`, `z = 1 - x - y`, with integer exponents `≥ -1`,
  and `hasTri_triMono`, its integral by the half-integer values `gHalf n = Γ((n + 1)/2)`;
* `Lip k S S' a a' j`: `|a|, |a'| ≤ j` and `S |a - a'| ≤ k (S - S') j`; closed under sums and
  products;
* `loopBd_of_lip` and `partLoop_of`: from a majorant of the loop integrand to `PartLoopBound i`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.TotalProof.Lbl

/-! ### Dirichlet integrals -/

/-- The beta integral on the unit interval. -/
theorem lintegral_beta {p q : ℝ} (hp : -1 < p) (hq : -1 < q) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ p * (1 - x) ^ q) =
      ENNReal.ofReal (Real.Gamma (p + 1) * Real.Gamma (q + 1) / Real.Gamma (p + q + 2)) := by
  have hp' : 0 < p + 1 := by linarith
  have hq' : 0 < q + 1 := by linarith
  have hb := ProbabilityTheory.beta_pos hp' hq'
  have k := ProbabilityTheory.lintegral_betaPDF_eq_one hp' hq'
  rw [ProbabilityTheory.lintegral_betaPDF] at k
  simp only [add_sub_cancel_right, mul_assoc] at k
  simp only [ENNReal.ofReal_mul (one_div_pos.2 hb).le] at k
  rw [lintegral_const_mul _ (by fun_prop)] at k
  have e : Real.Gamma (p + 1) * Real.Gamma (q + 1) / Real.Gamma (p + q + 2) =
      ProbabilityTheory.beta (p + 1) (q + 1) := by
    rw [ProbabilityTheory.beta]; congr 2; ring
  rw [e]
  calc _ = ENNReal.ofReal (ProbabilityTheory.beta (p + 1) (q + 1)) *
        (ENNReal.ofReal (1 / ProbabilityTheory.beta (p + 1) (q + 1)) *
          ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ p * (1 - x) ^ q)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hb.le, mul_one_div_cancel hb.ne',
          ENNReal.ofReal_one, one_mul]
    _ = _ := by rw [k, mul_one]

/-- The beta integral on the interval `(0, r)`. -/
theorem lintegral_beta_scaled {p q r : ℝ} (hp : -1 < p) (hq : -1 < q) (hr : 0 < r) :
    ∫⁻ y in Ioo 0 r, ENNReal.ofReal (y ^ p * (r - y) ^ q) = ENNReal.ofReal (r ^ (p + q + 1)) *
      ENNReal.ofReal (Real.Gamma (p + 1) * Real.Gamma (q + 1) / Real.Gamma (p + q + 2)) := by
  have im : (fun v => r * v) '' Ioo (0 : ℝ) 1 = Ioo 0 r := by
    rw [image_mul_left_Ioo hr]; simp
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => r)
    (fun v _ => by simpa using ((hasDerivAt_id v).const_mul r).hasDerivWithinAt)
    (fun a _ b _ h => mul_left_cancel₀ hr.ne' h), ← lintegral_beta hp hq,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity), abs_of_pos hr]
  congr 1
  rw [show r - r * v = r * (1 - v) by ring, Real.mul_rpow hr.le hv.1.le,
    Real.mul_rpow hr.le (by linarith [hv.2]), Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]
  ring

theorem lintegral_dirichlet {a b c : ℝ} (ha : -1 < a) (hb : -1 < b) (hc : -1 < c) :
    ∫⁻ p in feynTri, ENNReal.ofReal (p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c) =
      ENNReal.ofReal (Real.Gamma (a + 1) * Real.Gamma (b + 1) * Real.Gamma (c + 1) /
        Real.Gamma (a + b + c + 3)) := by
  have hm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c) := by fun_prop
  have hbc : 0 < b + c + 2 := by linarith
  have g1 := Real.Gamma_pos_of_pos (by linarith : 0 < b + 1)
  have g2 := Real.Gamma_pos_of_pos (by linarith : 0 < c + 1)
  have g3 := Real.Gamma_pos_of_pos hbc
  have g4 := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1)
  have g5 := Real.Gamma_pos_of_pos (by linarith : 0 < a + b + c + 3)
  have inner : ∀ x : ℝ, ∫⁻ y, feynTri.indicator
        (fun p => ENNReal.ofReal (p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c)) (x, y) =
      (Ioo (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (x ^ a * (1 - x) ^ (b + c + 1)) *
        ENNReal.ofReal (Real.Gamma (b + 1) * Real.Gamma (c + 1) / Real.Gamma (b + c + 2))) x := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hx1 : 0 < 1 - x := by linarith [hx.2]
      have e : (fun y => feynTri.indicator
          (fun p => ENNReal.ofReal (p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c)) (x, y)) =
          (Ioo 0 (1 - x)).indicator fun y =>
            ENNReal.ofReal (x ^ a) * ENNReal.ofReal (y ^ b * (1 - x - y) ^ c) := by
        funext y
        have : (x, y) ∈ feynTri ↔ y ∈ Ioo 0 (1 - x) := by
          constructor
          · rintro ⟨_, h2, h3⟩
            exact ⟨h2, by simp only at h3; linarith⟩
          · rintro ⟨h2, h3⟩
            exact ⟨hx.1, h2, by simp only; linarith⟩
        simp only [indicator, this]
        split_ifs
        · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.1.le _), mul_assoc]
        · rfl
      rw [e, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop),
        lintegral_beta_scaled hb hc hx1, indicator_of_mem hx, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.1.le _)]
    · have : ∀ y, (x, y) ∉ feynTri := by
        rintro y ⟨h1, h2, h3⟩
        exact hx ⟨h1, by simp only at h2 h3; linarith⟩
      simp [indicator, this, hx]
  rw [← lintegral_indicator measurableSet_feynTri, Measure.volume_eq_prod,
    lintegral_prod _ (hm.indicator measurableSet_feynTri).aemeasurable]
  simp only [inner]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ (by fun_prop),
    lintegral_beta ha (by linarith), ← ENNReal.ofReal_mul (by
      rw [show b + c + 1 + 1 = b + c + 2 by ring, show a + (b + c + 1) + 2 = a + b + c + 3 by ring]
      positivity)]
  congr 1
  rw [show b + c + 1 + 1 = b + c + 2 by ring, show a + (b + c + 1) + 2 = a + b + c + 3 by ring]
  field_simp

/-- Part D of the remainder estimate. -/
theorem partDirichlet : PartDirichlet := by
  intro a b c ha hb hc
  have hm : Measurable fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c := by fun_prop
  have h0 : 0 ≤ᵐ[volume.restrict feynTri]
      fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c := by
    refine ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => ?_
    have h1 := hp.1
    have h2 := hp.2.1
    have h3 : 0 < 1 - p.1 - p.2 := by linarith [hp.2.2]
    simp only [Pi.zero_apply]
    positivity
  have l := lintegral_dirichlet ha hb hc
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h0, l]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hm.aestronglyMeasurable, l, ENNReal.toReal_ofReal]
    have g1 := Real.Gamma_pos_of_pos (by linarith : 0 < b + 1)
    have g2 := Real.Gamma_pos_of_pos (by linarith : 0 < c + 1)
    have g4 := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1)
    have g5 := Real.Gamma_pos_of_pos (by linarith : 0 < a + b + c + 3)
    positivity

/-! ### Monomials with half-integer exponents -/

/-- `gHalf n = Γ((n + 1) / 2)`. -/
@[expose] noncomputable def gHalf : ℕ → ℝ
  | 0 => √Real.pi
  | 1 => 1
  | n + 2 => (n + 1) / 2 * gHalf n

theorem gamma_half : ∀ n : ℕ, Real.Gamma ((n + 1) / 2) = gHalf n
  | 0 => by rw [gHalf, ← Real.Gamma_one_half_eq]; norm_num
  | 1 => by rw [gHalf, ← Real.Gamma_one]; norm_num
  | n + 2 => by
    rw [gHalf, ← gamma_half n, ← Real.Gamma_add_one (by positivity)]
    congr 1
    push_cast
    ring

/-- `f` is integrable over the triangle, with integral `v`. -/
def HasTri (f : ℝ × ℝ → ℝ) (v : ℝ) : Prop :=
  IntegrableOn f feynTri ∧ ∫ p in feynTri, f p = v

theorem HasTri.integrableOn {f : ℝ × ℝ → ℝ} {v : ℝ} (h : HasTri f v) : IntegrableOn f feynTri := h.1

theorem HasTri.integral_eq {f : ℝ × ℝ → ℝ} {v : ℝ} (h : HasTri f v) :
    ∫ p in feynTri, f p = v := h.2

theorem HasTri.add {f g : ℝ × ℝ → ℝ} {v w : ℝ} (hf : HasTri f v) (hg : HasTri g w) :
    HasTri (fun p => f p + g p) (v + w) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem HasTri.sub {f g : ℝ × ℝ → ℝ} {v w : ℝ} (hf : HasTri f v) (hg : HasTri g w) :
    HasTri (fun p => f p - g p) (v - w) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem HasTri.const_mul {f : ℝ × ℝ → ℝ} {v : ℝ} (c : ℝ) (hf : HasTri f v) :
    HasTri (fun p => c * f p) (c * v) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

theorem HasTri.congr {f g : ℝ × ℝ → ℝ} {v w : ℝ} (hf : HasTri f v)
    (h : ∀ p ∈ feynTri, g p = f p) (e : v = w) : HasTri g w :=
  ⟨hf.1.congr_fun (fun p hp => (h p hp).symm) measurableSet_feynTri, by
    rw [setIntegral_congr_fun measurableSet_feynTri h, hf.2, e]⟩

/-- The monomial `√x^a √y^b √z^c` on the triangle, `z = 1 - x - y`. -/
@[expose] noncomputable def triMono (a b c : ℤ) (p : ℝ × ℝ) : ℝ :=
  √p.1 ^ a * √p.2 ^ b * √(1 - p.1 - p.2) ^ c

/-- The integral of a monomial. The exponents are `l - 1, m - 1, n - 1` with natural `l, m, n`. -/
theorem hasTri_triMono (l m n : ℕ) : HasTri (triMono ((l : ℤ) - 1) ((m : ℤ) - 1) ((n : ℤ) - 1))
    (gHalf l * gHalf m * gHalf n / gHalf (l + m + n + 2)) := by
  have hl : (-1 : ℝ) < ((l : ℝ) - 1) / 2 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hm : (-1 : ℝ) < ((m : ℝ) - 1) / 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hn : (-1 : ℝ) < ((n : ℝ) - 1) / 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have pw : ∀ (u : ℝ) (k : ℕ), 0 < u → √u ^ ((k : ℤ) - 1) = u ^ (((k : ℝ) - 1) / 2) := by
    intro u k hu
    rw [← Real.rpow_intCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
    congr 1
    push_cast
    ring
  refine HasTri.congr (partDirichlet _ _ _ hl hm hn) (fun p hp => ?_) ?_
  · rw [triMono, pw _ _ hp.1, pw _ _ hp.2.1, pw _ _ (by linarith [hp.2.2])]
  · rw [← gamma_half, ← gamma_half, ← gamma_half, ← gamma_half]
    push_cast
    ring_nf

/-! ### Lipschitz bounds in `log S` -/

/-- `a = f S` and `a' = f S'` with `0 ≤ S' ≤ S`: both are bounded by `j`, and the difference is at
most `k (S - S') / S` times `j`. -/
structure Lip (k S S' a a' j : ℝ) : Prop where
  nonneg : 0 ≤ S'
  le : S' ≤ S
  fst : |a| ≤ j
  snd : |a'| ≤ j
  diff : S * |a - a'| ≤ k * (S - S') * j

namespace Lip

variable {k k' S S' a a' b b' j j' : ℝ}

theorem bound_nonneg (h : Lip k S S' a a' j) : 0 ≤ j := (abs_nonneg _).trans h.fst

/-- A larger factor and a larger bound. -/
theorem mono (h : Lip k S S' a a' j) (hk : k ≤ k') (hk0 : 0 ≤ k) (hj : j ≤ j') :
    Lip k' S S' a a' j' := by
  have h0 := h.bound_nonneg
  have h1 : 0 ≤ S - S' := sub_nonneg.2 h.le
  have h2 := hk0.trans hk
  exact ⟨h.nonneg, h.le, h.fst.trans hj, h.snd.trans hj, h.diff.trans (by gcongr)⟩

/-- A quantity that does not depend on `S`. -/
theorem const (hS' : 0 ≤ S') (hS : S' ≤ S) (h : |a| ≤ j) : Lip 0 S S' a a j :=
  ⟨hS', hS, h, h, by simp⟩

theorem neg (h : Lip k S S' a a' j) : Lip k S S' (-a) (-a') j :=
  ⟨h.nonneg, h.le, by rw [abs_neg]; exact h.fst, by rw [abs_neg]; exact h.snd, by
    rw [← neg_sub', abs_neg]; exact h.diff⟩

theorem add (h : Lip k S S' a a' j) (h' : Lip k S S' b b' j') :
    Lip k S S' (a + b) (a' + b') (j + j') := by
  refine ⟨h.nonneg, h.le, (abs_add_le _ _).trans (add_le_add h.fst h'.fst),
    (abs_add_le _ _).trans (add_le_add h.snd h'.snd), ?_⟩
  have hS := h.nonneg.trans h.le
  have t : |a + b - (a' + b')| ≤ |a - a'| + |b - b'| := by
    rw [show a + b - (a' + b') = (a - a') + (b - b') by ring]
    exact abs_add_le _ _
  have := mul_le_mul_of_nonneg_left t hS
  linarith [h.diff, h'.diff]

theorem sub (h : Lip k S S' a a' j) (h' : Lip k S S' b b' j') :
    Lip k S S' (a - b) (a' - b') (j + j') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul (h : Lip k S S' a a' j) (h' : Lip k' S S' b b' j') :
    Lip (k + k') S S' (a * b) (a' * b') (j * j') := by
  have h0 := h.bound_nonneg
  have h0' := h'.bound_nonneg
  have hS := h.nonneg.trans h.le
  refine ⟨h.nonneg, h.le, ?_, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul h.fst h'.fst (abs_nonneg _) h0
  · rw [abs_mul]; exact mul_le_mul h.snd h'.snd (abs_nonneg _) h0
  have t : |a * b - a' * b'| ≤ |a - a'| * |b| + |a'| * |b - b'| := by
    rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring, ← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  calc _ ≤ S * (|a - a'| * |b| + |a'| * |b - b'|) := mul_le_mul_of_nonneg_left t hS
    _ = (S * |a - a'|) * |b| + |a'| * (S * |b - b'|) := by ring
    _ ≤ (k * (S - S') * j) * j' + j * (k' * (S - S') * j') :=
        add_le_add
          (mul_le_mul h.diff h'.fst (abs_nonneg _) ((mul_nonneg hS (abs_nonneg _)).trans h.diff))
          (mul_le_mul h.snd h'.diff (mul_nonneg hS (abs_nonneg _)) h0)
    _ = _ := by ring

theorem const_mul (c : ℝ) (h : Lip k S S' a a' j) : Lip k S S' (c * a) (c * a') (|c| * j) := by
  simpa using (const (a := c) h.nonneg h.le le_rfl).mul h

theorem sq (h : Lip k S S' a a' j) : Lip (2 * k) S S' (a ^ 2) (a' ^ 2) (j ^ 2) := by
  simpa only [pow_two, two_mul] using h.mul h

theorem cube (h : Lip k S S' a a' j) : Lip (3 * k) S S' (a ^ 3) (a' ^ 3) (j ^ 3) := by
  have e := h.sq.mul h
  rwa [← pow_succ, ← pow_succ, ← pow_succ, show 2 * k + k = 3 * k by ring] at e

/-- The inverse of a denominator `p + c S`; the bound `j` is any bound of the inverse at `S'`. -/
theorem inv' {A A' p c : ℝ} (hS' : 0 ≤ S') (hS : S' ≤ S) (hp : 0 < p) (hc : 0 ≤ c)
    (hA : A = p + c * S) (hA' : A' = p + c * S') (hj : A'⁻¹ ≤ j) : Lip 1 S S' A⁻¹ A'⁻¹ j := by
  have h0 : 0 ≤ S := hS'.trans hS
  have c1 : 0 ≤ c * S := mul_nonneg hc h0
  have c2 : 0 ≤ c * S' := mul_nonneg hc hS'
  have q1 : 0 < A := by linarith
  have q2 : 0 < A' := by linarith
  have e1 : A⁻¹ ≤ A'⁻¹ := inv_anti₀ q2 (by nlinarith)
  refine ⟨hS', hS, ?_, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.2 q1)]; exact e1.trans hj
  · rw [abs_of_pos (inv_pos.2 q2)]; exact hj
  have d : A⁻¹ - A'⁻¹ = -(c * (S - S') * (A⁻¹ * A'⁻¹)) := by
    rw [hA] at q1 ⊢
    rw [hA'] at q2 ⊢
    field_simp
    ring
  have hd : 0 ≤ S - S' := sub_nonneg.2 hS
  have u : c * S * A⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one q1]; linarith
  rw [d, abs_neg, abs_of_nonneg (by positivity)]
  calc S * (c * (S - S') * (A⁻¹ * A'⁻¹)) = (c * S * A⁻¹) * ((S - S') * A'⁻¹) := by ring
    _ ≤ 1 * ((S - S') * j) := by
        refine mul_le_mul u (mul_le_mul_of_nonneg_left hj hd) (by positivity) zero_le_one
    _ = _ := by ring

/-- The inverse of a denominator `p + c S`; the bound `j` is any bound of `p⁻¹`. -/
theorem inv {A A' p c : ℝ} (hS' : 0 ≤ S') (hS : S' ≤ S) (hp : 0 < p) (hc : 0 ≤ c)
    (hA : A = p + c * S) (hA' : A' = p + c * S') (hj : p⁻¹ ≤ j) : Lip 1 S S' A⁻¹ A'⁻¹ j :=
  inv' hS' hS hp hc hA hA' ((inv_anti₀ hp (by linarith [mul_nonneg hc hS'])).trans hj)

/-- The factor `n / A²` with `A = p + c S`, `|n| ≤ A² / 4` and `n` of slope at most `c`. -/
theorem quarter {A A' p c n n' : ℝ} (hS' : 0 ≤ S') (hS : S' ≤ S) (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hA : A = p + c * S) (hA' : A' = p + c * S') (hn : |n| ≤ A ^ 2 / 4) (hn' : |n'| ≤ A' ^ 2 / 4)
    (hd : |n - n'| ≤ c * (S - S')) : Lip 3 S S' (n * A⁻¹ ^ 2) (n' * A'⁻¹ ^ 2) (1 / 4) := by
  have h0 : 0 ≤ S := hS'.trans hS
  have c1 : 0 ≤ c * S := mul_nonneg hc h0
  have c2 : 0 ≤ c * S' := mul_nonneg hc hS'
  have q1 : 0 < A := by linarith
  have q2 : 0 < A' := by linarith
  have hs : 0 ≤ S - S' := sub_nonneg.2 hS
  have hAA : A' ≤ A := by rw [hA, hA']; nlinarith
  have b1 : |n * A⁻¹ ^ 2| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < A⁻¹ ^ 2), inv_pow, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith
  have b2 : |n' * A'⁻¹ ^ 2| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < A'⁻¹ ^ 2), inv_pow, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hS', hS, b1, b2, ?_⟩
  have d : n * A⁻¹ ^ 2 - n' * A'⁻¹ ^ 2 =
      (n - n') * A⁻¹ ^ 2 - n' * A'⁻¹ ^ 2 * ((A ^ 2 - A' ^ 2) * A⁻¹ ^ 2) := by
    field_simp
    ring
  have u0 : c * S * A⁻¹ ^ 2 ≤ 1 / 4 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), hA]
    nlinarith [sq_nonneg (p - c * S)]
  have u1 : c * S * A⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one q1]; linarith
  have u2 : (A + A') * A⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ q1]; linarith
  have t1 : S * |(n - n') * A⁻¹ ^ 2| ≤ (S - S') / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < A⁻¹ ^ 2)]
    calc _ ≤ S * (c * (S - S') * A⁻¹ ^ 2) := by gcongr
      _ = c * S * A⁻¹ ^ 2 * (S - S') := by ring
      _ ≤ 1 / 4 * (S - S') := by gcongr
      _ = _ := by ring
  have t2 : S * |(A ^ 2 - A' ^ 2) * A⁻¹ ^ 2| ≤ 2 * (S - S') := by
    have e : (A ^ 2 - A' ^ 2) * A⁻¹ ^ 2 = c * (S - S') * A⁻¹ * ((A + A') * A⁻¹) := by
      rw [show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring,
        show A - A' = c * (S - S') by rw [hA, hA']; ring]
      ring
    rw [e, abs_of_nonneg (by positivity)]
    calc _ = (c * S * A⁻¹) * ((A + A') * A⁻¹) * (S - S') := by ring
      _ ≤ 1 * 2 * (S - S') := by gcongr
      _ = _ := by ring
  rw [d]
  calc _ ≤ S * (|(n - n') * A⁻¹ ^ 2| + |n' * A'⁻¹ ^ 2 * ((A ^ 2 - A' ^ 2) * A⁻¹ ^ 2)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) h0
    _ = S * |(n - n') * A⁻¹ ^ 2| + |n' * A'⁻¹ ^ 2| * (S * |(A ^ 2 - A' ^ 2) * A⁻¹ ^ 2|) := by
        rw [abs_mul (n' * A'⁻¹ ^ 2)]; ring
    _ ≤ (S - S') / 4 + 1 / 4 * (2 * (S - S')) := by gcongr
    _ = _ := by ring

end Lip

/-- Decay of the inverse: from `1 + Q² r² ≤ p` the bound `1 / (2 Q r)`. -/
theorem inv_le_half {p Q r : ℝ} (hQ : 0 < Q) (hr : 0 < r) (h : 1 + Q ^ 2 * r ^ 2 ≤ p) :
    p⁻¹ ≤ Q⁻¹ * (r⁻¹ / 2) := by
  have e : Q⁻¹ * (r⁻¹ / 2) = (2 * (Q * r))⁻¹ := by field_simp
  rw [e]
  exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (Q * r - 1)])

/-- Decay of the inverse: from `1 + Q² r² ≤ p` the bound `1 / (Q r)²`. -/
theorem inv_le_sq {p Q r : ℝ} (hQ : 0 < Q) (hr : 0 < r) (h : 1 + Q ^ 2 * r ^ 2 ≤ p) :
    p⁻¹ ≤ Q⁻¹ ^ 2 * r⁻¹ ^ 2 := by
  rw [← mul_pow, ← mul_inv, inv_pow]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-! ### The node factor -/

/-- The majorant `1 - 4 x y - 2 x z - 2 y z` of `|(1 - 2 x) (1 - 2 y)|`. -/
@[expose] noncomputable def nodeMaj (x y : ℝ) : ℝ :=
  1 - 4 * (x * y) - 2 * (x * (1 - x - y)) - 2 * (y * (1 - x - y))

theorem abs_node_le_nodeMaj (x y : ℝ) : |(1 - 2 * x) * (1 - 2 * y)| ≤ nodeMaj x y := by
  unfold nodeMaj
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (1 - 2 * x + (1 - 2 * y)), sq_nonneg (1 - 2 * x - (1 - 2 * y))]

/-! ### From a majorant of the integrand to the loop function -/

/-- The two bounds of `PartLoopBound i` at given momenta, with the bound `G`. -/
@[expose] def LoopBd (Q₁ Q₂ : ℝ) (i : Fin 12) (G : ℝ) : Prop :=
  (∀ t ∈ Ioo (-1 : ℝ) 1, |loopFun Q₁ Q₂ t i| ≤ G) ∧
  ∀ t ∈ Ioo (0 : ℝ) 1, |loopFun Q₁ Q₂ t i - loopFun Q₁ Q₂ (-t) i| ≤
    4 * loopLip i * (Q₁ * Q₂) * t / max Q₁ Q₂ ^ 2 * G

theorem LoopBd.min {Q₁ Q₂ G G' : ℝ} {i : Fin 12} (h : LoopBd Q₁ Q₂ i G)
    (h' : LoopBd Q₁ Q₂ i G') : LoopBd Q₁ Q₂ i (min G G') := by
  rcases min_choice G G' with e | e <;> rw [e]
  exacts [h, h']

/-- `PartLoopBound i` from the three separate bounds. -/
theorem partLoop_of {i : Fin 12}
    (h0 : ∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ → LoopBd Q₁ Q₂ i (loopCap i))
    (h1 : ∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ → Q₂ < Q₁ →
      LoopBd Q₁ Q₂ i (loopDecOne i / Q₁ ^ loopPow i))
    (h2 : ∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ → Q₁ ≤ Q₂ →
      LoopBd Q₁ Q₂ i (loopDecTwo i / Q₂ ^ loopPow i)) : PartLoopBound i := by
  intro Q₁ Q₂ p1 p2
  refine (h0 Q₁ Q₂ p1 p2).min ?_
  by_cases h : Q₁ ≤ Q₂
  · rw [ite_eq_left h, max_eq_right h]
    exact h2 Q₁ Q₂ p1 p2 h
  · rw [ite_eq_right h, max_eq_left (not_le.1 h).le]
    exact h1 Q₁ Q₂ p1 p2 (not_le.1 h)

/-- The bounds of a loop function from a majorant `J` of its integrand on the triangle. -/
theorem loopBd_of_lip {Q₁ Q₂ G v : ℝ} {i : Fin 12} (h1 : 0 < Q₁) (h2 : 0 < Q₂) {J : ℝ × ℝ → ℝ}
    (hJ : HasTri J v) (hv : v ≤ G)
    (H : ∀ S S' x y : ℝ, (Q₁ - Q₂) ^ 2 ≤ S' → S' ≤ S → 0 < x → 0 < y → 0 < 1 - x - y →
      Lip (loopLip i) S S' (loopInt (Q₁ ^ 2) (Q₂ ^ 2) S x y i)
        (loopInt (Q₁ ^ 2) (Q₂ ^ 2) S' x y i) (J (x, y))) : LoopBd Q₁ Q₂ i G := by
  have hk : 0 ≤ loopLip i := by
    fin_cases i <;> simp [loopLip]
  have hp : ∀ p ∈ feynTri, 0 < p.1 ∧ 0 < p.2 ∧ 0 < 1 - p.1 - p.2 := fun p hp =>
    ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
  have hS : ∀ t ∈ Ioo (-1 : ℝ) 1, (Q₁ - Q₂) ^ 2 ≤ thirdSq Q₁ Q₂ t := fun t ht =>
    sq_sub_le_thirdSq h1 h2 ht.1
  -- the integrand
  have bd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ p ∈ feynTri,
      ‖loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i‖ ≤ J p := fun t ht p hq =>
    (H _ _ p.1 p.2 (hS t ht) le_rfl (hp p hq).1 (hp p hq).2.1 (hp p hq).2.2).fst
  have int : ∀ t ∈ Ioo (-1 : ℝ) 1,
      IntegrableOn (fun p : ℝ × ℝ => loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i)
        feynTri := fun t ht => by
    have m : Measurable fun p : ℝ × ℝ =>
        loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i :=
      (measurable_loopInt i).comp
        (measurable_const.prodMk measurable_id : Measurable fun p : ℝ × ℝ => ((Q₁, Q₂, t), p))
    exact Integrable.mono' hJ.1 m.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_feynTri (bd t ht))
  have eq : ∀ t ∈ Ioo (-1 : ℝ) 1, loopFun Q₁ Q₂ t i =
      ∫ p in feynTri, loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i := fun t ht =>
    (setIntegral_feynTri (int t ht)).symm
  have hG0 : 0 ≤ ∫ p in feynTri, J p :=
    setIntegral_nonneg measurableSet_feynTri fun p hq =>
      (norm_nonneg _).trans (bd 0 (by norm_num) p hq)
  have hG : ∫ p in feynTri, J p ≤ G := hJ.2.trans_le hv
  constructor
  · intro t ht
    rw [eq t ht]
    exact (norm_integral_le_of_norm_le hJ.1
      (ae_restrict_of_forall_mem measurableSet_feynTri (bd t ht))).trans hG
  · intro t ht
    have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht2 : -t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [eq t ht1, eq (-t) ht2, ← integral_sub (int t ht1) (int (-t) ht2)]
    set S := thirdSq Q₁ Q₂ t with hSd
    set S' := thirdSq Q₁ Q₂ (-t) with hSd'
    set M := max Q₁ Q₂ with hM
    have hM0 : 0 < M := lt_max_of_lt_left h1
    have hu : 0 < Q₁ * Q₂ * t := mul_pos (mul_pos h1 h2) ht.1
    have e : S - S' = 4 * (Q₁ * Q₂) * t := by rw [hSd, hSd']; unfold thirdSq; ring
    have hMS : M ^ 2 ≤ S := by
      rw [hSd]; unfold thirdSq
      rcases max_choice Q₁ Q₂ with c | c <;> rw [hM, c] <;>
        nlinarith [sq_nonneg Q₁, sq_nonneg Q₂]
    have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hMS
    have pt : ∀ p ∈ feynTri, ‖loopInt (Q₁ ^ 2) (Q₂ ^ 2) S p.1 p.2 i -
        loopInt (Q₁ ^ 2) (Q₂ ^ 2) S' p.1 p.2 i‖ ≤
          4 * loopLip i * (Q₁ * Q₂) * t / M ^ 2 * J p := by
      intro p hq
      have L := H S S' p.1 p.2 (hS _ ht2) (by linarith) (hp p hq).1 (hp p hq).2.1 (hp p hq).2.2
      have j0 := L.bound_nonneg
      have d := L.diff
      rw [e] at d
      rw [Real.norm_eq_abs]
      calc _ ≤ loopLip i * (4 * (Q₁ * Q₂) * t) * J p / S := by
            rw [le_div_iff₀ hS0, mul_comm]; exact d
        _ ≤ loopLip i * (4 * (Q₁ * Q₂) * t) * J p / M ^ 2 := by
            refine div_le_div_of_nonneg_left ?_ (by positivity) hMS
            exact mul_nonneg (mul_nonneg hk (by linarith)) j0
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le (hJ.1.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_feynTri pt)).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left hG (div_nonneg ?_ (by positivity))
    have := mul_nonneg hk hu.le
    linarith

end QED.TotalProof.Lbl

end
