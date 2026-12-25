/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblMaster
public import Mathlib.MeasureTheory.Integral.Prod
import QED.TotalProof.LblAvgPolar
import QED.TotalProof.LblAvgLimit
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Reduction of rotation-invariant integrals over two momenta

An integral over `ℝ⁴ × ℝ⁴` of a function of `|k₁|²`, `|k₂|²`, `k₁ · k₂` and of the components of
`k₁`, `k₂` along one fixed axis is an integral over the two lengths, the cosine `t` of the angle and
the direction of the axis relative to the pair. The direction enters only through its two components
`(x, y)` in the plane of the pair, and these are uniformly distributed on the unit disc.

* `pairInv`, `pairRef`: the five invariants on `ℝ⁴ × ℝ⁴` and at a reference pair;
* `map_pairInv`: the equality of the two image measures;
* `integral_pairInv`: the equality of the integrals, for values in a Banach space.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.TotalProof.Lbl

/-- The invariants `|k₁|²`, `|k₂|²`, `k₁ · k₂` and the components of `k₁`, `k₂` along the axis. -/
def pairInv (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (∑ i, k.1 i ^ 2, ∑ i, k.2 i ^ 2, ∑ i, k.1 i * k.2 i, k.1 0, k.2 0)

/-- The invariants at lengths `Q₁`, `Q₂` and cosine `t`, for an axis with components `(x, y)` in the
plane of the pair: `x` along the first vector, `y` orthogonal to it. -/
noncomputable def pairRef (q : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (q.1 ^ 2, q.2.1 ^ 2, q.1 * q.2.1 * q.2.2, q.1 * p.1,
    q.2.1 * (q.2.2 * p.1 + √(1 - q.2.2 ^ 2) * p.2))

/-- The open unit disc. -/
def disc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

theorem measurableSet_disc : MeasurableSet disc :=
  measurableSet_lt (by fun_prop) measurable_const

theorem measurable_pairInv : Measurable pairInv := by unfold pairInv; fun_prop

theorem measurable_pairRef : Measurable fun u : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => pairRef u.1 u.2 := by
  unfold pairRef; fun_prop

private theorem lintegral_split_four {F : (Fin 4 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ k, F k = ∫⁻ a : ℝ, ∫⁻ v : Fin 3 → ℝ, F (Fin.cons a v) := by
  have hc : Measurable fun p : ℝ × (Fin 3 → ℝ) => (Fin.cons p.1 p.2 : Fin 4 → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using measurable_fst
    · simpa [Function.comp_def] using
        (measurable_pi_apply j).comp (measurable_snd (α := ℝ) (β := Fin 3 → ℝ))
  have hFc : Measurable fun p : ℝ × (Fin 3 → ℝ) => F (Fin.cons p.1 p.2) := hF.comp hc
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).lintegral_comp
    (f := fun p : ℝ × (Fin 3 → ℝ) => F (Fin.cons p.1 p.2)) hFc
  rw [Measure.volume_eq_prod, lintegral_prod _ hFc.aemeasurable] at h
  rw [← h]
  refine lintegral_congr fun k => ?_
  congr 1
  exact (Fin.cons_self_tail k).symm

/-- First step: polar coordinates in the three directions orthogonal to the axis. -/
private theorem lintegral_step_one {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ k₁ : Fin 4 → ℝ, ∫⁻ k₂ : Fin 4 → ℝ, g (pairInv (k₁, k₂)) =
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (8 * Real.pi ^ 2 * r ^ 2 * s ^ 2) *
          g (a ^ 2 + r ^ 2, b ^ 2 + s ^ 2, a * b + r * s * c, a, b) := by
  have hm : Measurable fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) => g (pairInv (k.1, k.2)) :=
    hg.comp measurable_pairInv
  rw [lintegral_split_four (hm.lintegral_prod_right')]
  refine lintegral_congr fun a => ?_
  have h1 (v : Fin 3 → ℝ) : ∫⁻ k₂ : Fin 4 → ℝ, g (pairInv (Fin.cons a v, k₂)) =
      ∫⁻ b : ℝ, ∫⁻ w : Fin 3 → ℝ,
        g (a ^ 2 + ∑ i, v i ^ 2, b ^ 2 + ∑ i, w i ^ 2, a * b + ∑ i, v i * w i, a, b) := by
    have hv : Measurable fun k₂ : Fin 4 → ℝ => g (pairInv (Fin.cons a v, k₂)) :=
      hm.comp measurable_prodMk_left
    rw [lintegral_split_four hv]
    simp only [pairInv, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ]
  simp only [h1]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (Measurable.lintegral_prod_right'
    (f := fun p : ((Fin 3 → ℝ) × ℝ) × (Fin 3 → ℝ) =>
      g (a ^ 2 + ∑ i, p.1.1 i ^ 2, p.1.2 ^ 2 + ∑ i, p.2 i ^ 2, a * p.1.2 + ∑ i, p.1.1 i * p.2 i,
        a, p.1.2)) (by fun_prop)))]
  exact lintegral_congr fun b => lintegral_pair_three
    (h := fun p : ℝ × ℝ × ℝ => g (a ^ 2 + p.1, b ^ 2 + p.2.1, a * b + p.2.2, a, b)) (by fun_prop)

/-- The substitution `t = x z + √(1-x²) √(1-z²) c`; the range is a positive Gram determinant. -/
private theorem lintegral_gram {x z : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hz : z ∈ Ioo (-1 : ℝ) 1)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (√(1 - x ^ 2) * √(1 - z ^ 2)) *
        f (x * z + √(1 - x ^ 2) * √(1 - z ^ 2) * c) =
      ∫⁻ t in Ioo (-1 : ℝ) 1,
        {t : ℝ | (z - t * x) ^ 2 < (1 - t ^ 2) * (1 - x ^ 2)}.indicator f t := by
  have hx' : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hz' : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  set d := √(1 - x ^ 2) * √(1 - z ^ 2) with hd
  have hd0 : 0 < d := mul_pos (Real.sqrt_pos.2 hx') (Real.sqrt_pos.2 hz')
  have hd2 : d ^ 2 = (1 - x ^ 2) * (1 - z ^ 2) := by
    rw [hd, mul_pow, Real.sq_sqrt hx'.le, Real.sq_sqrt hz'.le]
  have hS : MeasurableSet {t : ℝ | (z - t * x) ^ 2 < (1 - t ^ 2) * (1 - x ^ 2)} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have him : (fun c => x * z + d * c) '' Ioo (-1) 1 =
      {t : ℝ | (z - t * x) ^ 2 < (1 - t ^ 2) * (1 - x ^ 2)} ∩ Ioo (-1) 1 := by
    ext t
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hc2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
      have hp : 0 < d ^ 2 * (1 - c ^ 2) := by positivity
      have h1 : (z - (x * z + d * c) * x) ^ 2 < (1 - (x * z + d * c) ^ 2) * (1 - x ^ 2) := by
        nlinarith
      have h2 : 0 < 1 - (x * z + d * c) ^ 2 :=
        pos_of_mul_pos_left ((sq_nonneg _).trans_lt h1) hx'.le
      exact ⟨h1, abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith))⟩
    · rintro ⟨h1, -⟩
      have h1' : (z - t * x) ^ 2 < (1 - t ^ 2) * (1 - x ^ 2) := h1
      have h3 : ((t - x * z) / d) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (by positivity), hd2]
        nlinarith
      refine ⟨(t - x * z) / d, abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h3), ?_⟩
      dsimp only
      field_simp
      ring
  rw [lintegral_indicator hS, Measure.restrict_restrict hS, ← him,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (f' := fun _ => d)
      (fun c _ => by
        simpa using (((hasDerivAt_id c).const_mul d).const_add (x * z)).hasDerivWithinAt)
      (fun c _ c' _ h => by simpa [hd0.ne'] using h)]
  simp only [abs_of_pos hd0]

/-- The substitution `z = t x + √(1-t²) y`, which turns the Gram condition into the disc. -/
private theorem lintegral_disc {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) {f : ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in Ioo (-1 : ℝ) 1, ∫⁻ z in Ioo (-1 : ℝ) 1,
        {p : ℝ × ℝ | (p.2 - t * p.1) ^ 2 < (1 - t ^ 2) * (1 - p.1 ^ 2)}.indicator f (x, z) =
      ∫⁻ p in disc, ENNReal.ofReal √(1 - t ^ 2) * f (p.1, t * p.1 + √(1 - t ^ 2) * p.2) := by
  have ht' : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hq : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 ht'
  have hq2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht'.le
  set q := √(1 - t ^ 2)
  let S : Set (ℝ × ℝ) := {p | (p.2 - t * p.1) ^ 2 < (1 - t ^ 2) * (1 - p.1 ^ 2)}
  have hin (x z : ℝ) (h : (x, z) ∈ S) : x ∈ Ioo (-1 : ℝ) 1 ∧ z ∈ Ioo (-1 : ℝ) 1 := by
    have h' : (z - t * x) ^ 2 < (1 - t ^ 2) * (1 - x ^ 2) := h
    have hx : 0 < 1 - x ^ 2 := pos_of_mul_pos_right ((sq_nonneg _).trans_lt h') ht'.le
    have hz : 0 < (1 - t ^ 2) * (1 - z ^ 2) := by nlinarith [sq_nonneg (x - t * z)]
    have hz : 0 < 1 - z ^ 2 := pos_of_mul_pos_right hz ht'.le
    exact ⟨abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith)),
      abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith))⟩
  have h1 (x : ℝ) : ∫⁻ z in Ioo (-1 : ℝ) 1, S.indicator f (x, z) = ∫⁻ z, S.indicator f (x, z) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z => ?_
    by_cases h : (x, z) ∈ S
    · rw [indicator_of_mem (hin x z h).2]
    · simp [indicator_apply, h]
  have h2 : ∫⁻ x in Ioo (-1 : ℝ) 1, ∫⁻ z, S.indicator f (x, z) =
      ∫⁻ x, ∫⁻ z, S.indicator f (x, z) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      have (z : ℝ) : S.indicator f (x, z) = 0 := indicator_of_notMem (fun h' => h (hin x z h').1) _
      simp [this]
  have h3 (x : ℝ) : ∫⁻ z, S.indicator f (x, z) =
      ∫⁻ y, ENNReal.ofReal q * S.indicator f (x, t * x + q * y) := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (f' := fun _ => q)
      (f := fun y => t * x + q * y)
      (fun c _ => by
        simpa only [id, mul_one] using
          (((hasDerivAt_id c).const_mul q).const_add (t * x)).hasDerivWithinAt)
      (fun c _ c' _ h => by simpa [hq.ne'] using h) (fun z => S.indicator f (x, z))
    have hu : (fun y => t * x + q * y) '' univ = univ := by
      refine image_univ_of_surjective fun z => ⟨(z - t * x) / q, ?_⟩
      field_simp
      ring
    rw [hu, Measure.restrict_univ] at h
    simpa only [abs_of_pos hq] using h
  have h4 (x y : ℝ) : ENNReal.ofReal q * S.indicator f (x, t * x + q * y) =
      disc.indicator (fun p => ENNReal.ofReal q * f (p.1, t * p.1 + q * p.2)) (x, y) := by
    have hiff : (x, t * x + q * y) ∈ S ↔ (x, y) ∈ disc := by
      change (t * x + q * y - t * x) ^ 2 < (1 - t ^ 2) * (1 - x ^ 2) ↔ x ^ 2 + y ^ 2 < 1
      rw [add_sub_cancel_left, mul_pow, hq2, mul_lt_mul_iff_right₀ ht', lt_sub_iff_add_lt']
    by_cases h : (x, y) ∈ disc
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hiff.1 h')), mul_zero]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal q * f (p.1, t * p.1 + q * p.2) := by fun_prop
  change ∫⁻ x in Ioo (-1 : ℝ) 1, ∫⁻ z in Ioo (-1 : ℝ) 1, S.indicator f (x, z) = _
  simp only [h1]
  rw [h2]
  simp only [h3, h4]
  rw [← lintegral_indicator measurableSet_disc, Measure.volume_eq_prod,
    lintegral_prod _ (hm.indicator measurableSet_disc).aemeasurable]

/-- Tonelli form of the reduction, as an iterated integral. -/
theorem lintegral_pairInv_iterated {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ k₁ : Fin 4 → ℝ, ∫⁻ k₂ : Fin 4 → ℝ, g (pairInv (k₁, k₂)) =
      ∫⁻ Q₁ in Ioi (0 : ℝ), ∫⁻ Q₂ in Ioi (0 : ℝ), ∫⁻ t in Ioo (-1 : ℝ) 1, ∫⁻ p in disc,
        ENNReal.ofReal (8 * Real.pi ^ 2 * weight Q₁ Q₂ t) * g (pairRef (Q₁, Q₂, t) p) := by
  -- the integrand in the variables `a, r, b, s, c`
  let A : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (8 * Real.pi ^ 2 * p.1.1.1.2 ^ 2 * p.1.2 ^ 2) *
      g (p.1.1.1.1 ^ 2 + p.1.1.1.2 ^ 2, p.1.1.2 ^ 2 + p.1.2 ^ 2,
        p.1.1.1.1 * p.1.1.2 + p.1.1.1.2 * p.1.2 * p.2, p.1.1.1.1, p.1.1.2)
  have hA : Measurable A := by fun_prop
  let B : ((ℝ × ℝ) × ℝ) × ℝ → ℝ≥0∞ := fun p => ∫⁻ c in Ioo (-1 : ℝ) 1, A (p, c)
  have hB : Measurable B := hA.lintegral_prod_right'
  let C : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p => ∫⁻ s in Ioi (0 : ℝ), B (p, s)
  have hC : Measurable C := hB.lintegral_prod_right'
  let D : ℝ × ℝ → ℝ≥0∞ := fun p => ∫⁻ b : ℝ, C (p, b)
  have hD : Measurable D := hC.lintegral_prod_right'
  have e1 : ∫⁻ k₁ : Fin 4 → ℝ, ∫⁻ k₂ : Fin 4 → ℝ, g (pairInv (k₁, k₂)) =
      ∫⁻ a : ℝ, ∫⁻ r in Ioi (0 : ℝ), D (a, r) := by
    rw [lintegral_step_one hg]
    refine lintegral_congr fun a => ?_
    exact lintegral_lintegral_swap (f := fun b r => C ((a, r), b))
      (Measurable.aemeasurable (by fun_prop))
  have e2 (a r : ℝ) : D (a, r) = ∫⁻ Q₂ in Ioi 0, ∫⁻ z in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (Q₂ / √(1 - z ^ 2)) * B (((a, r), Q₂ * z), Q₂ * √(1 - z ^ 2)) :=
    lintegral_halfPlane (f := fun p : ℝ × ℝ => B (((a, r), p.1), p.2)) (by fun_prop)
  rw [e1, lintegral_halfPlane hD]
  refine setLIntegral_congr_fun measurableSet_Ioi fun Q₁ hQ₁ => ?_
  have hQ₁' : 0 < Q₁ := hQ₁
  -- the integrand after both substitutions
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {p | (p.1.2 - p.2 * p.1.1) ^ 2 < (1 - p.2 ^ 2) * (1 - p.1.1 ^ 2)}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  let G : ℝ × (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p =>
    S.indicator (fun u => ENNReal.ofReal (8 * Real.pi ^ 2 * Q₁ ^ 3 * p.1 ^ 3) *
      g (Q₁ ^ 2, p.1 ^ 2, Q₁ * p.1 * u.2, Q₁ * u.1.1, p.1 * u.1.2)) p.2
  have hG : Measurable G := by
    have : G = (univ ×ˢ S).indicator (fun p : ℝ × (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (8 * Real.pi ^ 2 * Q₁ ^ 3 * p.1 ^ 3) *
          g (Q₁ ^ 2, p.1 ^ 2, Q₁ * p.1 * p.2.2, Q₁ * p.2.1.1, p.1 * p.2.1.2)) := by
      ext p
      by_cases h : p.2 ∈ S <;> simp [G, h, indicator_apply]
    rw [this]
    exact Measurable.indicator (by fun_prop) (MeasurableSet.univ.prod hS)
  have e3 (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      ENNReal.ofReal (Q₁ / √(1 - x ^ 2)) * D (Q₁ * x, Q₁ * √(1 - x ^ 2)) =
        ∫⁻ Q₂ in Ioi (0 : ℝ), ∫⁻ z in Ioo (-1 : ℝ) 1, ∫⁻ t in Ioo (-1 : ℝ) 1,
          G (Q₂, (x, z), t) := by
    have hx' : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hqx : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hx'
    rw [e2, ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun Q₂ hQ₂ => ?_
    have hQ₂' : 0 < Q₂ := hQ₂
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    have hz' : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hqz : 0 < √(1 - z ^ 2) := Real.sqrt_pos.2 hz'
    have hgr := lintegral_gram hx hz (fun t => ENNReal.ofReal (8 * Real.pi ^ 2 * Q₁ ^ 3 * Q₂ ^ 3) *
      g (Q₁ ^ 2, Q₂ ^ 2, Q₁ * Q₂ * t, Q₁ * x, Q₂ * z))
    refine Eq.trans ?_ (hgr.trans ?_)
    · dsimp only [B]
      rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_congr fun c => ?_
      dsimp only [A]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc (ENNReal.ofReal (√(1 - x ^ 2) * √(1 - z ^ 2))),
        ← ENNReal.ofReal_mul (by positivity)]
      have sx := Real.sq_sqrt hx'.le
      have sz := Real.sq_sqrt hz'.le
      congr 2
      · field_simp
      · simp only [mul_pow, sx, sz, Prod.mk.injEq, and_true]
        refine ⟨by ring, by ring, by ring⟩
    · rfl
  rw [setLIntegral_congr_fun measurableSet_Ioo e3]
  -- reorder the variables
  have hG1 : Measurable fun p : (ℝ × ℝ) × ℝ => ∫⁻ t in Ioo (-1 : ℝ) 1, G (p.1.2, (p.1.1, p.2), t) :=
    Measurable.lintegral_prod_right'
      (f := fun p : ((ℝ × ℝ) × ℝ) × ℝ => G (p.1.1.2, (p.1.1.1, p.1.2), p.2)) (by fun_prop)
  rw [lintegral_lintegral_swap (f := fun x Q₂ => ∫⁻ z in Ioo (-1 : ℝ) 1, ∫⁻ t in Ioo (-1 : ℝ) 1,
    G (Q₂, (x, z), t)) hG1.lintegral_prod_right'.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun Q₂ hQ₂ => ?_
  have hQ₂' : 0 < Q₂ := hQ₂
  have e4 (x : ℝ) : ∫⁻ z in Ioo (-1 : ℝ) 1, ∫⁻ t in Ioo (-1 : ℝ) 1, G (Q₂, (x, z), t) =
      ∫⁻ t in Ioo (-1 : ℝ) 1, ∫⁻ z in Ioo (-1 : ℝ) 1, G (Q₂, (x, z), t) :=
    lintegral_lintegral_swap (f := fun z t => G (Q₂, (x, z), t))
      (Measurable.aemeasurable (by fun_prop))
  simp only [e4]
  have hG2 : Measurable fun p : ℝ × ℝ => ∫⁻ z in Ioo (-1 : ℝ) 1, G (Q₂, (p.1, z), p.2) :=
    Measurable.lintegral_prod_right'
      (f := fun p : (ℝ × ℝ) × ℝ => G (Q₂, (p.1.1, p.2), p.1.2)) (by fun_prop)
  rw [lintegral_lintegral_swap (f := fun x t => ∫⁻ z in Ioo (-1 : ℝ) 1, G (Q₂, (x, z), t))
    hG2.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  refine (lintegral_disc ht (f := fun p : ℝ × ℝ =>
    ENNReal.ofReal (8 * Real.pi ^ 2 * Q₁ ^ 3 * Q₂ ^ 3) *
      g (Q₁ ^ 2, Q₂ ^ 2, Q₁ * Q₂ * t, Q₁ * p.1, Q₂ * p.2)) (by fun_prop)).trans ?_
  refine lintegral_congr fun p => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp only [pairRef, weight]
  congr 2
  ring

/-- The measure `8 π² √(1-t²) Q₁³ Q₂³ dQ₁ dQ₂ dt` on the domain of the master integral. -/
noncomputable def pairMeasure : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict domain).withDensity fun q =>
    ENNReal.ofReal (8 * Real.pi ^ 2 * weight q.1 q.2.1 q.2.2)

theorem weight_measurable : Measurable fun q : ℝ × ℝ × ℝ => weight q.1 q.2.1 q.2.2 := by
  unfold weight; fun_prop

instance : SFinite pairMeasure := by unfold pairMeasure; infer_instance

/-- Tonelli on the domain of the master integral. -/
private theorem lintegral_domain {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q in domain, F q =
      ∫⁻ Q₁ in Ioi (0 : ℝ), ∫⁻ Q₂ in Ioi (0 : ℝ), ∫⁻ t in Ioo (-1 : ℝ) 1, F (Q₁, Q₂, t) := by
  have hdom : (volume : Measure (ℝ × ℝ × ℝ)).restrict domain = (volume.restrict (Ioi 0)).prod
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-1) 1))) := by
    rw [domain, Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_restrict,
      Measure.prod_restrict]
  rw [hdom, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun Q₁ => ?_
  have hF' : Measurable fun u : ℝ × ℝ => F (Q₁, u) := hF.comp measurable_prodMk_left
  exact lintegral_prod _ hF'.aemeasurable

/-- Tonelli form of the reduction, over the domain of the master integral. -/
theorem lintegral_pairInv {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ k, g (pairInv k) = ∫⁻ q in domain,
      ENNReal.ofReal (8 * Real.pi ^ 2 * weight q.1 q.2.1 q.2.2) *
        ∫⁻ p in disc, g (pairRef q p) := by
  have hgi : Measurable fun k => g (pairInv k) := hg.comp measurable_pairInv
  have hgr : Measurable fun u : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => g (pairRef u.1 u.2) :=
    hg.comp measurable_pairRef
  have hi : Measurable fun q : ℝ × ℝ × ℝ => ∫⁻ p in disc, g (pairRef q p) :=
    hgr.lintegral_prod_right'
  have hw : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (8 * Real.pi ^ 2 *
      weight q.1 q.2.1 q.2.2) := (weight_measurable.const_mul _).ennreal_ofReal
  have h1 : ∫⁻ k, g (pairInv k) = ∫⁻ k₁ : Fin 4 → ℝ, ∫⁻ k₂ : Fin 4 → ℝ, g (pairInv (k₁, k₂)) :=
    lintegral_prod _ hgi.aemeasurable
  have h2 := lintegral_domain (hw.mul hi)
  refine h1.trans ((lintegral_pairInv_iterated hg).trans (Eq.trans ?_ h2.symm))
  refine lintegral_congr fun Q₁ => lintegral_congr fun Q₂ => lintegral_congr fun t => ?_
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The invariants of a pair have the same distribution as those of the reference pair. -/
theorem map_pairInv : (volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))).map pairInv =
    (pairMeasure.prod (volume.restrict disc)).map (fun u => pairRef u.1 u.2) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hgr : Measurable fun u : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => g (pairRef u.1 u.2) :=
    hg.comp measurable_pairRef
  have hw : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (8 * Real.pi ^ 2 *
      weight q.1 q.2.1 q.2.2) := (weight_measurable.const_mul _).ennreal_ofReal
  have hi : Measurable fun q : ℝ × ℝ × ℝ => ∫⁻ p in disc, g (pairRef q p) :=
    hgr.lintegral_prod_right'
  rw [lintegral_map hg measurable_pairInv, lintegral_map hg measurable_pairRef,
    lintegral_pairInv hg, lintegral_prod _ hgr.aemeasurable, pairMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hw hi]
  rfl

variable {E : Type*} [NormedAddCommGroup E]

/-- Absolute convergence can be tested at the reference pair. -/
theorem integrable_pairInv_iff {G : ℝ × ℝ × ℝ × ℝ × ℝ → E} (hG : StronglyMeasurable G) :
    Integrable (fun k => G (pairInv k)) ↔
      Integrable (fun u : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => G (pairRef u.1 u.2))
        (pairMeasure.prod (volume.restrict disc)) := by
  have h1 := integrable_map_measure (μ := volume) (f := pairInv) hG.aestronglyMeasurable
    measurable_pairInv.aemeasurable
  have h2 := integrable_map_measure (μ := pairMeasure.prod (volume.restrict disc))
    (f := fun u => pairRef u.1 u.2) hG.aestronglyMeasurable measurable_pairRef.aemeasurable
  rw [map_pairInv] at h1
  exact h1.symm.trans h2

/-- **Reduction of rotation-invariant integrals.** The integral over two momenta of a function of
their invariants and of their components along an axis is the integral over the lengths and the
cosine of the integral over the direction of the axis, with weight `8 π² √(1-t²) Q₁³ Q₂³`. The
average over directions is `1/π` times the integral over the disc. -/
theorem integral_pairInv [NormedSpace ℝ E] {G : ℝ × ℝ × ℝ × ℝ × ℝ → E}
    (hG : StronglyMeasurable G) (hint : Integrable (fun k => G (pairInv k))) :
    ∫ k, G (pairInv k) = ∫ q in domain,
      (8 * Real.pi ^ 2 * weight q.1 q.2.1 q.2.2) • ∫ p in disc, G (pairRef q p) := by
  have hw : Measurable fun q : ℝ × ℝ × ℝ => 8 * Real.pi ^ 2 * weight q.1 q.2.1 q.2.2 :=
    weight_measurable.const_mul _
  rw [← integral_map measurable_pairInv.aemeasurable hG.aestronglyMeasurable, map_pairInv,
    integral_map measurable_pairRef.aemeasurable hG.aestronglyMeasurable,
    integral_prod _ ((integrable_pairInv_iff hG).1 hint), pairMeasure]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul hw.real_toNNReal]
  refine setIntegral_congr_fun domain_measurableSet fun q hq => ?_
  have h1 : 0 < q.1 := hq.1
  have h2 : 0 < q.2.1 := hq.2.1
  have : 0 ≤ 8 * Real.pi ^ 2 * weight q.1 q.2.1 q.2.2 := by unfold weight; positivity
  rw [NNReal.smul_def, Real.coe_toNNReal _ this]

end QED.TotalProof.Lbl

end
