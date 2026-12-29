/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LongSound
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Relations with long coefficients: the limit at `e = 0`

If only the first powers of `e` are compared, an accepted relation holds up to a multiple of
`e ^ q`. Here one factor of the denominators is `e` itself. If more powers are compared than the
denominators contain, the sum of the terms, divided by the scale of the column, has the limit that
is given by the first coefficients.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

noncomputable section

open Filter Topology
open QED.Algebra.RowCert (Pol2 ev py)

/-- The power of the factor `i` in a number with 5 bits for each factor. -/
def factorPower (E i : ℕ) : ℕ := E / 32 ^ i % 32

/-- The product of an integer and the powers of the factors other than `i₀`, at `e = 0`. -/
def denominatorAtZero (Fs : ℕ → Factor) (i₀ : ℕ) (x : ℂ) (k E : ℕ) : ℂ :=
  k * ∏ i ∈ (Finset.range 64).erase i₀, ev x 0 (Fs i).pol ^ factorPower E i

/-- The value of a polynomial is continuous in the second variable. -/
theorem ev_continuous (x : ℂ) (p : Pol2) : Continuous fun y : ℂ => ev x y p := by
  have h : (fun y : ℂ => ev x y p) =
      fun y => (p.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x)).eval y := by
    funext y
    exact Polynomial.eval₂_eq_eval_map _
  rw [h]
  exact Polynomial.continuous _

/-- The factor `e` is split off from a denominator. -/
theorem denominator_split {Fs : ℕ → Factor} {i₀ : ℕ} (h0 : i₀ < 64) (hF : (Fs i₀).pol = py)
    (x y : ℂ) (k E : ℕ) :
    denominator Fs x y k E = y ^ factorPower E i₀ *
      (k * ∏ i ∈ (Finset.range 64).erase i₀, ev x y (Fs i).pol ^ factorPower E i) := by
  have h1 : ev x y (Fs i₀).pol = y := by
    rw [hF]
    exact Polynomial.eval₂_X _ _
  rw [denominator, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 h0), h1]
  unfold factorPower
  ring

/-- The rest of a denominator is continuous. -/
theorem tendsto_denominatorAtZero (Fs : ℕ → Factor) (i₀ : ℕ) (x : ℂ) (k E : ℕ) :
    Tendsto (fun y : ℂ => k * ∏ i ∈ (Finset.range 64).erase i₀, ev x y (Fs i).pol ^ factorPower E i)
        (𝓝 0)
      (𝓝 (denominatorAtZero Fs i₀ x k E)) := by
  have h : Continuous fun y : ℂ => (k : ℂ) * ∏ i ∈ (Finset.range 64).erase i₀, ev x y (Fs i).pol ^
      factorPower E i :=
    continuous_const.mul (continuous_finsetProd _ fun i _ => (ev_continuous x _).pow _)
  exact h.tendsto 0

/-- **The limit of an accepted relation in a lane.** The value of the lane `t` is divided by the
scale `y ^ s * W` of its column. The powers of `e` in the common denominator and in the scale
together are `factorPower r.E i₀ + s`; the known part `M` has the remaining powers of `e` as a
factor, more powers than these are compared, and the other factors of the denominators are not zero
at `e = 0`. -/
theorem longRelation_tendsto {Fs : ℕ → Factor} {P : PackParams} {c : DigitClass} {q g : ℕ}
    {r : LongRelation}
    (hP : checkParams P = true) (hA : checkLongShape r = true) (hR : checkLongInGroup Fs P c q g r =
        true)
    (hL : ∀ u ∈ r.list, smallLabelInGroup P g u.2.2 = true) (hM : smallLabelInGroup P g r.M = true)
    {t : ℕ} (ht : t < P.ts) {i₀ : ℕ} (h0 : i₀ < 64) (hF : (Fs i₀).pol = py) {s b : ℕ} {W M : Pol2}
    (hs : factorPower r.E i₀ + s < comparedPowers q t)
    (hb : factorPower (cofactorPowers r.v) i₀ + b = factorPower r.E i₀ + s)
    (hMb : labelPoly P r.M g t = py ^ b * M) {x : ℂ} (hW : ev x 0 W ≠ 0)
    (hx : ∀ i < 64, i ≠ i₀ → factorPower r.E i ≠ 0 → ev x 0 (Fs i).pol ≠ 0)
    {α : Type*} {l : Filter α} {y : α → ℂ} (hy : Tendsto y l (𝓝 0)) (hy0 : ∀ᶠ d in l, y d ≠ 0)
    (hFs : ∀ᶠ d in l, ∀ i < 64, ev x (y d) (Fs i).pol ≠ 0) :
    Tendsto (fun d => r.val Fs x (y d) (fun L => ev x (y d) (labelPoly P L g t)) / (y d ^ s * ev x
        (y d) W)) l
      (𝓝 (denominatorAtZero Fs i₀ x (cofactorInteger r.v) (cofactorPowers r.v) * ev x 0 M /
        (denominatorAtZero Fs i₀ x r.K r.E * ev x 0 W))) := by
  obtain ⟨R, -, hv⟩ := longLaneSound Fs P c q g r hP hA hR hL hM t ht
  have hK : r.K ≠ 0 := by
    obtain ⟨⟨N, B, z⟩, K, E, v, M, p, n⟩ := r
    simp only [checkLongShape, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hA
    have := hA.2.1.1
    change K ≠ 0
    omega
  have hD : denominatorAtZero Fs i₀ x r.K r.E ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hK) (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
    by_cases h3 : factorPower r.E i = 0
    · rw [h3, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (hx i (Finset.mem_range.1 h2) h1 h3)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hs
  have hc (p : Pol2) : Tendsto (fun d => ev x (y d) p) l (𝓝 (ev x 0 p)) :=
      ((ev_continuous x p).tendsto 0).comp hy
  -- the quotient after the common power of `e` is cancelled
  have h1 : Tendsto (fun d => ((cofactorInteger r.v : ℂ) * (∏ i ∈ (Finset.range 64).erase i₀,
      ev x (y d) (Fs i).pol ^ factorPower (cofactorPowers r.v) i) * ev x (y d) M + y d ^ (m + 1) *
          ev x (y d) R) /
      (((r.K : ℂ) * ∏ i ∈ (Finset.range 64).erase i₀, ev x (y d) (Fs i).pol ^ factorPower r.E i) *
          ev x (y d) W)) l
      (𝓝 ((denominatorAtZero Fs i₀ x (cofactorInteger r.v) (cofactorPowers r.v) * ev x 0 M +
        0 ^ (m + 1) * ev x 0 R) / (denominatorAtZero Fs i₀ x r.K r.E * ev x 0 W))) :=
    ((((tendsto_denominatorAtZero Fs i₀ x _ _).comp hy).mul (hc M)).add ((hy.pow _).mul (hc R))).div
      (((tendsto_denominatorAtZero Fs i₀ x _ _).comp hy).mul (hc W)) (mul_ne_zero hD hW)
  rw [zero_pow (Nat.succ_ne_zero m), zero_mul, add_zero] at h1
  refine h1.congr' ((hy0.and hFs).mono fun d ⟨h2, h3⟩ => ?_)
  have h4 : ev x (y d) (py ^ b * M) = y d ^ b * ev x (y d) M := by
    rw [map_mul, map_pow]
    congr 2
    exact Polynomial.eval₂_X _ _
  dsimp only
  rw [hv x (y d) h3, hMb, h4, denominator_split h0 hF, denominator_split h0 hF, hm]
  have h5 : y d ^ (factorPower r.E i₀ + s) ≠ 0 := pow_ne_zero _ h2
  rw [div_div, ← mul_div_mul_left _ _ h5]
  congr 1
  · rw [mul_add, ← mul_assoc (y d ^ (factorPower r.E i₀ + s)) (y d ^ (m + 1)), ← pow_add,
      ← Nat.add_assoc _ m 1]
    congr 1
    rw [← hb, pow_add]
    ring
  · rw [pow_add]
    ring

end

end QED.Algebra.RatCert.Replay

end
