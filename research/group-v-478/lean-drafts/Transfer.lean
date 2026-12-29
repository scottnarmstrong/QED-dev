/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.MatrixLimits

/-!
# Using only finitely many coefficients of a path row

Take u to be the difference between d and 4. The first result converts a cleared
identity into a limit. The second result transfers the matrix certificate from the
candidate rows to the actual rows. It does not use estimates on individual integrals.
-/

public section

namespace QED.FourLoop.GroupV.Path.RowB

open Filter Topology Polynomial
open QED.Algebra.RowCert (Side)

/-- A residual cleared by a regular denominator and a power of u. -/
theorem cleared_limit {l : Filter ℝ} {u f D Q : ℝ → ℂ} {d₀ q₀ : ℂ} {p s : ℕ}
    (hu : Tendsto u l (𝓝 0)) (hu' : ∀ᶠ d in l, u d ≠ 0)
    (hD : Tendsto D l (𝓝 d₀)) (hd : d₀ ≠ 0) (hQ : Tendsto Q l (𝓝 q₀))
    (he : ∀ᶠ d in l, u d ^ p * (f d * D d) = u d ^ (p + s + 1) * Q d) :
    Tendsto (fun d => f d / u d ^ s) l (𝓝 0) := by
  have h := hu.mul (hQ.div hD hd)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [hu', hD.eventually_ne hd, he] with d hu₀ hd₀ hrow
  change u d * (Q d / D d) = f d / u d ^ s
  rw [← mul_div_assoc, div_eq_div_iff hd₀ (pow_ne_zero s hu₀)]
  apply mul_left_cancel₀ (pow_ne_zero p hu₀)
  rw [hrow, pow_succ, pow_add]
  ac_rfl

/-- The products in the matrix test are unchanged in the limit. -/
theorem transfer {l : Filter ℝ} {n N : ℕ} {hn : n ≤ N} {F : Fin N → Side}
    {den : Fin n → ℕ} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
    {A B : ℕ → Fin N → ℝ → ℝ → ℂ} {V : Fin N → Fin N → ℝ → ℝ → ℂ}
    {P : ℕ → Fin N → ℤ[X]} {U : ℕ → ℤ[X]} {c : Fin n → ℤ[X]}
    {M : Fin n → Fin N → ℤ[X]}
    (h : HasMatrixLimits l hn F den e m A V P U c M)
    {u : ℝ → ℂ} (hu : ∀ᶠ d in l, u d ≠ 0) (s : Fin N → ℕ)
    (hr : ∀ i < N + n, ∀ j, GenZ fun z =>
      Tendsto (fun d => (B i j d z - A i j d z) / u d ^ s j) l (𝓝 0))
    (hv : ∀ j k, GenZ fun z => ∃ v, Tendsto (fun d => u d ^ s j * V j k d z) l (𝓝 v)) :
    HasMatrixLimits l hn F den e m B V P U c M := by
  refine ⟨?_, h.denominator_ne, h.det_ne, h.factor_ne, h.system, h.coefficient, h.relation⟩
  intro i hi k
  refine ((h.prod i hi k).and (genZ_all fun j => (hr i hi j).and (hv j k))).mono ?_
  rintro z _ _ ⟨hA, hBV⟩
  have hdiff (j : Fin N) :
      Tendsto (fun d => (B i j d z - A i j d z) * V j k d z) l (𝓝 0) := by
    obtain ⟨hb, v, hv'⟩ := hBV j
    have hh := hb.mul hv'
    rw [zero_mul] at hh
    refine hh.congr' (hu.mono fun d hd => ?_)
    dsimp only
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  have hs := (tendsto_finsetSum Finset.univ fun j _ => hdiff j).add hA
  simp only [Finset.sum_const_zero, zero_add] at hs
  exact hs.congr fun d => by
    simp only [sub_mul, Finset.sum_sub_distrib, sub_add_cancel]

end QED.FourLoop.GroupV.Path.RowB

end
