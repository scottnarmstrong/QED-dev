/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.Continuation
public import QED.Quadrature.EvenPrimitive
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The solution and the integral on a path in the half plane

`exists_path`: a real solution `F` of a linear system, with one component `g` that is the
restriction of a holomorphic function on `Re T > 0`, and the integral of `g` with the weight `rho`
together are the values at real points of one solution `W` of a linear system at the complex points
with `Re T > 0`, `Im T ≥ 0` where the system is regular. The start value of the last function at a
point of `(0, 4)` is zero, and the real part of its value at a real point `T > 4` is the integral
divided by `v`, `T = 4 / (1 - v²)`. The branch of `1 / v` in the proof is the one that is
differentiable for `Im T ≥ 0`.
-/

public section

open Polynomial Set
open QED.TwoLoop.VPUnit (rho)

namespace QED.Quadrature
open ObservableMod

/-- **The solution on a path in the half plane.** The functions `W i` with `i < N` continue `F i`,
and `W N` belongs to the integral. -/
theorem exists_path {N : ℕ} {E : ℤ[X]} {M : Fin N → Fin N → ℤ[X]} {i₀ : Fin N} {r : ℤ}
    {F : ℝ → Fin N → ℝ} {g : ℝ → ℝ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {z | 0 < z.re})
    (hg : ∀ T : ℝ, 0 < T → G T = g T) (hdet : (rowMat E M i₀).det ≠ 0)
    (hF : ∀ T, 0 < T → valAt r T E ≠ 0 →
      HasDerivAt F (fun i => ∑ j, valAt r T (M i j) / valAt r T E * F T j) T)
    (h0 : ∀ T, 0 < T → valAt r T E ≠ 0 → F T i₀ = g T)
    {a : ℝ} (ha : 0 < a) (ha4 : a < 4) (haE : valAt r a E ≠ 0) :
    ∃ W : ℕ → ℂ → ℂ, (∀ T : ℝ, 0 < T → valAt r T E ≠ 0 → ∀ i : Fin N, W i T = F T i) ∧
      W N a = 0 ∧
      (∀ v : ℝ, 0 < v → v < 1 → ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2)) =
        v * (W N ((4 / (1 - v ^ 2) : ℝ) : ℂ)).re) ∧
      ∀ T : ℂ, 0 < T.re → 0 ≤ T.im → valC r T E ≠ 0 →
        (∀ i : Fin N, HasDerivAt (W i) (∑ j : Fin N, valC r T (M i j) / valC r T E * W j T) T) ∧
        (T ≠ 4 → HasDerivAt (W N)
          ((T + 2) / (3 * T ^ 2) * W i₀ T - 2 / (T * (T - 4)) * W N T) T) := by
  have hH : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : Continuous fun s => valAt r s E :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_valAt r E s).continuousAt
  have hU : IsOpen {s : ℝ | 0 < s ∧ valAt r s E ≠ 0} :=
    isOpen_Ioi.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨Z, hZ, hZd, -⟩ := exists_continuation (g := G) hH
    (convex_halfSpace_re_gt 0).isPreconnected hG hU ⟨a, ha, haE⟩ (fun s hs => by simpa using hs.1)
    (fun s hs => hs.2) (fun s hs => hF s hs.1 hs.2)
    (fun s hs => by rw [h0 s hs.1 hs.2, hg s hs.1]) hdet
  obtain ⟨h, h1, hd, hre⟩ := exists_homogeneous ha ha4
  set κ : ℝ := (evenK G a).re with hκ
  have hκ' : evenK G a = κ := by
    rw [hκ, evenK_ofReal hg ha, Complex.ofReal_re]
  -- the component `i₀` is `G` at all regular points
  have hG0 : ∀ T : ℂ, 0 < T.re → valC r T E ≠ 0 → Z T i₀ = G T := fun T hT hE => (hZd T hT hE).2
  refine ⟨fun i T => if hi : i < N then Z T ⟨i, hi⟩ else evenK G T - κ * h T,
    fun T hT hE i => ?_, ?_, fun v hv hv1 => ?_, fun T hT hT0 hE => ⟨fun i => ?_, fun h4 => ?_⟩⟩
  · simpa using hZ T ⟨hT, hE⟩ i
  · simp [h1, hκ']
  · have hT : 4 < 4 / (1 - v ^ 2) := by
      rw [lt_div_iff₀ (by nlinarith)]; nlinarith [pow_pos hv 2]
    have := hre _ hT
    simp only [lt_irrefl, dite_false, Complex.sub_re, Complex.re_ofReal_mul, this, mul_zero,
      sub_zero]
    exact integral_rho hg hv hv1
  · have := hasDerivAt_pi.1 (hZd T hT hE).1 i
    simpa using this
  · have hT1 : T ≠ 0 := fun e => by simp [e] at hT
    have h2 := (hasDerivAt_evenK hG hT h4).sub ((hd T hT0 hT1 h4).const_mul (κ : ℂ))
    simp only [lt_irrefl, dite_false, Fin.is_lt, dite_true, Fin.eta, hG0 T hT hE]
    refine h2.congr_deriv ?_
    ring

/-- **The solution in the half plane, real on the real axis.** The functions `W i` with `i < N`
continue `F i`, and `W N` is the integral divided by `v`. It is real at real points and has no
singularity at `T = 4`. All functions are meromorphic, also at the zeros of `E`. -/
theorem exists_solution {N : ℕ} {E : ℤ[X]} {M : Fin N → Fin N → ℤ[X]} {i₀ : Fin N} {r : ℤ}
    {F : ℝ → Fin N → ℝ} {g : ℝ → ℝ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {z | 0 < z.re})
    (hg : ∀ T : ℝ, 0 < T → G T = g T) (hdet : (rowMat E M i₀).det ≠ 0)
    (hF : ∀ T, 0 < T → valAt r T E ≠ 0 →
      HasDerivAt F (fun i => ∑ j, valAt r T (M i j) / valAt r T E * F T j) T)
    (h0 : ∀ T, 0 < T → valAt r T E ≠ 0 → F T i₀ = g T)
    {a : ℝ} (ha : 0 < a) (haE : valAt r a E ≠ 0) :
    ∃ W : ℕ → ℂ → ℂ, (∀ T : ℝ, 0 < T → valAt r T E ≠ 0 → ∀ i : Fin N, W i T = F T i) ∧
      (∀ T : ℝ, 0 < T → (W N T).im = 0) ∧
      (∀ v : ℝ, 0 < v → v < 1 → ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2)) =
        v * (W N ((4 / (1 - v ^ 2) : ℝ) : ℂ)).re) ∧
      (∀ T : ℂ, 0 < T.re → valC r T E ≠ 0 →
        (∀ i : Fin N, HasDerivAt (W i) (∑ j : Fin N, valC r T (M i j) / valC r T E * W j T) T) ∧
        (T ≠ 4 → HasDerivAt (W N)
          ((T + 2) / (3 * T ^ 2) * W i₀ T - 2 / (T * (T - 4)) * W N T) T)) ∧
      ∀ i ≤ N, ∀ T : ℂ, 0 < T.re → MeromorphicAt (W i) T := by
  have hH : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : Continuous fun s => valAt r s E :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_valAt r E s).continuousAt
  have hU : IsOpen {s : ℝ | 0 < s ∧ valAt r s E ≠ 0} :=
    isOpen_Ioi.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨Z, hZ, hZd, hZm⟩ := exists_continuation (g := G) hH
    (convex_halfSpace_re_gt 0).isPreconnected hG hU ⟨a, ha, haE⟩ (fun s hs => by simpa using hs.1)
    (fun s hs => hs.2) (fun s hs => hF s hs.1 hs.2)
    (fun s hs => by rw [h0 s hs.1 hs.2, hg s hs.1]) hdet
  refine ⟨fun i T => if hi : i < N then Z T ⟨i, hi⟩ else evenK G T,
    fun T hT hE i => ?_, fun T hT => ?_, fun v hv hv1 => ?_,
    fun T hT hE => ⟨fun i => ?_, fun h4 => ?_⟩, fun i hi T hT => ?_⟩
  · simpa using hZ T ⟨hT, hE⟩ i
  · simp only [lt_irrefl, dite_false]
    rw [evenK_ofReal hg hT, Complex.ofReal_im]
  · simp only [lt_irrefl, dite_false]
    exact integral_rho hg hv hv1
  · have := hasDerivAt_pi.1 (hZd T hT hE).1 i
    simpa using this
  · simp only [lt_irrefl, dite_false, Fin.is_lt, dite_true, Fin.eta, (hZd T hT hE).2]
    exact hasDerivAt_evenK hG hT h4
  · by_cases h : i < N
    · simp only [h, dite_true]
      obtain ⟨n, hn⟩ := hZm T hT
      exact ⟨n, by simpa using (analyticAt_pi_iff.1 hn) ⟨i, h⟩⟩
    · simp only [h, dite_false]
      exact ((DifferentiableOn.analyticOnNhd
        (fun z hz => (differentiableAt_evenK hG hz).differentiableWithinAt) hH)
        T hT).meromorphicAt

end QED.Quadrature
end
