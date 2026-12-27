/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ComplexPath
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The solution in the half plane, with a holomorphic component

`exists_solution_holo` is `exists_solution` with two additions: the component `i₀` is holomorphic
for `Re T > 0`, also at the singular points of the system, with the values `g T` at all real points,
and the function of the integral is differentiable for `Re T > 0`.
-/

public section

open Polynomial Set Filter Topology
open QED.TwoLoop.VPUnit (rho)

namespace QED.Quadrature
open ObservableMod

/-- **The solution in the half plane.** The functions `W i` with `i < N` continue `F i`, and `W N`
is the integral divided by `v`. All functions are meromorphic, also at the zeros of `E`; `W i₀` and
`W N` have no singularities. -/
theorem exists_solution_holo {N : ℕ} {E : ℤ[X]} {M : Fin N → Fin N → ℤ[X]} {i₀ : Fin N} {r : ℤ}
    {F : ℝ → Fin N → ℝ} {g : ℝ → ℝ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {z | 0 < z.re})
    (hg : ∀ T : ℝ, 0 < T → G T = g T) (hdet : (rowMat E M i₀).det ≠ 0)
    (hF : ∀ T, 0 < T → valAt r T E ≠ 0 →
      HasDerivAt F (fun i => ∑ j, valAt r T (M i j) / valAt r T E * F T j) T)
    (h0 : ∀ T, 0 < T → valAt r T E ≠ 0 → F T i₀ = g T)
    {a : ℝ} (ha : 0 < a) (haE : valAt r a E ≠ 0) :
    ∃ W : ℕ → ℂ → ℂ, (∀ T : ℝ, 0 < T → valAt r T E ≠ 0 → ∀ i : Fin N, W i T = F T i) ∧
      (∀ T : ℝ, 0 < T → W i₀ T = g T) ∧ (∀ T : ℝ, 0 < T → (W N T).im = 0) ∧
      (∀ v : ℝ, 0 < v → v < 1 → ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2)) =
        v * (W N ((4 / (1 - v ^ 2) : ℝ) : ℂ)).re) ∧
      (∀ T : ℂ, 0 < T.re → valC r T E ≠ 0 →
        (∀ i : Fin N, HasDerivAt (W i) (∑ j : Fin N, valC r T (M i j) / valC r T E * W j T) T) ∧
        (T ≠ 4 → HasDerivAt (W N)
          ((T + 2) / (3 * T ^ 2) * W i₀ T - 2 / (T * (T - 4)) * W N T) T)) ∧
      (∀ T : ℂ, 0 < T.re → DifferentiableAt ℂ (W i₀) T ∧ DifferentiableAt ℂ (W N) T) ∧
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
  have hGd {T : ℂ} (hT : 0 < T.re) : DifferentiableAt ℂ G T := hG.differentiableAt (hH.mem_nhds hT)
  have hGm : ∀ T : ℂ, 0 < T.re → MeromorphicAt G T := fun T hT =>
    (hG.analyticOnNhd hH T hT).meromorphicAt
  have hKm : ∀ T : ℂ, 0 < T.re → MeromorphicAt (evenK G) T := fun T hT =>
    (DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_evenK hG hz).differentiableWithinAt) hH T hT).meromorphicAt
  set W : ℕ → ℂ → ℂ := fun i => if i = i₀ then G else
    fun T => if hi : i < N then Z T ⟨i, hi⟩ else evenK G T with hW
  have hW0 : W i₀ = G := by simp [hW]
  have hWN : W N = evenK G := by
    have : N ≠ i₀ := i₀.2.ne'
    simp [hW, this]
  -- outside the zeros of `E` the functions are the components of `Z`
  have hWZ {T : ℂ} (hT : 0 < T.re) (hE : valC r T E ≠ 0) (i : Fin N) : W i T = Z T i := by
    by_cases hi : i = i₀
    · rw [hi, hW0, (hZd T hT hE).2]
    · simp [hW, Fin.val_ne_of_ne hi]
  refine ⟨W, fun T hT hE i => ?_, fun T hT => by rw [hW0, hg T hT], fun T hT => ?_,
    fun v hv hv1 => ?_, fun T hT hE => ⟨fun i => ?_, fun h4 => ?_⟩, fun T hT => ?_,
    fun i hi T hT => ?_⟩
  · rw [hWZ (by simpa using hT) (by rw [valC_ofReal]; exact_mod_cast hE), hZ T ⟨hT, hE⟩]
  · rw [hWN, evenK_ofReal hg hT, Complex.ofReal_im]
  · rw [hWN]; exact integral_rho hg hv hv1
  · have h1 := hasDerivAt_pi.1 (hZd T hT hE).1 i
    have h2 : W i =ᶠ[𝓝 T] fun z => Z z i := by
      filter_upwards [hH.mem_nhds hT, (differentiable_valC r E T).continuousAt.eventually_ne hE]
        with z h3 h4 using hWZ h3 h4 i
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    exact Finset.sum_congr rfl fun j _ => by rw [hWZ hT hE]
  · rw [hWN, hW0]; exact hasDerivAt_evenK hG hT h4
  · rw [hW0, hWN]; exact ⟨hGd hT, differentiableAt_evenK hG hT⟩
  · by_cases h : i = i₀
    · rw [h, hW0]; exact hGm T hT
    rcases hi.lt_or_eq with h1 | rfl
    · obtain ⟨n, hn⟩ := hZm T hT
      have h2 : W i = fun T => Z T ⟨i, h1⟩ := by simp [hW, h, h1]
      rw [h2]
      exact ⟨n, by simpa using (analyticAt_pi_iff.1 hn) ⟨i, h1⟩⟩
    · rw [hWN]; exact hKm T hT

end QED.Quadrature
end
