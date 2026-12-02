/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3PhotonSecond

/-!
# Logarithmic derivative of the compact photon integrand

Grouping the derivative by affine factors removes the pairings A,D and B,C.
This is the cancellation needed to avoid the quadratic resultants of those pairs.
-/

public section

open Real Set QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

private theorem i3e_compact_derivative {A B C D : ℝ → ℝ} {a b c d δ r : ℝ}
    (hA : HasDerivAt A a r) (hB : HasDerivAt B b r) (hC : HasDerivAt C c r)
    (hD : HasDerivAt D d r) (pA : 0 < A r) (pB : 0 < B r)
    (pC : 0 < C r) (pD : 0 < D r) (pδ : 0 < δ) (pr : 0 < r)
    (hdet : A r * D r - C r * B r = δ ^ 2) :
    HasDerivAt (fun x => Li₂ (δ ^ 2 / (A x * D x)) +
      log (A x * D x / (C x * B x)) *
        (2 * log (A x / C x) + 2 * log (B x) - log (D x) - log x))
      ((3 * log (A r) + log (B r) - 3 * log (C r) - log r) * (a / A r) +
        (-4 * log (B r) + 3 * log (D r) + log r) * (b / B r) +
        (-4 * log (A r) + 4 * log (C r) - log (D r) + log r) * (c / C r) +
        (4 * log (B r) - 3 * log (D r) - log r) * (d / D r) -
        log (A r * D r / (C r * B r)) / r) r := by
  let z := δ ^ 2 / (A r * D r)
  have hz : z ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by unfold z; positivity, (div_lt_one (mul_pos pA pD)).mpr ?_⟩
    rw [← hdet]
    linarith [mul_pos pC pB]
  have h1z : 1 - z = C r * B r / (A r * D r) := by
    unfold z
    rw [← hdet]
    field_simp [pA.ne', pD.ne']
    ring
  have hzD : HasDerivAt (fun x => δ ^ 2 / (A x * D x))
      (-(z * (a / A r + d / D r))) r := by
    refine ((hasDerivAt_const r (δ ^ 2)).div (hA.mul hD) (mul_pos pA pD).ne').congr_deriv ?_
    unfold z
    simp only [Pi.mul_apply, zero_mul, zero_sub]
    field_simp [pA.ne', pD.ne']
  have hpoly := (hasDerivAt_Li₂' hz).comp r hzD
  have hLogA := hA.log pA.ne'
  have hLogB := hB.log pB.ne'
  have hLogC := hC.log pC.ne'
  have hLogD := hD.log pD.ne'
  have hLogR := (hasDerivAt_id r).log pr.ne'
  have hRatio := ((hLogA.add hLogD).sub hLogC).sub hLogB
  have hMixed := ((((hLogA.sub hLogC).const_mul 2).add (hLogB.const_mul 2)).sub
    hLogD).sub hLogR
  have hf := hpoly.add (hRatio.mul hMixed)
  have he : (fun x => Li₂ (δ ^ 2 / (A x * D x)) +
      log (A x * D x / (C x * B x)) *
        (2 * log (A x / C x) + 2 * log (B x) - log (D x) - log x)) =ᶠ[nhds r]
      (Li₂ ∘ fun x => δ ^ 2 / (A x * D x)) +
        ((((fun x => log (A x)) + fun x => log (D x)) - fun x => log (C x)) -
          fun x => log (B x)) *
        ((fun y => 2 * ((fun y => log (A y)) - fun y => log (C y)) y) +
          (fun y => 2 * log (B y)) - (fun y => log (D y)) - (fun y => log (id y))) := by
    filter_upwards [hA.continuousAt.eventually_ne pA.ne', hB.continuousAt.eventually_ne pB.ne',
      hC.continuousAt.eventually_ne pC.ne', hD.continuousAt.eventually_ne pD.ne'] with
      x hxA hxB hxC hxD
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, id_eq]
    rw [log_div (mul_ne_zero hxA hxD) (mul_ne_zero hxC hxB), log_mul hxA hxD,
      log_mul hxC hxB, log_div hxA hxC]
    ring
  refine (hf.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  rw [h1z, log_div (mul_pos pC pB).ne' (mul_pos pA pD).ne',
    log_div (mul_pos pA pD).ne' (mul_pos pC pB).ne',
    log_mul pC.ne' pB.ne', log_mul pA.ne' pD.ne']
  have hz' : z ≠ 0 := hz.1.ne'
  field_simp [hz', pr.ne']
  ring

/-- Derivative of the compact second-photon integrand, grouped by the five factors. -/
theorem hasDerivAt_i3eCompactPhoton {c e1 e3 r : ℝ} (hc : 0 < c) (he1 : 0 < e1)
    (he3 : 0 < e3) (hr : r ∈ Ioo (0 : ℝ) 1) :
    let δ := i3VDel c e1 e3
    let j := δ / e1
    let g := j * (1 - r)
    let A := g + (c + e3) * r
    let B := (c + e1) * g + δ * r
    let C := A + e3 ^ 2 * r
    let D := (c + e1 + e1 ^ 2) * g + (1 + e1 + e3) * δ * r
    HasDerivAt (i3eCompactPhoton c e1 e3)
      ((3 * log A + log B - 3 * log C - log r) * ((c + e3 - j) / A) +
        (-4 * log B + 3 * log D + log r) * ((δ - (c + e1) * j) / B) +
        (-4 * log A + 4 * log C - log D + log r) * ((c + e3 - j + e3 ^ 2) / C) +
        (4 * log B - 3 * log D - log r) *
          (((1 + e1 + e3) * δ - (c + e1 + e1 ^ 2) * j) / D) -
        log (A * D / (C * B)) / r) r := by
  intro δ j g A B C D
  have hδ : 0 < δ := by unfold δ i3VDel; positivity
  have hj : 0 < j := div_pos hδ he1
  have hr₀ := hr.1
  have hr₁ := sub_pos.mpr hr.2
  have hg : 0 < g := mul_pos hj hr₁
  have pA : 0 < A := by unfold A; positivity
  have pB : 0 < B := by unfold B; positivity
  have pC : 0 < C := by unfold C; positivity
  have pD : 0 < D := by unfold D; positivity
  have hdet : A * D - C * B = δ ^ 2 := by
    dsimp [A, B, C, D, g, j, δ, i3VDel]
    field_simp [he1.ne']
    ring
  have hgD : HasDerivAt (fun x : ℝ => j * (1 - x)) (-j) r := by
    simpa only [id_eq, zero_sub, mul_neg, mul_one] using ((hasDerivAt_id r).const_sub 1).const_mul j
  have hD₁ (m : ℝ) : HasDerivAt (fun x : ℝ => m * x) m r := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul m
  have ha := hgD.add (hD₁ (c + e3))
  have hb := (hgD.const_mul (c + e1)).add (hD₁ δ)
  have hC := ha.add (hD₁ (e3 ^ 2))
  have hd := (hgD.const_mul (c + e1 + e1 ^ 2)).add (hD₁ ((1 + e1 + e3) * δ))
  simp only [neg_add_eq_sub, mul_neg] at ha hb hC hd
  exact i3e_compact_derivative ha hb hC hd pA pB pC pD hδ hr₀ hdet

end QED.ThreeLoopE
