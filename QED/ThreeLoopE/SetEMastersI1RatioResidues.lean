/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AdjacentRegion

/-!
# Simple photon coefficients in the physical ratio measure

The inverse scale Jacobian and the adjacent-pair Jacobian eliminate
all dependence of the simple coefficients on the pair fraction except
the reciprocal square of its affine gap.
-/

public section

open Set Real

namespace QED.ThreeLoopE

/-- The factor left after removing the adjacent-pair Jacobian from the inverse denominator. -/
@[expose] def i1RatioDenominator (p q z : ℝ) : ℝ := z*(1-p)-(1-q)

private theorem i1RatioWeightedResidues {W H Q L M z : ℝ}
    (hW : 0 < W) (hM : 0 < M) (hH : H ≠ 0) (hQ : Q ≠ 0)
    (hz : z ≠ 0) (hz₁ : z ≠ 1) (hm : M*Q = H) (hl : L = z*M) :
    let J := |W*H|/(W*Q)^2
    let B := |Q|/(2*H^2*(z-1))
    (W*J/(2*L^2*(L-M)) = B/z^2) ∧ (W*J/(2*M^2*(L-M)) = B) := by
  let J := |W*H|/(W*Q)^2
  let B := |Q|/(2*H^2*(z-1))
  have hK : L-M = (z-1)*M := by rw [hl]; ring
  have hJ : W*J/M^3 = |Q|/H^2 := by
    unfold J
    rw [← hm]
    simp only [abs_mul, abs_of_pos hW, abs_of_pos hM]
    field_simp [hW.ne',hQ,hM.ne']
  have hp : H^2 ≠ 0 := pow_ne_zero 2 hH
  have hN : z-1 ≠ 0 := sub_ne_zero.mpr hz₁
  change _ ∧ W*J/(2*M^2*(L-M)) = B
  constructor
  · rw [hK, hl]
    calc
      W*J/(2*(z*M)^2*((z-1)*M)) = (W*J/M^3)/(2*(z-1))/z^2 := by
        field_simp [hM.ne',hN,hz]
      _ = B/z^2 := by rw [hJ]; unfold B; field_simp [hp,hN,hz]
  · rw [hK]
    calc
      W*J/(2*M^2*((z-1)*M)) = (W*J/M^3)/(2*(z-1)) := by
        field_simp [hM.ne',hN]
      _ = B := by rw [hJ]; unfold B; field_simp [hp,hN]

/-- At fixed fractions the two Lebesgue weights are a single inverse square times ratio factors. -/
theorem i1AdjacentRatioWeightedResidues {w : Fin 3 → ℝ} (hw : w ∈ i1AdjacentShapeBox)
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1) (hi : z ∈ i1AdjacentRatioInterval w) :
    let v := i1AdjacentAmplitudes w
    let a := v 0
    let d := v 3
    let α := v 2*(v 0+v 1)
    let β := v 1*(v 2+v 3)
    let s := i1ScaleMobiusInv a d α β z
    let L := a+α*s
    let M := d+β*s
    let J := w 0*(1-w 0)*(|a*β-d*α|/(z*β-α)^2)
    let B := |i1RatioDenominator (w 1) (w 2) z|/(2*(i1AdjacentGap w)^2*(z-1))
    0 < s ∧ L ≠ M ∧ (J/(2*L^2*(L-M)) = B/z^2) ∧ (J/(2*M^2*(L-M)) = B) := by
  let v := i1AdjacentAmplitudes w
  let a := v 0
  let d := v 3
  let α := v 2*(v 0+v 1)
  let β := v 1*(v 2+v 3)
  let W := w 0*(1-w 0)
  let H := i1AdjacentGap w
  let Q := i1RatioDenominator (w 1) (w 2) z
  let s := i1ScaleMobiusInv a d α β z
  let L := a+α*s
  let M := d+β*s
  have hA := hw 0
  have hp := hw 1
  have hq := hw 2
  have hW : 0 < W := mul_pos hA.1 (sub_pos.mpr hA.2)
  have hp' : 0 < 1-w 1 := sub_pos.mpr hp.2
  have hd : 0 < d := mul_pos (sub_pos.mpr hA.2) hq.1
  have hβ : 0 < β := by
    change 0 < w 0*(1-w 1)*((1-w 0)*(1-w 2)+(1-w 0)*w 2)
    rw [show (1-w 0)*(1-w 2)+(1-w 0)*w 2 = 1-w 0 by ring]
    exact mul_pos (mul_pos hA.1 hp') (sub_pos.mpr hA.2)
  have hH : H ≠ 0 := by
    rcases i1AdjacentGap_sign hw hz hi with h | h
    · exact h.2.ne'
    · exact h.2.ne
  have eΔ : a*β-d*α = W*H := by
    simp [a,d,α,β,W,H,v,i1AdjacentAmplitudes,i1AdjacentGap]
    ring
  have eD : z*β-α = W*Q := by
    simp [α,β,W,Q,i1RatioDenominator,v,i1AdjacentAmplitudes]
    ring
  have hΔ : a*β-d*α ≠ 0 := by rw [eΔ]; exact mul_ne_zero hW.ne' hH
  have hImage : z ∈ i1ScaleMobius a d α β '' Ioi (0 : ℝ) := by
    rw [i1ScaleMobius_image hd hβ hΔ]
    exact hi
  obtain ⟨t,ht,he⟩ := hImage
  have ht' : 0 < t := ht
  have htM : 0 < d+β*t := add_pos hd (mul_pos hβ ht')
  have hs : s = t := by
    change i1ScaleMobiusInv a d α β z = t
    rw [← he]
    exact i1ScaleMobius_leftInverse hΔ htM.ne'
  have hM : 0 < M := by dsimp only [M]; rwa [hs]
  have hRatio : L/M = z := by
    change i1ScaleMobius a d α β s = z
    rwa [hs]
  have hL : L = z*M := (div_eq_iff hM.ne').mp hRatio
  have hD : z*β-α = (a*β-d*α)/M := by
    rw [← hRatio]
    change i1ScaleMobius a d α β s*β-α = _
    unfold i1ScaleMobius
    change (a+α*s)/M*β-α = (a*β-d*α)/M
    field_simp [hM.ne']
    dsimp only [M]
    ring
  have hMQ : M*Q = H := by
    have H' := (eq_div_iff hM.ne').mp hD
    rw [eΔ,eD] at H'
    apply mul_left_cancel₀ hW.ne'
    calc
      W*(M*Q) = (W*Q)*M := by ring
      _ = W*H := H'
  have hQ : Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hMQ
    exact hH hMQ.symm
  have hK : L ≠ M := by
    intro h
    apply hz₁
    exact (mul_right_cancel₀ hM.ne') (by simpa only [← hL, one_mul] using h)
  change 0 < s ∧ L ≠ M ∧ _
  refine ⟨hs.symm ▸ ht',hK,?_⟩
  have E := i1RatioWeightedResidues hW hM hH hQ hz.ne' hz₁ hMQ hL
  simpa only [← eΔ,← eD] using E

end QED.ThreeLoopE
