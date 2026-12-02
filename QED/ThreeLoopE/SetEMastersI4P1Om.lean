/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OL

/-!
# Set (e), master I₄: the `τ`-integral of the bracket in closed form

For `a, c > 0`, `a + c < 1`, the bracket `QED.ThreeLoopE.i4TBr a c τ` vanishes for
`τ ≤ τ₀ = -c²/((1 - a)(a + c))`, and on `(τ₀, ∞)` it is `(Up - Lo)/((1 + τ)(c + τ))`. The upper
part has the primitives `i4OFUf` on `(τ₀, τ∞)` and `i4OFUi` on `(τ∞, ∞)`
(`QED.ThreeLoopE.SetEMastersI4P1OU`), the lower part `i4OFLn` on `(τ₀, 0)` and `i4OFLp` on
`(0, ∞)` (`QED.ThreeLoopE.SetEMastersI4P1OL`). Splitting at `τ∞ = (a - c)/(1 - a)` and `0`
(`QED.ThreeLoopE.i4O_split`, in either order) gives, for integrable brackets,

  `∫ τ, i4TBr a c τ = Ω(a, c)`,
  `Ω = Uf(τ∞) - Uf(τ₀) - Ui(τ∞) - (Ln(0) - Ln(τ₀)) + Lp(0)` (`QED.ThreeLoopE.i4OOm`),

a weight-two function of `(a, c)`: logarithms, `Li₂` and `dilogI` at rational arguments. Hence
`P'(0) = ∫_{(a, b)} Ω(a, 1 - a - b)` over the triangle (`QED.ThreeLoopE.i4P1_Om`).

## Main definitions

* `QED.ThreeLoopE.i4OOm`.

## Main results

* `QED.ThreeLoopE.integral_i4TBr`: `∫ τ, i4TBr a c τ = i4OOm a c`.
* `QED.ThreeLoopE.i4P1_Om`: `P'(0) = ∫_{i4STri} i4OOm q.1 (1 - q.1 - q.2)`, with integrability.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace QED.ThreeLoopE

/-- **The `τ`-integral of the bracket**, as endpoint values of the primitives. -/
noncomputable def i4OOm (a c : ℝ) : ℝ :=
  (i4OFUf a c (i4OTi a c) - i4OFUf a c (i4OT0 a c)) + (0 - i4OFUi a c (i4OTi a c)) -
    ((i4OFLn a c 0 - i4OFLn a c (i4OT0 a c)) + (0 - i4OFLp a c 0))

theorem i4TBr_eq_zero {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (ht : t ≤ i4OT0 a c) : i4TBr a c t = 0 := by
  have hk : 0 < 1 - a := by linarith
  unfold i4TBr
  rw [ite_eq_left_iff.2 (fun h => absurd ?_ h)]
  unfold i4OT0 at ht
  have hs : 0 < (1 - a) * (a + c) := by positivity
  have := mul_le_mul_of_nonneg_left ht hs.le
  rw [mul_neg, mul_div_cancel₀ _ hs.ne'] at this
  linarith

theorem i4TBr_eq_sub {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (ht : i4OT0 a c < t) :
    i4TBr a c t = i4TUp a c t / ((1 + t) * (c + t)) - i4TLo a c t / ((1 + t) * (c + t)) := by
  have hk : 0 < 1 - a := by linarith
  unfold i4TBr
  rw [ite_eq_right_iff.2 (fun h => absurd h ?_), sub_div]
  unfold i4OT0 at ht
  have hs : 0 < (1 - a) * (a + c) := by positivity
  have := mul_lt_mul_of_pos_left ht hs
  rw [mul_neg, mul_div_cancel₀ _ hs.ne'] at this
  push Not
  linarith

/-- **The `τ`-integral of the bracket in closed form.** -/
theorem integral_i4TBr {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (hI : Integrable (i4TBr a c)) : ∫ τ, i4TBr a c τ = i4OOm a c := by
  have hT := i4OT0_lt_i4OTi ha hc hac
  have hT0 := i4OT0_neg ha hc hac
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (i4OT0 a c)) fun t ht =>
    i4TBr_eq_zero ha hc hac (not_lt.1 ht)]
  exact i4O_split hT hT0 hI.integrableOn (fun t h0 _ _ => i4TBr_eq_sub ha hc hac h0)
    (fun t ht => hasDerivAt_i4OFUf ha hc hac ht.1 ht.2) (continuousOn_i4OFUf ha hc hac)
    (fun t ht => hasDerivAt_i4OFUi ha hc hac (hT.trans ht) ht)
    ((continuousOn_i4OFUi ha hc hac _ (mem_Ici.2 hT.le)).mono (Ici_subset_Ici.2 hT.le))
    (tendsto_i4OFUi ha hc hac)
    (fun t ht => hasDerivAt_i4OFLn ha hc hac ht.1 ht.2) (continuousOn_i4OFLn ha hc hac)
    (fun t ht => hasDerivAt_i4OFLp ha hc hac ht)
    ((continuousOn_i4OFLp ha hc hac _ (mem_Ici.2 hT0.le)).mono (Ici_subset_Ici.2 hT0.le))
    (tendsto_i4OFLp ha hc hac)

/-- **`P'(0)` as the triangle integral of `Ω`.** -/
theorem i4P1_Om :
    IntegrableOn (fun q : ℝ × ℝ => i4OOm q.1 (1 - q.1 - q.2)) i4STri ∧
      iteratedDeriv 1 i4PInt 0 = ((∫ q in i4STri, i4OOm q.1 (1 - q.1 - q.2) : ℝ) : ℂ) := by
  obtain ⟨hae, hI, hE⟩ := i4P1_Br
  have key : ∀ᵐ q ∂(volume.restrict i4STri),
      ∫ τ, i4TBr q.1 (1 - q.1 - q.2) τ = i4OOm q.1 (1 - q.1 - q.2) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_i4STri] with q hq hT
    obtain ⟨h1, h2, h3⟩ := hT
    exact integral_i4TBr h1 (by linarith) (by linarith) hq
  exact ⟨hI.congr_fun_ae key, by rw [hE, integral_congr_ae key]⟩

end QED.ThreeLoopE

end
