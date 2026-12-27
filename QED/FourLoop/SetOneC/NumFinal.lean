/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumFinalIntegral
public import QED.FourLoop.SetOneC.NumFinalConst
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: from the panels to the coefficient

* `glue`: such an integral from its parts at the two ends and in the middle.
* `reflect`: the part at the end `x = 1` in the variable `t = 1 - x`.
* `chain`: the errors at the ends of consecutive panels.
* `coefficient_le`: the enclosure of the coefficient from enclosures of `V` and `W`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real QED.Polylog QED.TwoLoop.UnitVPLink

namespace QED.FourLoop.DressedLoop.Num.Final

noncomputable section

/-! ### Parts of an integral over `(0, 1)` -/

section
variable {f : ℝ → ℝ} {a c : ℝ}

/-- An integral over `(0, 1)` from its parts over `(0, a]`, `[a, c]` and `(c, 1)`. -/
theorem glue (ha : 0 < a) (hac : a ≤ c) (hc : c < 1) (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ x in Ioo 0 1, f x =
      ((∫ x in (0 : ℝ)..a, f x) + ∫ x in a..c, f x) + ∫ x in Ioo c 1, f x := by
  have e1 : Ioc 0 a ∪ Ioc a c = Ioc 0 c := Ioc_union_Ioc_eq_Ioc ha.le hac
  have e2 : Ioc 0 c ∪ Ioo c 1 = Ioo 0 1 := Ioc_union_Ioo_eq_Ioo (ha.le.trans hac) hc
  have d1 : Disjoint (Ioc 0 a) (Ioc a c) :=
    Set.disjoint_left.mpr fun x hx hy => absurd hx.2 (not_le.mpr hy.1)
  have d2 : Disjoint (Ioc 0 c) (Ioo c 1) :=
    Set.disjoint_left.mpr fun x hx hy => absurd hx.2 (not_le.mpr hy.1)
  have h01 : IntegrableOn f (Ioc 0 c) := hf.mono_set (e2 ▸ subset_union_left)
  have h1 : IntegrableOn f (Ioo c 1) := hf.mono_set (e2 ▸ subset_union_right)
  have h0 : IntegrableOn f (Ioc 0 a) := h01.mono_set (e1 ▸ subset_union_left)
  have hm : IntegrableOn f (Ioc a c) := h01.mono_set (e1 ▸ subset_union_right)
  rw [← e2, setIntegral_union d2 measurableSet_Ioo h01 h1, ← e1,
    setIntegral_union d1 measurableSet_Ioc h0 hm, intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_of_le hac]

/-- The part at the end `x = 1` in the variable `t = 1 - x`. The derivative of a primitive
`F (1 - t)` is `g t = -f (1 - t)`. -/
theorem reflect {g : ℝ → ℝ} (hg : ∀ t ∈ Ioo 0 a, g t = -f (1 - t)) :
    ∫ x in Ioo (1 - a) 1, f x = -∫ t in Ioc 0 a, g t := by
  have hp : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  have he : MeasurableEmbedding (fun t : ℝ => 1 - t) :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
  have hs : (fun t : ℝ => 1 - t) ⁻¹' Ioo (1 - a) 1 = Ioo 0 a := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hp.setIntegral_preimage_emb he, hs, ← integral_neg, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  change f (1 - t) = -g t
  rw [hg t ht, neg_neg]

end

/-! ### The errors at the ends of the panels -/

/-- **Consecutive panels.** The functions `Z` are compared with `A k` at the left end of the panel
`k` and with `B k` at its right end. -/
theorem chain {N m : ℕ} {Z : ℝ → Fin m → ℝ} {b : ℕ → ℝ} {A B w : ℕ → Fin m → ℝ} {e E : ℕ → ℝ}
    (h0 : ∀ i, |Z (b 0) i - A 0 i| ≤ w 0 i * e 0)
    (hs : ∀ k < N, (∀ i, |Z (b k) i - A k i| ≤ w k i * e k) →
      ∀ i, |Z (b (k + 1)) i - B k i| ≤ w k i * E k)
    (hj : ∀ k < N, ∀ i, w k i * E k + |B k i - A (k + 1) i| ≤ w (k + 1) i * e (k + 1)) :
    ∀ i, |Z (b N) i - A N i| ≤ w N i * e N := by
  suffices h : ∀ k ≤ N, ∀ i, |Z (b k) i - A k i| ≤ w k i * e k from h N le_rfl
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih =>
    intro hk i
    exact (abs_sub_le _ (B k i) _).trans
      ((add_le_add_left (hs k hk (ih (Nat.le_of_succ_le hk)) i) _).trans (hj k hk i))

/-! ### The coefficient -/

/-- **The enclosure of the coefficient** from enclosures of the two integrals. -/
theorem coefficient_le {v w δ ε : ℝ}
    (h1 : |(∫ x in Ioo (0 : ℝ) 1, integrand polRow x) - v| ≤ δ)
    (h2 : |(∫ x in Ioo (0 : ℝ) 1, integrand polPi x) - w| ≤ ε) :
    |coefficientIc - (v + piValue * w)| ≤ δ + 10 * ε + |w| / 10 ^ 100 := by
  rw [coefficient_eq]
  set V := ∫ x in Ioo (0 : ℝ) 1, integrand polRow x
  set W := ∫ x in Ioo (0 : ℝ) 1, integrand polPi x
  have hp := pi_enclosure
  have h10 : |π ^ 2| ≤ 10 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have e : V + π ^ 2 * W - (v + piValue * w) =
      (V - v) + π ^ 2 * (W - w) + (π ^ 2 - piValue) * w := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := mul_le_mul h10 h2 (abs_nonneg _) (by norm_num)
  have a2 := mul_le_mul_of_nonneg_right hp (abs_nonneg w)
  rw [one_div_mul_eq_div] at a2
  linarith

end

end QED.FourLoop.DressedLoop.Num.Final

end
