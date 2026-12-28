/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Main
public import QED.DimReg.GaussCert.LineConv
public import QED.FourLoop.LoopB.Bases
public import QED.FourLoop.LoopB.Poles

/-!
# The limit `d → 4` of labels with a closed electron loop, and of their combinations

* `ext_label`: near each `(4, t₀)` with `t₀ > 0`, a label of the eight families is `(d - 4) ^ (-4)`
  times a function that is holomorphic in the dimension and in the constant `t` of the loop;
* `ext_side`: the same for a combination of labels whose coefficients are polynomials in `t` and
  `d - 4`;
* `expansion_side`: **if such a combination, divided by a power of `d - 4`, is bounded near each
  `(4, t₀)`, then it has a limit**, and an expansion in powers of `d - 4` to every order, with
  coefficients that are analytic on `(0, ∞)`;
* `ext_conv`, `limit_conv`: a label with at most two numerators that passes the check `packConv` has
  a limit itself, and so has its derivative in `t`.
-/

@[expose] public section

open Filter Topology Asymptotics Set QED.DimReg QED.DimReg.GaussCert
open QED.Algebra.RowCert (Side Poly)
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopB.Families

variable {l : Filter ℝ} [l.NeBot]

/-- **Every label near `d = 4`.** The number of the family is less than `8`, and the digits of the
numerators are at most `6`. -/
theorem ext_label {κ : ℕ} (hk : κ / 16 ^ 14 < 8) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Ext l t₀ 4 fun x => prob.packVal 14 x.1 x.2 κ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 8, κ / 16 ^ 14 = k := ⟨⟨_, hk⟩, rfl⟩
  have h := (shell k).ext_pack (sec_K k) hk (fun a ha h => hκ a ha (by rwa [sec_N] at h)) hl hi
    (t₀ := t₀) (by simpa using ht₀)
  rwa [prob_L] at h

omit [l.NeBot] in
/-- The coefficients are polynomials in `t` and `d - 4`. -/
theorem ext_poly (p : Poly) (t₀ : ℝ) :
    Ext l t₀ 0 fun x => p.eval ((x.2 : ℝ) : ℂ) ((x.1 : ℂ) - 4) := by
  simp only [QED.Algebra.RowCert.Poly.eval]
  refine Ext.list_sum p fun u _ => (Ext.const _).mul_left (Ext.mul_left ?_ ?_)
  · exact .right (g := fun t => t ^ u.1) (.of_forall fun _ => by fun_prop)
  · exact .left (g := fun d => (d - 4) ^ u.2.1) (.of_forall fun _ => by fun_prop)

/-- **Combinations of labels** near `d = 4`. -/
theorem ext_side {S : Side} (hS : ∀ u ∈ S, u.1 / 16 ^ 14 < 8 ∧ ∀ a < 14, 11 ≤ a → dgt u.1 a ≤ 6)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Ext l t₀ 4 fun x => (S.map fun u =>
      u.2.eval ((x.2 : ℝ) : ℂ) ((x.1 : ℂ) - 4) * prob.packVal 14 x.1 x.2 u.1).sum :=
  Ext.list_sum S fun u hu =>
    (ext_poly u.2 t₀).mul_left (ext_label (hS u hu).1 (hS u hu).2 hl hi ht₀)

/-- **Bounded combinations have limits, to every order in `d - 4`.** If the real part of the
combination, divided by `(d - 4) ^ k`, is bounded near `(4, t₀)` for each `t₀ > 0`, then it is
`∑ i < n, (d - 4) ^ i g i + (d - 4) ^ n R` with functions `g i` of `t` that are analytic on
`(0, ∞)`, and `R` has a limit at each `(4, t₀)`. -/
theorem expansion_side {S : Side}
    (hS : ∀ u ∈ S, u.1 / 16 ^ 14 < 8 ∧ ∀ a < 14, 11 ≤ a → dgt u.1 a ≤ 6)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {k : ℕ}
    (hb : ∀ t₀ : ℝ, 0 < t₀ → (fun x : ℝ × ℝ => ((S.map fun u =>
      u.2.eval ((x.2 : ℝ) : ℂ) ((x.1 : ℂ) - 4) * prob.packVal 14 x.1 x.2 u.1).sum).re /
        (x.1 - 4) ^ k) =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℝ)) (n : ℕ) :
    ∃ (g : ℕ → ℝ → ℝ) (R : ℝ × ℝ → ℝ), (∀ i, AnalyticOnNhd ℝ (g i) (Ioi 0)) ∧
      (∀ t₀ : ℝ, 0 < t₀ → ∃ v, Tendsto R (l ×ˢ 𝓝 t₀) (𝓝 v)) ∧ ∀ x : ℝ × ℝ, x.1 ≠ 4 →
        ((S.map fun u => u.2.eval ((x.2 : ℝ) : ℂ) ((x.1 : ℂ) - 4) *
          prob.packVal 14 x.1 x.2 u.1).sum).re / (x.1 - 4) ^ k =
            ∑ i ∈ Finset.range n, (x.1 - 4) ^ i * g i x.2 + (x.1 - 4) ^ n * R x :=
  exists_expansion_re hl (ne_four_of_irr hi) (fun _ ht₀ => ⟨4, ext_side hS hl hi ht₀⟩) hb n

/-! ### Labels without a pole -/

/-- **A label that passes the check** has a holomorphic extension near `(4, t₀)`. In particular it
is bounded there (`Ext.isBigO_one`). The label may have two numerators, or one numerator with the
power two. -/
theorem ext_conv {κ : ℕ} (hk : κ / 16 ^ 14 < 8) (hκ : prob.packConv 14 baseTable κ = true)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Ext l t₀ 0 fun x => prob.packVal 14 x.1 x.2 κ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 8, κ / 16 ^ 14 = k := ⟨⟨_, hk⟩, rfl⟩
  exact (shell k).ext_pack_of_conv (sec_K k) hk (baseTable_eq k) hκ hl hi (by simpa using ht₀)

/-- **The limit of a label that passes the check**: it exists at each `t₀ > 0`, locally uniformly in
`t`, and is analytic in `t`. The derivatives in `t` converge to the derivative of the limit. -/
theorem limit_conv {κ : ℕ} (hk : κ / 16 ^ 14 < 8) (hκ : prob.packConv 14 baseTable κ = true)
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    ∃ g : ℝ → ℂ, AnalyticOnNhd ℝ g (Ioi 0) ∧ ∀ t₀ : ℝ, 0 < t₀ →
      Tendsto (fun x : ℝ × ℝ => prob.packVal 14 x.1 x.2 κ) (l ×ˢ 𝓝 t₀) (𝓝 (g t₀)) ∧
      Tendsto (fun x : ℝ × ℝ => deriv (fun t : ℝ => prob.packVal 14 x.1 t κ) x.2) (l ×ˢ 𝓝 t₀)
        (𝓝 (deriv g t₀)) := by
  obtain ⟨g, h1, h2, h3⟩ := exists_limit hl fun t₀ ht₀ => ext_conv hk hκ hl hi ht₀
  refine ⟨g, h1, fun t₀ ht₀ => ⟨h2 t₀ ht₀, ?_⟩⟩
  obtain ⟨G, hG, h4⟩ := ext_conv hk hκ hl hi ht₀
  have h5 := h4.mono fun x h => show prob.packVal 14 x.1 x.2 κ = G (HolNear.cpt x) by
    rw [← h, pow_zero, one_mul]
  rw [Filter.EventuallyEq.deriv_eq (h3 t₀ ht₀ G hG h5)]
  exact Ext.tendsto_deriv hl hG h5

end QED.FourLoop.LoopB.Families

end
