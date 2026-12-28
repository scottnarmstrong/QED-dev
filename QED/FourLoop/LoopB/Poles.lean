/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineOrder
public import QED.FourLoop.LoopB.Families

/-!
# The order of the poles at `d = 4` for the graphs with a closed electron loop

Every label of the eight families has at `d = 4` a pole of order at most `4`. The label may have
any powers of the eleven lines and any powers of the three numerators.

* `packPole`: the bound locally uniformly in the constant `t > 0` of the closed loop;
* `packPole_at`: the bound at one constant `t`, for example `t = 1`.
-/

@[expose] public section

open Filter Topology Asymptotics QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopB.Families

theorem prob_L : prob.L = 4 := rfl

theorem sec_K : ∀ k : Fin 8, (prob.sec k).K = 14 := by decide

theorem sec_N : ∀ k : Fin 8, (prob.sec k).N = 11 := by decide

/-- **The poles of all labels of the eight families have at most the order `4`**, for `d → 4` along
dimensions that are not rational, locally uniformly in `t` near each `t₀ > 0`. The number of the
family is less than `8`, and the digits of the numerators are at most `6`. -/
theorem packPole {κ : ℕ} (hk : κ / 16 ^ 14 < 8) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    prob.PackPole 14 (l ×ˢ 𝓝 t₀) 4 κ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 8, κ / 16 ^ 14 = k := ⟨⟨_, hk⟩, rfl⟩
  have h := (shell k).packPole (sec_K k) hk (fun a ha h => hκ a ha (by rwa [sec_N] at h)) hl hi
    (t₀ := t₀) (by simpa using ht₀)
  rwa [prob_L] at h

/-- The bound at one constant `t` of the closed loop. -/
theorem packPole_at {κ : ℕ} (hk : κ / 16 ^ 14 < 8) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t : ℝ} (ht : 0 < t) :
    (fun d : ℝ => prob.packVal 14 d t κ) =O[l] fun d => (((d : ℂ) - 4)⁻¹) ^ 4 :=
  (packPole hk hκ hl hi ht).at_const

end QED.FourLoop.LoopB.Families

end
