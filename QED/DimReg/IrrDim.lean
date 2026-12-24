/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopSEVal
public import Mathlib.Topology.Instances.Irrational

/-!
# Irrational dimensions near four

The continued integrals need only that `d = 4 - 2 ε` is irrational (`Irr`), which holds for
nonreal `ε`. The filters `irrNear` and `irrNearNeg` are for real `ε → 0`.
-/

@[expose] public section

open Complex Filter Topology Set

namespace QED.DimReg

open TwoLoopSESector (Irr)

/-- An argument `a d + b` with rational `a ≠ 0` and `b` is not a pole of Gamma. -/
theorem TwoLoopSESector.Irr.no_pole {d z : ℂ} (hd : Irr d) (a b : ℚ) {k : ℕ} (h : z = -(k : ℂ))
    (ha : a ≠ 0 := by norm_num) (hz : z = a * d + b := by push_cast; ring1) : False := by
  refine hd ((-k - b) / a) ?_
  rw [Rat.cast_div, eq_div_iff (by exact_mod_cast ha)]
  push_cast
  linear_combination h - hz

theorem TwoLoopSESector.Irr.Gamma_ne_zero {d z : ℂ} (hd : Irr d) (a b : ℚ)
    (ha : a ≠ 0 := by norm_num) (hz : z = a * d + b := by push_cast; ring1) : Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun _ h => hd.no_pole a b h ha hz

/-- A sector exponent that depends on `ε` is not a pole at an irrational dimension. -/
theorem TwoLoopSESector.Irr.exponent_ne_zero {ε : ℂ} (hd : Irr (4 - 2 * ε)) {a b : ℤ}
    (hb : b ≠ 0) (j : ℕ) : (a : ℂ) - (b : ℂ) * ε + (j : ℂ) ≠ 0 := fun h =>
  hd.no_pole (b / 2) (a - 2 * b) (eq_neg_of_add_eq_zero_left h)
    (div_ne_zero (by exact_mod_cast hb) two_ne_zero)

theorem irr_of_im_ne {d : ℂ} (h : d.im ≠ 0) : Irr d := fun q hq => h (by rw [hq, ratCast_im])

theorem irr_dim {ε : ℂ} (h : ε.im ≠ 0) : Irr (4 - 2 * ε) := irr_of_im_ne (by simp [h])

/-- What holds near `0` at irrational dimensions holds near `0` at nonreal `ε`. -/
theorem eventually_nonreal_of_irr {p : ℂ → Prop}
    (h : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) → p ε) :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), p ε := by
  have hs : {z : ℂ | z.im ≠ 0} ⊆ {(0 : ℂ)}ᶜ := by rintro _ hz rfl; exact hz zero_im
  filter_upwards [nhdsWithin_mono _ hs h, self_mem_nhdsWithin] with ε hε him
  exact hε (irr_dim him)

/-- Real `ε → 0` at irrational dimensions `4 - 2 ε`. -/
noncomputable def irrNear : Filter ℂ :=
  map ofReal (𝓝[{ε : ℝ | Irrational (4 - 2 * ε)}] 0)

/-- Real `ε → 0`, `ε < 0`, at irrational dimensions `4 - 2 ε > 4`. -/
noncomputable def irrNearNeg : Filter ℂ :=
  map ofReal (𝓝[{ε : ℝ | ε < 0 ∧ Irrational (4 - 2 * ε)}] 0)

theorem irrNearNeg_le_irrNear : irrNearNeg ≤ irrNear := map_mono (nhdsWithin_mono _ fun _ h => h.2)

instance irrNearNeg_neBot : irrNearNeg.NeBot := by
  refine (map_neBot_iff _).2 (mem_closure_iff_nhdsWithin_neBot.1 ?_)
  have h : Dense ((fun ε : ℝ => 4 - 2 * ε) ⁻¹' {x | Irrational x}) :=
    dense_irrational.preimage (IsOpenMap.of_inverse (f' := fun x => (4 - x) / 2)
      (by fun_prop) (fun x => by ring) fun x => by ring)
  exact closure_minimal (h.open_subset_closure_inter isOpen_Iio) isClosed_closure
    (by rw [closure_Iio]; exact self_mem_Iic)

instance irrNear_neBot : irrNear.NeBot := irrNearNeg_neBot.mono irrNearNeg_le_irrNear

theorem irrNear_le : irrNear ≤ 𝓝[≠] (0 : ℂ) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa only [ofReal_zero] using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε h
    rw [mem_singleton_iff, ofReal_eq_zero] at h
    exact hε ⟨4, by simp [h]⟩

theorem irrNearNeg_le : irrNearNeg ≤ 𝓝[≠] (0 : ℂ) := irrNearNeg_le_irrNear.trans irrNear_le

theorem eventually_irrNear : ∀ᶠ ε in irrNear, Irr (4 - 2 * ε) := eventually_map.2 <| by
  filter_upwards [self_mem_nhdsWithin] with ε hε q hq
  exact hε ⟨q, by exact_mod_cast hq.symm⟩

end QED.DimReg
