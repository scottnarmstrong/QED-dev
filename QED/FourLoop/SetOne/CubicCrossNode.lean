/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegXEngine.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicCrossBound
import all QED.ChainProof.SetCRegXFixedT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Light and heavy limits on the crossed simplex
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitXClose QED.ChainProof.SetCUnitM
open QED.Integration.TwoLoop QED.ChainProof.SetCUnit
open QED.TwoLoop.UnitsRegulated

/-- Both signs of the crossed trace at fixed spectator mass. -/
theorem measurable_crossNode {p q : ℝ} (hp : 0 < p) (hpq : p < q) (μ : ℝ) :
    Measurable fun u : ℝ × (Fin 5 → ℝ) =>
      crossAt (line3 1 p q (max u.1 4)) μ u.2 := by
  unfold crossAt
  dsimp only
  apply Measurable.sub <;> apply Measurable.mul
  · unfold gPsi1 psiT1h gXan gXbn gXU
    fun_prop
  · apply der_comp hp hpq measurable_fst
    unfold gXE gXEn gXU
    fun_prop
  · unfold gPsi2 psiT2h gXan gXbn gXU
    fun_prop
  · apply val_comp p q measurable_fst
    unfold gXE gXEn gXU
    fun_prop

theorem measurable_crossHalf {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    Measurable fun T => crossHalf (line3 1 p q (max T 4)) p q := by
  apply underInt
  exact ((measurable_crossNode hp hpq _).sub (measurable_crossNode hp hpq _)).comp
    (measurable_fst.prodMk ((continuous_simplexPoint' (m := 4)).measurable.comp measurable_snd))

theorem tendsto_crossNode {m T : ℝ} (hm : 0 < m) (hT : 0 < T) {z : Fin 5 → ℝ}
    (hz : ∀ i, 0 < z i) :
    Tendsto (fun p : ℝ × ℝ =>
      let R := line3 1 (p.1/m) (p.2/m) T
      crossAt R ((p.1/m)^2) z - crossAt R ((p.2/m)^2) z)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (crossedAt 0 T z)) := by
  let l := 𝓝[>] (0:ℝ) ×ˢ (atTop : Filter ℝ)
  let U := gXU (z 0) (z 1) (z 2) (z 3) (z 4)
  let E := gXE (z 0) (z 1) (z 2) (z 3) (z 4)
  let F := z 1 * gPsi1 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) / (2 * U ^ 6)
  let G := z 1 * gPsi2 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) / (2 * U ^ 5)
  let y := fun a : ℝ => (E+a^2*z 3)/z 4
  let a := fun p : ℝ × ℝ => p.1/m
  let b := fun p : ℝ × ℝ => p.2/m
  have hE : 0 < E := gXE_pos (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)
  have hs := div_pos hE (hz 4)
  have h0 : Tendsto a l (𝓝 0) :=
    (tendsto_fst.comp (tendsto_regulator_div_mass hm)).mono_right nhdsWithin_le_nhds
  have h1 : Tendsto b l atTop := tendsto_snd.comp (tendsto_regulator_div_mass hm)
  have hL : Tendsto (fun p => y (a p)) l (𝓝 (E / z 4)) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] using
      (((h0.pow 2).mul_const (z 3)).const_add E).div_const (z 4)
  have hH : Tendsto (fun p => y (b p)) l atTop := by
    apply (tendsto_div_const_atTop_of_pos (hz 4)).2
    apply tendsto_atTop_add_const_left
    simpa only [Function.comp_apply, mul_comm] using
      (((tendsto_pow_atTop (n := 2) two_ne_zero).comp h1).const_mul_atTop (hz 3))
  have hV := tendsto_line3_regulators hm hT hs hL
  have hD := tendsto_deriv_line3_regulators hm hT hs hL
  obtain ⟨hV',hD'⟩ := tendsto_line3_and_deriv_atTop hm hT hH
  have h := ((hD.const_mul (-(F/z 4^2))).sub (hV.const_mul (G/z 4))).sub
    ((hD'.const_mul (-(F/z 4^2))).sub (hV'.const_mul (G/z 4)))
  suffices e : crossedAt 0 T z =
      -(F / z 4 ^ 2) * (-1 / (E / z 4 + T) ^ 2) - G / z 4 * (1 / (E / z 4 + T)) by
    rw [e]
    simp only [mul_zero, sub_zero] at h
    exact h
  rw [crossedAt_eq_inv,zero_mul,add_zero]
  have eq : E / z 4 + T = (E + T*z 4)/z 4 := by
    rw [add_div,mul_div_cancel_right₀ _ (hz 4).ne']
  rw [eq]
  dsimp only [F,G,U,E]
  simp only [div_eq_mul_inv,mul_inv,inv_inv, inv_pow]
  have hv := (hz 4).ne'
  field_simp

end
end QED.ChainPilot.Cubic
end
