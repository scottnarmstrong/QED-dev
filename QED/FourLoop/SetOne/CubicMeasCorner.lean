/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndCornerRadial.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicMeas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurability of the corner integral with variable lower endpoint
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitSCGraph
open QED.TwoLoop.UnitSCLimit

variable {α : Type*} [MeasurableSpace α]

private theorem metric {o y z a b : α → ℝ} (ho : Measurable o)
    (hy : Measurable y) (hz : Measurable z) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun u => gCE (o u) (y u) (z u) (a u) (b u)) ∧
    Measurable (fun u => gCW (o u) (y u) (z u) (b u) *
      gCM1 (o u) (o u/2) (y u) (z u) (a u) (b u) / (2*gCU (o u) (y u) (z u) (a u) (b u)^6)) ∧
    Measurable (fun u => gCM2 (o u) (o u/2) (y u) (z u) (a u) (b u) /
      (2*gCU (o u) (y u) (z u) (a u) (b u)^5)) := by
  simp only [gCE,gCEn,gCU,gCW,gCM1,gCM2,cpM1pa,cpM1pb,cpM1pc,cpM1pd,
    cpM2pa,cpM2pb,cpM2pc,cpM2pd]
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

theorem corner_meas_node {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (outer : Bool) (μ : ℝ) {t o y z a b : α → ℝ}
    (ht : Measurable t) (ho : Measurable o) (hy : Measurable y) (hz : Measurable z)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun u => cornerTermDressed (line3 1 p q (max (t u) 4)) outer μ
      (o u) (y u) (z u) (a u) (b u) := by
  obtain ⟨hE,hA,hB⟩ := metric ho hy hz ha hb
  let W := if outer then a else b
  let H := if outer then b else a
  have hW : Measurable W := by unfold W; split <;> assumption
  have hH : Measurable H := by unfold H; split <;> assumption
  have hs := (hE.add (hH.const_mul μ)).div hW
  have h := ho.mul ((((hA.div (hW.pow_const 2)).neg).mul (der_comp hp hpq ht hs)).sub
    ((hB.div hW).mul (val_comp p q ht hs)))
  cases outer <;> exact h

theorem measurable_corner {p q : ℝ} (hp : 0 < p) (hpq : p < q) (outer : Bool) :
    Measurable fun T => corner (line3 1 p q (max T 4)) p q outer := by
  unfold corner
  apply underInt
  apply underInt
  have shift (y z x : ℝ) (g : ℝ → ℝ) := integral_Ioi_shift g (cornerLower y z x)
  simp_rw [shift]
  apply underInt
  have h (μ : ℝ) : Measurable fun u : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
      cornerDressedRadial (line3 1 p q (max u.1.1.1 4)) outer μ
        u.1.1.2.1 u.1.1.2.2 u.1.2
        (u.2 + cornerLower u.1.1.2.1 u.1.1.2.2 u.1.2) := by
    unfold cornerDressedRadial cornerLower
    apply Measurable.mul _ (by fun_prop)
    apply corner_meas_node hp hpq <;> fun_prop
  exact (h _).sub (h _)

end
end QED.ChainPilot.Cubic
end
