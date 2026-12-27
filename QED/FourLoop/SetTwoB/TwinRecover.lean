/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAutomatic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Measurability from physical cutoff samples away from the boundary
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}
variable {B : ℝ} {K : Kernel} {f g : ℝ → ℝ}
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine QED.ChainProof.SetCRegDisp
variable {P X : Params}
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QFT.Fold.Extension (simple)

theorem large (h : Pass K) (n : ℕ) :
    ∃ R : PV, n ≤ R.a ∧ n ≤ R.b ∧
      AEStronglyMeasurable (test (mixed R) (mixed R) K) square := by
  obtain ⟨M,hM⟩ := exists_gt (max 1 (n:ℝ))
  rw [max_lt_iff] at hM
  have hm := zero_lt_one.trans hM.1
  let c := (1-4*M^2)/(3*M^2)
  let d := (M^2-1)/(3*M^2)
  have hv : Heavy OrderNine.unit M (2*M) c d := by
    refine ⟨one_ne_zero,zero_lt_one,hM.1,show (1:ℝ) < 2*M by linarith,?_,?_⟩
    · unfold c d
      field_simp
      ring
    · change 1^2+c*M^2+d*(2*M)^2 = 0
      unfold c d
      field_simp
      ring
  refine ⟨hv.data,?_,?_,measurable_limit (unit_control h) (hv.transfer.mono fun _ ht => ht.1)⟩
  · change (n:ℝ) ≤ M^2/1^2
    nlinarith [hM.1,hM.2]
  · change (n:ℝ) ≤ (2*M)^2/1^2
    nlinarith [hM.1,hM.2]

theorem strip (R : ℕ → PV) (ha : ∀ n, n ≤ (R n).a) (hb : ∀ n, n ≤ (R n).b)
    (hu : u ∈ J) :
    ∀ᶠ n in atTop, mixed (R n) u = profile 1 u := by
  obtain ⟨m,hm⟩ := exists_nat_ge (1/u^4)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hx : 1/u^4 ≤ (n:ℝ) := hm.trans (Nat.cast_le.mpr hn)
  have h := pow_pos hu.1 4
  rw [mixed,above ((div_le_iff₀ h).mp (hx.trans (ha n))),
    above ((div_le_iff₀ h).mp (hx.trans (hb n)))]
  ring

theorem physical_meas (h : Pass K) :
    AEStronglyMeasurable (test (profile 1) (profile 1) K) square := by
  choose R ha hb hm using large h
  refine aestronglyMeasurable_of_tendsto_ae atTop hm ?_
  filter_upwards [both] with v hv
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [strip R ha hb hv.1,strip R ha hb hv.2] with n h₁ h₂
  rw [test,test,h₁,h₂]
end
end QED.ChainPilot.Twin
end
