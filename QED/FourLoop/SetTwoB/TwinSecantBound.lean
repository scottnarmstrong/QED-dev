/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantStage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The first cutoff-independent majorant for all six placements and both local orders
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Contacts
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Ward.Host
open Nodes (Step Panel Gaps End triple left right center rate approx)
open Difference (Range recover recover_bend)
variable {h k l u v : ℝ}

open QED.ChainPilot.Marked.Coil.Panel
open Nodes.Taylor (pack model)

theorem quantitative (d : Probe.Setup P T) (r : Range (Photon.small P) (Photon.large P))
    (hu : 4 ≤ U) (n : ℕ) :
    |2*Solitary.symmetric P T U - Q (Photon.small P) (Photon.large P) T U n| ≤
      Series.error T U n := by
  rw [actual d hu]
  exact Series.separating r d.mass hu (model d.toRegulated r d.mass) (value_limit d r hu) n

theorem bound (d : Probe.Setup P T) (r : Range (Photon.small P) (Photon.large P)) (hu : 4 ≤ U) :
    |2*Solitary.symmetric P T U| ≤ 16*Series.magnitude T U := by
  rw [actual d hu]
  exact Series.bound r d.mass hu (model d.toRegulated r d.mass) (value_limit d r hu)

open QFT.Corner (J)
open Same.Folded (mass supported)

theorem fourth_root (hu : u ∈ J) : √(Series.size (mass u)) ≤ u := by
  have hp := hu.1
  have h : √(mass u) = 2/u^2 := by
    rw [mass,Real.sqrt_div (by norm_num),root_four,show u^4=(u^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  rw [Series.size,h,one_div,inv_div,sqrt_le_iff]
  exact ⟨hp.le,by nlinarith⟩

theorem uniform (hp : KS.Physical P) (hb : 2*P.m ≤ P.Λ)
    (r : Range (Photon.small P) (Photon.large P)) (hu : u ∈ J) (hv : v ∈ J) :
    |16 * Solitary.symmetric P (mass u) (mass v) / (u*v)| ≤ 128 * Series.fee := by
  have he := bound (T:=mass u) ⟨hp,hb,supported hu⟩ r (supported hv)
  have hn := Series.fee_nn
  have h₁ := fourth_root hu
  have h₂ := fourth_root hv
  have hm : Series.magnitude (mass u) (mass v) ≤ Series.fee*u*v :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₁ hn) h₂ (sqrt_nonneg _) (mul_nonneg hn hu.1.le)
  rw [show (16:ℝ) = 8*2 by norm_num,mul_assoc,abs_div,abs_mul,abs_of_pos (mul_pos hu.1 hv.1),
    abs_of_pos (show (0:ℝ)<8 by norm_num),div_le_iff₀ (mul_pos hu.1 hv.1)]
  linarith
end
end QED.ChainPilot.Twin.Line.Contacts
end
