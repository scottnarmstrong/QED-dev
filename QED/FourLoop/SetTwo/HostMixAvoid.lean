/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixWeight
public import QED.FourLoop.Quadrature.CornerGate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A singleton pole mass has zero weight
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
noncomputable section
variable {P : Params} {f g : ℂ → ℂ} {G : Reader} {C B x y z a b s t q : ℝ}
variable {F : ℝ → ℂ → ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {u w : Ω → ℝ}
open QED.ChainPilot.Insert (amplitude profile profile_spec spectral_size damped_profile supported)
open QFT.Corner (μ J inside mass_meas mass_lower)
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS

theorem site_injective (hs : 1 ≤ s) : InjOn (site s) J := by
  intro x hx y hy he
  have hx' : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hy' : 0 < 1-y^2 := by nlinarith [hy.1,hy.2]
  have hp := zero_lt_one.trans_le hs
  have h := mul_left_cancel₀ hp.ne' he
  unfold QFT.Corner.mass at h
  field_simp at h
  nlinarith [hx.1,hy.1]

theorem avoid_site (hs : 1 ≤ s) (a : ℝ) : ∀ᵐ z ∂μ, a ≠ site s z := by
  by_cases h : ∃ x ∈ J, a = site s x
  · obtain ⟨x,hx,rfl⟩ := h
    filter_upwards [inside,QFT.Corner.avoid x] with z hz hxz
    exact fun e => hxz (site_injective hs hz hx e.symm)
  filter_upwards [inside] with z hz
  exact fun e => h ⟨z,hz,e⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
