/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineRegular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Linearity and restriction to the positive radial axis for a response
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

structure Map (J : (ℝ → ℝ) → ℝ) : Prop where
  plus : ∀ {R S}, Regular R → Regular S → J (R+S) = J R + J S
  scale : ∀ {R}, Regular R → ∀ c : ℝ, J (c • R) = c * J R
  same : ∀ {R S}, EqOn R S (Ioi (0:ℝ)) → J R = J S

variable {J L : (ℝ → ℝ) → ℝ}

theorem Map.minus (h : Map J) (hr : Regular R) (hs : Regular S) :
    J (R-S) = J R - J S := by
  have he := h.plus hr (hs.smul (-1))
  rw [h.scale hs] at he
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using he

theorem Map.sum (h : Map J) (k : Map L) : Map (fun R => J R + L R) := by
  refine ⟨fun hr hs => ?_,fun hr c => ?_,fun he => ?_⟩
  · rw [h.plus hr hs,k.plus hr hs]
    ring
  · rw [h.scale hr,k.scale hr,mul_add]
  rw [h.same he,k.same he]

theorem Map.mult (h : Map J) (c : ℝ) : Map (fun R => c * J R) := by
  refine ⟨fun hr hs => ?_,fun hr y => ?_,fun he => ?_⟩
  · rw [h.plus hr hs,mul_add]
  · rw [h.scale hr,mul_left_comm]
  rw [h.same he]

theorem chart_map {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : (ℝ → ℝ) → Ω → ℝ} (h : Chart μ F) : Map (fun R => ∫ u, F R u ∂μ) := by
  refine ⟨fun {R S} hr hs => ?_,fun {R} hr c => ?_,fun {R S} he => ?_⟩
  · rw [← integral_add (h.integrate hr.decay.choose_spec) (h.integrate hs.decay.choose_spec)]
    refine integral_congr_ae ?_
    filter_upwards [h.sites] with u hu
    obtain ⟨s,t,A,B,C,D,h₁,h₂,he⟩ := hu
    simp only [he,Pi.add_apply,deriv_add (hr.smooth h₁) (hs.smooth h₁),
      deriv_add (hr.smooth h₂) (hs.smooth h₂)]
    ring
  · rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h.sites] with u hu
    obtain ⟨s,t,A,B,C,D,h₁,h₂,he⟩ := hu
    have hd (s : ℝ) (hs : 0 < s) : deriv (c • R) s = c * deriv R s :=
      ((hr.smooth hs).hasDerivAt.const_mul c).deriv
    simp only [he,Pi.smul_apply,smul_eq_mul,hd _ h₁,hd _ h₂]
    ring
  exact integral_congr_ae (h.sites.mono fun _ hu => pair_congr hu he)
end
end QED.ChainPilot.Twin.Line
end
