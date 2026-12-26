/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectrumExpansion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Isolate the scalar polarization by an off-diagonal test even at zero invariant
-/

@[expose] public section
open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.ChainPilot.Spectral QED.OrderNine
namespace QED.ChainPilot.Dispersion.Continuation
noncomputable section
variable {P : Params} {D : Ct} {m M x ε s : ℝ} {z : ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
open QFT.Fold.Extension (height)
open QED.TwoLoop.VPHalfAtAssembly
open QED.ChainPilot.Marked.Coil.Tube.Second (threshold threshold_pos form canonical)
variable {f : ℂ → ℂ}

theorem witness (s : ℝ) :
    ∃ k : Momentum, Minkowski.dot k k = s ∧ k 0 ≠ 0 ∧ k 1 ≠ 0 := by
  have ha : 0 < s^2 + 1 := by positivity
  have hb : 0 < s^2 + 1 + s := by nlinarith [sq_nonneg (s+1/2)]
  refine ⟨![Real.sqrt (s^2 + 1),Real.sqrt (s^2 + 1 + s),0,0],?_,
    (Real.sqrt_pos.mpr ha).ne',(Real.sqrt_pos.mpr hb).ne'⟩
  simp [Minkowski.dot_eq,← pow_two,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  ring

theorem above (hp : Regulated P) (hs : -(threshold P ^ 2) < s) : -(4 * P.m ^ 2) < s := by
  have ht := pow_le_pow_left₀ (threshold_pos hp).le (show threshold P ≤ P.m from min_le_left _ _) 2
  linarith [sq_nonneg P.m]

def Matches (P : Params) (f : ℂ → ℂ) := ∀ s : ℝ, -(threshold P^2) < s → f s = form P s

theorem extract (hp : KS.Physical P) (hd : OrderNine.lower P D)
    (U : Pair (floor P) 1)
    (hu : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k, KS.vp P D 2 ε k = gap P 1 U ε k)
    (hf : Extends (threshold P) U.G f) : Matches P f := by
  intro s hs
  obtain ⟨k,hk,ha,hb⟩ := witness s
  have he : -(4 * P.m^2) < Minkowski.dot k k := hk.symm ▸ above hp.toRegulated hs
  have hc := canonical hp hd he (0,1)
  have h : Tendsto (fun ε => KS.vp P D 2 ε k 0 1) (𝓝[>] 0)
      (𝓝 (-(f s * (k 0:ℂ) * (k 1:ℂ)))) := by
    refine (((hf s hs).mul_const _).mul_const _).neg.congr' ?_
    filter_upwards [ev_pos_le_one] with ε hε
    simp [hu ε hε.1 hε.2,gap,Pair.tensor_apply,Minkowski.metric,hk]
  have ht := tendsto_nhds_unique h hc
  simp [vpT,Minkowski.metric,hk,← mul_assoc] at ht
  exact (ht.resolve_right hb).resolve_right ha

theorem exists_expansion (hp : KS.Physical P) (hd : OrderNine.lower P D) :
    ∃ f, Expansion (threshold P) 1 f ∧ Matches P f := by
  obtain ⟨U,hu⟩ := hp.spectrum hd
  obtain ⟨f,hf,hv⟩ := extend (threshold_pos hp.toRegulated) U.longitudinal
  exact ⟨f,hf,extract hp hd U hu hv⟩
end
end QED.ChainPilot.Dispersion.Continuation
end
