/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectralCore

/-!
# Energy-first limits for products of up to three spectral functions

The packet theorem preserves the exact limiting integral on each
Feynman cube. The general theorem only asks for existence.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

namespace QED.ChainPilot.Spectral
noncomputable section

variable {r j d : ℕ} {N : Vec → ℂ} {p' p : Vec} {P : Params} {α : ℂ}

def Leading (N : Vec → ℂ) (α : ℂ) := ∀ v : Spatial, ∃ β γ : ℂ, ∀ t : ℝ,
    N (Fin.cons t v : Vec) = α * (t:ℂ)^2 + β * t + γ

theorem eval_cube (hp : ChainAdmissible P) (hs : IsPairQ P.m p' p) (hn : QuadN N)
    (ha : Leading N α) (a : Fin r → Slot P.m) (hr : r ≤ 3) (hj : j ≤ 3) :
    Integrable (answer P a N p' p j α) (cube r) ∧
      HasValue (weighted P N p' p j (packet a)) (∫ t, answer P a N p' p j α t ∂cube r) := by
  have hu : Uniform (integrand P a N p' p j) := by
    rcases hr.eq_or_lt with e|e
    · subst r; exact three hp hs hn a hj
    · exact small hp hs hn a (by omega) hj
  obtain ⟨C,hC⟩ := hu
  have hg : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G : Spatial → ℝ, ∀ᵐ t ∂cube r,
      Good (integrand P a N p' p j ε t) C G :=
    ev_pos_le_one.mono fun ε h => hC ε h.1 h.2
  have ht : ∀ᵐ t ∂cube r, Tendsto
      (fun ε => energyFirstIntegral (integrand P a N p' p j ε t)) (𝓝[>] 0)
      (𝓝 (answer P a N p' p j α t)) := by
    obtain ⟨L,hL⟩ := hn.bound
    filter_upwards [inside r] with t hx
    have hl := tendsto_efi_specInt hp.hm (pos hp) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
      hn.cont ha hL tendsto_id (j+r) r 6 (by omega) (ms8 P) (fun ε _ => ε)
      (ms a) (xs t) (ge hp) (fun i => (low P).trans (a i).lower)
      (x_mem hx) (fun _ => tendsto_id)
    refine (hl.const_mul (coeff a t)).congr' (Filter.Eventually.of_forall fun ε => ?_)
    exact (efi_const_mul _ _).symm
  have hm := integrand_meas a hn j p' p
  have hex : ∀ᶠ ε in 𝓝[>] (0:ℝ), EFInt (weighted P N p' p j (packet a) ε) ∧
      energyFirstIntegral (weighted P N p' p j (packet a) ε) =
        ∫ t, energyFirstIntegral (integrand P a N p' p j ε t) ∂cube r := by
    filter_upwards [hg] with ε h
    rw [packed]
    exact efi_integral_eq_of_good _ (hm ε) h.choose_spec
  exact ⟨integrable_of_tendsto_efi_of_good _ _ hm hg ht,hex.mono fun _ h => h.1,
    (tendsto_integral_efi_of_good _ _ (Filter.Eventually.of_forall hm) hg ht).congr'
      (hex.mono fun _ h => h.2.symm)⟩

theorem Built.limit (hp : ChainAdmissible P) (hs : IsPairQ P.m p' p) (hn : QuadN N)
    {F : Scalar} (h : Built P.m d F) (hd : d ≤ 3) (hj : j ≤ 3) :
    ∃ A, HasValue (weighted P N p' p j F) A := by
  induction h with
  | base a hr => exact ⟨_,(eval_cube hp hs hn hn.quad.choose_spec a (hr.trans hd) hj).2⟩
  | add _ _ i k =>
    rw [weighted_add]
    exact ⟨_,i.choose_spec.add k.choose_spec⟩
  | scale hc _ i =>
    rw [weighted_scale]
    exact ⟨_,i.choose_spec.scale hc⟩

end
end QED.ChainPilot.Spectral
end
