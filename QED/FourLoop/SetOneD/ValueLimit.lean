/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Reduced

/-!
# The prescription limit of the polarization with a single closed loop

At fixed regulators the polarization with a single closed electron loop has a limit as `ε → 0+` at
every spacelike momentum. The limit is real and does not depend on the choice of the counterterms.
Since `regulatedPol` is defined by this limit, `ValueStatement` follows. This gives no formula for
`regulatedPol`.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.Graded QED.PowerCounting
open QED.ChainPilot.KS (Physical)
open QED.Numerical.Level QED.FourLoop.Shares
open QED.ChainPilot.Marked.Coil.Panel (Solitary.portion)
open QED.FourLoop.Nested (EuclideanLimit)
open QED.ChainProof.SetANestedAt (spVec)
open scoped Real ComplexConjugate

namespace QED.FourLoop.QuenchedLoop

variable {X : Params} {D E : Ct}

/-- The two parts of the condition on the share of group I(d). -/
theorem share_reading (hX : Physical X) (hD : lower X D) :
    (quenchedShare X D).1 = (wholeShare D).1 - triple (Solitary.portion X) ∧
      LightReading X (flavors X) (withPhotonShare D (quenchedShare X D)) QuenchedSel 0 :=
  (quenched_iff hX hD _).mp ((isQuenchedVPShareOnShell_iff hX hD _).mpr rfl)

/-- **The share does not depend on the counterterms** renormalized through order `e⁴`. -/
theorem quenchedShare_congr (hX : Physical X) (hD : lower X D) (hE : lower X E) :
    quenchedShare X D = quenchedShare X E := by
  have ha : Agree D E 2 := hX.toRegulated.agree hD hE
  obtain ⟨d1, dr⟩ := share_reading hX hD
  obtain ⟨e1, er⟩ := share_reading hX hE
  have h1 : (quenchedShare X D).1 = (quenchedShare X E).1 := by
    obtain ⟨a, b, c⟩ := ha.1 electron 1 one_lt_two
    rw [d1, e1]
    simp only [wholeShare, a, b, c]
  refine Prod.ext h1 ?_
  have er' : LightReading X (flavors X)
      (withPhotonShare E ((quenchedShare X D).1, (quenchedShare X E).2)) QuenchedSel 0 := by
    rw [h1]; exact er
  exact ((quenched_reading_unique hX ha dr).mp er').symm

/-- **The polarization with a single closed loop does not depend on the counterterms** renormalized
through order `e⁴`. -/
theorem quenchedPolarization_congr (hX : Physical X) (hD : lower X D) (hE : lower X E) (ε : ℝ)
    (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    quenchedPolarization X D ε k μ ν = quenchedPolarization X E ε k μ ν := by
  have ha : Agree D E 2 := hX.toRegulated.agree hD hE
  set P : Params := { X with ε }
  set τ := quenchedShare X E with hτ
  have hs : quenchedShare X D = τ := quenchedShare_congr hX hD hE
  have h : Agree (withPhotonShare D τ) (withPhotonShare E τ) 2 :=
    withPhotonShare_agree_two ha τ.1 τ.2 τ.2
  have h₁ := difference quenched_proper (j := 0) (by decide) trees_photon P (flavors X) h
    ![] ![] ![k, -k] ![] ![] ![μ, ν]
  have h₂ := photon_plus P (flavors X) _ _ (k := 1) h k μ ν
  have h₃ (B : Ct) : (withPhotonShare B τ).d₃ 2 = τ.2 := by
    simp [withPhotonShare, Counterterms.withLevel]
  simp only [vacuumPolarizationPart, Nat.reduceAdd, Nat.reduceMul, h₃] at h₂
  change vacuumPolarizationSelPart P (flavors X) (withPhotonShare D (quenchedShare X D))
    QuenchedSel 3 k μ ν = vacuumPolarizationSelPart P (flavors X) (withPhotonShare E τ)
      QuenchedSel 3 k μ ν
  rw [hs]
  simp only [vacuumPolarizationSelPart]
  simp only [Nat.add_zero] at h₁
  simp at h₂ ⊢
  linear_combination h₁ + h₂

/-- **The value at spacelike momentum** as the limit `ε → 0+`: it exists, is real, and is the same
for all counterterms renormalized through order `e⁴`. -/
theorem valueStatement : ValueStatement := by
  intro X D hX hD K hK
  have hm := hX.hm
  have he := hX.he
  have hr := hX.toRegulated
  let A : Ct := withPhotonShare D (quenchedShare X D)
  have hu : Uniform (flavors X) A 2 := DressedLoop.Nest.uniform_share hD _ _
  have hp : -(lightRadius X) ^ 2 < Minkowski.dot (spVec K) (spVec K) := by
    rw [QED.ChainProof.SetANestedAt.dot_spVec hK.le]
    exact (neg_neg_of_pos (sq_pos_of_pos (radius_pos hr))).trans hK
  have hi : Irreducible QuenchedSel := fun _ _ h => h.1
  have ht : Tendsto (fun ε => quenchedPolarization X D ε (spVec K) 2 2) (𝓝[>] 0)
      (𝓝 (lightAt X A QuenchedSel (spVec K) 2 2)) := light_tendsto hr hu hi hp 2 2
  obtain ⟨r, hv⟩ := Complex.conj_eq_iff_real.mp (light_fixed hr hu hi hp 2 2)
  rw [hv] at ht
  have hK' : X.m ^ 2 * (K / X.m ^ 2) = K := mul_div_cancel₀ K (pow_ne_zero 2 hm.ne')
  have hR : regulatedPol X (K / X.m ^ 2) = r / (X.e ^ 6 / (64 * π ^ 6) * K) := by
    rw [regulatedPol, hK']
    refine Tendsto.limUnder_eq ?_
    refine (((Complex.continuous_re.tendsto _).comp ht).div_const _).congr fun ε => ?_
    rw [Function.comp_apply, quenchedPolarization_congr hX hD (someLower_spec hr)]
  rw [hR]
  convert ht using 3
  have : 0 < π := Real.pi_pos
  field_simp

end QED.FourLoop.QuenchedLoop

end
