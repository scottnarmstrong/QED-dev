/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkPack
public import QED.FourLoop.SetFour.LinkKernel

/-!
# The limit of the light-by-light tensor with one renormalized photon

`limitTensor h D Q` is the integral over the rotated path of the light-by-light tensor times three
photon lines and the sum of the three factors `gainC`, at the prescription zero and at the pair
`boostMomentum X.m Q`, `restMomentum X.m`. It is continuous in `Q` (`continuous_limitTensor`), and
the energy-first integrals converge to such integrals when the prescription tends to zero
(`Rotates.tendsto`).
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.TwoLoop (jointEnergyFirstIntegrable jointEnergyFirstIntegral)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)
open QED.OrderNine

variable {X : Params}

/-- The sum over the three photons of the factor of a renormalized photon. -/
noncomputable def gainSum (X : Params) (D : Ct) (ε : ℝ) (q : Fin 4 → ℝ) (w : CLoops) : ℂ :=
  ∑ i, gainC X D ε (photonSq q i w)

/-- Three photon lines, one of them renormalized, summed over the three choices. -/
noncomputable def dressing (X : Params) (D : Ct) (ω : Corner (topQ X)) (w : CLoops) : ℂ :=
  photonLines X ω.1.1 (shellQ X.m ω.1.2) w * gainSum X D ω.1.1 (shellQ X.m ω.1.2) w

theorem tilt_dressing (h : Physical X) (D : Ct) (o : Bool) :
    Tilt (shellRoute X) (sdWardRows o) photonExpo (dressing X D) := by
  have := (tilt_lines h o).mul (Tilt.sum Finset.univ fun i _ =>
    tilt_photon_mild h (mild_gainC h D) o i)
  rwa [add_zero] at this

/-- The point `(ε, Q)` of the corner; outside of the corner, the nearest one. -/
noncomputable def corner (h : Physical X) (ε Q : ℝ) : Corner (topQ X) :=
  ⟨(projIcc 0 1 zero_le_one ε, projIcc 0 (topQ X) (topQ_pos h).le Q),
    (projIcc 0 1 zero_le_one ε).2, (projIcc 0 (topQ X) (topQ_pos h).le Q).2⟩

theorem corner_eq (h : Physical X) {ε Q : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (hQ : Q ∈ Icc 0 (topQ X)) : (corner h ε Q).1 = (ε, Q) := by
  simp only [corner, projIcc_of_mem _ hε, projIcc_of_mem _ hQ]

theorem continuous_corner (h : Physical X) : Continuous fun x : ℝ × ℝ => corner h x.1 x.2 := by
  unfold corner
  fun_prop

/-- **The limit** of the light-by-light tensor with one renormalized photon. -/
noncomputable def limitTensor (h : Physical X) (D : Ct) (Q : ℝ) (μ ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β => (X.e : ℂ) ^ 7 * ∑ f, (X.loopCoeff f : ℂ) * (I ^ 3 * ∫ ℓ,
    turned (shellRoute X) (fun ω w => tensorKer X.m (X.mass f) ω.1.1 (restMomentum X.m)
      (shellQ X.m ω.1.2) μ ρ α β w * dressing X D ω w) (corner h 0 Q) ℓ)

theorem rotates_derivative (h : Physical X) (D : Ct) (f : Fin 3) (μ ρ α β : Fin 4) :
    Rotates (shellRoute X) fun ω w => tensorKer X.m (X.mass f) ω.1.1 (restMomentum X.m)
      (shellQ X.m ω.1.2) μ ρ α β w * dressing X D ω w :=
  rotates_tensor h (mass_ge h f) μ ρ α β (tilt_dressing h D)

theorem continuous_limitTensor (h : Physical X) (D : Ct) : Continuous (limitTensor h D) := by
  refine continuous_pi fun μ => continuous_pi fun ρ => continuous_matrix fun α β => ?_
  unfold limitTensor
  simp only [Matrix.of_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun f _ => continuous_const.mul
    (continuous_const.mul ((rotates_derivative h D f μ ρ α β).cont.comp
      ((continuous_corner h).comp (by fun_prop : Continuous fun Q : ℝ => ((0 : ℝ), Q))))))

/-- The integral of a rotated family converges when the prescription tends to zero. -/
theorem Rotates.tendsto (h : Physical X) {F : Corner (topQ X) → CLoops → ℂ}
    (hF : Rotates (shellRoute X) F) (Q : ℝ) :
    Tendsto (fun ε => jointEnergyFirstIntegral 3 fun ℓ => F (corner h ε Q) fun s => cv (ℓ s))
      (𝓝[>] 0) (𝓝 (I ^ 3 * ∫ ℓ, turned (shellRoute X) F (corner h 0 Q) ℓ)) := by
  have hc : Continuous fun ε : ℝ => I ^ 3 * ∫ ℓ, turned (shellRoute X) F (corner h ε Q) ℓ :=
    continuous_const.mul (hF.cont.comp ((continuous_corner h).comp
      (by fun_prop : Continuous fun ε : ℝ => (ε, Q))))
  refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
  refine (hF.eq _ ?_).symm
  exact hε.1.trans_eq (congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hε.1.le, hε.2⟩)).symm

end QED.FourLoop.Link

end
