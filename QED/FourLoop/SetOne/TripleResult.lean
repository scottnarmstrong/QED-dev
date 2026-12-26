/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleRoute

/-!
# The four-loop triple-vacuum-polarization contribution

The standalone result uses the signed, factorial-normalized chain from
the original momentum-space definition with the physical electron and two
Pauli–Villars flavors. The corresponding graded order-nine block is also
provided. No table of published coefficients enters these proofs.
-/

@[expose] public section
open QED.WickModel QED.OrderNine QED.ChainProof
open QED.ChainPilot.Words

namespace QED.ChainPilot.Eight

/-- The original chain vertex with three insertions, including all photon
counterterm replacements, with uniform regulator removal. -/
theorem four_loop_chain :
    ∃ A : ℝ, (0.0008768658588899899 < A ∧ A < 0.0008768658588899911) ∧
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ P : Params, ChainAdmissible P →
      R < P.M₁/P.m → R < P.M₂/P.m → P.mγ/P.m < δ → L < P.Λ/P.m →
      ∃ Q₀ > 0, ∀ p' p, shell P.m Q₀ p' p →
        ∃ V F, VPChain.IsVertexChainLimit 3 P (chainFlavors P) p' p V ∧
          OneLoop.IsFormFactorPair P.e P.m p' p V F ∧
          ‖256 * (Real.pi:ℂ)^8 * F.2 / (P.e:ℂ)^8 - (A:ℂ)‖ < η := by
  refine ⟨moment 3,eight_bounds,?_⟩
  simpa only [Words.lim,scaled_three,observable] using conditional_moment table Spectral.Path.laws

/-- The contribution to the graded order-nine sum, whenever the graded
counterterms are renormalized through level three. -/
theorem four_loop_block :
    ∃ A : ℝ, Block triple A ∧ 0.0008768658588899899 < A ∧ A < 0.0008768658588899911 :=
  eight_conditional Spectral.Path.laws

end QED.ChainPilot.Eight
end
