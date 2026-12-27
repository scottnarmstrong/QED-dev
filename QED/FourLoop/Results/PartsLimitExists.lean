/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Results.GroupLimitThree

/-!
# Group III: the limit `ε → 0` at fixed regulators exists

The statement `IsGroupIIICoefficient A` takes the limit `ε → 0` of the sum of the two parts before
the regulators are removed. At admissible regulators, for counterterms renormalized on shell
through order `e⁴` and counterterms of the two parts given by `IsGroupIIIData`, this limit exists
for on-shell momenta with a small enough positive `(p' - p)²` (`parts_limit_exists`). Nothing is
said here about the limits that remove the regulators.

The theorem and its proof come from an independent audit of group III.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.PowerCounting QED.PowerCounting.Plane
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop

/-- **The limit `ε → 0` in the statement for group III exists**, at admissible regulators: there is
`q > 0` such that for all `p'`, `p` with `shell P.m q p' p` the sum of the two parts has a limit
`V`. -/
theorem parts_limit_exists {P : Params} {D : Ct} (hp : Physical P) (hd : lower P D)
    (E : GroupIIIPart → Ct) (hE : IsGroupIIIData P D E) :
    ∃ q > 0, ∀ p' p, shell P.m q p' p →
      ∃ V, IsPartsVertexLimit P E (fun a => a.graphs) p' p V := by
  obtain ⟨τ, -, rfl⟩ := hE
  refine ⟨interval P 9, interval_pos hp.toRegulated (by decide), fun p' p hs => ?_⟩
  have hu := PowerCounting.uniform hd (flavors P)
  have key (S : OrderNine.Selection) (X : Ct) (hX : Uniform (flavors P) X 2) :=
    Shares.Weak.family_of hp.toRegulated hX (fun C g => IsOnePI C ∧ S C g) (K := 9) le_rfl
      (fun _ _ _ h => h.1) (Nearby.of_shell hs)
  have h₁ := key (fun C g => IsSetIII C g) _ (uniform_noLoopRemainder hu τ.1)
  have h₂ := key (fun C g => IsDressedLineInsertion C g) (Shares.withLineShares D τ.1 τ.2)
    (uniform_above (Shares.uniform_withLevel hu τ.1) _ _)
  obtain ⟨V₁, h₁⟩ : ∃ V, Graded.IsFamilyVertexLimit P (flavors P)
    (ThreeLoop.noLoopRemainder D τ.1) (fun C g => IsOnePI C ∧ IsSetIII C g) 9 p' p V := ⟨_, h₁⟩
  obtain ⟨V₂, h₂⟩ : ∃ V, Graded.IsFamilyVertexLimit P (flavors P)
    (Shares.withLineShares D τ.1 τ.2)
    (fun C g => IsOnePI C ∧ IsDressedLineInsertion C g) 9 p' p V := ⟨_, h₂⟩
  refine ⟨fun μ => V₁ μ + V₂ μ, fun μ i j => ?_⟩
  simp only [GroupIIIPart.sum]
  exact (h₁ μ i j).add (h₂ μ i j)

end QED.FourLoop

end
