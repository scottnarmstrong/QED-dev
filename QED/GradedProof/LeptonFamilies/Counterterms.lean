/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.ChargeShell
public import QED.FourLoop.Statement.LevelExtension

/-!
# Counterterms through order `e⁶` with the muon and the tau

For the electron and any number of heavier leptons, all with their Pauli–Villars regulators, the
renormalization conditions through order `e⁶` have a solution. It extends every solution through
order `e⁴`, and the coefficients of the new order are unique (`existsUnique_level_two`).
-/

@[expose] public section

open QED.WickModel QED.Graded QED.PowerCounting QED.Numerical.Level QED.GradedProof
open QED.OrderNine (Regulated)

namespace QED.LeptonFamilies

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton}
  {D : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}

/-- The limits that the renormalization conditions of order `e⁶` ask for exist and are real. -/
theorem inputs_exist (hA : Admissible P (Lepton.leptonFlavors P H) leptonRep)
    (hp : ∀ b, Regulated (own P H b)) (hD : BlockedBelow D leptonRep 2) :
    ∃ u, Inputs P (Lepton.leptonFlavors P H) D leptonRep 2 u := by
  choose s a hs using fun f => selfData_exists hA hD.cleared f
  choose c hc using fun f => chargeData_exists hA hD.cleared f
  obtain ⟨b, hb⟩ := photonData_exists hA hp hD
  exact ⟨⟨s, a, c, b⟩, fun f _ => ⟨hs f, hc f⟩, hb⟩

/-- **The counterterms of order `e⁶`** exist and are unique, with any number of heavier leptons. -/
theorem existsUnique_level_two (hA : Admissible P (Lepton.leptonFlavors P H) leptonRep)
    (hp : ∀ b, Regulated (own P H b))
    (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep 2) :
    ∃! z : (Fin 3 ⊕ Fin n × Fin 3 → ℝ × ℝ × ℝ) × ℝ,
      IsRenormalizedThrough P (Lepton.leptonFlavors P H) (D.withLevel 2 z.1 z.2) leptonRep 3 :=
  (extension_iff (k := 1) (hp none).he (fun f _ => hA.mass_pos f) hA.idem hD).mpr
    (inputs_exist hA hp fun f k hk => hD.1 f k hk)

end

end QED.LeptonFamilies

end
