/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonLower
public import QED.Textbook.PhotonScalar
public import QED.Textbook.PhotonThree
public import QED.Frozen.FourLoop.ElectronFlavors

@[expose] public section

open Filter Topology Complex
open QED.WickModel QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.LeptonFamilies
open QED.GradedProof QED.GradedProof.VP2
open QED.Minkowski (dot)

namespace QED.Textbook

noncomputable section

variable {P : Params} {D : Ct}

private theorem current_cleared (j : ℕ) (hD : BlockedBelow D leptonRep j) :
    BlockedBelow (replaceAt D j (0, D.d₃ j)) leptonRep (j+1) := by
  intro f k hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | h
  · simp [replaceAt, Counterterms.withLevel]
  · have := hD f k h
    simpa [replaceAt, Counterterms.withLevel, h.ne] using this

private theorem replace_photon_eq (j : ℕ) (hj : 1 ≤ j) (k : Vec) (μ ν : Fin 4) :
    vacuumPolarizationPart P (flavors P) (replaceAt D (j-1) (0, D.d₃ (j-1))) j k μ ν =
      vacuumPolarizationPart P (flavors P) D j k μ ν := by
  rcases j with _ | j
  · omega
  rcases j with _ | j
  · unfold vacuumPolarizationPart
    rw [show 2*1 = 2 from rfl, onePIPart_two_photon, onePIPart_two_photon]
    simp [replaceAt, Counterterms.withLevel]
  · have he := photon_plus (k := j) P (flavors P)
      (replaceAt D (j+1) (0, D.d₃ (j+1))) D (below D (j+1) _) k μ ν
    simp only [replaceAt, Counterterms.withLevel, ↓reduceIte] at he ⊢
    exact add_right_cancel he

end

end QED.Textbook

namespace QED.GradedProof.Bridge

noncomputable section

open QED.Textbook QED.FourLoop

/-- A transverse limit including the photon tree counterterm at order `e^(2j)`. -/
def photonLimitIs (P : Params) (D : Ct) (j : ℕ) (Pi : ℝ → ℂ) : Prop :=
  QED.Textbook.photonLimitIs P (electronFlavors P) D j Pi

/-- At each of the first three orders, sharing the lower-level fermion counterterms with the
regulator copies suffices for a unique analytic transverse coefficient below the explicit
threshold. The photon on-shell condition is precisely its vanishing at zero invariant momentum. -/
theorem photon_pole_bridge_of_blocked (P : Params) (hp : Regulated P) (D : Ct) (j : ℕ)
    (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) (hD : BlockedBelow D leptonRep (j - 1)) :
    ∃ Pi : ℝ → ℂ,
      AnalyticOnNhd ℝ Pi (Set.Ioi (-(lightRadius P)^2)) ∧
      photonLimitIs P D j Pi ∧
      (∀ Pi' : ℝ → ℂ, photonLimitIs P D j Pi' →
        Set.EqOn Pi' Pi (Set.Ioi (-(lightRadius P)^2))) ∧
      (IsPhotonOnShellAt P (electronFlavors P) D j ↔ Pi 0 = 0) ∧
      (IsRenormalizedThrough P (electronFlavors P) D leptonRep 3 → Pi 0 = 0) := by
  let E := replaceAt D (j-1) (0, D.d₃ (j-1))
  have hE : BlockedBelow E leptonRep j := by
    have h := current_cleared (j-1) hD
    rwa [show j-1+1 = j by omega] at h
  have hform :
      ∃ Pi : ℝ → ℂ, AnalyticAt ℝ Pi 0 ∧
        QED.Textbook.photonLimitIs P (flavors P) E j Pi ∧
        (IsPhotonOnShellAt P (flavors P) E j ↔ Pi 0 = 0) := by
    interval_cases j
    · exact photon_one_bridge hp hE
    · exact photon_two_bridge hp hE
    · exact photon_three_bridge hp hE
  obtain ⟨Pi, _, hPi, honshell⟩ := hform
  have he (ε : ℝ) (k : Vec) (μ ν : Fin 4) :
      vacuumPolarizationPart {P with ε} (flavors P) E j k μ ν =
        vacuumPolarizationPart {P with ε} (flavors P) D j k μ ν :=
    replace_photon_eq (D := D) j hj₁ k μ ν
  have hlimit : photonLimitIs P D j Pi := by
    intro k hk μ ν
    exact (hPi k hk μ ν).congr fun ε => he ε k μ ν
  have hiff : IsPhotonOnShellAt P (electronFlavors P) D j ↔ Pi 0 = 0 := by
    rw [← honshell]
    unfold IsPhotonOnShellAt
    simp only [he]
    rfl
  refine ⟨Pi, photon_scalar_analytic (admissible_one hp) hE hPi, hlimit, ?_, hiff, ?_⟩
  · intro Pi' hPi'
    exact photon_scalar_unique hPi' hlimit
  · intro h
    exact hiff.mp (h.2 j hj₁ hj₃).2

/-- At each of the first three orders, lower-order renormalization gives a unique analytic
transverse coefficient of the full photon polarization below the explicit threshold. The photon
on-shell condition is equivalent to its vanishing at zero invariant momentum. -/
theorem photon_pole_bridge (P : Params) (hp : Regulated P) (D : Ct) (j : ℕ)
    (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep (j - 1)) :
    ∃ Pi : ℝ → ℂ,
      AnalyticOnNhd ℝ Pi (Set.Ioi (-(lightRadius P)^2)) ∧
      photonLimitIs P D j Pi ∧
      (∀ Pi' : ℝ → ℂ, photonLimitIs P D j Pi' →
        Set.EqOn Pi' Pi (Set.Ioi (-(lightRadius P)^2))) ∧
      (IsPhotonOnShellAt P (electronFlavors P) D j ↔ Pi 0 = 0) ∧
      (IsRenormalizedThrough P (electronFlavors P) D leptonRep 3 → Pi 0 = 0) :=
  photon_pole_bridge_of_blocked P hp D j hj₁ hj₃ hD.1

end

end QED.GradedProof.Bridge

end
