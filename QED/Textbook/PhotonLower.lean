/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonAxis
public import QED.GradedProof.X1EPiOne
public import QED.Frozen.Graded.VacuumPolarizationPartTwoExistsUnique

@[expose] public section

open Filter Topology Complex
open QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.OrderNine QED.PowerCounting.Polarization
open QED.GradedProof QED.GradedProof.RPi4 QED.GradedProof.VP2
open QED.Minkowski (dot dot_eq)

namespace QED.Textbook

noncomputable section

variable {P : Params} {D : Ct}

/-- The momentum on the spatial 2-axis has square `x²`. -/
theorem photon_axis_square (x : ℝ) : dot (x • dir) (x • dir) = x^2 := by
  simp [dot_eq, dir, Minkowski.metric, pow_two]

/-- The longitudinal entry of the transverse tensor on the spatial 2-axis is zero. -/
theorem photon_axis_tensor (x : ℝ) : vpT (x • dir) 2 2 = 0 := by
  simp [vpT, photon_axis_square, dir, Minkowski.metric, pow_two]

/-- The longitudinal entry of the one-loop photon polarization vanishes on the spatial axis. -/
theorem photon_one_axis (hP : Regulated P) (hD : BlockedBelow D leptonRep 1) (x : ℝ) :
    photonLimit P (flavors P) D 1 (x • dir) 2 2 = 0 := by
  have hA := admissible_one hP
  have hk : -(lightRadius P)^2 < dot (x • dir) (x • dir) := by
    rw [photon_axis_square]
    nlinarith [sq_pos_of_pos hA.lightRadius_pos, sq_nonneg x]
  have h := X1E.tendsto_piOne P (flavors P) D hP.hm
    (le_leptonFlavors_mass P noHeavy hP.h₁ hP.h₂ (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0))
    (leptonFlavors_sum_coeff P noHeavy hP.ha (fun j => j.elim0))
    (leptonFlavors_sum_coeff_mass P noHeavy hP.hb (fun j => j.elim0))
    (k := x • dir) (by
      rw [photon_axis_square]
      nlinarith [sq_pos_of_pos (lt_min one_pos hP.hm), sq_nonneg x]) 2 2
  have hl := tendsto_nhds_unique (photonLimit_tendsto hA hD hk 2 2) h
  simpa [X1E.piOneLim, photon_axis_tensor] using hl

/-- The longitudinal entry of the two-loop photon polarization vanishes on the spatial axis. -/
theorem photon_two_axis (hP : Regulated P) (hD : BlockedBelow D leptonRep 2) (x : ℝ) :
    photonLimit P (flavors P) D 2 (x • dir) 2 2 = 0 := by
  have hA := admissible_one hP
  obtain ⟨f, hf, _⟩ := (vacuumPolarizationPart_two_existsUnique P (flavors P) D leptonRep P.m
    hP.hm (le_leptonFlavors_mass P noHeavy hP.h₁ hP.h₂ (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0)) hP.hγ hP.hΛ leptonRep_idem
    (leptonFlavors_blockPV₁ P noHeavy hP.ha (fun j => j.elim0))
    (leptonFlavors_blockPV₂ P noHeavy hP.hb (fun j => j.elim0))
    (fun g => hD g 0 (by decide))).2
  have hk : -(lightRadius P)^2 < dot (x • dir) (x • dir) := by
    rw [photon_axis_square]
    nlinarith [sq_pos_of_pos hA.lightRadius_pos, sq_nonneg x]
  have h := hf (x • dir) (by
    rw [photon_axis_square]
    nlinarith [sq_pos_of_pos hP.hm, sq_nonneg x]) 2 2
  have ht := tendsto_nhds_unique (photonLimit_tendsto hA hD hk 2 2) h
  change photonLimit P (flavors P) D 2 (x • dir) 2 2 = _ * vpT (x • dir) 2 2 at ht
  simpa only [photon_axis_tensor, mul_zero] using ht

/-- The order-`e²` polarization has an analytic transverse scalar coefficient. The photon
on-shell condition at this order says exactly that the coefficient vanishes at zero. -/
theorem photon_one_bridge (hP : Regulated P) (hD : BlockedBelow D leptonRep 1) :
    ∃ Pi : ℝ → ℂ, AnalyticAt ℝ Pi 0 ∧
      (∀ k : Vec, -(lightRadius P)^2 < dot k k → ∀ μ ν : Fin 4,
        Tendsto (fun ε : ℝ => vacuumPolarizationPart {P with ε} (flavors P) D 1 k μ ν)
          (𝓝[>] 0) (𝓝 (Pi (dot k k) * vpT k μ ν))) ∧
      (IsPhotonOnShellAt P (flavors P) D 1 ↔ Pi 0 = 0) :=
  photon_form_from_transverse (admissible_one hP) hD
    (photon_transverse_from_axis (admissible_one hP) hD (photon_one_axis hP hD))

/-- The order-`e⁴` polarization has an analytic transverse scalar coefficient. The photon
on-shell condition at this order says exactly that the coefficient vanishes at zero. -/
theorem photon_two_bridge (hP : Regulated P) (hD : BlockedBelow D leptonRep 2) :
    ∃ Pi : ℝ → ℂ, AnalyticAt ℝ Pi 0 ∧
      (∀ k : Vec, -(lightRadius P)^2 < dot k k → ∀ μ ν : Fin 4,
        Tendsto (fun ε : ℝ => vacuumPolarizationPart {P with ε} (flavors P) D 2 k μ ν)
          (𝓝[>] 0) (𝓝 (Pi (dot k k) * vpT k μ ν))) ∧
      (IsPhotonOnShellAt P (flavors P) D 2 ↔ Pi 0 = 0) :=
  photon_form_from_transverse (admissible_one hP) hD
    (photon_transverse_from_axis (admissible_one hP) hD (photon_two_axis hP hD))

end

end QED.Textbook

end
