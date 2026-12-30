/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonRows
public import QED.Textbook.PhotonLower
public import QED.FourLoop.Statement.LevelTrees

@[expose] public section

open Filter Topology Complex
open QED.WickModel QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.LeptonFamilies QED.PowerCounting.Polarization
open QED.GradedProof QED.GradedProof.VP2
open QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction
open QED.Minkowski (dot)

namespace QED.Textbook

noncomputable section

variable {P : Params} {D : Ct}

private theorem pi2_axis (hP : Regulated P) (E : Ct) (hE : Allowed E) (z : ℝ) :
    Tendsto (fun ε => pi2 P E ε (z • dir) 2 2) (𝓝[>] 0) (𝓝 0) := by
  have h1 : BlockedBelow E leptonRep 1 := by
    intro f k hk
    have he : k = 0 := by omega
    subst k
    exact hE f
  have hA := admissible_one hP
  have hk : -(lightRadius P)^2 < dot (z • dir) (z • dir) := by
    rw [photon_axis_square]
    nlinarith [sq_pos_of_pos hA.lightRadius_pos, sq_nonneg z]
  have h := photonLimit_tendsto hA h1.cleared hk 2 2
  rwa [photon_two_axis hP h1.cleared] at h

/-- The longitudinal polarization of the 21 reduced three-loop graphs tends to zero as `ε → 0⁺` on
the spatial momentum axis, by their reduction to transverse two-loop sums. -/
theorem extra_axis_zero (hP : Regulated P) (hD : BlockedBelow D leptonRep 2) (z : ℝ) :
    Tendsto (fun ε => extraPart P (flavors P) D ε (z • dir) 2 2) (𝓝[>] 0) (𝓝 0) := by
  rw [extraPart_eq_blend hD]
  have h0 := pi2_axis hP off off_ok z
  have h1 := pi2_axis hP (ordinary P.e (cleared D 2)) (ordinary_allowed (P := P) hD) z
  have h2 := pi2_axis hP (shifted 2 P.e (cleared D 2)) (shifted_allowed (P := P) 2 hD) z
  unfold blend
  simpa only [Pi.add_apply, Pi.smul_apply, smul_zero, add_zero] using
    ((h0.const_smul (2 * Reduction.x P (flavors P) (cleared D 2) - 1)).add
      (h1.const_smul (((2 : ℕ) : ℝ) * Reduction.x P (flavors P) (cleared D 2)))).add h2

private theorem cleared_axis_eq (z : ℝ) :
    vacuumPolarizationPart P (flavors P) D 3 (z • dir) 2 2 =
      vacuumPolarizationPart P (flavors P) (cleared D 2) 3 (z • dir) 2 2 := by
  have h := photon_plus (k := 1) P (flavors P) D (cleared D 2)
    (below_symm (below D 2 0)) (z • dir) 2 2
  simpa [GEx2.vpT, photon_axis_square, dir, Minkowski.metric, pow_two] using h

private theorem photon_three_axis_nonzero (hP : Regulated P)
    (hD : BlockedBelow D leptonRep 3) {z : ℝ} (hz : z ≠ 0) :
    photonLimit P (flavors P) D 3 (z • dir) 2 2 = 0 := by
  have hd : BlockedBelow D leptonRep 2 := fun f k hk => hD f k (by omega)
  have h := (main_axis_zero hP hd hz).add (extra_axis_zero hP hd z)
  rw [add_zero] at h
  have hlim : Tendsto (fun ε => vacuumPolarizationPart {P with ε} (flavors P) D 3
      (z • dir) 2 2) (𝓝[>] 0) (𝓝 0) := by
    refine h.congr fun ε => ?_
    have he := cleared_axis_eq (P := {P with ε}) (D := D) z
    change vacuumPolarizationPart {P with ε} (flavors P) D 3 (z • dir) 2 2 =
      vacuumPolarizationPart {P with ε} (flavors P) (cleared D 2) 3 (z • dir) 2 2 at he
    rw [he, polarization_eq]
  have hA := admissible_one hP
  have hk : -(lightRadius P)^2 < dot (z • dir) (z • dir) := by
    rw [photon_axis_square]
    nlinarith [sq_pos_of_pos hA.lightRadius_pos, sq_nonneg z]
  exact tendsto_nhds_unique (photonLimit_tendsto hA hD hk 2 2) hlim

/-- The longitudinal entry of the three-loop polarization vanishes on the entire spatial axis,
including at zero by continuity. -/
theorem photon_three_axis (hP : Regulated P) (hD : BlockedBelow D leptonRep 3) (z : ℝ) :
    photonLimit P (flavors P) D 3 (z • dir) 2 2 = 0 := by
  by_cases hz : z = 0
  · subst z
    rw [zero_smul]
    have h := photonLimit_continuous (admissible_one hP) hD dir 2 2
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (photon_three_axis_nonzero hP hD (ne_of_gt hu)).symm
  · exact photon_three_axis_nonzero hP hD hz

/-- The order-`e⁶` polarization has an analytic transverse scalar coefficient. The photon
on-shell condition at this order says exactly that the coefficient vanishes at zero. -/
theorem photon_three_bridge (hP : Regulated P) (hD : BlockedBelow D leptonRep 3) :
    ∃ Pi : ℝ → ℂ, AnalyticAt ℝ Pi 0 ∧
      (∀ k : Vec, -(lightRadius P)^2 < dot k k → ∀ μ ν : Fin 4,
        Tendsto (fun ε : ℝ => vacuumPolarizationPart {P with ε} (flavors P) D 3 k μ ν)
          (𝓝[>] 0) (𝓝 (Pi (dot k k) * vpT k μ ν))) ∧
      (IsPhotonOnShellAt P (flavors P) D 3 ↔ Pi 0 = 0) :=
  photon_form_from_transverse (admissible_one hP) hD
    (photon_transverse_from_axis (admissible_one hP) hD (photon_three_axis hP hD))

end

end QED.Textbook

end
