/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Contour
public import QED.FourLoop.PowerCounting.CutClear
public import QED.FourLoop.PowerCounting.SharpDamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Families of leptons in which the electron is the lightest, and the contour at zero momentum

`Admissible P Φ rep`: positive masses, no fermion lighter than the electron, and the two
Pauli–Villars conditions on every block. At zero external momentum the energy contour then rotates
to imaginary energies without meeting a pole (`good_plane`).
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Routing QED.TwoLoop.Bridge
open QED.PowerCounting QED.PowerCounting.Plane QED.PowerCounting.Frame
open QED.PowerCounting.Network

namespace QED.LeptonFamilies

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} [Fintype F] [DecidableEq F]

/-- A family of leptons with regulators: the electron of mass `P.m` is the lightest fermion, and
each block of `rep` satisfies the two Pauli–Villars conditions. -/
structure Admissible (P : Params) (Φ : Lepton.Flavors F) (rep : F → F) : Prop
    extends Blocks Φ rep where
  electron_pos : 0 < P.m
  photon_pos : 0 < P.mγ
  cutoff_pos : 0 < P.Λ
  lightest : ∀ f, P.m ≤ Φ.mass f

variable {P : Params} {Φ : Lepton.Flavors F} {rep : F → F}

theorem Admissible.mass_pos (hA : Admissible P Φ rep) (f : F) : 0 < Φ.mass f :=
  hA.electron_pos.trans_le (hA.lightest f)

theorem Admissible.threshold_pos (hA : Admissible P Φ rep) (i : Line C) : 0 < threshold P i := by
  rcases i with f | u
  · exact hA.electron_pos
  · exact lt_min hA.photon_pos hA.cutoff_pos

theorem Admissible.threshold_le (hA : Admissible P Φ rep) {i : Line C} {M : ℝ}
    (h : occurs P Φ i M) : threshold P i ^ 2 ≤ M ^ 2 := by
  refine pow_le_pow_left₀ (hA.threshold_pos i).le ?_ _
  rcases i with f | u
  · obtain ⟨x, rfl⟩ := h
    exact hA.lightest x
  · rcases (show M = P.mγ ∨ M = P.Λ from h) with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Without external momenta no shift of the energies is needed. -/
theorem Admissible.straight (hA : Admissible P Φ rep) {po pi : Fin nf → Vec} {k : Fin na → Vec}
    (h : extPart C po pi k = 0) : LineClear P Φ po pi k C 0 := by
  refine line_clear ⟨continuous_const, fun i => ?_⟩
  obtain ⟨δ, hδ⟩ := gap_of_ratio (a := coefficients C i) (q := extPart C po pi k i)
    (θ := 0) (t := 1 / 2) (hA.threshold_pos i) (by norm_num) (by norm_num) (fun v => by
      have hn := energy_nonneg (threshold P i) (reading (coefficients C i) v +
        Fin.tail (extPart C po pi k i))
      apply le_trans (b := 0) _ (mul_nonneg (by norm_num) hn)
      simp [offset, reading, h])
  exact ⟨_, δ, hδ, fun _ hm => hA.threshold_le hm⟩

theorem Admissible.good_plane (hA : Admissible P Φ rep) (C : Contraction nf na κ)
    (s : unitInterval) : LineGood P Φ (0 : Line C → Vec) (RealForm.plane s) := by
  have h0 : LineGood P Φ (0 : Line C → Vec) diag := by
    rw [← Plane.zero_parts C]
    exact line_good_base (hA.straight (Plane.zero_parts C))
  intro i
  obtain ⟨b, hb, h⟩ := h0 i
  refine ⟨b * 24, by positivity, fun m hm x => ?_⟩
  have ht := h m hm x
  rw [← RealForm.at_one, Pi.zero_apply, RealForm.plane_den,
    show RealForm.slope 1 = zeta by simp [RealForm.slope, zeta]] at ht
  rw [Pi.zero_apply, RealForm.plane_den, mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (RealForm.control s (add_nonneg (sq3_nonneg _) (sq_nonneg _)) _) hb.le)

end QED.LeptonFamilies

end
