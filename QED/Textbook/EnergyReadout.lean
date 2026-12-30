/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyStatement

@[expose] public section

open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.TwoLoop QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Relabel
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.LeptonFamilies
open Complex
open scoped Classical

namespace QED.GradedProof.Bridge

noncomputable section

/-- The real input density uses the same rational expression and routing as
`imaginaryDensity_explicit`, before removal of the Feynman prescription. -/
theorem realDensity_routed_amplitude {nf na N : ℕ} {κ : Fin N → QED.Wick.VertexKind}
    (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (p : ExternalMomenta ℝ nf na) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (ℓ : Loops (n C)) {ε : ℝ} (hε : ε ≠ 0) :
    realDensity {P with ε} D C g p a b μ ℓ =
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        QED.LeptonFamilies.amplitude P (electronFlavors P) D g p.2.1 p.2.2 a b μ
          (fun i : Line C => lc (coefficients C i) (extPart C p.1 p.2.1 p.2.2 i)
            (fun j => cv (ℓ j))) ε := by
  unfold realDensity QED.OrderNine.VertexReduction.density
  have hΦ : electronFlavors {P with ε} = electronFlavors P := rfl
  rw [hΦ, QED.LeptonFamilies.regulatedAmplitude_eq (C := C) P (electronFlavors P)
    D g p.2.1 p.2.2 a b μ _ hε]
  have hr : (fun i => cv (lineMomentum₂ C p.1 p.2.1 p.2.2 ℓ i)) =
      (fun i : Line C => lc (coefficients C i) (extPart C p.1 p.2.1 p.2.2 i)
        (fun j => cv (ℓ j))) := by
    funext i
    rw [QED.PowerCounting.lc_cv, ← QED.PowerCounting.momentum_eq]
  rw [hr]

end

end QED.GradedProof.Bridge

end
