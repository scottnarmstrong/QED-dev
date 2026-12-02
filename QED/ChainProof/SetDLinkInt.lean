/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDLinkClassMain
public import QED.ChainProof.SetALinkInt

/-!
# Reduction of (HD₀) to the six set (d) classes

Joint energy-first integrability passes from the representatives to every 1PI set (d)
contraction of graded order seven, by classification and relabelling.
-/

public section

namespace QED.ChainProof.SetDLink

open QED.WickModel QED.TwoLoop.Relabel QED.ChainProof.SetALink
open QED.ThreeLoop (IsSetD)

private theorem repSD_class {N : ℕ} (R : RepA N) (hR : R ∈ repsSD N)
    (hcls : ∀ i, ClassIntA (repSD i) 0) : IsOnePI R.rep ∧ ClassIntA R.rep R.grad := by
  unfold repsSD at hR
  split at hR
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hR
    exact ⟨repSD_isOnePI i, hcls i⟩
  · exact (List.not_mem_nil hR).elim

/-- (HD₀) follows from the joint integrability obligation for each representative. -/
theorem jointEnergyFirstIntegrable_setD_of_classes
    (hcls : ∀ i, QED.ChainProof.SetALink.ClassIntA (repSD i) 0)
    (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F) (hε : 0 < P.ε)
    (hrep : ∀ f, rep (rep f) = rep f)
    (hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0)
    (hPV₂ : ∀ b, rep b = b →
      ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0)
    (hD : ∀ f, D.d₁ f 0 = D.d₁ (rep f) 0 ∧ D.d₂ f 0 = D.d₂ (rep f) 0 ∧
      D.dm f 0 = D.dm (rep f) 0)
    {N : ℕ} {κ : Fin N → Wick.VertexKind} (g : Graded.Grading κ)
    (hg : Graded.gradedOrder κ g = 7) (C : Contraction 1 1 κ) (hC₁ : IsOnePI C)
    (hC : IsSetD C)
    (pOut pIn : Fin 1 → Fin 4 → ℝ) (kIn : Fin 1 → Fin 4 → ℝ) (hmom : pOut 0 = pIn 0 + kIn 0)
    (αOut βIn μ : Fin 1 → Fin 4) :
    QED.TwoLoop.jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        Graded.regulatedAmplitude P Φ D C g pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn
          μ := by
  obtain ⟨R, hR, π, hκ, rfl, rfl⟩ := exists_rep_setD g hg C hC₁ hC
  obtain ⟨hPI, hInt⟩ := repSD_class R hR hcls
  exact classIntA_relabelK π hκ hPI hInt P Φ D rep
    ⟨hε, hrep, hPV₁, hPV₂, hD⟩ pOut pIn kIn hmom αOut βIn μ

end QED.ChainProof.SetDLink

end
