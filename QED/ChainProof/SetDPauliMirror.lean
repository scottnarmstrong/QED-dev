/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.GradedMirrorConj
public import QED.Frozen.ThreeLoop.IsSetD

/-! # Charge conjugation for the set (d) vertex -/

public section

open Matrix QED.WickModel

namespace QED.ChainProof.SetDPauli

open Conj GradedMirror

/-- Charge conjugation reverses the open line and preserves the closed cycle and photon slots. -/
theorem isSetD_ccC {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
    (hC : ThreeLoop.IsSetD C) : ThreeLoop.IsSetD (ccC C) := by
  obtain ⟨hk, a, b, c, u, sa, sb, sc, su, xa, xb, xc, ha, hab, hbc, hc,
    hu, hv, hsu, hph, hsa, hsb, hsc, hxa, hxb, hxc, va, vb, vc, hva, hvb, hvc,
    hca, hcb, hcc⟩ := hC
  refine ⟨hk, c, b, a, u, sc, sb, sa, su, xc, xb, xa,
    (ccC_apply_eq_iff C _ _).mpr hc, (ccC_apply_eq_iff C _ _).mpr hbc,
    (ccC_apply_eq_iff C _ _).mpr hab, (ccC_apply_eq_iff C _ _).mpr ha, ?_, ?_,
    hsu, hph, hsc, hsb, hsa, hxc, hxb, hxa, vc, vb, va, hvc, hvb, hva, ?_, ?_, ?_⟩
  · simpa only [ccC_fst, Equiv.Perm.sameCycle_inv] using hu
  · simpa only [ccC_fst, Equiv.Perm.sameCycle_inv, or_comm, or_left_comm] using hv
  · simpa only [ccC_fst, Equiv.Perm.sameCycle_inv] using hcc
  · simpa only [ccC_fst, Equiv.Perm.sameCycle_inv] using hcb
  · simpa only [ccC_fst, Equiv.Perm.sameCycle_inv] using hca

/-- The finite-prescription set (d) family vertex satisfies the swapped-pair mirror relation. -/
theorem chargeConj_familyVertex_setD (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Dirac.chargeConj *
        (Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p' p μ)ᵀ *
        Dirac.chargeConj =
      chir *
        Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p p' μ *
        chir :=
  chargeConj_familyVertex P Φ D _ (fun _ _ h => ⟨isOnePI_ccC h.1, isSetD_ccC h.2⟩)
    (fun _ _ h => h.1) 7 p' p μ

end QED.ChainProof.SetDPauli

end
