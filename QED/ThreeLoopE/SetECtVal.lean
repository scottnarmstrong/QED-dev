/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCert
public import QED.ThreeLoopE.SetECtFacets
public import QED.ThreeLoopE.SetECertF1aFamily
public import QED.ThreeLoopE.SetECertF2aFamily
public import QED.ThreeLoopE.SetECertF2bV0p
public import QED.ThreeLoopE.SetECertF2bV1p
public import QED.ThreeLoopE.SetECertF2bV0t
public import QED.ThreeLoopE.SetECertF2bS0
public import QED.ThreeLoopE.SetEBridgeSum

/-!
# The value functions of the lower families `f1a`, `f2a`, `f2b`

`f1aVal`, `f2aVal`, `f2bVal` are the values of the integrals at integer labels, numerators
included: the continued Lee–Pomeransky integrals of the jets, in the Minkowski sign.

* `f1aVal_ibpHolds`, `f2aVal_ibpHolds`: all integration-by-parts relations. Every propagator is a
  line of the face, so no label is excluded.
* `f1aVal_zeroSectors`, `f2aVal_zeroSectors`, `f2bVal_eq_zero`: the scaleless sectors.
* `f2bV0p_value` and three more: the certified reductions of `f2b`, whose last propagator is a
  numerator. The seeds of the certificates have no positive power there.
-/

public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg QED.DimReg.Sector
open QED.DimReg.F3cJet QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f1a`.** -/
@[expose] noncomputable def f1aVal : (Fin f1a.nProp → ℤ) → ℂ → ℂ := f1aJet.jet.certVal

/-- **The value function of `f2a`.** -/
@[expose] noncomputable def f2aVal : (Fin f2a.nProp → ℤ) → ℂ → ℂ := f2aJet.jet.certVal

/-- **The value function of `f2b`.** -/
@[expose] noncomputable def f2bVal : (Fin f2b.nProp → ℤ) → ℂ → ℂ := f2bJet.jet.certVal

/-! ### The checks -/

private theorem ibp1a : ∀ i < f1a.nLoop, jetIbpOk f1a 2 (f1aJet.U ++ f1aJet.Φ) i = true := by
  decide +kernel

private theorem ibp2a : ∀ i < f2a.nLoop, jetIbpOk f2a 3 (f2aJet.U ++ f2aJet.Φ) i = true := by
  decide +kernel

private theorem ibp2b : ∀ i < f2b.nLoop, jetIbpOk f2b 3 (f2bUK ++ f2bΦK) i = true := by
  decide +kernel

private theorem zero2b : jetZeroOk f2b 3 f2bJet.jet.g (f2bU ++ f2bΦ) = true := by
  change jetZeroOk f2b 3 f2bJet.g (f2bU ++ f2bΦ) = true
  decide +kernel

private theorem off2b : ∀ b : Fin 5, b ∉ Set.range f2bJet.g → (b : ℕ) ∈ [4] := by
  decide +kernel

/-! ### The families without numerators -/

/-- **The integration-by-parts relations of `f1a`.** -/
theorem f1aVal_ibpHolds {d : ℂ} (hd : Irr d) : f1a.IBPHolds f1aVal d := fun _ hi _ hj _ =>
  JetFamily.certVal_ibpHoldsAt (F := f1a) f1aJet.jet ibp1a rfl rfl hi hj
    (fun b hb => absurd ⟨b, rfl⟩ hb) hd

/-- **The scaleless sectors of `f1a`.** -/
theorem f1aVal_zeroSectors {d : ℂ} (hd : Irr d) : f1a.ZeroSectors f1aVal d := fun _ hS _ hν =>
  JetFamily.certVal_eq_zero (F := f1a) f1aJet.jet rfl (G := f1FacetG) rfl (fun _ _ => rfl)
    (by change jetZeroOk f1a 2 f1aJet.g f1FacetG = true; decide +kernel) hS hν hd

/-- **The integration-by-parts relations of `f2a`.** -/
theorem f2aVal_ibpHolds {d : ℂ} (hd : Irr d) : f2a.IBPHolds f2aVal d := fun _ hi _ hj _ =>
  JetFamily.certVal_ibpHoldsAt (F := f2a) f2aJet.jet ibp2a rfl rfl hi hj
    (fun b hb => absurd ⟨b, rfl⟩ hb) hd

/-- **The scaleless sectors of `f2a`.** -/
theorem f2aVal_zeroSectors {d : ℂ} (hd : Irr d) : f2a.ZeroSectors f2aVal d := fun _ hS _ hν =>
  JetFamily.certVal_eq_zero (F := f2a) f2aJet.jet rfl (G := f2aU ++ f2aΦ) rfl (fun _ _ => rfl)
    (by change jetZeroOk f2a 3 f2aJet.g (f2aU ++ f2aΦ) = true; decide +kernel) hS hν hd

/-! ### The family `f2b` -/

/-- **The scaleless sectors of `f2b`**, at every label. -/
theorem f2bVal_eq_zero {n : Fin f2b.nProp → ℤ} {S : List ℕ} (hS : S ∈ f2b.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : f2bVal n d = 0 :=
  JetFamily.certVal_eq_zero (F := f2b) f2bJet.jet rfl (G := f2bU ++ f2bΦ) rfl (fun _ _ => rfl)
    zero2b hS hν hd

/-- The reduction of `f2bV0pTarget` for `f2bVal`. -/
theorem f2bV0p_value {d : ℂ} (hd : Irr d) (hq : Poly.eval d f2bV0pDen ≠ 0) :
    setETargetValue f2b f2bV0pTarget f2bVal d = (f2bV0pMasters.map fun m =>
      Poly.eval d m.2 / Poly.eval d f2bV0pDen * f2bVal (toVec f2b.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f2b) f2bJet.jet ibp2b rfl rfl
    (G := f2bU ++ f2bΦ) rfl (fun _ _ => rfl) zero2b off2b (C := f2bV0pCtx) (p := 1) f2bV0pZS_eq
    f2bV0pBlocks_ok (by decide +kernel) hd
  exact gcert_reduction_at (P := 1) (den := f2bV0pDen) (T := f2bV0pTarget) (Ms := f2bV0pMs)
    (tl := f2bV0pTargetL) (ml := f2bV0pMsL) f2bV0pMT_ok f2bV0pFac_ok f2bV0pBlocks_ok
    f2bV0pClaim_range f2bV0pTargetL_lt f2bV0pMsL_lt f2bV0pBound f2bV0p_parts f2bVal d hI hz hq

/-- The reduction of `f2bV1pTarget` for `f2bVal`. -/
theorem f2bV1p_value {d : ℂ} (hd : Irr d) (hq : Poly.eval d f2bV1pDen ≠ 0) :
    setETargetValue f2b f2bV1pTarget f2bVal d = (f2bV1pMasters.map fun m =>
      Poly.eval d m.2 / Poly.eval d f2bV1pDen * f2bVal (toVec f2b.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f2b) f2bJet.jet ibp2b rfl rfl
    (G := f2bU ++ f2bΦ) rfl (fun _ _ => rfl) zero2b off2b (C := f2bV1pCtx) (p := 1) f2bV1pZS_eq
    f2bV1pBlocks_ok (by decide +kernel) hd
  exact gcert_reduction_at (P := 1) (den := f2bV1pDen) (T := f2bV1pTarget) (Ms := f2bV1pMs)
    (tl := f2bV1pTargetL) (ml := f2bV1pMsL) f2bV1pMT_ok f2bV1pFac_ok f2bV1pBlocks_ok
    f2bV1pClaim_range f2bV1pTargetL_lt f2bV1pMsL_lt f2bV1pBound f2bV1p_parts f2bVal d hI hz hq

/-- The reduction of `f2bV0tTarget` for `f2bVal`. -/
theorem f2bV0t_value {d : ℂ} (hd : Irr d) (hq : Poly.eval d f2bV0tDen ≠ 0) :
    setETargetValue f2b f2bV0tTarget f2bVal d = (f2bV0tMasters.map fun m =>
      Poly.eval d m.2 / Poly.eval d f2bV0tDen * f2bVal (toVec f2b.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f2b) f2bJet.jet ibp2b rfl rfl
    (G := f2bU ++ f2bΦ) rfl (fun _ _ => rfl) zero2b off2b (C := f2bV0tCtx) (p := 1) f2bV0tZS_eq
    f2bV0tBlocks_ok (by decide +kernel) hd
  exact gcert_reduction_at (P := 1) (den := f2bV0tDen) (T := f2bV0tTarget) (Ms := f2bV0tMs)
    (tl := f2bV0tTargetL) (ml := f2bV0tMsL) f2bV0tMT_ok f2bV0tFac_ok f2bV0tBlocks_ok
    f2bV0tClaim_range f2bV0tTargetL_lt f2bV0tMsL_lt f2bV0tBound f2bV0t_parts f2bVal d hI hz hq

/-- The reduction of `f2bS0Target` for `f2bVal`. -/
theorem f2bS0_value {d : ℂ} (hd : Irr d) (hq : Poly.eval d f2bS0Den ≠ 0) :
    setETargetValue f2b f2bS0Target f2bVal d = (f2bS0Masters.map fun m =>
      Poly.eval d m.2 / Poly.eval d f2bS0Den * f2bVal (toVec f2b.nProp m.1) d).sum := by
  obtain ⟨hI, hz⟩ := JetFamily.certVal_local (F := f2b) f2bJet.jet ibp2b rfl rfl
    (G := f2bU ++ f2bΦ) rfl (fun _ _ => rfl) zero2b off2b (C := f2bS0Ctx) (p := 1) f2bS0ZS_eq
    f2bS0Blocks_ok (by decide +kernel) hd
  exact gcert_reduction_at (P := 1) (den := f2bS0Den) (T := f2bS0Target) (Ms := f2bS0Ms)
    (tl := f2bS0TargetL) (ml := f2bS0MsL) f2bS0MT_ok f2bS0Fac_ok f2bS0Blocks_ok
    f2bS0Claim_range f2bS0TargetL_lt f2bS0MsL_lt f2bS0Bound f2bS0_parts f2bVal d hI hz hq

end QED.ThreeLoopE
