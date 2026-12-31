module

public import QED.FourLoop.MuonTau.ReduceIb.Polarization
public import QED.LeptonProof.HMAssemblyAux
public import QED.TotalProof.LeptonBPauli
import QED.FourLoop.SetOne.SpectralVP

@[expose] public section

set_option autoImplicit false

open Filter Topology Complex
open scoped Real

namespace QED.FourLoop.MuonTau

open WickModel (Params vacuumPolarizationLoop)
open Lepton (HeavyLepton leptonFlavors)
open Lepton.Proof.HM
open ChainProof (ChainAdmissible)
open ChainPilot.Spectral
open ChainPilot.Dispersion
open TwoLoop.VPHalfAtAssembly (vpT)
open GradedProof (onePIPart_two_photon)
open Graded (vacuumPolarizationPart)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The auxiliary three-flavour theories all have the same open mass. -/
theorem Physical.aux_ok (h : Physical P H) :
    AuxOK H (fun i => auxMass (H i)) P.m :=
  auxOK_of h.hm h.heavy (fun i => (h.pairs i).first) (fun i => (h.pairs i).second)
    (fun i => (h.pairs i).charge) (fun i => (h.pairs i).mass)

theorem Physical.aux_gt (h : Physical P H) :
    AuxGt H (fun i => auxMass (H i)) P.m :=
  auxGt_of h.hm h.heavy (fun i => (h.pairs i).first) (fun i => (h.pairs i).second)

/-- The one-loop tensor with the photon counterterm read from the graded data. -/
def photonParams (P : Params) (D : Terms n) : Params :=
  { P with δ₃ := P.e ^ 2 * D.d₃ 0 }

def auxiliary (P : Params) (H : Fin n → HeavyLepton) (i : Fin n) (j : Fin 3) : Params :=
  auxParams P (H i) (auxMass (H i)) j

/-- Make the auxiliary photon on shell when constructing its spectral coefficients. -/
def shellPhoton (P : Params) : Params := { P with δ₃ := vacuumPolarizationLoop P 0 }

private theorem admissible (X : Params) (hm : 0 < X.m) (he : X.e ≠ 0)
    (hg : 0 < X.mγ) (hl : X.mγ < X.Λ) (hs : X.mγ < 2 * X.m)
    (h₁ : X.m < X.M₁) (h₂ : X.m < X.M₂) (ha : 1 + X.c₁ + X.c₂ = 0)
    (hb : X.m ^ 2 + X.c₁ * X.M₁ ^ 2 + X.c₂ * X.M₂ ^ 2 = 0) :
    ChainAdmissible (shellPhoton X) :=
  ⟨hm, hg, hg.trans hl, h₁, h₂, ha, hb, he, hl, hs,
    (TwoLoop.Scaling.isPhotonOnShell_iff (shellPhoton X) hm h₁ h₂ ha hb).mpr rfl⟩

theorem Physical.photon_admissible (h : Physical P H) :
    ChainAdmissible (shellPhoton (photonParams P D)) :=
  admissible _ h.hm h.he h.photon h.ordered h.small h.electron.first h.electron.second
    h.electron.charge h.electron.mass

theorem Physical.aux_admissible (h : Physical P H) (i : Fin n) (j : Fin 3) :
    ChainAdmissible (shellPhoton (auxiliary (photonParams P D) H i j)) :=
  admissible _ h.hm h.he h.photon h.ordered h.small
    (h.aux_gt.lt_mass i j) (h.aux_gt.lt_X i)
    (auxParams_PV₁ (photonParams P D) (H i) (auxMass (H i)) j)
    (auxParams_PV₂ (photonParams P D) (H i) j (h.aux_ok.hX i j))

/-- Scalar coefficients of an arbitrary three-flavour photon at positive prescription. -/
def firstA {X : Params} (h : ChainAdmissible (shellPhoton X)) : Scalar :=
  fun ε s => polar h ε s - X.δ₃

def firstB {X : Params} (h : ChainAdmissible (shellPhoton X)) : Scalar :=
  E h 0

theorem firstA_built {X : Params} (h : ChainAdmissible (shellPhoton X)) :
    Built X.m 1 (firstA h) :=
  (built_polar h).sub (Built.const _)

theorem firstB_built {X : Params} (h : ChainAdmissible (shellPhoton X)) :
    Built X.m 1 (firstB h) :=
  built_E h 0

/-- The positive-prescription one-loop identity for a general photon counterterm. -/
theorem first_tensor {X : Params} (h : ChainAdmissible (shellPhoton X))
    {ε : ℝ} (he : 0 < ε) (k : Momentum) (u v : Fin 4) :
    (1 / I) * Lepton.onePIFunction₂ { X with ε } (t1F X)
      0 2 2 ![] ![] ![k, -k] ![] ![] ![u, v] =
      vpT (firstA h ε (Minkowski.dot k k)) (firstB h ε (Minkowski.dot k k)) k u v := by
  change (1/I) * WickModel.onePIFunction₂ { X with ε } 0 2 2 ![] ![] ![k, -k]
    ![] ![] ![u, v] = _
  rw [WickModel.onePIFunction₂_eq_onePIFunction _ 0 2 2 (by norm_num),
    WickModel.onePIFunction_vacuumPolarization]
  have hv := TwoLoop.VPHalfAt.energyFirstIntegral_vacuumPolarizationIntegrand_eq
    (P := { X with ε }) h.hm h.hM₁ h.hM₂ h.hPV₁ h.hPV₂ he k u v
  rw [hv]
  simp only [firstA, firstB, E, ↓reduceIte, polar_at h he, remainder_at h he,
    vpT, ofReal_mul, ofReal_sub]
  change (1/I) * (-I * ((X.δ₃ : ℂ) * (((Minkowski.dot k k) : ℂ) *
      (Minkowski.metric u v : ℂ) - (k u : ℂ) * (k v : ℂ))) +
    (I * TwoLoop.VPHalfAt.vpLoopEps X ε (Minkowski.dot k k) *
      (((Minkowski.dot k k) : ℂ) * (Minkowski.metric u v : ℂ) - (k u : ℂ) * (k v : ℂ)) +
     (ε : ℂ) * TwoLoop.VPHalfAt.vpExtraEps X ε (Minkowski.dot k k) * (Minkowski.metric u v : ℂ))) = _
  rw [show TwoLoop.VPHalfAt.vpLoopEps (shellPhoton X) ε (Minkowski.dot k k) =
    TwoLoop.VPHalfAt.vpLoopEps X ε (Minkowski.dot k k) from rfl,
    show TwoLoop.VPHalfAt.vpExtraEps (shellPhoton X) ε (Minkowski.dot k k) =
    TwoLoop.VPHalfAt.vpExtraEps X ε (Minkowski.dot k k) from rfl]
  field_simp
  ring

end

end QED.FourLoop.MuonTau

end
