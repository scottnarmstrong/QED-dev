/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispLink
import QED.GradedProof.LevelOnePhoton
import QED.LeptonProof.EmbedRelabel
import QED.WickModel.TwoPointClassification
import QED.TwoLoop.VPHalfAtInner

/-!
# The first polarization at positive prescription
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
open QED.Graded QED.GradedProof.RPi4 QED.OrderNine QED.ChainPilot.Dispersion
namespace QED.ChainPilot.KS
noncomputable section


variable {P : Params} {D : Ct}

theorem Physical.pos (h : Physical P) : Positive P := ⟨h.hm,h.hγ,h.hΛ⟩

theorem Physical.simple (h : Physical P) (hd : OrderNine.lower P D) :
    Simple P (vp P D 1) := by
  let Y := update₃ P D
  have ha : ChainAdmissible Y := h.chain hd
  let A : Scalar := fun ε s => polar ha ε s - (Y.δ₃:ℂ)
  refine ⟨A,Spectral.E ha 0,(built_polar ha).sub (Built.const _),built_E ha 0,?_⟩
  intro ε hε _ k
  funext u v
  unfold vp vacuumPolarizationPart
  rw [show 2*1 = 2 from rfl,GradedProof.onePIPart_two_photon]
  change _ * Lepton.onePIFunction₂ { Y with ε } (Lepton.leptonFlavors Y noHeavy)
    0 2 2 ![] ![] ![k,-k] ![] ![] ![u,v] = _
  rw [Lepton.Proof.onePIFunction₂_leptonFlavors_zero_polarization,
    onePIFunction_vacuumPolarization]
  have hv := energyFirstIntegral_vacuumPolarizationIntegrand_eq
    (P:={Y with ε}) ha.hm ha.hM₁ ha.hM₂ ha.hPV₁ ha.hPV₂ hε k u v
  rw [hv]
  simp only [A,Spectral.E,↓reduceIte,polar_at ha hε,remainder_at ha hε,vpT,ofReal_mul,ofReal_sub]
  change (1/I) * (-I * ((Y.δ₃:ℂ) * (((Minkowski.dot k k):ℂ) *
      (Minkowski.metric u v:ℂ) - (k u:ℂ)*(k v:ℂ))) +
    (I * vpLoopEps Y ε (Minkowski.dot k k) *
      (((Minkowski.dot k k):ℂ) * (Minkowski.metric u v:ℂ) - (k u:ℂ)*(k v:ℂ)) +
     (ε:ℂ) * vpExtraEps Y ε (Minkowski.dot k k) * (Minkowski.metric u v:ℂ))) = _
  field_simp
  ring
end
end QED.ChainPilot.KS
end
