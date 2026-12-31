module

public import QED.FourLoop.MuonTau.Links
public import QED.FourLoop.SetOne.InsertModel
public import QED.FourLoop.SetTwo.RayErrorTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The true two-loop polarization at fixed fermion regulators. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real Filter Topology

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep)
open GradedProof.RPi4
open ChainProof.SetAKS
open ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

theorem Fermions.config (hf : Fermions P H) :
    Config P (leptonFlavors P H) leptonRep P.m :=
  ⟨hf.he, hf.hm, le_leptonFlavors_mass P H hf.electron.first hf.electron.second hf.heavy
    (fun i => (hf.pairs i).first) (fun i => (hf.pairs i).second), leptonRep_idem,
    leptonFlavors_blockPV₁ P H hf.electron.charge (fun i => (hf.pairs i).charge),
    leptonFlavors_blockPV₂ P H hf.electron.mass (fun i => (hf.pairs i).mass)⟩

private theorem piece (m M K : ℝ) :
    decT ksG ksPhi ksKappa m (M ^ 2) K = ((spaceQ m M K / (16 * π ^ 4) : ℝ) : ℂ) := by
  rw [decT, ksG, ksPhi, ksKappa, spaceQ, show Chain.piHat4 = ThreeLoop.piHatFour from rfl]
  push_cast
  ring

private theorem block_eq (h : HeavyLepton) (K : ℝ) :
    decBlock (decT ksG ksPhi ksKappa) h.m h.M₁ h.M₂ h.c₁ h.c₂ K =
      ((block spaceQ h K / (16 * π ^ 4) : ℝ) : ℂ) := by
  simp only [decBlock, piece, block]
  push_cast
  ring

/-- The full complex identity before any heavy regulator is removed. -/
theorem Fermions.model (hf : Fermions P H) {K : ℝ} (hK : 0 ≤ K) :
    asmPolLim (leptonFlavors P H) leptonRep P.e K / (P.e : ℂ) ^ 4 =
      (((block spaceQ (MuonTau.electron P) K + ∑ i, block spaceQ (H i) K) /
        (16 * π ^ 4) : ℝ) : ℂ) := by
  obtain ⟨a, b, h⟩ := ksV_setAKSFix_of_core ksWY_ksCore hf.he
  have hd := decRep_ksG_of_scal P (fun i => (H i).m) hf.he hf.hm hf.heavy
    (faceId_decFaceGen_all _) h
  have hk : -(4 * P.m ^ 2) < K := by
    have := hf.hm
    nlinarith
  have he := hd P.M₁ P.M₂ P.c₁ P.c₂ hf.electron.first hf.electron.second
    hf.electron.charge hf.electron.mass (fun i => (H i).M₁) (fun i => (H i).M₂)
    (fun i => (H i).c₁) (fun i => (H i).c₂) (fun i => (hf.pairs i).first)
    (fun i => (hf.pairs i).second) (fun i => (hf.pairs i).charge)
    (fun i => (hf.pairs i).mass) K hk
  refine he.trans ?_
  rw [add_div, Finset.sum_div, Complex.ofReal_add, Complex.ofReal_sum]
  exact congrArg₂ (· + ·) (block_eq (MuonTau.electron P) K)
    (Finset.sum_congr rfl fun i _ => block_eq (H i) K)

/-- Uniform weighted error, including the local increment estimate used in
the marked-line vertex. The photon filter allows independent cutoffs. -/
theorem Fermions.weighted (hf : Fermions P H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in photons, Weighted ε (remainder (leptonFlavors P H) leptonRep P.e p.1 p.2) :=
  ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.weighted
    hf.config hε

end QED.FourLoop.MuonTau

end

end
