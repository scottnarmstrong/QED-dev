module

public import QED.FourLoop.MuonTau.Links
public import QED.FourLoop.Statement.KsSecond
public import QED.GradedProof.RPi4PairQ
import QED.ChainProof.SetANestedAtValReal

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped Real

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep vacuumPolarizationPart)
open GradedProof.RPi4
open ChainProof.SetANestedAt
open ChainProof.SetASpec
open ChainPilot.Dispersion
open TwoLoop.VPHalfAtAssembly (vpT)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The photon amplitude at the given prescription, with the full flavour data. -/
def gradedPol (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (j : ℕ) : Current :=
  fun ε k => vacuumPolarizationPart { P with ε } (leptonFlavors P H) D j k

/-- Every mass in the flavour space is at least the open-line mass. -/
theorem Fermions.mass_bound (h : Fermions P H) (f : Flavour n) :
    P.m ≤ (leptonFlavors P H).mass f :=
  le_leptonFlavors_mass P H h.electron.first h.electron.second h.heavy
    (fun i => (h.pairs i).first) (fun i => (h.pairs i).second) f

/-- The two-loop spectral representation for the complete set of flavours. -/
theorem Physical.second_spectrum (h : Physical P H) (hd : Lower P H D) :
    HasSpectrum P 1 (gradedPol P H D 2) := by
  obtain ⟨L, hL, hV⟩ := setASpecU_vacuumPolarizationPart_two P (leptonFlavors P H) D
    leptonRep P.m h.hm h.toFermions.mass_bound h.photon (h.photon.trans h.ordered)
    leptonRep_idem h.blocks.charge h.blocks.mass
    (hD_of_renormalized _ _ _ hd)
  obtain ⟨W, hw⟩ := ChainPilot.KS.realize_list hL
  refine ⟨W, fun ε he ht k => ?_⟩
  funext u v
  rw [gradedPol, hV ε he ht, hw ε he]
  simp [ChainPilot.Dispersion.gap]
  rfl

end

end QED.FourLoop.MuonTau

end
