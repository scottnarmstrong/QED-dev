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


/-- The transverse order-four coefficient is real and is subtracted at zero momentum. -/
theorem Physical.second_limit (h : Physical P H) (hd : Lower P H D)
    {k : Momentum} (hk : 0 < Minkowski.dot k k) (u v : Fin 4) :
    Tendsto (fun ε => gradedPol P H D 2 ε k u v) (𝓝[>] 0)
      (𝓝 (vpT ((P.e ^ 4 / (16 * Real.pi ^ 4) *
        regulatedQ P H (Minkowski.dot k k) : ℝ) : ℂ) 0 k u v)) := by
  let Φ := leptonFlavors P H
  have hΛ := h.photon.trans h.ordered
  obtain ⟨Pol, hPol⟩ := exists_pol P Φ D leptonRep P.m h.hm h.toFermions.mass_bound
    h.photon hΛ leptonRep_idem h.blocks.charge h.blocks.mass hd
  have hs : -(4 * P.m ^ 2) < Minkowski.dot k k := by nlinarith
  have hr := pol_im_eq_zero P Φ D leptonRep P.m h.hm h.toFermions.mass_bound
    h.photon hΛ leptonRep_idem h.blocks.charge h.blocks.mass
    (hD_of_renormalized _ _ _ hd) hPol hs
  have hq := pol_eq_qPair_sub Φ leptonRep h.hm h.toFermions.mass_bound
    leptonRep_idem h.blocks.charge h.blocks.mass P D h.he h.photon hΛ hd hPol hs
  have heq : Pol (Minkowski.dot k k) =
      ((P.e ^ 4 / (16 * Real.pi ^ 4) * regulatedQ P H (Minkowski.dot k k) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [hq]
      change _ = P.e ^ 4 / (16 * Real.pi ^ 4) * regulatedQ P H (Minkowski.dot k k)
      unfold regulatedQ
      dsimp [Φ]
      field_simp [h.he, Real.pi_ne_zero]
    · simp only [Complex.ofReal_im]
      exact hr
  rw [← heq, vpT, zero_mul, add_zero]
  exact hPol k hs u v

end

end QED.FourLoop.MuonTau

end
