module

public import QED.FourLoop.MuonTau.Polarization
public import QED.ChainProof.SetANestedAtValReal

/-! The subtracted fourth-order form factor in the same lepton theory as the
shell equations. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Complex

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep vacuumPolarizationPart)
open GradedProof.RPi4
open ChainProof.SetANestedAt
open ChainPilot.Marked.Coil.Panel.Ports.Single (units)
open Minkowski (dot metric)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The complex scalar of the transverse two-loop polarization is real and
is the normalized scalar used in the fixed-regulator line. -/
theorem regulatedQ_reading (hp : Physical P H) (hd : Lower P H D)
    {k : Momentum} (hk : 0 ≤ dot k k) (μ ν : Fin 4) :
    Tendsto (fun ε : ℝ => vacuumPolarizationPart {P with ε} (leptonFlavors P H) D 2 k μ ν)
      (𝓝[>] 0) (𝓝 ((((units P)⁻¹ * regulatedQ P H (dot k k) : ℝ) : ℂ) *
        ((dot k k * metric μ ν - k μ * k ν : ℝ) : ℂ))) := by
  have hf := hp.toFermions.config
  obtain ⟨Pol, hPol⟩ := exists_pol P (leptonFlavors P H) D leptonRep P.m hp.hm hf.mass
    hp.photon (hp.photon.trans hp.ordered) hf.repr hf.pv₁ hf.pv₂ hd
  have hm := hp.hm
  have hs : -(4 * P.m ^ 2) < dot k k := by nlinarith
  have he := pol_eq_qPair_sub (leptonFlavors P H) leptonRep hp.hm hf.mass hf.repr hf.pv₁ hf.pv₂
    P D hp.he hp.photon (hp.photon.trans hp.ordered) hd hPol hs
  have hr := pol_im_eq_zero P (leptonFlavors P H) D leptonRep P.m hp.hm hf.mass
    hp.photon (hp.photon.trans hp.ordered) hf.repr hf.pv₁ hf.pv₂
    (hD_of_renormalized P (leptonFlavors P H) D hd) hPol hs
  have hscalar : Pol (dot k k) = (((units P)⁻¹ * regulatedQ P H (dot k k) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [he, ofReal_re, regulatedQ, ← units, inv_mul_cancel_left₀ (Shares.units_ne
        ⟨hp.he, hp.hm, hp.photon, hp.photon.trans hp.ordered, hp.electron.first, hp.electron.second,
          hp.electron.charge, hp.electron.mass⟩)]
    · simpa only [ofReal_im] using hr
  simpa only [hscalar] using hPol k hs μ ν

end QED.FourLoop.MuonTau

end
