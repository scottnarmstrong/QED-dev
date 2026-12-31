module

public import QED.FourLoop.MuonTau.ShellShares.SelfReading
public import QED.FourLoop.MuonTau.ShellShares.ChargeReading
public import QED.GradedProof.LeptonFamilies.Leptons

/-! The two shell systems at fixed lepton regulators. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep)
open LeptonFamilies Shares
open Numerical.Level (cleared)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

theorem Physical.share_admissible (hp : Physical P H) :
    Admissible P (leptonFlavors P H) leptonRep :=
  admissible_leptonFlavors hp.hm hp.photon (hp.photon.trans hp.ordered)
    hp.electron.first hp.electron.second hp.heavy (fun i => (hp.pairs i).first)
    (fun i => (hp.pairs i).second) hp.electron.charge hp.electron.mass
    (fun i => (hp.pairs i).charge) (fun i => (hp.pairs i).mass)

/-- Existence and uniqueness of a level-two share for any proper selections
in the physical lepton theory. -/
theorem existsUnique_selectedShare (hp : Physical P H) (hd : Lower P H D)
    {S : Selection 1 0} {V : Selection 1 1} (hs : Proper S) (hv : Proper V) :
    ∃! s, Share P (leptonFlavors P H) D S V s := by
  have hc : BlockedBelow (cleared D 2) leptonRep 3 :=
    BlockedBelow.cleared (show BlockedBelow D leptonRep 2 from hd.1)
  exact Shares.exists_unique hs hv hp.he hp.hm
    (selectedSelf_reading hp.share_admissible hc hs.irreducible)
    (selectedCharge_reading hp.share_admissible hc hv.irreducible)

/-- The fourth-order polarization shell system has exactly one solution. -/
theorem existsUnique_twoLoopShare (hp : Physical P H) (hd : Lower P H D) :
    ∃! s, IsTwoLoopVPShareOnShell P (leptonFlavors P H) D s := by
  simpa only [twoLoop_share_iff] using
    existsUnique_selectedShare hp hd (S := selfA) (V := vertexA) (withTree_proper _) (withTree_proper _)

/-- The shell system for two one-loop polarizations has exactly one solution. -/
theorem existsUnique_chainShare (hp : Physical P H) (hd : Lower P H D) :
    ∃! s, IsVPChainTwoShareOnShell P (leptonFlavors P H) D s := by
  simpa only [chain_share_iff] using
    existsUnique_selectedShare hp hd (S := selfC) (V := vertexC) (withTree_proper _) (withTree_proper _)

end QED.FourLoop.MuonTau

end
