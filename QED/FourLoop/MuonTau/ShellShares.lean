module

public import QED.FourLoop.MuonTau.ShellShares.BlockForms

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
open Filter Topology MeasureTheory Complex
open ChainPilot
open ChainPilot.Marked.Coil (E)
open PowerCounting (CVec)
open ChainPilot.Marked.Coil.Panel.Ports.Single (units)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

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

private theorem share_iff_of_dressed_forms (hp : Physical P H) (hd : Lower P H D)
    {S : Selection 1 0} {V : Selection 1 1} (hs : Proper S) (hv : Proper V)
    {R : ℝ → ℝ} {Q : ℂ → ℂ} {M : CVec → Mixed.Duo → ℂ}
    (hq : Tame Q) (hM : Dressed M Q)
    (hR : ∀ K : ℝ, 0 < K → (K : ℂ) * Q K = (((units P)⁻¹ * R K : ℝ) : ℂ))
    (hS : ∀ w : ℝ, |w| < P.m → ∀ i j : Fin 4,
      Integrable (fun x : E 1 => selfBody P (still w) M i j (along x)) ∧
      selectedSelf P (leptonFlavors P H) (cleared D 2) S (still w) i j =
        (1 / I) * (PowerCounting.zeta * ∫ x : E 1, selfBody P (still w) M i j (along x)))
    (hV : ∀ w : ℝ, |w| < P.m → ∀ i j : Fin 4,
      Integrable (fun x : E 1 => vertexBody P (still w) M i j 0 (along x)) ∧
      selectedVertex P (leptonFlavors P H) (cleared D 2) V (still w) (still w) 0 i j =
        (1 / I) * (PowerCounting.zeta * ∫ x : E 1, vertexBody P (still w) M i j 0 (along x)))
    (s : ℝ × ℝ × ℝ) : Share P (leptonFlavors P H) D S V s ↔ s = shareOf P R := by
  have hu := units_ne (hp.own_physical none).toRegulated
  refine share_iff_of_radial hp hd hs hv (tame_int hq (inv_ne_zero hu) hR) ?_ ?_ s
  · intro z hz
    have hw : |(-z)| < P.m := by
      rw [abs_neg]
      exact abs_lt.mpr ⟨hz.1, by linarith [hz.2, hp.hm]⟩
    have he : selectedSelf P (leptonFlavors P H) (cleared D 2) S (still (-z)) =
        Matrix.of fun i j => (1 / I) * (PowerCounting.zeta *
          ∫ x : E 1, selfBody P (still (-z)) M i j (along x)) := Matrix.ext fun i j => (hS _ hw i j).2
    rw [he, selfBody_radial hp.hm hq hM hR hz.1 hz.2 (fun i j => (hS _ hw i j).1)]
    congr 1
    rw [units, inv_div]
    ring
  · intro z hz
    have hw : |(-z)| < P.m := by
      rw [abs_neg]
      exact abs_lt.mpr ⟨hz.1, by linarith [hz.2, hp.hm]⟩
    have he : selectedVertex P (leptonFlavors P H) (cleared D 2) V (still (-z)) (still (-z)) 0 =
        Matrix.of fun i j => (1 / I) * (PowerCounting.zeta *
          ∫ x : E 1, vertexBody P (still (-z)) M i j 0 (along x)) := Matrix.ext fun i j => (hV _ hw i j).2
    rw [he, vertexBody_radial hp.hm hq hM hR hz.1 hz.2 (fun i j => (hV _ hw i j).1)]
    congr 1
    rw [units, inv_div]
    ring

/-- The two frozen shell systems characterize exactly the stated level-two triples. -/
theorem shareLaws : ShareLaws := by
  constructor
  · intro n P H D hp hd
    choose E he using fun b => (hp.own_physical b).toRegulated.lower_exists
    obtain ⟨f, hf, ht, hr⟩ := exists_continuedTwoLoop hp
    intro s
    change IsTwoLoopVPShareOnShell P (leptonFlavors P H) D s ↔ s = shareOf P (lineA P H)
    rw [twoLoop_share_iff]
    exact share_iff_of_dressed_forms hp hd (withTree_proper _) (withTree_proper _)
      ht (dressedLineA_dressed hp he hf) hr (blockSelfA_form hp hd he) (blockVertexA_form hp hd he) s
  · intro n P H D hp hd
    choose E he using fun b => (hp.own_physical b).toRegulated.lower_exists
    intro s
    change IsVPChainTwoShareOnShell P (leptonFlavors P H) D s ↔ s = shareOf P (MuonTau.lineC P H)
    rw [chain_share_iff]
    exact share_iff_of_dressed_forms hp hd (withTree_proper _) (withTree_proper _)
      (continuedChain_tame hp) (dressedLineC_dressed hp he) (fun _ hK => continuedChain_real hp hK)
      (blockSelfC_form hp hd he) (blockVertexC_form hp hd he) s

end QED.FourLoop.MuonTau

end
