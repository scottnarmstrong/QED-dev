/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Project the exact single-mass representation
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel.Solitary
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
open QED.OrderNine.VertexReduction (Core)
open QED.OrderNine.Campaign.Spectator (up bills price)
variable {c : Core}
open Photon (plain vp feed_eq)
open QED.ChainPilot.KS (Physical)
variable {i : Fin 5} {S : Outer 1}
open QFT.Corner (J μ inside)
open Photon.Distinct (part density)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QFT.Fold.Extension (region)
open QFT.Fold.Extension QFT.Fold
open QED.ChainPilot.Same.Folded
open Photon (scale scalar)
open Photon.Distinct (weight_int part_eq)
open QED.ChainProof.SetANest
variable {u T : ℝ}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.Cubic (charge)
open QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open scoped Real

def sectionAt (P : Params) (D : Ct) (u : ℝ) (v : ℝ) :=
  (Photon.Distinct.density P v:ℂ) * numerator P D u (mass v)

def divided (P : Params) (D : Ct) (u : ℝ) (v : ℝ) :=
  (Photon.Distinct.density P v:ℂ) * quotient P D u (mass v)

def response (P : Params) (D : Ct) (v : ℝ) :=
  (Photon.Distinct.density P v:ℂ) * (Unity.divisor P * size P D (mass v))

theorem project (hp : Physical P) (hd : Compatible P D) {u : ℝ}
    (hu : band P (curveMomentum P.m u) (restMomentum P.m)) :
    Integrable (sectionAt P (Spectator.offset P D) u) μ ∧
    pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
      (result P (Spectator.offset P D) (curveMomentum P.m u) (restMomentum P.m)) =
        ∫ v, sectionAt P (Spectator.offset P D) u v ∂μ := by
  let q := curveMomentum P.m u
  let p := restMomentum P.m
  let W (j : PauliZeroLimit.Idx) := pauliWt P.m q p j.1 j.2.1 j.2.2
  let f (j : PauliZeroLimit.Idx) := weighted P (Spectator.offset P D) q p (j.2.1,j.2.2,j.1)
  have hi (j : PauliZeroLimit.Idx) (_ : j ∈ Finset.univ) : Integrable (fun v => W j * f j v) μ :=
    ((resolved hp hd hu).1 _).const_mul _
  have he : sectionAt P (Spectator.offset P D) u = fun v => ∑ j, W j * f j v := by
    funext v
    rw [sectionAt,numerator,pauliNum_eq_sum_idx,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [he,integral_finsetSum _ hi]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [pauliNum_eq_sum_idx]
  simp only [integral_const_mul]
  rfl

theorem divide (hp : Physical P) (hd : Compatible P D) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), Integrable (divided P (Spectator.offset P D) u) μ ∧
    evenQuot (fun t => pauliNum P.m (curveMomentum P.m t) (restMomentum P.m)
      (result P (Spectator.offset P D) (curveMomentum P.m t) (restMomentum P.m))) u =
        ∫ v, divided P (Spectator.offset P D) u v ∂μ := by
  have hn : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have he := Unity.nearby hp.toRegulated
  filter_upwards [nhdsWithin_le_nhds he,nhdsWithin_le_nhds (hn.eventually he)] with u hu hn'
  obtain ⟨hi,hi'⟩ := project hp hd hu.1
  obtain ⟨hj,hj'⟩ := project hp hd hn'.1
  have hv : divided P (Spectator.offset P D) u = fun v =>
      (sectionAt P (Spectator.offset P D) u v + sectionAt P (Spectator.offset P D) (-u) v) / (2*(u:ℂ)^2) := by
    funext v
    unfold divided quotient evenQuot sectionAt
    ring
  rw [hv,integral_div,integral_add hi hj,evenQuot,hi',hj']
  exact ⟨(hi.add hj).div_const _,rfl⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
