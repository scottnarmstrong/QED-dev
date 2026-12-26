/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctReassemble
public import QED.FourLoop.SetTwo.UniformSlope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A bounded and convergent Pauli quotient at every permitted mass pair
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

open QFT.Corner (one_has)
open QED.ChainProof.SetALinkV QED.ChainProof.SetANest QED.PowerCounting.Detour
open QED.OrderNine.Campaign.Ledger
variable {N : ℕ} {H : Host}
variable {q : ℂ} {u : ℝ} {i : Fin 6}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB

open Metric
variable {v : ℝ × ℝ}

def entry (P : Params) (D : Ct) (j : Idx) (u : ℝ) (T : ℝ × ℝ) :=
  sample P D (curveMomentum P.m u) (restMomentum P.m) T j.1 j.2.1 j.2.2

def numerator (P : Params) (D : Ct) (u : ℝ) (T : ℝ × ℝ) :=
  pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
    (sample P D (curveMomentum P.m u) (restMomentum P.m) T)

def quotient (P : Params) (D : Ct) (u : ℝ) (T : ℝ × ℝ) :=
  evenQuot (fun v => numerator P D v T) u

theorem entry_cover (hp : Regulated P) (D : Ct) (j : Idx) :
    Ports.Uniform.Cover (allowed P) (entry P D j) := by
  let t : Ends := (j.2.1,j.2.2,j.1)
  have h := Ports.Uniform.Cover.sum (fun i => host_cover hp (Drive.raw (id₀ i)) D t)
  exact h.scalar (1/I)

theorem numerator_cover (hp : Regulated P) (D : Ct) :
    Ports.Uniform.Cover (allowed P) (numerator P D) := by
  refine (Ports.Uniform.Cover.sum (fun j => (Ports.Uniform.weight P.m j).mul (entry_cover hp D j))).congr ?_
  exact fun u T _ => pauliNum_eq_sum_idx ..

theorem bounded (hp : Regulated P) (D : Ct) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u in 𝓝[≠] (0:ℝ), ∀ T, allowed P T →
      ‖quotient P D u T‖ ≤ B := by
  refine (numerator_cover hp D).even ?_
  intro T _
  rw [numerator,curveMomentum_zero,pauliNum_self _ _ dot_restMomentum]

def image (P : Params) (D : Ct) (T : ℝ × ℝ) :=
  Ports.Uniform.second (fun u => numerator P D u T)

theorem converge (hp : Regulated P) (D : Ct) {T : ℝ × ℝ} (h : allowed P T) :
    Tendsto (fun u => quotient P D u T) (𝓝[≠] 0) (𝓝 (image P D T)) := by
  refine (numerator_cover hp D).limit h ?_
  rw [numerator,curveMomentum_zero,pauliNum_self _ _ dot_restMomentum]
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
