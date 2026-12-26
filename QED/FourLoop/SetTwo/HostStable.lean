/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pointwise limits of insertions commute with the full Pauli projection at fixed masses
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real
open QED.TwoLoop.UnitVPLink
open Set
variable {a b x : ℝ}
variable {R S : ℝ → ℝ} {A H : ℝ}

variable {g : ℂ → ℂ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

variable [l.IsCountablyGenerated]

theorem Converges.total (h : Converges P B l Y f) (hp : Regulated P)
    (D : Ct) (t : Ends) (hb : band P p' p) :
    Tendsto (fun i => Single.total P D (Y i) p' p t.2.2 t.1 t.2.1) l
      (𝓝 (Single.total P D f p' p t.2.2 t.1 t.2.1)) := by
  rcases t with ⟨a,b,μ⟩
  let t : Ends := (a,b,μ)
  simp only [Single.total,Matrix.of_apply]
  refine Tendsto.const_mul _ (Tendsto.add ?_ (Tendsto.add ?_ ?_))
  · exact tendsto_finsetSum _ (fun i _ => h.node hp (Drive.raw i) D t hb)
  · exact tendsto_finsetSum _ (fun i _ => h.node hp (Drive.charge i) D t hb)
  · exact tendsto_finsetSum _ (fun i _ => h.node hp (Drive.mass_ct i) D t hb)

theorem Converges.numerator (h : Converges P B l Y f) (hp : Regulated P) (D : Ct) :
    ∀ᶠ u in 𝓝 (0:ℝ), Tendsto (fun i => Single.numerator P D u (Y i)) l
      (𝓝 (Single.numerator P D u f)) := by
  filter_upwards [Unity.nearby hp] with u hu
  simp only [Single.numerator,pauliNum_eq_sum_idx]
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (h.total hp D (j.2.1,j.2.2,j.1) hu.1).const_mul _

theorem stable (h : Converges P B l Y f) (hp : Regulated P) (D : Ct) :
    Tendsto (fun i => response P D (Y i)) l (𝓝 (response P D f)) :=
  (cover hp D B).stable (fun y _ => rest P D y) h.limit h.bounded (h.numerator hp D)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
