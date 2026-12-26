/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostAct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The projected 17-term host is linear on its actual domain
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

theorem value_add (hp : Regulated P) (hc : Drive.Sound C) (D : Ct) (t : Ends)
    (hb : band P p' p) (hf : Acts P f) (hg : Acts P g) :
    value C P D p' p t (fun z => f z + g z) = value C P D p' p t f + value C P D p' p t g := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  have he : test C P D p' p t (fun z => f z + g z) =
      fun x => test C P D p' p t f x + test C P D p' p t g x := by
    funext x
    simp only [test,weight,add_div,mul_add]
  rw [value,value,value,he,integral_add (hf.node hp hc D t hb) (hg.node hp hc D t hb),mul_add]

theorem value_scale (C : Plate n r s) (P : Params) (D : Ct) (t : Ends) (c : ℂ) :
    value C P D p' p t (fun z => c * f z) = c * value C P D p' p t f := by
  have he : test C P D p' p t (fun z => c * f z) =
      fun x => c * test C P D p' p t f x := by
    funext x
    simp only [test,weight,mul_div_assoc,mul_left_comm c]
  rw [value,value,he,integral_const_mul,mul_left_comm c]

theorem response_scale (hp : Regulated P) (D : Ct) (hf : Acts P f) (c : ℂ) :
    response P D (fun z => c * f z) = c * response P D f := by
  refine tendsto_nhds_unique (limit hp D (hf.scale c)) (Unity.congr_near ((limit hp D hf).smul c) ?_)
  refine .of_forall fun _ => ?_
  funext μ
  ext i j
  simp only [total,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,value_scale,← Finset.mul_sum,← mul_add]
  ring

theorem response_add (hp : Regulated P) (D : Ct) (hf : Acts P f) (hg : Acts P g) :
    response P D (fun z => f z + g z) = response P D f + response P D g := by
  refine tendsto_nhds_unique (limit hp D (hf.add hg))
    (Unity.congr_near ((limit hp D hf).add (limit hp D hg)) ?_)
  filter_upwards [Unity.nearby hp] with u hu
  funext μ
  ext i j
  simp only [total,Matrix.add_apply,Matrix.of_apply,
    value_add hp (Drive.raw _) D _ hu.1 hf hg,value_add hp (Drive.charge _) D _ hu.1 hf hg,
    value_add hp (Drive.mass_ct _) D _ hu.1 hf hg,Finset.sum_add_distrib]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
