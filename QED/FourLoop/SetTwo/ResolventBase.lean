/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventRule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The closed kernel of a one-mark functional
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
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

variable {F G J : Reader}


abbrev floorMass (P : Params) := 4 * Tube.Second.threshold P ^ 2

theorem fit_pole (hp : Regulated P) (ha : floorMass P ≤ a) :
    Fits P (simple a) := by
  have ht := Tube.Second.threshold_pos hp
  have h0 : 0 < a/4 := by unfold floorMass at ha; nlinarith
  exact ⟨⟨_,test_pole hp ha⟩,fun z hz =>
    analyticAt_id.div (analyticAt_id.add analyticAt_const)
      (norm_pos_iff.mp (h0.trans_le (away_add ha hz)))⟩

structure Vanishes (P : Params) (J : Reader) : Prop extends Rule P J where
  const : J (fun _ => 1) = 0
  poles : ∀ a, floorMass P ≤ a → J (simple a) = 0

def Killed (P : Params) (J : Reader) (f : ℂ → ℂ) := Fits P f ∧ J f = 0

theorem Killed.same (h : Killed P J f) (hj : Rule P J)
    (he : EqOn f g (zone P)) : Killed P J g :=
  ⟨h.1.same he,(hj.eq_on h.1 he).symm.trans h.2⟩

theorem Killed.add (h : Killed P J f) (hj : Rule P J) (k : Killed P J g) :
    Killed P J (fun z => f z + g z) :=
  ⟨h.1.add k.1,by rw [hj.plus h.1 k.1,h.2,k.2,add_zero]⟩

theorem Killed.sub (h : Killed P J f) (hj : Rule P J) (k : Killed P J g) :
    Killed P J (fun z => f z - g z) := by
  have hn : Fits P (fun z => -g z) := by simpa using k.1.scale (-1)
  exact ⟨by simpa only [sub_eq_add_neg] using h.1.add hn,
    by rw [hj.sub h.1 k.1,h.2,k.2,sub_zero]⟩

theorem Killed.scale (h : Killed P J f) (hj : Rule P J) (c : ℝ) :
    Killed P J (fun z => c * f z) :=
  ⟨h.1.scale c,by rw [hj.real h.1,h.2,mul_zero]⟩

theorem kill_sum {α : Type} (hj : Rule P J) (v : Finset α) (g : α → ℂ → ℂ)
    (h : ∀ i ∈ v, Killed P J (g i)) : Killed P J (fun z => ∑ i ∈ v, g i z) := by
  classical
  induction v using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (show Killed P J (fun _ => 0) from ⟨.constant P 0,hj.zero⟩)
  | @insert i v hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add hj (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem kill_limit {U : ℕ → ℂ → ℂ} (hj : Rule P J)
    (h : Converges P B atTop U f) (ha : AnalyticOnNhd ℂ f (zone P))
    (hk : ∀ i, Killed P J (U i)) : Killed P J f :=
  ⟨⟨⟨_,h.limit⟩,ha⟩,tendsto_nhds_unique (hj.closed h ha (fun n => (hk n).1.2))
    (tendsto_const_nhds.congr fun i => (hk i).2.symm)⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
