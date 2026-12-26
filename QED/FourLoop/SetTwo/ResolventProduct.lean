/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Coalescing two simple poles under a uniform bound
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


def pair (a b : ℝ) (r : ℕ) (z : ℂ) := K a z ^ r * K b z

theorem pair_test (hp : Regulated P) (ha : floorMass P ≤ a) (hb : floorMass P ≤ b)
    (r : ℕ) : Test P (4^r*4) (pair a b r) := by
  refine ⟨by positivity,((cont hp ha).pow r).mul (cont hp hb),fun z hz => ?_⟩
  rw [pair,norm_mul,norm_pow]
  have h := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (bound hp ha hz) r)
    (bound hp hb hz) (norm_nonneg _) (by positivity)
  exact h.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg z)))

theorem kill_diag (hp : Regulated P) (hj : Rule P J) (ha : floorMass P ≤ a)
    (h : ∀ b, a < b → Killed P J (pair a b r)) : Killed P J (pair a a r) := by
  let u (i : ℕ) := a + 1 / ((i:ℝ)+1)
  have hh (i : ℕ) : a < u i := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto u atTop (𝓝 a) := by
    simpa [u] using (tendsto_const_nhds (x := a)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine kill_limit (U := fun i => pair a (u i) r) hj ⟨pair_test hp ha ha r,
    .of_forall (fun i => pair_test hp ha (ha.trans (hh i).le) r),?_⟩
    (fun _ hz => (((analyticAt_const.div (analyticAt_id.add analyticAt_const)
      (nz hp ha hz)).pow r).mul (analyticAt_const.div (analyticAt_id.add analyticAt_const)
      (nz hp ha hz)))) (fun i => h _ (hh i))
  intro z hz
  exact tendsto_const_nhds.mul ((cont_mass hp ha hz).tendsto.comp ht)

theorem partial_pair (hp : Regulated P) (ha : floorMass P ≤ a) (hab : a < b)
    (r : ℕ) (hz : z ∈ zone P) :
    ((b-a)⁻¹:ℝ) * ((b:ℂ) * pair a a r z - (a:ℂ) * pair a b r z) = pair a b (r+1) z := by
  have he := nz hp ha hz
  have hf := nz hp (ha.trans hab.le) hz
  have hne : (b:ℂ)-a ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
  simp only [pair,pow_succ,ofReal_inv,ofReal_sub]
  generalize K a z ^ r = q
  unfold K
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
