/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventPower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The linear test obtained by sending the mass to infinity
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


theorem at_infty (z : ℂ) : Tendsto (fun b => K b z) atTop (𝓝 1) := by
  have ht : Tendsto (fun b : ℝ => (b:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hh := ((ht.const_mul z).add_const 1).inv₀ (by simp)
  rw [mul_zero,zero_add,inv_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  have he : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  dsimp [K]
  have ht' : z * (b:ℂ)⁻¹ + 1 = (z+b)/b := by field_simp
  rw [ht',inv_div]

theorem kill_var (hp : Regulated P) (hj : Vanishes P J) :
    Killed P J (fun z => z) := by
  let u (i : ℕ) := floorMass P + (i:ℝ)
  have hh (i : ℕ) : floorMass P ≤ u i := le_add_of_nonneg_right (Nat.cast_nonneg i)
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_left (by unfold floorMass; positivity)) tendsto_natCast_atTop_atTop
  refine kill_limit (U := fun i z => z * K (u i) z) (B := 4) hj.toRule
    ⟨⟨by norm_num,continuousOn_id,fun z hz => by linarith [norm_nonneg z]⟩,?_,?_⟩ analyticOnNhd_id
    (fun i => by simpa using times hp hj (hh i) 0)
  · refine .of_forall fun i => ⟨by norm_num,continuousOn_id.mul (cont hp (hh i)),fun z hz => ?_⟩
    rw [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left (bound hp (hh i) hz) (norm_nonneg z)]
  · intro z _
    simpa using (((at_infty z).comp ht).const_mul z)

theorem monomial (hp : Regulated P) (hj : Vanishes P J) (ha : floorMass P ≤ a)
    (r : ℕ) {j : ℕ} (hj' : j ≤ 1) :
    Killed P J (fun z => z^j * K a z ^ r) := by
  interval_cases j
  · simpa using power hp hj ha r
  · cases r with
    | zero => simpa using kill_var hp hj
    | succ r => simpa using times hp hj ha r
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
