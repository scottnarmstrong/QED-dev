/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryTransfer
public import QED.FourLoop.SetTwo.BalanceShares
public import QED.ChainProof.SetCRegBndShell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence of both one-mark shell integrals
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
open Donor (Slice)
variable {s : Slice}
open QED.ChainProof.SetCK

def cap (P : Params) := photonK P.mγ P.Λ / P.m^2 * π

theorem tail_bound (hp : Physical P) (ht : 1 ≤ T) :
    0 ≤ photonTail (Balance.single P T) 0 ∧ photonTail (Balance.single P T) 0 ≤ cap P := by
  have h := zero_lt_one.trans_le ht
  exact ⟨photonTail_nonneg hp.hγ hp.hΛ h hp.hm le_rfl,
    (photonTail_le hp.hγ hp.hΛ h hp.hm le_rfl).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (photonK_nonneg _ _)
        (sq_pos_of_pos hp.hm) (le_mul_of_one_le_left (sq_nonneg _) ht)) Real.pi_pos.le)⟩

theorem shell_bound (hp : Physical P) (ht : 1 ≤ T) :
    ‖Balance.derivative P (Balance.single P T)‖ ≤ 8 ∧
      ‖seShellVal (Balance.single P T) P.m‖ ≤ 8 + (3/2)*cap P := by
  have hl : 8 / Real.sqrt T ≤ 8 :=
    div_le_self (by norm_num) (Real.one_le_sqrt.mpr ht)
  have ha := (norm_seShellSlope_add_tail_le hp.hm hp.hγ hp.hL.le ht).trans hl
  have hb := (norm_seShellVal_sub_tail_le hp.hm hp.hγ hp.hL.le
    (zero_lt_one.trans_le ht)).trans hl
  refine ⟨by simpa only [Balance.derivative,Balance.single,div_eq_inv_mul,mul_one] using ha,?_⟩
  obtain ⟨hh,hu⟩ := tail_bound hp ht
  have hw : ‖(3/2:ℝ)*photonTail (Balance.single P T) 0‖ ≤ (3/2)*cap P := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  have hz := add_le_add hb hw
  exact (norm_le_norm_sub_add _ _).trans hz

def slope (P : Params) (T : ℝ) := Balance.derivative P (Balance.single P T)
def valueShift (P : Params) (T : ℝ) := seShellVal (Balance.single P T) P.m
def massBand (P : Params) (f : ℝ → ℝ) (v : ℝ) := Photon.Distinct.density P v * f (mass v)

theorem shell_measurable (P : Params) : Measurable (slope P) ∧ Measurable (valueShift P) :=
  ⟨(measurable_seShellSlope P.m P.mγ P.Λ).add
    (((measurable_photonTail_vp P.m P.mγ P.Λ).comp (measurable_id.prodMk measurable_const)).div_const 2),
    measurable_seShellVal P.m P.mγ P.Λ⟩

theorem integrable (hp : Physical P) :
    Integrable (massBand P (slope P)) μ ∧ Integrable (massBand P (valueShift P)) μ := by
  have hr {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ T, 1 ≤ T → ‖f T‖ ≤ B) :
      Integrable (massBand P f) μ := by
    have hm : Measurable (fun v : ℝ => mass v) := by unfold mass; fun_prop
    have hi := Photon.Distinct.weight_int hp.toRegulated
    refine (hi.norm.mul_const B).mono' (hi.aestronglyMeasurable.mul
      (hf.comp hm).aestronglyMeasurable) ?_
    filter_upwards [inside] with v hv
    rw [massBand,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ ((by norm_num : (1:ℝ) ≤ 4).trans
      (Same.Folded.supported hv))) (norm_nonneg _)
  exact ⟨hr (shell_measurable P).1 (fun _ h => (shell_bound hp h).1),
    hr (shell_measurable P).2 (fun _ h => (shell_bound hp h).2)⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
