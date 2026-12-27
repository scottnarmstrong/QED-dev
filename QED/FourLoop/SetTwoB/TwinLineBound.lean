/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineSplit
public import QED.FourLoop.SetTwoB.TwinLineTruncate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform estimate for an arbitrary positive spectator difference
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

theorem tiny_anchor (h : Small (1/4) R) (hr : Regular R) (ha : 0 < a) :
    |locus R 1 a| ≤ |Height.allowance|/2 := by
  rw [(response zero_lt_one ha).same (cut_eq R)]
  have ht := tiny h hr
  rcases le_total 1 a with hx|hx
  · have he := Height.long ht le_rfl zero_lt_one le_rfl hx
    rw [root_four] at he
    exact he.trans (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))
  have he := Height.long ht le_rfl ha hx le_rfl
  have hm : Regular (cut R) := ⟨ht.meas,ht.decay⟩
  rw [reverse hm zero_lt_one ha,abs_neg]
  rw [root_four] at he
  exact he.trans (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))

theorem bound (h : Small N R) (hr : Regular R) (ha : 0 < a) (hb : 0 < b) :
    |locus R a b| ≤ width * N := by
  have hm : Map (fun S => locus S a b) := response ha hb
  rcases h.sign.eq_or_lt with he|he
  · have hz : EqOn R ((0:ℝ) • R) (Ioi (0:ℝ)) := by
      intro x hx
      have ht := (le_mul_of_one_le_left (abs_nonneg _) (factor_one x)).trans
        ((h.value x hx).trans_eq he.symm)
      simp only [Pi.smul_apply,smul_eq_mul,zero_mul]
      exact abs_nonpos_iff.mp ht
    have hi : locus R a b = 0 :=
      (hm.same hz).trans ((hm.scale hr 0).trans (zero_mul _))
    simp [hi,← he]
  have hs : Small (1/4) ((4*N)⁻¹ • R) := by
    refine (h.smul hr _).weaken ?_
    rw [abs_of_pos (by positivity)]
    field_simp
    exact le_rfl
  have hu := hr.smul (4*N)⁻¹
  have hv := (abs_sub ..).trans
    (add_le_add (tiny_anchor hs hu hb) (tiny_anchor hs hu ha))
  rw [split hu zero_lt_one ha hb,add_halves,
    show locus _ a b = (4*N)⁻¹ * locus R a b from hm.scale hr _,abs_mul,
    abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)] at hv
  exact hv.trans_eq (by unfold width;ring)
end
end QED.ChainPilot.Twin.Line
end
