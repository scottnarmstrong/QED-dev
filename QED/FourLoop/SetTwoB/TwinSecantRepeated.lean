/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantTerms
public import QED.FourLoop.SetTwoB.TwinSecantSlopes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A second one-sided expansion at the coincident upper spectral pole
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Contacts
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Ward.Host
open Nodes (Step Panel Gaps End triple left right center rate approx)
open Difference (Range recover recover_bend)
variable {h k l u v : ℝ}

theorem sample (H : ℝ → ℝ) (B k h : ℝ) :
    H (shift B k h) = H B + k*(h*B)*Probe.right H B -
      (k*(h*B))^2 * Probe.bend H B (shift B k h) := by
  rw [← shift_eq,sq,mul_assoc _ _ (Probe.bend _ _ _),recover_bend]
  linarith [recover H B (shift B k h)]

theorem diagonal (H : ℝ → ℝ) (hb : 0 < B) (hh : 0 < h) :
    exposure H (shift B 1 h) (shift B 2 h) (shift B 3 h) =
      (Probe.bend H B (shift B 1 h) - 8*Probe.bend H B (shift B 2 h) +
        9*Probe.bend H B (shift B 3 h))/2 := by
  have he {k : ℝ} (hk : k < 3) : shift B 3 h ≠ shift B k h := by
    apply sub_ne_zero.mp
    rw [shift_diff]
    exact (mul_pos (sub_pos.mpr hk) (mul_pos hh hb)).ne'
  rw [exposure,Probe.slope,Probe.slope,ite_eq_right (he (by norm_num)),
    ite_eq_right (he (by norm_num)),shift_diff,shift_diff,shift_diff,sample H B 1 h,
    sample H B 2 h,sample H B 3 h]
  norm_num
  field_simp
  ring

theorem triple_limit (hd : Smooth (Probe.slope H B) B) (hb : 0 < B) :
    Tendsto (fun h => exposure H (left B h) (right B h) (center B B h))
      (𝓝[>] 0) (𝓝 (Probe.bend H B B)) := by
  have v (k : ℝ) (hk : 0 < k) := hd.bend.comp (shift_right hb hk)
  have ht := (((v 1 zero_lt_one).sub ((v 2 (by norm_num)).const_mul 8)).add
    ((v 3 (by norm_num)).const_mul 9)).div_const 2
  rw [show (Probe.bend H B B-8*Probe.bend H B B+9*Probe.bend H B B)/2 =
    Probe.bend H B B by ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hl : left B h = shift B 1 h := by rw [left,shift,one_mul]
  have hc : center B B h = shift B 3 h := by
    rw [Nodes.center,rate,ite_eq_right (lt_irrefl _),shift]
  rw [hc,hl]
  exact (diagonal H hb hh).symm
end
end QED.ChainPilot.Twin.Line.Contacts
end
