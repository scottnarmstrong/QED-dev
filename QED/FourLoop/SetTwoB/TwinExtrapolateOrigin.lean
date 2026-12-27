/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolateLine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Identification and uniform size of the unshifted product in physical units
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Nodes.Taylor
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Share (one)
open Difference (Range)
variable {h : ℝ}

variable {f g : ℝ → ℝ} {d k u v w ε : ℝ}

open QED.ChainPilot.Marked.Coil.Panel
open Ports.Single.TraceLine
open SpectralLift.Damped.Ray (Ready)
open QED.OrderNine (Regulated)
open QED.ChainProof.SetCRegDisp (vpPhotonT)
open QED.TwoLoop.UnitVPLink (photonD)

theorem unshifted (hp : Regulated P) (r : Range (Photon.small P) (Photon.large P))
    (T : ℝ) (hs : 0 < s) :
    Share.weight P T s = product (Photon.small P) (Photon.large P) T 0 s := by
  rw [zero r T hs,Share.weight_eq hp T hs.le,vpPhotonT,photonD,
    one_div,one_div,one_pow,mul_one]
  unfold Photon.small Photon.large lo hi one
  ring

theorem ready_small (hf : Ready T R) (ht : 4 ≤ T) :
    Small (3*(1/√T)) R := by
  have ht' := hf.pos
  have hp : 0 < √T := by positivity
  have hq : √T ≤ T := by
    have hm : 2 ≤ √T := by rw [← root_four];exact sqrt_le_sqrt ht
    nlinarith [sq_sqrt ht'.le]
  have hl := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) hp hq
  refine ⟨by positivity,fun s hs => ?_,fun s hs => ?_⟩
  · unfold factor
    rcases le_total (√s) 1 with he|he
    · rw [max_eq_left he,one_mul]
      exact (hf.flat _ hs).1.trans (hl.trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
    have h := (le_div_iff₀ (by positivity)).mp (hf.mild.value s hs)
    rw [max_eq_right he,mul_comm]
    exact h.trans (by field_simp;norm_num)
  rw [abs_mul,abs_of_pos hs]
  unfold factor
  rcases le_total (√s) 1 with he|he
  · rw [max_eq_left he,one_mul]
    rw [← mul_div_assoc,mul_one]
    exact (hf.flat _ hs).2.trans (div_le_div_of_nonneg_left (by norm_num) hp hq)
  have h := (le_div_iff₀ (by positivity)).mp (hf.mild.slope s hs)
  rw [max_eq_right he,show √s*(s*|deriv R s|) = |deriv R s| * (s*√s) by ring]
  exact h.trans (by field_simp;norm_num)
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end
