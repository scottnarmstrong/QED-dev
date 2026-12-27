/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareCoincident
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two rational local difference quotients off the diagonal
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Share
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

open QED.ChainPilot.Marked.Coil.Panel.Ports
open Single (Envelope Varies)
open Ward.Host.Probe (contract right bend)
variable {S V : ℝ → ℝ} {K c : ℝ}

theorem quotient (R : ℝ → ℝ) (h : 0 < A) (ha : 0 < a) (hb : 0 < b) (he : b ≠ a) :
    (correction R (site A b) - correction R (site A a)) / (b-a) =
      correction R (two a b) := by
  rw [← sub (site_good h hb) (site_good h ha),div_eq_inv_mul,← scale
    ((site_good h hb).sub (site_good h ha))]
  refine same (fun s hs => ?_) _
  have h₀ := sub_ne_zero.mpr he
  have h₁ : 0 < s+a := by linarith
  have h₂ : 0 < s+b := by linarith
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,site_difference h ha hs,
    site_difference h hb hs,two,one]
  field_simp
  ring

theorem quotient_two (R : ℝ → ℝ) (ha : 0 < a) (hb : 0 < b) (he : b ≠ a) :
    (correction R (two a b) - correction R (two a a)) / (b-a) =
      -correction R (three a b) := by
  rw [← sub (two_good ha hb) (two_good ha ha),div_eq_inv_mul,← scale
    ((two_good ha hb).sub (two_good ha ha)),← neg_one_mul,← scale (three_good ha hb)]
  refine same (fun s hs => ?_) _
  have h₀ := sub_ne_zero.mpr he
  have h₁ : 0 < s+a := by linarith
  have h₂ : 0 < s+b := by linarith
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,three,two,one]
  field_simp
  ring

theorem dsite (R : ℝ → ℝ) (h : 0 < A) (ha : 0 < a) :
    HasDerivWithinAt (fun x => correction R (site A x))
      (correction R (two a a)) (Ioi a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show a ∉ Ioi a from lt_irrefl a),slope_fun_def_field]
  refine (two_lim R ha).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
  exact (quotient R h ha (ha.trans hb) hb.ne').symm

theorem dtwo (R : ℝ → ℝ) (ha : 0 < a) :
    HasDerivWithinAt (fun x => correction R (two a x))
      (-correction R (three a a)) (Ioi a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show a ∉ Ioi a from lt_irrefl a),slope_fun_def_field]
  refine (three_lim R ha).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
  exact (quotient_two R ha (ha.trans hb) hb.ne').symm
end
end QED.ChainPilot.Twin.Share
end
