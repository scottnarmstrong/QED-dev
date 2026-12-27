/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineResponse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A scale for uniform estimates on either argument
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

def factor (s : ℝ) := max 1 (√s)

theorem factor_one (s : ℝ) : 1 ≤ factor s := le_max_left _ _
theorem factor_root (s : ℝ) : √s ≤ factor s := le_max_right _ _
theorem factor_pos (s : ℝ) : 0 < factor s := zero_lt_one.trans_le (factor_one s)

structure Small (N : ℝ) (R : ℝ → ℝ) : Prop where
  sign : 0 ≤ N
  value : ∀ s, 0 < s → factor s * |R s| ≤ N
  slope : ∀ s, 0 < s → factor s * |s * deriv R s| ≤ N

theorem Small.weaken (h : Small N R) (e : N ≤ M) : Small M R :=
  ⟨h.sign.trans e,fun _ hs => (h.value _ hs).trans e,fun _ hs => (h.slope _ hs).trans e⟩

theorem Small.add (h : Small N R) (k : Small M S) (hr : Regular R) (hs : Regular S) :
    Small (N+M) (R+S) := by
  refine ⟨add_nonneg h.sign k.sign,fun t ht => ?_,fun t ht => ?_⟩
  · rw [Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (factor_pos t).le).trans ?_
    rw [mul_add]
    exact add_le_add (h.value _ ht) (k.value _ ht)
  rw [deriv_add (hr.smooth ht) (hs.smooth ht),mul_add]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (factor_pos t).le).trans ?_
  rw [mul_add]
  exact add_le_add (h.slope _ ht) (k.slope _ ht)

theorem Small.smul (h : Small N R) (hr : Regular R) (c : ℝ) : Small (|c| * N) (c • R) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.sign,fun s hs => ?_,fun s hs => ?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.value _ hs) (abs_nonneg _)
  have hd : deriv (c • R) s = c * deriv R s := ((hr.smooth hs).hasDerivAt.const_mul c).deriv
  rw [hd,mul_left_comm s,abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.slope _ hs) (abs_nonneg _)

theorem Small.sub (h : Small N R) (k : Small M S) (hr : Regular R) (hs : Regular S) :
    Small (N+M) (R-S) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_smul,sub_eq_add_neg] using
    h.add (k.smul hs (-1)) hr (hs.smul _)
end
end QED.ChainPilot.Twin.Line
end
