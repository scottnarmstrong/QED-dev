/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSharePoles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform integrable bounds through coincidence of the two spectral masses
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

theorem of_decay (hc : 0 ≤ C) (hm : Measurable S) (h : ∀ s, 0 ≤ s →
    0 < S s ∧ S s * (1+s^2) ≤ C ∧ 0 ≤ V s ∧ s * V s ≤ 3 ∧
      HasDerivAt S (-V s * S s) s) :
    Bound (3*C) S := by
  refine ⟨⟨by positivity,hm,?_⟩,fun s hs => (h s hs.le).2.2.2.2.differentiableAt,?_⟩
  · intro s hs
    obtain ⟨hp,hq,_⟩ := h s hs
    rw [Real.norm_of_nonneg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  intro s hs
  obtain ⟨hp,hq,hn,hv,hd⟩ := h s hs.le
  have hl : S s ≤ C := by nlinarith [mul_nonneg hp.le (sq_nonneg s)]
  rw [hd.deriv,neg_mul,mul_neg,norm_neg,← mul_assoc,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul hv hl hp.le (by norm_num)

def cost (A : ℝ) := A⁻¹ * A⁻¹ + 1

theorem two_cost (h : 0 < A) (ha : A ≤ a) (hb : A ≤ b) (hs : 0 ≤ s) :
    two a b s * (1+s^2) ≤ cost A := by
  have hp := one_pos (h.trans_le hb) hs
  have h₁ := mul_le_mul (one_le h ha hs) (one_le h hb hs) hp.le (by positivity)
  have h₂ := mul_le_mul (one_times (h.trans_le ha) hs) (one_times (h.trans_le hb) hs)
    (mul_nonneg hs hp.le) (by norm_num)
  unfold two cost
  linarith

theorem two_bound (h : 0 < A) (ha : A ≤ a) (hb : A ≤ b) :
    Bound (3*cost A) (two a b) := by
  refine of_decay (V:=fun s => one a s + one b s) (by unfold cost; positivity)
    (by unfold two one; fun_prop) fun s hs => ?_
  have hp := h.trans_le ha
  have hq := h.trans_le hb
  have hi := one_pos hp hs
  have hj := one_pos hq hs
  refine ⟨mul_pos hi hj,two_cost h ha hb hs,(add_pos hi hj).le,?_,two_deriv hp hq hs⟩
  linarith [one_times hp hs,one_times hq hs]

theorem three_bound (h : 0 < A) (ha : A ≤ a) (hb : A ≤ b) :
    Bound (3*(cost A*A⁻¹)) (three a b) := by
  refine of_decay (V:=fun s => one a s + one b s + one a s) (by unfold cost; positivity)
    (by unfold three two one; fun_prop) fun s hs => ?_
  have hp := h.trans_le ha
  have hq := h.trans_le hb
  have hi := one_pos hp hs
  have hj := one_pos hq hs
  refine ⟨mul_pos (mul_pos hi hj) hi,?_,(add_pos (add_pos hi hj) hi).le,?_,
    three_deriv hp hq hs⟩
  · rw [three,mul_right_comm]
    exact mul_le_mul (two_cost h ha hb hs) (one_le h ha hs) hi.le (by unfold cost; positivity)
  linarith [one_times hp hs,one_times hq hs]

theorem two_good (ha : 0 < a) (hb : 0 < b) : Good (two a b) :=
  ⟨_,two_bound (lt_min ha hb) (min_le_left ..) (min_le_right ..)⟩

theorem three_good (ha : 0 < a) (hb : 0 < b) : Good (three a b) :=
  ⟨_,three_bound (lt_min ha hb) (min_le_left ..) (min_le_right ..)⟩

theorem site_good (ha : 0 < A) (hx : 0 < X) : Good (site A X) :=
  (two_good ha hx).smul _
end
end QED.ChainPilot.Twin.Share
end
