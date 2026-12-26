/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraPoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounds uniform over all required pole masses, including the two fixed samples
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

def admits (P : Params) (T : ℝ) := (4 * delta P)^2 ≤ P.m^2 * T
def small (P : Params) := (P.mγ/P.m)^2
def large (P : Params) := (P.Λ/P.m)^2

variable {T : ℝ} {q : ℂ}

theorem admits.pos (h : admits P T) (hp : Regulated P) : 0 < T := by
  have hd := (width hp).1
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (sq_nonneg _)

theorem fixed (hp : Regulated P) : admits P (small P) ∧ admits P (large P) := by
  have hm := hp.hm
  have h := width hp
  have he (u : ℝ) (hu : 8*delta P ≤ u) : admits P ((u/P.m)^2) := by
    rw [admits,div_pow,mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hm))]
    exact pow_le_pow_left₀ (by linarith [h.1]) (by linarith [h.1]) _
  exact ⟨he _ (le_min_iff.mp h.2.2).1,he _ (le_min_iff.mp h.2.2).2⟩

theorem spectral_mass (hp : Regulated P) {u : ℝ} (hu : u ∈ J) : admits P (mass u) := by
  obtain ⟨hd,hm,_⟩ := width hp
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ 4*delta P)
    (by linarith : 4*delta P ≤ P.m) 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) ((by norm_num : (1:ℝ) ≤ 4).trans (Same.Folded.supported hu)))

theorem clearance (hp : Regulated P) (ht : admits P T) (x : Vec) :
    -(T/2) ≤ height (scale P (turn (-delta P) x)) := by
  have he (v : ℂ) : height (v/(P.m:ℂ)^2) = height v/P.m^2 := by
    rw [← ofReal_pow,height,height,div_ofReal_re,div_ofReal_im]
    ring
  have h : Tube.transverse (zeta * x 0 + ((-delta P:ℝ):ℂ)) = -delta P := by
    simp [Tube.transverse,zeta]
  rw [scale,he,turn,diagonal,h,le_div_iff₀ (sq_pos_of_pos hp.hm)]
  unfold admits at ht
  linarith [sq_nonneg (delta P),sq3_nonneg (Fin.tail x),
    sq_nonneg (zeta * x 0 + ((-delta P:ℝ):ℂ)).im]

theorem no_pole (ht : 0 < T) (hh : -(T/2) ≤ height q) :
    q+(T:ℂ) ≠ 0 ∧ ‖pole q T‖ ≤ 7 := by
  have h : T ≤ 6 * ‖q+(T:ℂ)‖ := by
    have hg := Complex.re_le_norm (q+(T:ℂ))
    have hi := (neg_le_abs _).trans (abs_im_le_norm (q+(T:ℂ)))
    simp only [add_re,add_im,ofReal_re,ofReal_im,add_zero] at hg hi
    unfold height at hh
    linarith
  have hv : 0 < ‖q+(T:ℂ)‖ := by linarith
  refine ⟨norm_pos_iff.mp hv,?_⟩
  rw [pole,norm_div,div_le_iff₀ hv]
  have hh' := norm_sub_le (q+(T:ℂ)) (T:ℂ)
  rw [add_sub_cancel_right,norm_real,Real.norm_eq_abs,abs_of_pos ht] at hh'
  linarith
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
