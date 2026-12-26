/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendFraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A valid contour for all connected irreducible graphs in a small transfer interval
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
variable {B : Contraction 1 na κ} {b : ℕ}

open Minkowski (dot)

theorem admissible (hp : Regulated P) (hc : IsOnePI B) (hn : N ≤ b) (hb : 0 < b)
    (po pi : Fin 1 → Vec) (q : Fin na → Vec) {t : ℝ}
    (ho : residual u (po 0) = t) (hi : residual u (pi 0) = t)
    (hq : ∀ j, residual u (q j) = 0) (hu : 0 < 1 - sq3 u)
    (ht : t^2 < (1-sq3 u) * (P.m^2 + interval P b)) :
    ∃ w, Feasible P po pi q B u w := by
  obtain ⟨e⟩ := endpoints hc.1
  have hle : (N:ℝ)*fraction P b ≤ (b:ℝ)*fraction P b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (fraction_pos hp hb).le
  obtain ⟨f,hf⟩ := average hc e (fraction_pos hp hb) (hle.trans (fraction_le P hb))
  refine ⟨_, from_spin e po pi q u ho hi hq hf, ?_⟩
  rintro (i|i)
  · exact spin_slack hp hb hu ht (hf.charged i)
  · exact photon_slack hp hb hu ht ((hf.neutral i).trans hle)

/-- Includes q=0. No restriction on the individual boost of either external vector. -/
def Nearby (m Q : ℝ) (p' p : Vec) :=
  dot p' p' = -m^2 ∧ dot p p = -m^2 ∧ 0 < p' 0 ∧ 0 < p 0 ∧
    0 ≤ dot (p'-p) (p'-p) ∧ dot (p'-p) (p'-p) < Q

theorem Nearby.of_shell {m Q : ℝ} {p' p : Vec} (h : shell m Q p' p) : Nearby m Q p' p :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1.le,h.2.2.2.2.2⟩

theorem Nearby.same {m Q : ℝ} {p : Vec} (hq : 0 < Q) (h : dot p p = -m^2)
    (ht : 0 < p 0) : Nearby m Q p p := by
  exact ⟨h,h,ht,ht,by simp [Minkowski.dot],by simpa [Minkowski.dot]⟩

theorem small_transfer (hp : Regulated P) {A : Contraction 1 1 κ} (hc : IsOnePI A)
    (hn : N ≤ b) (hb : 0 < b) {p' p : Vec} (h : Nearby P.m (interval P b) p' p) :
    ∃ θ, Clear P (OrderNine.flavors P) (fun _ => p') (fun _ => p) (fun _ => p'-p) A θ := by
  obtain ⟨hp',hp₀,h₁,h₂,hq,ht⟩ := h
  obtain ⟨hu,ho,hz,he⟩ := common_time hp.hm hp₀ hp' (add_pos h₁ h₂) hq
  obtain ⟨_,hw⟩ := admissible hp hc hn hb (fun _ => p') (fun _ => p) (fun _ => p'-p)
    ho rfl (fun _ => hz) hu (he.trans_lt (mul_lt_mul_of_pos_left (by linarith) hu))
  exact hw.admits hp (.of_one hc (by decide)) (by simp)

theorem size_le (g : Grading κ) : N ≤ gradedOrder κ g := by
  have hi (i : Fin N) : 1 ≤ (κ i).order := by cases κ i <;> decide
  have h : N ≤ ∑ i, (κ i).order := by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  exact h.trans (Nat.le_add_right _ _)

end
end QED.PowerCounting
end
