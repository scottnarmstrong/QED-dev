/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sufficient invariant cut condition for a simultaneous contour gap
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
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
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec} {S : Finset (Fin N)}

theorem gap_of_ratio {m t : ℝ} {a : Row L} {q : Vec} {θ : Shift L}
    (hm : 0 < m) (ht : 0 < t) (hl : t < 1)
    (h : ∀ v, |offset a q θ v| ≤ t * energy m (reading a v + Fin.tail q)) :
    ∃ δ, Gap a q θ m δ := by
  let B := 2 + (1 + 2*‖Fin.tail q‖^2)/m^2
  have hB : 0 < B := by unfold B; positivity
  have hg : 0 < 1-t^2 := by nlinarith
  refine ⟨min 1 ((1-t^2)/B), lt_min zero_lt_one (div_pos hg hB), min_le_left _ _,fun v => ?_⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h v) 2
  rw [sq_abs,mul_pow,energy_sq] at hs
  have hb := spatial_cost (reading a v) (Fin.tail q) m hm
  calc
    _ ≤ ((1-t^2)/B) * (1 + ‖reading a v‖^2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ ((1-t^2)/B) * (B*(sq3 (reading a v + Fin.tail q)+m^2)) :=
      mul_le_mul_of_nonneg_left hb (div_pos hg hB).le
    _ ≤ _ := by rw [← mul_assoc,div_mul_cancel₀ _ hB.ne'];linarith only [hs]

theorem Below.clear (h : Below P C po pi q) (hp : Regulated P) (hc : External C)
    (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i) :
    ∃ θ, Clear P (OrderNine.flavors P) po pi q C θ := by
  obtain ⟨t,ht,hl,hf⟩ := compatible_spatial h hc hm
  let w (v : Spaces (n C)) (i : Line C) := t * energy (threshold P i) (spaceAt C po pi q v i)
  let b (_ : Spaces (n C)) (v : Fin N) := -externalMomentum C po pi q v 0
  have hw (i : Line C) : Continuous (fun v => w v i) :=
    continuous_const.mul ((continuous_energy _).comp (continuous_spaceAt C po pi q i))
  have h₀ (v : Spaces (n C)) : ∑ x, b v x = 0 := by
    simpa [b,Finset.sum_apply] using congrFun (total_mom hc hm) 0
  obtain ⟨f,hc',hk,hb⟩ := solve (b:=b) (w:=w) Line.ends Finset.univ hw
    (fun _ _ => mul_nonneg ht.le (energy_nonneg _ _)) (fun _ => continuous_const) h₀ hf
  obtain ⟨θ,hθ,he⟩ := realize hc hm hc' hb
  refine ⟨θ,hθ,fun i => ?_⟩
  obtain ⟨δ,hδ⟩ := gap_of_ratio (q:=extPart C po pi q i) (a:=coefficients C i)
    (θ:=θ) (threshold_pos hp i) ht hl (fun v => by rw [he];exact hk v i)
  exact ⟨_,δ,hδ,fun _ hM => threshold_le hp hM⟩

end
end QED.PowerCounting.Network
end
