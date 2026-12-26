/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power counting without separate searches for line bases
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fifth {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (he : r*s^4 ≤ t) :
    t⁻¹ ≤ (r^5)⁻¹ + (s^5)⁻¹ := by
  rcases le_total r s with h|h
  · refine le_add_of_le_of_nonneg (inv_anti₀ (pow_pos hr _) ?_) (by positivity)
    refine le_trans ?_ he
    rw [show r^5 = r*r^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h _) hr.le
  · refine le_add_of_nonneg_of_le (by positivity) (inv_anti₀ (pow_pos hs _) ?_)
    refine le_trans ?_ he
    rw [show s^5 = s*s^4 by ring]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg hs.le _)

theorem dominate (hV : VerticesConnected C) (x : Fin (n C) → E)
    {e : Line C → ℕ} (he : Enough e) :
    ‖factorBound (coefficients C) e x‖ ≤
      major (spinRows C) x + ∑ c : Choice C, major (bothRows c) x := by
  obtain ⟨c,hc⟩ := reserve hV x he
  rw [factorBound,Finset.prod_inv_distrib,Real.norm_of_nonneg
    (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => pow_nonneg (nu_pos _).le _))]
  exact (fifth (product_pos _ _) (product_pos _ _) hc).trans
    (add_le_add le_rfl (Finset.single_le_sum (f:=fun c : Choice C => major (bothRows c) x)
      (fun _ _ => (major_pos _ _).le) (Finset.mem_univ c)))

theorem continuous_bound [FiniteDimensional ℝ E] {L : ℕ} {ι : Type} [Fintype ι] (r : ι → Row L) (e : ι → ℕ) :
    Continuous (factorBound (E:=E) r e) := by
  have hr (i : ι) : Continuous (fun x : Fin L → E => reading (r i) x) :=
    (continuous_apply i).comp (family E r).continuous_of_finiteDimensional
  exact continuous_finsetProd _ fun i _ =>
    ((continuous_const.add (hr i).norm).pow _).inv₀ fun x => (pow_pos (nu_pos _) _).ne'

theorem both (hc : External C) {e : Line C → ℕ} (he : Enough e) :
    Integrable (factorBound (E:=ℝ) (coefficients C) e) ∧
    Integrable (factorBound (E:=Fin 4 → ℝ) (coefficients C) e) := by
  constructor
  · exact ((energy (spin_span hc)).add (integrable_finsetSum _
      fun c _ => energy (both_span hc c))).mono' (continuous_bound _ _).aestronglyMeasurable
      (.of_forall fun x => dominate hc.connected x he)
  · exact ((euclidean (spin_span hc)).add (integrable_finsetSum _
      fun c _ => euclidean (both_span hc c))).mono' (continuous_bound _ _).aestronglyMeasurable
      (.of_forall fun x => dominate hc.connected x he)

end
end QED.PowerCounting
end
