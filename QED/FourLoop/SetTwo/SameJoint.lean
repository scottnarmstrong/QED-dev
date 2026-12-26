/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameMarked

/-!
# A joint bound in regulator masses for the marked-line model
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

namespace PV
variable (R : PV)

theorem uniform {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |R.marked a b - ∫ x, scalar x * dressing a b x ∂μ| ≤
      2 * (tailMass R.a + tailMass R.b) := by
  have h1 : Integrable (cost R.a) μ := (product_int le_rfl R.ha).abs
  have h2 : Integrable (cost R.b) μ := (product_int le_rfl R.hb).abs
  have ht : Integrable (fun x => cost R.a x + cost R.b x) μ := h1.add h2
  rw [marked,← integral_sub (dressed_int R.integrable_physical ha hab)
    (dressed_int scalar_formula.1 ha hab),← Real.norm_eq_abs,tailMass,tailMass,← integral_add h1 h2,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (ht.const_mul _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_)
  rw [← sub_mul]
  exact (absorb ha hab hx _).trans (R.remainder hx)

theorem joint {ε : ℝ} (he : 0 < ε) :
    ∃ K ≥ (1:ℝ), ∃ δ > (0:ℝ), ∃ B : ℝ, ∀ R : PV, K ≤ R.a → K ≤ R.b →
      ∀ a b : ℝ, 0 < a → a < δ → B < b →
        Integrable (fun x => R.physical x * dressing a b x) μ ∧ |R.marked a b - value| < ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp tail_zero).2 (ε/8) (by positivity))
  have hg := Metric.tendsto_nhds.mp (dressed_limit scalar_formula.1) _ (half_pos he)
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hg
  obtain ⟨δ,hδ,hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨B,hB⟩ := mem_atTop_sets.mp ht
  refine ⟨max 1 K,le_max_left _ _, min 1 δ,lt_min zero_lt_one hδ,max 1 B,
    fun R h₁ h₂ a b ha hδ' hB' => ?_⟩
  have hab := (lt_min_iff.mp hδ').1.trans (max_lt_iff.mp hB').1
  have hh : dist (∫ x, scalar x * dressing a b x ∂μ) (∫ x, scalar x ∂μ) < ε/2 :=
    hst (a:=(a,b)) ⟨hδs ⟨ha,(lt_min_iff.mp hδ').2⟩,hB _ (max_lt_iff.mp hB').2.le⟩
  rw [Real.dist_eq,show (∫ x, scalar x ∂μ) = value from scalar_formula.2] at hh
  refine ⟨dressed_int R.integrable_physical ha hab.le,
    (abs_sub_le _ (∫ x, scalar x * dressing a b x ∂μ) _).trans_lt ?_⟩
  linarith [R.uniform ha hab.le,hK R.a ((le_max_right _ _).trans h₁),
    hK R.b ((le_max_right _ _).trans h₂)]

end PV

end
end QED.ChainPilot.Same
end
