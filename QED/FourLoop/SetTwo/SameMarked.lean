/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameEscape
public import QED.FourLoop.Statement.OrderNineBlocks

/-!
# Removing the three photon factors on the marked line of the scalar model
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

open QED.Chain.ChainB QED.TwoLoop.UnitVPLink

/-- The spectator photon has already been integrated into setCLambda.
Only the photon carrying both insertions retains masses here. -/
def dressing (a b x : ℝ) := (setCKQ x * photonD a b (setCKQ x))^3

theorem dressing_meas (a b : ℝ) : Measurable (dressing a b) := by
  unfold dressing
  have hm : Measurable setCKQ := measurable_photonVar
  exact (hm.mul ((measurable_photonD a b).comp hm)).pow_const _

theorem dressing_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ dressing a b x ∧ dressing a b x ≤ 1 := by
  obtain ⟨h0,h1⟩ := photonD_bounds ha hab (qnn hx)
  exact ⟨pow_nonneg h0 _,pow_le_one₀ h0 h1⟩

theorem dressing_limit (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun p : ℝ × ℝ => dressing p.1 p.2 x) (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
  simpa only [one_pow] using! (tendsto_mul_photonD (photonVar_pos hx)).pow 3

theorem absorb {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ Ioo (0:ℝ) 1) (w : ℝ) :
    ‖w * dressing a b x‖ ≤ ‖w‖ := by
  obtain ⟨h0,h1⟩ := dressing_bounds ha hab hx
  rw [norm_mul,Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_right (norm_nonneg _) h1

theorem dressed_int {f : ℝ → ℝ} (hi : Integrable f μ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun x => f x * dressing a b x) μ :=
  hi.norm.mono' (hi.aestronglyMeasurable.mul (dressing_meas a b).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx => absorb ha hab hx _)

theorem dressed_limit {f : ℝ → ℝ} (hi : Integrable f μ) :
    Tendsto (fun p : ℝ × ℝ => ∫ x, f x * dressing p.1 p.2 x ∂μ)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (.of_forall fun p =>
      hi.aestronglyMeasurable.mul (dressing_meas p.1 p.2).aestronglyMeasurable) ?_ hi.norm ?_
  · have h : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ p.2 := by
      have h1 : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
      filter_upwards [h1.prod_inl atTop,(eventually_ge_atTop (1:ℝ)).prod_inr (𝓝[>] (0:ℝ))]
        with p ha hb using ⟨ha.1,ha.2.le.trans hb⟩
    filter_upwards [h] with p hp
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => absorb hp.1 hp.2 hx _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa using (dressing_limit hx).const_mul (f x)

namespace PV
variable (R : PV)

def marked (a b : ℝ) := ∫ x, R.physical x * dressing a b x ∂μ

theorem marked_limit : Tendsto (fun p : ℝ × ℝ => R.marked p.1 p.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 R.full) :=
  R.full_eq.symm ▸ dressed_limit R.integrable_physical

end PV

end
end QED.ChainPilot.Same
end
