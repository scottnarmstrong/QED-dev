module

public import QED.FourLoop.MuonTau.BlockLimit
public import QED.FourLoop.MuonTau.Links
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing all fermion regulator pairs with a single threshold on their masses. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology MeasureTheory

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton)
open ChainProof.SetCK (setCKQ)
open QFT.Corner (μ J inside)

variable {n : ℕ} {P₀ : Params} {mH : Fin n → ℝ}
  {P : ℕ → Params} {H : ℕ → Fin n → HeavyLepton}

/-- Paths of theories with no relation imposed between the diverging masses. -/
structure Path (P₀ : Params) (mH : Fin n → ℝ)
    (P : ℕ → Params) (H : ℕ → Fin n → HeavyLepton) : Prop where
  positive : 0 < P₀.m
  heavy : ∀ i, P₀.m < mH i
  light : Escapes (fun j => electron (P j)) P₀.m
  blocks : ∀ i, Escapes (fun j => H j i) (mH i)

theorem Path.pointwise (h : Path P₀ mH P H) (G : Family) {x : ℝ} (hx : x ∈ J) :
    Tendsto (fun j => G.pvDensity (P j) (H j) x) atTop
      (𝓝 (G.integrand (fun i => P₀.m / mH i) x)) := by
  let K := P₀.m ^ 2 * setCKQ x
  have hk : 0 ≤ K := mul_nonneg (sq_nonneg _) (momentum_nonneg hx)
  have hl := h.light.copies h.positive hk
  have hh (i) := (h.blocks i).copies (h.positive.trans (h.heavy i)) hk
  have hp := hl.1.add (tendsto_finsetSum Finset.univ fun i _ => (hh i).1)
  have hq := hl.2.add (tendsto_finsetSum Finset.univ fun i _ => (hh i).2)
  have hm (j) : (P j).m = P₀.m := h.light.fixed j
  obtain ⟨ep, eq⟩ := physical_copies h.positive mH h.heavy x
  simp only [Family.pvDensity, total, hm, Family.integrand, ← ep, ← eq]
  cases G
  · exact (hp.pow 3).const_mul _
  · exact (hp.const_mul _).mul hq
  · exact hq.const_mul _
  · exact (hp.pow 2).const_mul _

theorem block_sum_bound {a b : ℝ} {f : Fin n → ℝ}
    (ha : |a| ≤ 3 * b) (hf : ∀ i, |f i| ≤ 3 * b) :
    |a + ∑ i, f i| ≤ (3 * (n + 1 : ℝ)) * b := by
  refine (abs_add_le _ _).trans ((add_le_add ha ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hf i))).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem Path.dominated (h : Path P₀ mH P H) (G : Family) :
    ∀ᶠ j in atTop, ∀ᵐ x ∂μ, ‖G.pvDensity (P j) (H j) x‖ ≤
      (3 * (n + 1 : ℝ)) ^ G.degree * G.envelope x := by
  have hh := eventually_all.mpr fun i => (h.blocks i).bound h.positive (h.heavy i).le
  filter_upwards [h.light.bound h.positive le_rfl, hh] with j hl hu
  filter_upwards [inside] with x hx
  have hm : (P j).m = P₀.m := h.light.fixed j
  simp only [Family.pvDensity, total, hm]
  exact G.pv_bound hx (by positivity) (block_sum_bound (hl x hx).1 fun i => (hu i x hx).1)
    (block_sum_bound (hl x hx).2 fun i => (hu i x hx).2)

/-- Dominated convergence for the absolute error, together with integrability
of the actual signed density throughout the tail of the path. -/
theorem Path.close (h : Path P₀ mH P H) (G : Family) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, IntervalIntegrable (G.pvDensity (P j) (H j)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, |G.pvDensity (P j) (H j) x - G.integrand (fun i => P₀.m / mH i) x|) < ε := by
  let y := fun i => P₀.m / mH i
  let f := fun j => G.pvDensity (P j) (H j)
  have hi : Integrable (G.integrand y) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (G.integrable y fun i => by
      have hu := h.positive.trans (h.heavy i)
      rw [abs_of_pos (div_pos h.positive hu)]
      exact (div_le_one hu).mpr (h.heavy i).le)
  have hb := G.envelope_integrable.const_mul ((3 * (n + 1 : ℝ)) ^ G.degree)
  have hm (j) : AEStronglyMeasurable (f j) μ := (G.pv_measurable _ _).aestronglyMeasurable
  have ht : Tendsto (fun j => ∫ x, ‖f j x - G.integrand y x‖ ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun j x => ‖f j x - G.integrand y x‖) (f := fun _ => (0 : ℝ)) _
      (.of_forall fun j => ((hm j).sub hi.aestronglyMeasurable).norm) ?_ (hb.add hi.norm) ?_
    · filter_upwards [h.dominated G] with j hj
      filter_upwards [hj] with x hx
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add hx le_rfl)
    · filter_upwards [inside] with x hx
      simpa [f, y] using ((h.pointwise G hx).sub_const (G.integrand y x)).norm
  filter_upwards [h.dominated G, ht.eventually (gt_mem_nhds hε)] with j hj hlt
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hb.mono' (hm j) hj), ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact hlt

/-- A failure at every threshold would give a path of counterexamples by
choosing the j-th theory above j. This also covers the empty heavy vector. -/
theorem decouple (G : Family) : FermionLimit G := by
  intro n P₀ mH _ hm hh ε hε
  by_contra! bad
  choose P H hP using fun j : ℕ => bad (j : ℝ)
  have goes {v : ℕ → ℝ} (hv : ∀ j : ℕ, (j : ℝ) < v j) : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun j => (hv j).le) tendsto_natCast_atTop_atTop
  have fixed (j) := (hP j).2.1
  have mass (j) := (hP j).2.2.1
  have hf (j) := (hP j).2.2.2.1
  have ha (j) := (hP j).2.2.2.2.1
  have path : Path P₀ mH P H := by
    refine ⟨hm, hh, ⟨fixed, fun j => ?_, goes fun j => (ha j).1,
      goes fun j => (ha j).2.1⟩, fun i => ⟨fun j => mass j i, fun j => ?_,
        goes fun j => (ha j).2.2.1 i, goes fun j => (ha j).2.2.2 i⟩⟩
    · rw [← fixed j]
      exact (hf j).electron
    · rw [← mass j i]
      exact (hf j).pairs i
  obtain ⟨j, hi, ht⟩ := (path.close G hε).exists
  exact ht.not_ge ((hP j).2.2.2.2.2 hi)

end QED.FourLoop.MuonTau

end
