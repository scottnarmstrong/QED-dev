/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.PowerWeight

/-!
# Regularity across a singular face without specializing the formula there
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}

variable {r : ℕ} {x : Point n} {f : Point n → ℂ} {C : ℝ}

theorem continuous_scale (k : ℕ) : Continuous (scale k : Point n → ℝ) := by
  unfold scale
  simpa only [Real.rpow_natCast,Pi.pow_apply] using
    (continuous_finsetSum (Finset.univ : Finset (Fin (n+1)))
      fun i _ => (continuous_simplexPoint i).pow k)

theorem continuous_product : Continuous (product : Point n → ℝ) :=
  continuous_finsetProd _ fun i _ => continuous_simplexPoint i

theorem positive_on {k : ℕ} (hx : x ∈ simplexSet n) : 0 < scale k x := by
  have hh := simplexPoint_mem_stdSimplex hx
  obtain ⟨i,hi⟩ : ∃ i, 0 < simplexPoint x i := by
    by_contra! ha
    have ht := Finset.sum_nonpos (s:=Finset.univ) fun i _ => ha i
    rw [hh.2] at ht
    exact one_pos.not_ge ht
  exact (Real.rpow_pos_of_pos hi _).trans_le (Finset.single_le_sum
    (f:=fun i => simplexPoint x i ^ (k:ℝ))
    (fun j _ => Real.rpow_nonneg (hh.1 j) _) (Finset.mem_univ i))

theorem barrier_at (r : ℕ) (C : ℝ) (hx : x ∈ simplexSet n) :
    ContinuousAt (barrier r C) x := by
  have hp := positive_on (k:=2*r) hx
  have hd := ((continuous_scale (2*r)).continuousAt (x:=x)).pow (n+1)
  exact (continuousAt_const.mul continuous_product.continuousAt.abs).div
    (hd.rpow_const (Or.inl (pow_pos hp _).ne')).abs
    (abs_pos.mpr (Real.rpow_pos_of_pos (pow_pos hp _) _).ne').ne'

theorem boundary (hx : x ∈ simplexSet n) (hn : x ∉ inside n) : product x = 0 := by
  change ¬ ∀ i, 0 < simplexPoint x i at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (le_antisymm hi ((simplexPoint_mem_stdSimplex hx).1 i))

theorem continuous_pull (hr : 0 < r) (h : Controlled r f) :
    Continuous (pull (2*r) f) := by
  obtain ⟨hf,C,hc,he⟩ := h
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ inside n
  · have hk : 0 < 2*r := by omega
    have hm := (derivative hk hx).continuousAt
    have hj : ContinuousAt (jac (2*r)) x :=
      (continuousAt_const.mul (continuous_product.continuousAt.pow _)).div
        ((continuous_scale _).continuousAt.pow _) (pow_pos (scale_pos _ hx) _).ne'
    have hv := hf.continuousAt (isOpen_inside.mem_nhds (maps (↑(2*r : ℕ)) hx))
    exact (hj.smul (hv.comp hm)).congr
      (isOpen_inside.eventually_mem hx |>.mono fun y hy => (pull_inside _ _ hy).symm)
  by_cases hs : x ∈ simplexSet n
  · rw [ContinuousAt,pull_outside _ _ hx]
    have h0 : barrier r C x = 0 := by rw [barrier,boundary hs hx];simp
    have ht := (barrier_at r C hs).tendsto
    rw [h0] at ht
    exact squeeze_zero_norm (estimate_pull hr hc he) ht
  · have h0 : ∀ᶠ y in 𝓝 x, pull (2*r) f y = 0 := by
      filter_upwards [(QED.Integration.Feynman.isClosed_simplexSet _).isOpen_compl.mem_nhds hs]
        with y hy using pull_outside _ _ (fun hh => hy (subset hh))
    exact (continuousAt_const (y:=(0:ℂ))).congr (h0.mono fun y hy => hy.symm)

end
end QFT.PowerSimplex
end
