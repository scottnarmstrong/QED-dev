/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.RowsTheorem
public import QED.FourLoop.SetOneC.PolarizationValueInsertion

/-!
# The one-loop graph with one mass insertion

The contour integral `massOne` is `e²` times the tensor `insertion` of the one-loop vacuum
polarization with a unit mass insertion, which is known in closed form from group I(c).
-/

@[expose] public section
open Filter Topology Complex
open QED.WickModel QED.Graded QED.OrderNine QED.PowerCounting
open QED.GradedProof.RPi4
open QED.GradedProof.VP2
open QED.ChainPilot.KS (Physical)
open QED.Numerical.Level QED.FourLoop.Shares
open QED.OrderNine.Campaign.Source
open QED.FourLoop.DressedLoop.PolarizationValue
open scoped QED.OrderNine.Campaign QED.TwoLoop.Enumeration

namespace QED.FourLoop.QuenchedLoop.Rows
noncomputable section

variable {P : Params} {k : Fin 4 → ℝ} {μ ν : Fin 4}

/-- The unit mass counterterm at level `1`. -/
def unitOne : Ct := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 1, fun _ => 0⟩

/-- The two one-loop graphs with a unit mass insertion at fixed `ε`. -/
theorem lineLoops_unit (P : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    lineLoops P (Shares.lowered P.e unitOne) k μ ν =
      markedLoops P (Shares.lowered P.e unitOne) k μ ν := by
  have a := line_one_row (P := P) (E := unitOne) (k := k) (μ := μ) (ν := ν) itemP002 rfl
    (by decide +kernel)
  have b := line_one_row (P := P) (E := unitOne) (k := k) (μ := μ) (ν := ν) itemP006 rfl
    (by decide +kernel)
  rw [loop_row itemP002 repF1_isOnePI rfl (by decide +kernel) (by decide +kernel)] at a
  rw [loop_row itemP006 repF0_isOnePI rfl (by decide +kernel) (by decide +kernel)] at b
  have hC : OrderNine.VertexReduction.Common (cleared unitOne 2) 2 := fun _ j _ => by
    simp [unitOne, cleared, replaceAt, Counterterms.withLevel]
  have c := gauge_one_sum (P := P) (k := k) (μ := μ) (ν := ν) hC
  have h0 : (cleared unitOne 2).d₁ electron 1 = 0 := by
    simp [unitOne, cleared, replaceAt, Counterterms.withLevel]
  simp only [gaugeOneRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0] at c
  rw [loop_row itemP008 repG0_isOnePI rfl (by decide +kernel) (by decide +kernel),
    loop_row itemP012 repG1_isOnePI rfl (by decide +kernel) (by decide +kernel)] at c
  simp only [mul_zero, ofReal_zero, zero_mul, neg_zero] at c
  rw [lineLoops, markedLoops]
  linear_combination a + b + c

/-- **The one-loop graph with one mass insertion in closed form.** -/
theorem massOne_eq (h : Regulated P) (hk : |k 0| < P.m) :
    massOne P k μ ν = ((P.e ^ 2 : ℝ) : ℂ) * insertion P k μ ν := by
  have hk' : -(4 * P.m ^ 2) < Minkowski.dot k k := by
    have h1 : (k 0) ^ 2 < P.m ^ 2 := sq_lt_sq' (abs_lt.mp hk).1 (abs_lt.mp hk).2
    rw [Minkowski.dot_eq]
    nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3), h.hm]
  have hm := h.hm
  have hg := DressedLoop.Flavour.mass_ge h
  have h1 := block_charge h
  have h2 := block_mass h
  set F := Shares.lowered P.e unitOne with hF
  have hd : ∀ f, F.d₁ f 0 = F.d₂ f 0 := fun f => rfl
  have hu : ∀ f, F.d₁ f 0 = F.d₁ (leptonRep f) 0 ∧ F.d₂ f 0 = F.d₂ (leptonRep f) 0 ∧
      F.dm f 0 = F.dm (leptonRep f) 0 := fun f => ⟨rfl, rfl, rfl⟩
  have hu' := fun f => (hu f).2
  have t0 := tendsto_gauge_add_d₂ P (flavors P) F leptonRep hm hg rep_idem h1 h2 hu hd hk' μ ν
  have t1 := tendsto_wCl_F0 P (flavors P) (ctδ F) leptonRep hm hg rep_idem h1 h2
    (hD_ctδ F leptonRep hu') hk' μ ν
  have t2 := tendsto_wCl_F1 P (flavors P) (ctδ F) leptonRep hm hg rep_idem h1 h2
    (hD_ctδ F leptonRep hu') hk' μ ν
  have hl := (wCl_F_eq_fLim (flavors P) leptonRep hm hg rep_idem h1 h2 P h.he F hu' hk' μ ν).trans
    (fLim_const h _ hk')
  have ht := t0.add (t1.add t2)
  rw [zero_add, hl] at ht
  have hU : Uniform (flavors P) F 3 := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have hs := line_loops_limit (μ := μ) (ν := ν) h hU (fun _ => ⟨rfl, rfl⟩) hk
  have he : (P.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.he
  have hc := tendsto_nhds_unique hs (ht.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eq.trans ?_ (lineLoops_unit { P with ε } k μ ν).symm
    change _ = val0 { P with ε } (flavors P) F k μ ν repG0 +
      val0 { P with ε } (flavors P) F k μ ν repG1 +
      val0 { P with ε } (flavors P) F k μ ν repF0 + val0 { P with ε } (flavors P) F k μ ν repF1
    rw [val0_F0_split P (flavors P) F leptonRep hm hg rep_idem h1 h2 hu hε k μ ν,
      val0_F1_split P (flavors P) F leptonRep hm hg rep_idem h1 h2 hu hε k μ ν]
    ring))
  simp only [lineShift, massShift, hF, Shares.lowered, unitOne, mul_zero, mul_one, sub_zero,
    ofReal_zero, zero_mul, neg_zero, zero_add] at hc
  refine mul_left_cancel₀ (pow_ne_zero 2 he) ?_
  push_cast at hc ⊢
  linear_combination hc

end
end QED.FourLoop.QuenchedLoop.Rows
end
