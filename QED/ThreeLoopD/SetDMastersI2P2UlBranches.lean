/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMarginal
import QED.ThreeLoopD.SetDMastersI2P1FWS

/-!
# Branch decomposition of the mixed moment

Separate the regions (q<u(1-u)) and (u(1-u)<q) in the simplex marginal.
The high weights are polynomials in the single logarithm
`-log (1 - 1 / ρ)`, with `ρ = q / (u * (1-u))`.
-/

public section

open Set Real MeasureTheory Filter

namespace QED.ThreeLoopD

/-- Angular logarithm in the scaled shifted-photon variable. -/
@[expose] noncomputable def i2P2Ul_rhoG (ρ : ℝ) : ℝ := -log (1-1/ρ)

theorem i2P2Ul_W_high {q u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hq : u*(1-u) < q) :
    let G := i2P2Ul_rhoG (q/(u*(1-u)))
    i2P2Ul_W0 q u = G/u ∧
    i2P2Ul_W1 q u = ((log q+2)*G-G^2/2)/u := by
  dsimp only
  have hk : 0 < u*(1-u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hq0 := hk.trans hq
  have hr := sub_pos.mpr hq
  have he : i2P2Ul_rhoG (q/(u*(1-u))) = log q-log (q-u*(1-u)) := by
    unfold i2P2Ul_rhoG
    rw [show 1-1/(q/(u*(1-u))) = (q-u*(1-u))/q by
      field_simp [hq0.ne', hk.ne']]
    rw [log_div hr.ne' hq0.ne']
    ring
  simp only [i2P2Ul_W0, i2P2Ul_W1, i2P2Ul_V, ite_eq_right hq.not_gt, he, true_and,
    i2P2Ul_fullPrim]
  congr 1
  ring

/-- Domain of the low photon branch at fixed shifted momentum. -/
@[expose] def i2P2Ul_lowSet (q : ℝ) : Set ℝ :=
  Ioo 0 1 ∩ {u | q < u*(1-u)}

/-- Domain of the high photon branch at fixed shifted momentum. -/
@[expose] def i2P2Ul_highSet (q : ℝ) : Set ℝ :=
  Ioo 0 1 ∩ {u | u*(1-u) < q}

theorem measurableSet_i2P2Ul_lowSet (q : ℝ) : MeasurableSet (i2P2Ul_lowSet q) :=
  measurableSet_Ioo.inter (measurableSet_lt measurable_const (by fun_prop))

theorem measurableSet_i2P2Ul_highSet (q : ℝ) : MeasurableSet (i2P2Ul_highSet q) :=
  measurableSet_Ioo.inter (measurableSet_lt (by fun_prop) measurable_const)

/-- Integrand of the two branches before the shifted momentum is integrated. -/
@[expose] noncomputable def i2P2Ul_branchIntegrand (q u : ℝ) : ℝ :=
  (log q*i2P2Ul_elM q+i2P2Ul_elN q)*i2P2Ul_W0 q u+i2P2Ul_elM q*i2P2Ul_W1 q u

@[expose] noncomputable def i2P2Ul_lowMarginal (q : ℝ) : ℝ :=
  (∫ u in i2P2Ul_lowSet q, i2P2Ul_branchIntegrand q u)/q

@[expose] noncomputable def i2P2Ul_highMarginal (q : ℝ) : ℝ :=
  (∫ u in i2P2Ul_highSet q, i2P2Ul_branchIntegrand q u)/q

theorem i2P2Ul_marginal_split {q : ℝ} (hq : 0 < q) :
    i2P2Ul_marginal q = i2P2Ul_lowMarginal q+i2P2Ul_highMarginal q := by
  let L := i2P2Ul_lowSet q
  let H := i2P2Ul_highSet q
  let f := i2P2Ul_branchIntegrand q
  have hi : IntegrableOn f (Ioo 0 1) :=
    integrableOn_i2P2Ul_W hq (log q*i2P2Ul_elM q+i2P2Ul_elN q) (i2P2Ul_elM q)
  have hd : Disjoint L H := by
    rw [disjoint_left]
    exact fun u h h' => (show q < u*(1-u) from h.2).not_gt h'.2
  have hU : L ∪ H ⊆ Ioo (0 : ℝ) 1 := fun _ h => h.elim And.left And.left
  have he : (∫ u in Ioo (0 : ℝ) 1, f u) = ∫ u in L ∪ H, f u := by
    rw [← integral_indicator measurableSet_Ioo,
      ← integral_indicator ((measurableSet_i2P2Ul_lowSet q).union
        (measurableSet_i2P2Ul_highSet q))]
    apply integral_congr_ae
    filter_upwards [i2P1FWS_ae q] with u hu
    by_cases h : u ∈ Ioo (0 : ℝ) 1
    · have h' : u ∈ i2P2Ul_lowSet q ∪ i2P2Ul_highSet q := (lt_or_gt_of_ne hu).elim
        (fun hh => Or.inl ⟨h,hh⟩) (fun hh => Or.inr ⟨h,hh⟩)
      simp only [indicator_of_mem h, indicator_of_mem h']
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hh => h (hU hh))]
  change (∫ u in Ioo (0 : ℝ) 1, f u)/q = (∫ u in L, f u)/q+(∫ u in H, f u)/q
  rw [he, setIntegral_union hd (measurableSet_i2P2Ul_highSet q)
    (hi.mono_set fun _ h => h.1) (hi.mono_set fun _ h => h.1), add_div]

end QED.ThreeLoopD
