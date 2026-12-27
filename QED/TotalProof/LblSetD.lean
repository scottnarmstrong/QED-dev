/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.TotalProof.LeptonAssembly
public import QED.TotalProof.LblMaster
import QED.ChainProof.SetDDom
import QED.ChainProof.SetDIdentAinf
import QED.TotalProof.LblForm
import QED.TotalProof.LblRedMain
import QED.TotalProof.LblRemInt
import QED.TotalProof.LblEuclidAssembly
import QED.TotalProof.LeptonDScaling

/-!
# The 12-term integral at equal masses is the three-loop set (d)

* `lblLepton_eq_lblMaster_of_le_one`: the light-by-light term of a lepton of mass `1/y` is the
  12-term integral for every mass ratio `y ≤ 1`, not only for small ones;
* `lblMaster_one`: at equal masses the 12-term integral is the closed form of the three-loop
  set (d).
-/

public section

open MeasureTheory Set Filter Topology

namespace QED.TotalProof.Lbl

/-- The light-by-light term of a lepton that is not lighter than the electron is the 12-term
integral. -/
theorem lblLepton_eq_lblMaster_of_le_one {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    lblLepton y = lblMaster y := by
  refine lblLepton_eq_lblMaster_of_reg_at hy hy1 ?_ (integrableOn_lblMaster hy)
  have h1 : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ ∧ μ ≤ 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with r hr
  exact sdPauliFlavour_eq_reg lblEuclidForm traceForm certForm hy hr.1.1 (hr.1.2.trans hr.2)
    (integrableOn_lblMaster hy)

/-- **At equal masses the 12-term integral is the closed form of the three-loop set (d).** -/
theorem lblMaster_one : lblMaster 1 = ThreeLoop.a1SixSetD := by
  rw [← lblLepton_eq_lblMaster_of_le_one one_pos le_rfl,
    ← ChainProof.SetDModel.ainf_eq_a1SixSetD ChainProof.SetDModel.sdMerged_dominated one_pos]
  exact (LeptonD.Ainf_eq_ratio one_pos 1).symm

end QED.TotalProof.Lbl

end
