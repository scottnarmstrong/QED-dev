/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsTable
public import QED.FourLoop.SetThree.CounterStatement
public import QED.FourLoop.SetFour.LinkSplit

/-!
# The metric and the longitudinal rows of group III

The renormalized photon is the sum of its metric part `metricPhoton` and its longitudinal part
`longPhoton`. The rows of group III are divided in the same way:

* a graph with a marked photon, which carries one of the two parts;
* a graph in which the level of one counterterm is raised by one. The raised counterterm is a share
  of the dressed photon (`dressedLineShare`). It is divided into `longShares`, given by the number
  `longShare`, and the rest `metricShares`.

`longRows` is the longitudinal part of the amplitude of group III, over all 121 graphs of
`graphThree`. The metric part is divided into the 50 graphs without counterterm (`metricBare`) and
the 71 graphs with counterterms (`metricCounter`). **This file contains definitions only.** It does
not prove that the three amplitudes add up to `markedVertex`.
-/

@[expose] public section

open Complex
open QED.WickModel (Params)
open QED.OrderNine QED.ThreeLoop
open QED.ChainPilot.Mixed (Id light)
open QED.FourLoop.Link QED.FourLoop.Rows QED.FourLoop.Shares

namespace QED.FourLoop.SetThree

/-- The shares of the longitudinal part of the renormalized photon: at level `1` the same number
`longShare P / e⁴` for `d₁`, `d₂`, `d_m`, at level `2` this number times the counterterms of level
`0`. -/
noncomputable def longShares (P : Params) (D : Ct) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  let ζ := longShare P / P.e ^ 4
  ((ζ, ζ, ζ), (ζ * D.d₁ electron 0, ζ * D.d₂ electron 0, ζ * D.dm electron 0))

/-- **The rows over the graphs `S`** with the function `G` on the marked photon and the shares `τ`
in the raised counterterms. The graphs with a marked photon have the counterterms of level `1`
without the share of the dressed photon (`noLoopRemainder`). -/
noncomputable def groupRows (S : Finset (Fin 121))
    (G : Params → Ct → Momentum → Id → Id → ℂ)
    (τ : Params → Ct → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : Amplitude := fun P D p' p ε μ =>
  Matrix.of fun α β => (1 / I) * ∑ x ∈ S,
    (∑ k, (graphThree x).value { P with ε } (noLoopRemainder D (dressedLineShare P D).1)
        ((graphThree x).onPhoton { P with ε } k (G { P with ε } D)) p' p (α, β, μ) +
      ∑ i ∈ (graphThree x).ctSites, ((graphThree x).raise i).value { P with ε }
        (withLineShares D (τ P D).1 (τ P D).2) (fun _ => light { P with ε }) p' p (α, β, μ))

/-- The shares of the metric and of the longitudinal part add up to the shares of the photon. -/
theorem metricShares_eq (P : Params) (D : Ct) :
    metricShares P D = dressedLineShare P D - longShares P D := rfl

/-- The graphs without counterterm. -/
def bareGraphs : Finset (Fin 121) := Finset.univ.filter fun x => x.val < 50

theorem bareGraphs_union : Finset.univ = bareGraphs ∪ counterGraphs ∧
    Disjoint bareGraphs counterGraphs := by
  constructor <;> decide +kernel

/-- The metric rows of the 50 graphs without counterterm. -/
noncomputable def metricBare : Amplitude := fun P D p' p ε => metricRows bareGraphs P D ε p' p

/-- The metric rows of the 71 graphs with counterterms. -/
noncomputable def metricCounter : Amplitude :=
  fun P D p' p ε => metricRows counterGraphs P D ε p' p

/-- **The longitudinal part of the amplitude of group III.** -/
noncomputable def longRows : Amplitude := groupRows Finset.univ longPhoton longShares

end QED.FourLoop.SetThree

end
