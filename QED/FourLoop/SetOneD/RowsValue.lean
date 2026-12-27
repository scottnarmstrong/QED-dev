/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.RowsTable

/-!
# The rows with vertex counterterms

A `gaugeCt` vertex is a multiple of the electron vertex, and this multiple is the same for all
flavours. So a row with `gaugeCt` vertices is a multiple of a graph without them (`strip_row`). For
the 12 rows with one such vertex on a two-loop graph these graphs are the three two-loop graphs,
each four times. The level-`1` counterterms are moved to level `0` (`lowered`). Together this
expresses the 53 rows at fixed `ε` (`rows_value`).
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof QED.GradedProof.VP2 QED.ChainProof.SetCPauli
open QED.OrderNine.VertexReduction QED.OrderNine.Campaign.Source
open QED.Numerical.Level
open QED.FourLoop.Shares
open QED.FourLoop.DressedLoop.PolarizationValue (loopGraph loopGraph_irreducible)
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop.QuenchedLoop.Rows

noncomputable section

variable {P : Params} {E : Ct} {k : Fin 4 → ℝ} {μ ν : Fin 4}

/-- **A row with `gaugeCt` vertices is a multiple of the graph without them.** -/
theorem strip_row {N : ℕ} {κ : Fin N → Wick.VertexKind} (hE : Common E 2) (hN : 0 < N)
    (r : Source.Entry 0 2 6 N) {R : Contraction 0 2 κ} (hR : IsOnePI R) (hs : r.sign = -1)
    (hg : ∀ t, erase r.grad t = 0)
    (h : Campaign.signature (toGK r.rep) 0 = Campaign.signature R 0) {v : List ℕ}
    (hv : labels r.grad = v) :
    lightRow P E k μ ν r =
      -(scalar P.e E electron v * val0 P (flavors P) E k μ ν R) := by
  have hi : IsOnePI (toGK r.rep) := (irreducible r.rep).mpr r.irreducible
  obtain ⟨π, hκ, rfl, h0⟩ := (Campaign.identifies hi hR).mp h
  have h₁ := contractionValue_relabelK P (flavors P) E π hκ hi 0
    (pOut := ![]) (pIn := ![]) (kIn := ![k,-k]) (by simp) ![] ![] ![μ,ν]
  rw [← h0] at h₁
  have h₂ := (reduction P (flavors P) E (pOut := ![]) (pIn := ![]) (kIn := ![k,-k]) ![] ![] ![μ,ν]
    r.irreducible (uniform hE (r.degree.trans_lt (by omega)) (flavors P)) (by simp)).1
  rw [show erase r.grad = 0 from funext hg, labels_product, hv,
    show (OrderNine.flavors P).openLine = electron from rfl] at h₂
  rw [lightRow, r.actual, hs, h₂, val0, h₁]
  change ((-1 : ℤ) : ℂ) * (scalar P.e E electron v * _) = _
  push_cast
  ring

/-- A row whose `fermionCt` has level `1`, at the lowered counterterms. -/
theorem line_one_row {N : ℕ} (r : Source.Entry 0 2 6 N) (hs : r.sign = -1)
    (hg : ∀ t, r.grad t = 1) :
    lightRow P (cleared E 2) k μ ν r = -val0 P (flavors P) (Shares.lowered P.e E) k μ ν r.rep :=
  loop_row r r.irreducible hs hg rfl P E k μ ν

/-- The three two-loop graphs. -/
def twoLoops (P : Params) (E : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  val0 P (flavors P) E k μ ν repVA + val0 P (flavors P) E k μ ν repVB +
    val0 P (flavors P) E k μ ν repVC

/-- The one-loop graph with one `fermionCt` on either line. -/
def lineLoops (P : Params) (E : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  val0 P (flavors P) E k μ ν itemP002.rep + val0 P (flavors P) E k μ ν itemP006.rep

theorem gauge_sum (hE : Common E 2) :
    (gaugeRows.map (lightRow P E k μ ν)).sum =
      -(4 * ((P.e ^ 2 * E.d₁ electron 0 : ℝ) : ℂ) * twoLoops P E k μ ν) := by
  simp only [gaugeRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [strip_row hE (by decide) itemP017 repVC_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP019 repVC_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP022 repVA_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP023 repVA_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP025 repVB_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP031 repVB_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP037 repVC_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP038 repVA_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP039 repVB_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP040 repVC_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP041 repVA_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP042 repVB_isOnePI rfl (by decide +kernel) (by decide +kernel)
      (v := [0]) (by decide +kernel)]
  simp only [scalar, VertexReduction.delta, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, twoLoops, Nat.zero_add, mul_one]
  ring

theorem gauge_gauge_sum (hE : Common E 2) :
    (gaugeGaugeRows.map (lightRow P E k μ ν)).sum =
      -(((P.e ^ 2 * E.d₁ electron 0 : ℝ) : ℂ) ^ 2 * val0 P (flavors P) E k μ ν loopGraph) := by
  simp only [gaugeGaugeRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [strip_row hE (by decide) itemP011 loopGraph_irreducible rfl (by decide +kernel)
    (by decide +kernel) (v := [0,0]) (by decide +kernel)]
  simp only [scalar, VertexReduction.delta, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Nat.zero_add, mul_one]
  ring

theorem gauge_one_sum (hE : Common E 2) :
    (gaugeOneRows.map (lightRow P E k μ ν)).sum =
      -(2 * ((P.e ^ 4 * E.d₁ electron 1 : ℝ) : ℂ) * val0 P (flavors P) E k μ ν loopGraph) := by
  simp only [gaugeOneRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [strip_row hE (by decide) itemP008 loopGraph_irreducible rfl (by decide +kernel)
      (by decide +kernel) (v := [1]) (by decide +kernel),
    strip_row hE (by decide) itemP012 loopGraph_irreducible rfl (by decide +kernel)
      (by decide +kernel) (v := [1]) (by decide +kernel)]
  simp only [scalar, VertexReduction.delta, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Nat.reduceAdd, Nat.reduceMul, mul_one]
  ring

theorem line_gauge_sum (hE : Common E 2) :
    (lineGaugeRows.map (lightRow P E k μ ν)).sum =
      -(2 * ((P.e ^ 2 * E.d₁ electron 0 : ℝ) : ℂ) * lineLoops P E k μ ν) := by
  simp only [lineGaugeRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [strip_row hE (by decide) itemP005 itemP006.irreducible rfl (by decide +kernel)
      (by decide +kernel) (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP007 itemP002.irreducible rfl (by decide +kernel)
      (by decide +kernel) (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP009 itemP002.irreducible rfl (by decide +kernel)
      (by decide +kernel) (v := [0]) (by decide +kernel),
    strip_row hE (by decide) itemP010 itemP006.irreducible rfl (by decide +kernel)
      (by decide +kernel) (v := [0]) (by decide +kernel)]
  simp only [scalar, VertexReduction.delta, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, lineLoops, Nat.zero_add, mul_one]
  ring

theorem line_one_sum : (lineOneRows.map (lightRow P (cleared E 2) k μ ν)).sum =
    -lineLoops P (Shares.lowered P.e E) k μ ν := by
  simp only [lineOneRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [line_one_row itemP002 rfl (by decide +kernel), line_one_row itemP006 rfl (by decide +kernel),
    lineLoops]
  ring

theorem photon_sum : (photonRows.map (lightRow P (cleared E 2) k μ ν)).sum = 0 := by
  simp only [photonRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [tree_row itemP064 ⟨0, by decide⟩ rfl, tree_row itemP063 ⟨0, by decide⟩ rfl]
  simp

/-- **The rows at fixed `ε`** without the level-`2` photon counterterm. The vertex counterterms are
collected in the coefficients of the smaller graphs. -/
theorem rows_value (hE : Common (cleared E 2) 2) :
    vacuumPolarizationSelPart P (flavors P) (cleared E 2) QuenchedSel 3 k μ ν =
      (1 / I) * ((bareRows.map (lightRow P (cleared E 2) k μ ν)).sum +
        ((lineRows.map (lightRow P (cleared E 2) k μ ν)).sum -
          4 * ((P.e ^ 2 * (cleared E 2).d₁ electron 0 : ℝ) : ℂ) *
            twoLoops P (cleared E 2) k μ ν) +
        ((lineLineRows.map (lightRow P (cleared E 2) k μ ν)).sum -
          2 * ((P.e ^ 2 * (cleared E 2).d₁ electron 0 : ℝ) : ℂ) *
            lineLoops P (cleared E 2) k μ ν -
          ((P.e ^ 2 * (cleared E 2).d₁ electron 0 : ℝ) : ℂ) ^ 2 *
            val0 P (flavors P) (cleared E 2) k μ ν loopGraph) -
        (lineLoops P (Shares.lowered P.e E) k μ ν +
          2 * ((P.e ^ 4 * (cleared E 2).d₁ electron 1 : ℝ) : ℂ) *
            val0 P (flavors P) (cleared E 2) k μ ν loopGraph)) := by
  have h := graded_formula Source.Pi.table (fun C _ => IsQuenchedPolarization C)
    Source.Pi.complete (fun π h C _ => quenched_relabel π h C) P (flavors P) (cleared E 2)
    ![] ![] ![k, -k] (by simp) ![] ![] ![μ,ν]
  refine (congrArg _ (h.trans (rows_sum (lightRow P (cleared E 2) k μ ν)))).trans ?_
  rw [gauge_sum hE, gauge_gauge_sum hE, gauge_one_sum hE, line_gauge_sum hE, line_one_sum,
    photon_sum]
  ring

end

end QED.FourLoop.QuenchedLoop.Rows

end
