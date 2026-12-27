/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.AssemblyProj
public import QED.FourLoop.SetThree.AssemblyBreit
public import QED.FourLoop.SetThree.AssemblyLaw
public import QED.FourLoop.SetThree.AssemblyWeight
public import QED.FourLoop.SetThree.AssemblySplit
import QED.LeptonProof.HMAssemblyAux

/-!
# The coefficient of group III from two statements about its graphs

**The theorems of this file about the coefficient are conditional.** The coefficient of group III,
`coefficientIII`, is derived from two statements at fixed regulators, which are hypotheses here:
* `CounterFormula X D`: the value of the metric rows of the 71 graphs with counterterms;
* `LongGamma X D`: at the pairs on the mass shell in a neighbourhood of the rest pair the limit of
  the longitudinal rows `longRows` exists, and its form factor `F₂` is `0`.

Both are proved in other files. The first is `counterFormula_of_levelTwo` (AssemblyCounter.lean)
with `levelTwo_of_long` (MetricShare.lean) and `longHalf` (LevelLongRest.lean); the second is
`longGamma` (GroupOpen.lean). The theorem without hypotheses is `isOrderNinePartsLimit_III` in
GroupTheorem.lean.

Proved are: the division of `markedVertex` into the metric rows and `longRows`
(`markedVertex_split`), the value of the 50 graphs without counterterm (`hasRestValue_bare`), the
covariance of the limit of `markedVertex` (`markedVertex_law`), and the passage from the vertex
function near the rest pair to the form factor (`tendsto_pauliAtCanonical_of_proj_eq`). The constant
`1 / 3072` in `regulatedIII` is a result of these computations (`rest_constant`).

* `longGamma_of_form`: the limit of the longitudinal rows exists near rest (`limit_longRows`), so
  for `LongGamma X D` it suffices to know that the limit has form factors `(c, 0)`.
* `restValue_marked`: the value of the amplitude `markedVertex` at fixed regulators.
* `isGroupIIICoefficient_of_rows`: the coefficient of group III.

The metric and the longitudinal rows are compared only near the rest pair. At the other pairs with
the same momentum transfer the covariance of the limit of `markedVertex` is used. Therefore the
hypotheses `MetricFormula` and `LongitudinalVanishes` of `isGroupIIICoefficient_of_formula`, which
are about all pairs with a small momentum transfer, are not needed.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.OneLoop (IsFormFactorPair formFactorProj₂)
open QED.DimReg.DilVal (orth)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof (CovFamily IsPairQ)
open QED.ChainProof.SetEFixed (VertexFun EntryLim)
open QED.ChainProof.SetECtNumLink (linkProj LinkDiff)
open QED.ChainProof.SetECrossDom (bareRho)
open QED.ThreeLoopE
open QED.GradedProof.X1D (pairY)
open QED.FourLoop.Rows (exists_shifts)

namespace QED.FourLoop.SetThree

variable {X : Params} {D : Ct}

/-! ### The longitudinal rows -/

/-- **The longitudinal rows contribute to `F₁` only.** A statement, proved as `longGamma` in
GroupOpen.lean: for all pairs of momenta `(p', p)` in a neighbourhood of the rest pair that are on
the mass shell with `q² > 0`, the limit `ε → 0⁺` of the longitudinal rows exists, and it has form
factors `(c, 0)`. The number `c` may depend on the pair. Nothing is said about pairs with a small
momentum transfer that are far from rest, and nothing about the derivatives of the limit. -/
def LongGamma (X : Params) (D : Ct) : Prop :=
  ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m), IsPairQ X.m x.1 x.2 → ∃ V, ∃ c : ℂ,
    Approaches (longRows X D x.1 x.2) V ∧ IsFormFactorPair X.e X.m x.1 x.2 V (c, 0)

/-- **`LongGamma` from the form of the limit.** It is enough that near rest, at the pairs on the
mass shell with `q² > 0`, every limit of the longitudinal rows has form factors `(c, 0)`. The
existence of the limit is proved. -/
theorem longGamma_of_form (h : Physical X) (hd : lower X D)
    (hF : ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m), IsPairQ X.m x.1 x.2 →
      ∀ V, Approaches (longRows X D x.1 x.2) V →
        ∃ c : ℂ, IsFormFactorPair X.e X.m x.1 x.2 V (c, 0)) : LongGamma X D := by
  obtain ⟨b, hb⟩ := exists_shifts h QED.FourLoop.Rows.graphThree
  have hc : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (pairY x.1 x.2 : Ext) := by
    refine continuous_pi fun s => ?_
    fin_cases s
    · exact continuous_fst
    · exact continuous_snd
  have ht := hc.tendsto (restMomentum X.m, restMomentum X.m)
  filter_upwards [hF, (show Tendsto _ _ (𝓝 (rest X.m)) from ht).eventually
    (limit_longRows h hd hb).near] with x hx hl hp
  obtain ⟨c, hV⟩ := hx hp _ hl.2
  exact ⟨_, c, hl.2, hV⟩

/-! ### The value of the metric rows -/

/-- The integrals of the graphs without counterterm converge. -/
theorem integrableOn_bare (h : Physical X) (hd : lower X D) (f : Fin 10) (i : Fin 3) :
    IntegrableOn (fun a => (photonRegulator Finset.univ (lineWeight X i ∘ photonNames f) a : ℂ) *
      bareRho 4 f a) (orth (Fin 3)) := by
  choose V hV hL using fun j => (smooth_open (f := f) (j := j) h.hm (half_pos h.hγ)
    (A := fun c => .scalar (metricLine X D i c))
      fun c => PhotonFun.decays_scalar (fast_metricLine h D i c)).exists_linkDiff
  exact (bare_value h hd (familyValue f) i hL).1

/-- **The value of all metric rows of group III**, if the graphs with counterterms have the value
`CounterFormula`. -/
theorem hasRestValue_metric (h : Physical X) (hd : lower X D) (hC : CounterFormula X D) :
    HasRestValue X (fun ε p' p μ => metricRows bareGraphs X D ε p' p μ +
        metricRows counterGraphs X D ε p' p μ)
      (I * (4 * loopUnit X) * (loopUnit X : ℂ) ^ 3 / 48 *
        ((∑ i, ∫ a in orth (Fin 3), photonRegulator Finset.univ (lineWeight X i) a *
          densityIII a : ℝ) : ℂ)) := by
  rw [← sum_lineWeight h photonNames (integrableOn_bare h hd), mul_add]
  exact (hasRestValue_bare h hd).add_value hC

/-- The normalization of the observable turns the factor of the metric rows into `1 / 3072`. -/
theorem rest_constant (he : X.e ≠ 0) (x : ℂ) :
    256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * (4 * loopUnit X * (loopUnit X : ℂ) ^ 3 / 48 * x) =
      1 / 3072 * x := by
  have h1 : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [loopUnit]
  push_cast
  field_simp
  ring

/-! ### The form factor -/

/-- A vertex with form factors `(c, 0)` does not change the projection onto `F₂`. -/
theorem formFactorProj₂_sub (h : Physical X) {p' p : Momentum} (hs : IsPairQ X.m p' p)
    {U W : OrderNine.Vertex} {F : ℂ × ℂ} {c : ℂ} (hU : IsFormFactorPair X.e X.m p' p U F)
    (hW : IsFormFactorPair X.e X.m p' p W (c, 0)) :
    formFactorProj₂ X.e X.m p' p (U - W) = formFactorProj₂ X.e X.m p' p U := by
  have e {V : OrderNine.Vertex} {G : ℂ × ℂ} (hV : IsFormFactorPair X.e X.m p' p V G) :
      formFactorProj₂ X.e X.m p' p V = G.2 := by
    rw [QED.OneLoop.eq_formFactorProj_of_isFormFactorPair h.he h.hm.ne' hs.1 hs.2.1
      hs.2.2.2.2 hV]
  have h1 := QED.Lepton.Proof.HM.isFormFactorPair_add hU
    (QED.Lepton.Proof.HM.isFormFactorPair_smul (-1) hW)
  rw [neg_one_smul, ← sub_eq_add_neg] at h1
  rw [e h1, e hU]
  simp

theorem shell_isPairQ {m Q : ℝ} {p' p : Momentum} (h : shell m Q p' p) : IsPairQ m p' p :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **The limit of the Pauli form factor of group III** at fixed regulators, as the momentum
transfer tends to `0`. -/
theorem tendsto_marked (h : Physical X) (hd : lower X D) (hC : CounterFormula X D)
    (hL : LongGamma X D) :
    ∃ z : ℂ, 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * z = (regulatedIII X : ℂ) ∧
      Tendsto (CovFamily.pauliAtCanonical (Soft.relation markedVertex X D) X.e X.m) (𝓝[>] 0)
        (𝓝 z) := by
  obtain ⟨V, hV, hlim, hval⟩ := hasRestValue_metric h hd hC
  have law := markedVertex_law h hd
  refine ⟨(X.e : ℂ)⁻¹ * linkProj X.m V, ?_, tendsto_pauliAtCanonical_of_proj_eq law.cov hV ?_⟩
  · have hz : (X.e : ℂ)⁻¹ * linkProj X.m V = 4 * loopUnit X * (loopUnit X : ℂ) ^ 3 / 48 *
        ((∑ i, ∫ a in orth (Fin 3), photonRegulator Finset.univ (lineWeight X i) a *
          densityIII a : ℝ) : ℂ) := by
      refine mul_left_cancel₀ I_ne_zero ?_
      rw [← mul_assoc, hval]
      ring
    rw [hz, rest_constant h.he, regulatedIII, constantIII]
    push_cast
    rfl
  · have hsplit : ∀ᶠ x : (Fin 4 → ℝ) × (Fin 4 → ℝ) in 𝓝 (restMomentum X.m, restMomentum X.m),
        ∀ ε ∈ Set.Ioc (0 : ℝ) 1, markedVertex X D x.1 x.2 ε = metricBare X D x.1 x.2 ε +
          metricCounter X D x.1 x.2 ε + longRows X D x.1 x.2 ε := by
      have hc : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (pairY x.1 x.2 : Ext) := by
        refine continuous_pi fun s => ?_
        fin_cases s
        · exact continuous_fst
        · exact continuous_snd
      have ht := hc.tendsto (restMomentum X.m, restMomentum X.m)
      exact (show Tendsto _ _ (𝓝 (rest X.m)) from ht).eventually (Rows.markedVertex_split h hd)
    filter_upwards [hlim, hL, hsplit] with x hx hL hS hpair U hU
    obtain ⟨W, c, hW, hc⟩ := hL hpair
    have hsum : Approaches (markedVertex X D x.1 x.2) (V x.1 x.2 + W) := by
      intro μ i j
      refine ((hx μ i j).add (hW μ i j)).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
      rw [hS ε hε]
      rfl
    obtain ⟨F, hF, -⟩ := law.factors h.toRegulated hpair hU
    have e : V x.1 x.2 = U - W := by rw [Soft.unique hU hsum, add_sub_cancel_right]
    rw [e, formFactorProj₂_sub h hpair hF hc]

/-! ### The value at fixed regulators -/

/-- **The value of group III at fixed regulators**, from `CounterFormula` and `LongGamma`. -/
theorem restValue_marked (h : Physical X) (hC : ∀ D, lower X D → CounterFormula X D)
    (hL : ∀ D, lower X D → LongGamma X D) : RestValue markedVertex X (regulatedIII X) := by
  refine fun η hη => ⟨h.toRegulated.lower_exists, fun D hd => ?_⟩
  have law := markedVertex_law h hd
  obtain ⟨z, hz, ht⟩ := tendsto_marked h hd (hC D hd) (hL D hd)
  set N : ℂ := 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 with hNdef
  have hN : 0 < ‖N‖ := norm_pos_iff.2 (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _
    (ofReal_ne_zero.2 Real.pi_ne_zero))) (pow_ne_zero _ (ofReal_ne_zero.2 h.he)))
  obtain ⟨Q, hQ, hu⟩ := law.cov.uniform_of_tendsto X.e ht (η / ‖N‖) (div_pos hη hN)
  refine ⟨Q, hQ, fun p' p hs => ?_⟩
  have hp := shell_isPairQ hs
  refine ⟨law.cov.exists' _ _ hp, fun V hV => ⟨(law.factors h.toRegulated hp hV).exists, ?_⟩⟩
  intro F hF
  have hf : F.2 = formFactorProj₂ X.e X.m p' p V := by
    rw [QED.OneLoop.eq_formFactorProj_of_isFormFactorPair h.he h.hm.ne' hp.1 hp.2.1
      hp.2.2.2.2 hF]
  have hh := hu p' p hp hs.2.2.2.2.2 V hV
  change ‖observable X F - (regulatedIII X : ℂ)‖ < η
  rw [show observable X F = N * F.2 by rw [observable, hNdef, div_mul_eq_mul_div], ← hz, ← mul_sub,
    norm_mul, hf, mul_comm]
  exact (lt_div_iff₀ hN).mp hh

/-! ### The coefficient -/

/-- **The coefficient of group III from two statements.** If at all admissible regulators and for
all counterterms renormalized on shell
* the metric rows of the 71 graphs with counterterms have the value `CounterFormula`,
* the longitudinal rows contribute near rest to `F₁` only (`LongGamma`),

then group III contributes `coefficientIII` to the coefficient of `(α/π)⁴`. Both statements are
proved, see the head of this file. -/
theorem isGroupIIICoefficient_of_rows
    (hC : ∀ X D, Physical X → lower X D → CounterFormula X D)
    (hL : ∀ X D, Physical X → lower X D → LongGamma X D) :
    IsGroupIIICoefficient coefficientIII :=
  isGroupIIICoefficient_of_restValue fun X h =>
    restValue_marked h (fun D => hC X D h) fun D => hL X D h

end QED.FourLoop.SetThree

end
