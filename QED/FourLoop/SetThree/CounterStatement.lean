/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsTable
public import QED.FourLoop.SetThree.ShareLevels
public import QED.ChainProof.SetECtSmoothFermion
public import QED.ChainProof.SetECtProjGraph
public import QED.FourLoop.SetFour.LinkGain

/-!
# The values of the counterterm graphs of group III: the statements

Among the 121 open-line graphs `graphThree` of order `e⁷`, 71 contain an electron counterterm: 54
have two photons and one counterterm of level `0`, 5 have one photon and one counterterm of level
`1`, and 12 have one photon and two counterterms of level `0`. In group III one photon of a graph
has the renormalized vacuum polarization, or the level of one counterterm is raised by one and the
counterterm is a share.

This file contains statements only:
* `CounterFormula X D`: the metric part of the 71 graphs, with the marked photon and with the raised
  counterterms, has a limit `ε → 0⁺` near the rest pair, the limit is differentiable at the rest
  pair, and its soft Pauli projection is the integral of the counterterm density `ctDens 4` with the
  weight `metricWeight X` on each of the three photons in turn;
* `PairFormula`, `InnerFormula`, `DoubleFormula`: the same for the 54, the 5 and the 12 graphs with
  arbitrary counterterms, without a marked photon and with one.

**None of the four statements is proved here.** `CounterFormula` is proved as
`counterFormula_of_levelTwo` (AssemblyCounter.lean) with `levelTwo_of_long` (MetricShare.lean) and
`longHalf` (LevelLongRest.lean). The other three are proved, when the vertex and the kinetic
coefficient of `E` agree at the level in question, as `Rows.pairFormula`
(CounterVertexPairValue.lean), `Rows.innerFormula` and `Rows.doubleFormula`
(CounterVertexInner.lean). Proved in this file are the numbers of the graphs, that
`HasRestValue` contains the existence of the limit (`HasRestValue.smooth`), and that it determines
the value (`HasRestValue.unique`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open QED.WickModel QED.OrderNine QED.ThreeLoopE
open QED.ChainPilot.Mixed (Id Ends light)
open QED.ChainProof.SetEFixed (VertexFun EntryLim)
open QED.ChainProof.SetECtSmooth (SmoothVertex)
open QED.ChainProof.SetECtNumLink (linkProj LinkDiff axis)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.GradedProof.X1D (pairY)
open QED.DimReg.DilVal (orth)
open QED.FourLoop.Rows QED.FourLoop.Link
open QED.FourLoop.Shares (withLineShares)
open QED.ThreeLoop (noLoopRemainder)

namespace QED.FourLoop.SetThree

/-! ### The photon and the shares without their longitudinal parts -/

/-- The metric part of the photon with one renormalized vacuum polarization. -/
noncomputable def metricPhoton (P : Params) (D : Ct) (k : Momentum) (a b : Id) : ℂ :=
  light P k a b * gainC P D P.ε (Minkowski.dot k k)

/-- The shares `(s, σ)` of group III without the parts that come from the longitudinal part of the
photon. -/
noncomputable def metricShares (X : Params) (D : Ct) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  let τ := dressedLineShare X D
  let z := longShare X / X.e ^ 4
  (τ.1 - (z, z, z), τ.2 - (z * D.d₁ electron 0, z * D.d₂ electron 0, z * D.dm electron 0))

/-! ### Sums over the graphs -/

/-- The 71 graphs with a counterterm. -/
def counterGraphs : Finset (Fin 121) := Finset.univ.filter fun i => 50 ≤ i.val

/-- The 54 graphs with two photons and one counterterm of level `0`. -/
def pairGraphs : Finset (Fin 121) := Finset.univ.filter fun i => 50 ≤ i.val ∧ i.val < 104

/-- The 5 graphs with one photon and one counterterm of level `1`. -/
def innerGraphs : Finset (Fin 121) := Finset.univ.filter fun i => 104 ≤ i.val ∧ i.val < 109

/-- The 12 graphs with one photon and two counterterms of level `0`. -/
def doubleGraphs : Finset (Fin 121) := Finset.univ.filter fun i => 109 ≤ i.val

/-- The three kinds of graphs with a counterterm. The levels of the counterterms are listed from
the input to the output. -/
theorem counterGraphs_kinds :
    (counterGraphs = pairGraphs ∪ (innerGraphs ∪ doubleGraphs) ∧
      Disjoint pairGraphs (innerGraphs ∪ doubleGraphs) ∧ Disjoint innerGraphs doubleGraphs) ∧
    (pairGraphs.card = 54 ∧ innerGraphs.card = 5 ∧ doubleGraphs.card = 12) ∧
    (∀ i ∈ pairGraphs, (graphThree i).c = 2 ∧ (graphThree i).ctSites.card = 1) ∧
    (∀ i ∈ innerGraphs, (graphThree i).c = 1 ∧ (graphThree i).ctSites.card = 1 ∧
      ∀ j ∈ (graphThree i).ctSites, ((graphThree i).step j).level = 1) ∧
    (∀ i ∈ doubleGraphs, (graphThree i).c = 1 ∧ (graphThree i).ctSites.card = 2) ∧
    ∀ i ∈ pairGraphs ∪ doubleGraphs, ∀ j, ((graphThree i).step j).level = 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

variable (S : Finset (Fin 121)) (X : Params) (D E : Ct)

/-- The graphs `S` with the counterterms `E` and the regulated propagator on every photon. -/
noncomputable def plainRows (ε : ℝ) : VertexFun := fun p' p μ => Matrix.of fun α β =>
  (1 / I) * ∑ i ∈ S, (graphThree i).value { X with ε } E (fun _ => light { X with ε }) p' p
    (α, β, μ)

/-- The graphs `S` with the counterterms `E`, summed over the photons: the marked photon is
`metricPhoton`, with the photon counterterm of `D`, and the others are regulated propagators. -/
noncomputable def markedRows (ε : ℝ) : VertexFun := fun p' p μ => Matrix.of fun α β =>
  (1 / I) * ∑ i ∈ S, ∑ k, (graphThree i).value { X with ε } E
    ((graphThree i).onPhoton { X with ε } k (metricPhoton { X with ε } D)) p' p (α, β, μ)

/-- The graphs `S` with the counterterms `E`, summed over the counterterms: the level of one of them
is raised by one. All photons are regulated propagators. -/
noncomputable def raisedRows (ε : ℝ) : VertexFun := fun p' p μ => Matrix.of fun α β =>
  (1 / I) * ∑ i ∈ S, ∑ j ∈ (graphThree i).ctSites, ((graphThree i).raise j).value { X with ε } E
    (fun _ => light { X with ε }) p' p (α, β, μ)

/-- **The metric part of the rows of group III on the graphs `S`**: the rows with a marked photon
have the counterterms of `D` without the share `s`, those with a raised counterterm the shares
`metricShares`. -/
noncomputable def metricRows (ε : ℝ) : VertexFun := fun p' p μ =>
  markedRows S X D (noLoopRemainder D (dressedLineShare X D).1) ε p' p μ +
    raisedRows S X (withLineShares D (metricShares X D).1 (metricShares X D).2) ε p' p μ

/-! ### Values at the rest pair -/

variable {X}

/-- `Y ε` has a limit `V` as `ε → 0⁺` at all pairs of momenta near the rest pair, `V` is
differentiable at the rest pair, and `i e⁻¹` times the soft Pauli projection of `V` is `v`. The
factor `i` removes the factor `1 / i` of the amplitudes. -/
def HasRestValue (X : Params) (Y : ℝ → VertexFun) (v : ℂ) : Prop :=
  ∃ V : VertexFun, LinkDiff X.m V ∧
    (∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m), EntryLim Y x.1 x.2 (V x.1 x.2)) ∧
    I * (X.e : ℂ)⁻¹ * linkProj X.m V = v

namespace HasRestValue

variable {Y Z : ℝ → VertexFun} {v w : ℂ}

theorem smooth (h : HasRestValue X Y v) : SmoothVertex X.m Y := by
  obtain ⟨V, hV, hL, -⟩ := h
  have hd : DifferentiableAt ℝ (fun y : Fin 2 → Fin 4 → ℝ => (y 0, y 1))
      (pairY (restMomentum X.m) (restMomentum X.m)) := by fun_prop
  refine fun μ i j => ⟨fun y => V (y 0) (y 1) μ i j, ?_, ?_⟩
  · exact (hd.continuousAt.eventually hL).mono fun y hy => hy μ i j
  · exact DifferentiableAt.comp (g := fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => V x.1 x.2 μ i j)
      (f := fun y : Fin 2 → Fin 4 → ℝ => (y 0, y 1)) _ (hV μ i j) hd

/-- The value is determined by the function. -/
theorem unique (h : HasRestValue X Y v) (h' : HasRestValue X Y w) : v = w := by
  obtain ⟨V, -, hV, rfl⟩ := h
  obtain ⟨W, -, hW, rfl⟩ := h'
  have he : ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m), V x.1 x.2 = W x.1 x.2 := by
    filter_upwards [hV, hW] with x h1 h2 using h1.unique h2
  have h0 := he.self_of_nhds
  unfold linkProj
  simp only at h0 ⊢
  rw [h0]
  congr 3
  funext a μ
  congr 1
  ext i j
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : ContinuousAt (fun t : ℝ => (restMomentum X.m + (t / 2) • axis a,
      restMomentum X.m - (t / 2) • axis a)) 0 := by fun_prop
  have hz : (restMomentum X.m + ((0 : ℝ) / 2) • axis a,
      restMomentum X.m - ((0 : ℝ) / 2) • axis a) =
        (restMomentum X.m, restMomentum X.m) := by simp
  have hc' : Tendsto (fun t : ℝ => (restMomentum X.m + (t / 2) • axis a,
      restMomentum X.m - (t / 2) • axis a)) (𝓝 0)
        (𝓝 (restMomentum X.m, restMomentum X.m)) := by
    rw [← hz]; exact hc
  filter_upwards [hc'.eventually he] with t ht
  exact congrFun (congrFun (congrFun ht μ) i) j

end HasRestValue

/-! ### The formulas -/

/-- **The metric part of the 71 counterterm graphs.** A statement, proved as
`counterFormula_of_levelTwo` in AssemblyCounter.lean with `levelTwo_of_long` (MetricShare.lean) and
`longHalf` (LevelLongRest.lean). The factor `4 * loopUnit X` belongs to the photon with the vacuum
polarization. -/
def CounterFormula (X : Params) (D : Ct) : Prop :=
  HasRestValue X (metricRows counterGraphs X D)
    (I * (4 * loopUnit X) * (loopUnit X : ℂ) ^ 3 / 48 * ∑ i : Fin 3, ∫ a in orth (Fin 3),
      (photonRegulator Finset.univ (Function.update (fun _ => plainWeight X) i (metricWeight X)) a :
        ℂ) * ctDens 4 a)

/-- The coefficients of `pslash + m` and of the mass in an electron counterterm of level `l`, with
their power of `e`. -/
noncomputable def kineticPart (X : Params) (E : Ct) (l : ℕ) : ℝ :=
  X.e ^ (2 * (l + 1)) * E.d₂ electron l

@[inherit_doc kineticPart]
noncomputable def massPart (X : Params) (E : Ct) (l : ℕ) : ℝ :=
  X.e ^ (2 * (l + 1)) * (E.dm electron l - E.d₂ electron l)

/-- The 54 graphs with two photons, for the counterterms `E`. A statement, proved as
`Rows.pairFormula` in CounterVertexPairValue.lean when `E.d₁ electron 0 = E.d₂ electron 0`. The
densities are not symmetric in the two photons, so both assignments of the weights occur. -/
def PairFormula (X : Params) (D E : Ct) : Prop :=
  HasRestValue X (plainRows pairGraphs X E) (I * (loopUnit X : ℂ) ^ 2 / 48 *
      (kineticPart X E 0 * twoW (plainWeight X) (plainWeight X) (ctV0Two 4) +
        massPart X E 0 * twoW (plainWeight X) (plainWeight X) (ctV1Two 4))) ∧
    HasRestValue X (markedRows pairGraphs X D E)
      (I * (4 * loopUnit X) * (loopUnit X : ℂ) ^ 2 / 48 *
        (kineticPart X E 0 * (twoW (plainWeight X) (metricWeight X) (ctV0Two 4) +
            twoW (metricWeight X) (plainWeight X) (ctV0Two 4)) +
          massPart X E 0 * (twoW (plainWeight X) (metricWeight X) (ctV1Two 4) +
            twoW (metricWeight X) (plainWeight X) (ctV1Two 4))))

/-- The 5 graphs with one counterterm of level `1`, for the counterterms `E`. A statement, proved
as `Rows.innerFormula` in CounterVertexInner.lean when `E.d₁ electron 1 = E.d₂ electron 1`. -/
def InnerFormula (X : Params) (D E : Ct) : Prop :=
  HasRestValue X (plainRows innerGraphs X E) (I * loopUnit X / 48 *
      (kineticPart X E 1 * oneW (plainWeight X) (ctV0One 4) +
        massPart X E 1 * oneW (plainWeight X) (ctV1One 4))) ∧
    HasRestValue X (markedRows innerGraphs X D E) (I * (4 * loopUnit X) * loopUnit X / 48 *
      (kineticPart X E 1 * oneW (metricWeight X) (ctV0One 4) +
        massPart X E 1 * oneW (metricWeight X) (ctV1One 4)))

/-- The 12 graphs with two counterterms of level `0`, for the counterterms `E`. A statement, proved
as `Rows.doubleFormula` in CounterVertexInner.lean when `E.d₁ electron 0 = E.d₂ electron 0`. The
terms with the coefficient of `pslash + m` cancel. -/
def DoubleFormula (X : Params) (D E : Ct) : Prop :=
  HasRestValue X (plainRows doubleGraphs X E)
      (I * loopUnit X / 48 * ((massPart X E 0 : ℂ) ^ 2 * oneW (plainWeight X) (ctV2One 4))) ∧
    HasRestValue X (markedRows doubleGraphs X D E) (I * (4 * loopUnit X) * loopUnit X / 48 *
      ((massPart X E 0 : ℂ) ^ 2 * oneW (metricWeight X) (ctV2One 4)))

/-- **The part of the vertex graphs.** A statement, proved as `Rows.counterVertexFormula` in
CounterVertexAssembly.lean: the three formulas for all counterterms `E` whose vertex and kinetic
coefficients agree. The counterterms of `D` are used only in the marked photon. -/
def CounterVertexFormula (X : Params) (D : Ct) : Prop :=
  ∀ E : Ct, (E.d₁ electron 0 = E.d₂ electron 0 → PairFormula X D E ∧ DoubleFormula X D E) ∧
    (E.d₁ electron 1 = E.d₂ electron 1 → InnerFormula X D E)

end QED.FourLoop.SetThree

end
