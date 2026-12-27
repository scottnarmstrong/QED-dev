/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterStatement
public import QED.FourLoop.SetThree.RotateLowRead

/-!
# The two halves of the level-two share of group III: the statements

The level-`2` share is fixed by the first-order change of the 5 self-energy graphs `graphSelf` of
order `e⁴` and of the 11 vertex graphs `graphTwo` of order `e⁵`: each photon in turn is replaced by
the photon with one renormalized vacuum polarization, and each counterterm in turn is raised from
level `0` to level `1`. The photon is the sum of `metricPhoton` and `longPhoton`, and the
counterterm of level `1` is the sum of `metricLevel` and `longLevel`. So the change is the sum of
two parts.

* `change`: the first-order change of one graph for given insertions.
* `ShellReading`: the value and the slope of a self-energy at the mass shell, read from the
  momenta `(-z, 0, 0, 0)` with `z` near `-m`.
* `RestReading`: the charge of a vertex at zero momentum transfer, read at rest.
* `MetricHalf X D`, `LongHalf X D`: the readings of the two parts. **They are definitions of
  statements. Nothing in this file proves them.** They are proved as `metricHalf` in
  MetricShare.lean and as `longHalf` in LevelLongRest.lean.
* `ShellReading.add`, `RestReading.add`: readings add. This is proved.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot.Mixed (Id light)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.FourLoop.Rows QED.FourLoop.Link
open QED.FourLoop.Shares (withLineShares)

namespace QED.FourLoop.SetThree

/-! ### The first-order change of a graph -/

/-- The sum over the photons `k` of the graph with `G` on `k`, the regulated photon on the others
and the counterterms `E`, and over its counterterms of the graph with this counterterm raised by one
level, with the counterterms `U`. For self-energy graphs the momenta `p'`, `p` are equal and `μ` is
not used. -/
noncomputable def change (x : LineGraph) (P : Params) (E U : Ct) (G : Momentum → Id → Id → ℂ) :
    VertexFun := fun p' p μ => Matrix.of fun α β =>
  ∑ k, x.value P E (x.onPhoton P k G) p' p (α, β, μ) +
    ∑ j ∈ x.ctSites, (x.raise j).value P U (fun _ => light P) p' p (α, β, μ)

/-- The change of the self-energy of order `e⁴`. -/
noncomputable def selfChange (P : Params) (E U : Ct) (G : Momentum → Id → Id → ℂ) (p : Momentum) :
    Matrix Id Id ℂ := (1 / I) • ∑ i, change (graphSelf i) P E U G p p 0

/-- The change of the vertex of order `e⁵`. -/
noncomputable def vertexChange (P : Params) (E U : Ct) (G : Momentum → Id → Id → ℂ) : VertexFun :=
  fun p' p μ => (1 / I) • ∑ i, change (graphTwo i) P E U G p' p μ

/-- The counterterms with the metric part of the level-`1` share at level `1`. -/
noncomputable def metricLevel (X : Params) (D : Ct) : Ct :=
  withLineShares D (metricShares X D).1 0

/-- The counterterms with the longitudinal part of the level-`1` share at level `1`: it is
`longShare X / e⁴` for `d₁`, `d₂` and `d_m`. -/
noncomputable def longLevel (X : Params) (D : Ct) : Ct :=
  let z := longShare X / X.e ^ 4
  withLineShares D (z, z, z) 0

/-! ### Readings -/

/-- The limit `ε → 0⁺` of the self-energy `S ε` has the value `s` and the slope `a` at the mass
shell, as a function of the eigenvalue `z` of the slashed momentum near `z = -m`. -/
def ShellReading (m : ℝ) (S : ℝ → Momentum → Matrix Id Id ℂ) (s a : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, (∀ᶠ z in 𝓝 (-m), Tendsto (fun ε => shellPart (S ε) z) (𝓝[>] 0) (𝓝 (f z))) ∧
    f (-m) = s ∧ HasDerivAt f a (-m)

/-- The limit `ε → 0⁺` of the vertex `V ε` at rest and at zero momentum transfer has the charge `c`:
a vertex `c γ⁰` has the charge `c`. -/
def RestReading (m : ℝ) (V : ℝ → VertexFun) (c : ℂ) : Prop :=
  Tendsto (fun ε => ((1 + gamma 0) * V ε (restMomentum m) (restMomentum m) 0).trace / 4) (𝓝[>] 0)
    (𝓝 c)

theorem ShellReading.add {m : ℝ} {S T : ℝ → Momentum → Matrix Id Id ℂ} {s a s' a' : ℂ}
    (h : ShellReading m S s a) (h' : ShellReading m T s' a') :
    ShellReading m (fun ε p => S ε p + T ε p) (s + s') (a + a') := by
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨g, k1, k2, k3⟩ := h'
  refine ⟨fun z => f z + g z, ?_, by simp only [h2, k2], h3.add k3⟩
  filter_upwards [h1, k1] with z hf hg
  refine (hf.add hg).congr fun ε => ?_
  simp only [shellPart, mul_add, trace_add, add_div]

theorem RestReading.add {m : ℝ} {V W : ℝ → VertexFun} {c c' : ℂ} (h : RestReading m V c)
    (h' : RestReading m W c') :
    RestReading m (fun ε p' p μ => V ε p' p μ + W ε p' p μ) (c + c') := by
  refine (Tendsto.add h h').congr fun ε => ?_
  simp only [mul_add, trace_add, add_div]

/-- The readings of a counterterm: the self-energy `-(a p̸ + b m)` has the value `m (a - b)` and the
slope `-a`. -/
theorem ShellReading.tree (m : ℝ) (a b : ℂ) : ShellReading m
    (fun _ p => -(a • slash p + (b * m) • (1 : Matrix Id Id ℂ))) (m * (a - b)) (-a) := by
  refine ⟨fun z => -(a * z + b * m), .of_forall fun z => ?_, by push_cast; ring, ?_⟩
  · refine tendsto_const_nhds.congr' (.of_forall fun ε => ?_)
    refine Eq.symm ((shellPart_eq (m := m) (a := fun _ => -a) (b := fun _ => -b) ?_).trans ?_)
    · module
    · simp only [QED.GradedProof.GEx2.shellFun]
      ring
  · have h := (((hasDerivAt_id (-m)).ofReal_comp.const_mul a).add_const (b * m)).neg
    rw [ofReal_one, mul_one] at h
    exact h

/-- The reading of a counterterm of the vertex. -/
theorem RestReading.tree (m : ℝ) (c : ℂ) :
    RestReading m (fun _ _ _ μ => c • gamma μ) c := by
  refine tendsto_const_nhds.congr' (.of_forall fun ε => ?_)
  have h : ((1 + gamma 0) * (c • gamma 0)).trace = 4 * c := by
    simp [gamma, trace, Fin.sum_univ_four, Matrix.mul_apply, Matrix.one_apply]
    ring
  change c = ((1 + gamma 0) * (c • gamma 0)).trace / 4
  rw [h]
  ring

/-! ### The two halves -/

/-- **The readings of the metric part.** A statement, proved as `metricHalf` in MetricShare.lean.
The form is the two-loop constant with one plain photon and one photon with the weight
`metricWeight X`. -/
def MetricHalf (X : Params) (D : Ct) : Prop :=
  let a := 4 * (loopUnit X : ℂ) ^ 3 * chargeTwo (plainWeight X) (metricWeight X)
  let b := 4 * (loopUnit X : ℂ) ^ 3 * massTwo (plainWeight X) (metricWeight X)
  ShellReading X.m (fun ε => selfChange { X with ε := ε } D (metricLevel X D)
      (metricPhoton { X with ε := ε } D)) (X.m * b) a ∧
    RestReading X.m (fun ε => vertexChange { X with ε := ε } D (metricLevel X D)
      (metricPhoton { X with ε := ε } D)) (-(X.e * a))

/-- **The readings of the longitudinal part.** A statement, proved as `longHalf` in
LevelLongRest.lean. -/
def LongHalf (X : Params) (D : Ct) : Prop :=
  let a : ℂ := longShare X * onShellδ₂ X
  let b : ℂ := longShare X * ((onShellδm X : ℂ) - onShellδ₂ X)
  ShellReading X.m (fun ε => selfChange { X with ε := ε } D (longLevel X D)
      (longPhoton { X with ε := ε } D)) (X.m * b) a ∧
    RestReading X.m (fun ε => vertexChange { X with ε := ε } D (longLevel X D)
      (longPhoton { X with ε := ε } D)) (-(X.e * a))

end QED.FourLoop.SetThree

end
