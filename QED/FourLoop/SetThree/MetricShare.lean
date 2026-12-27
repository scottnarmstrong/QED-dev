/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.MetricGraph
public import QED.FourLoop.SetThree.ShareOne
public import QED.FourLoop.SetThree.ShareAssemble
public import QED.ChainProof.SetECtTotalMain
import all QED.ChainProof.SetECtTotalMain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The metric half of the level-two share of group III

`metricHalf`: for physical parameters and counterterms renormalized on shell, the first-order change
of the 5 self-energy graphs of order `e⁴` and of the 11 vertex graphs of order `e⁵` by the metric
part of the photon and of the level-`1` share has the readings `MetricHalf X D`.

The two-loop part comes from the graphs with two photons, with the weights `plainWeight X` and
`metricWeight X` in both orders. The products of one-loop integrals come from the graphs with one
photon and one counterterm, whose values are the on-shell constants of level `0` and the metric
part of `LevelOneFormula`.

`levelTwo_of_long`: together with `LongHalf X D` this gives `LevelTwoFormula X D`.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac QED.ThreeLoopE QED.ThreeLoopE.SetETrace
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id light)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.RepsIntBB (cv)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.ChainProof.SetECtProj
open QED.ThreeLoopD.SetDTrace
open QED.FourLoop.Rows QED.FourLoop.Rows.Step QED.FourLoop.Link
open QED.FourLoop.Shares (withLineShares)

namespace QED.FourLoop.SetThree

/-! ### Sums of readings -/

theorem ShellReading.sum {m : ℝ} {ι : Type*} (S : Finset ι)
    {T : ι → ℝ → Momentum → Matrix Id Id ℂ} {s a : ι → ℂ}
    (h : ∀ i ∈ S, ShellReading m (T i) (s i) (a i)) :
    ShellReading m (fun ε p => ∑ i ∈ S, T i ε p) (∑ i ∈ S, s i) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0, .of_forall fun z => by simp [shellPart], rfl, hasDerivAt_const _ _⟩
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ShellReading.smul {m : ℝ} {T : ℝ → Momentum → Matrix Id Id ℂ} {s a : ℂ} (z : ℂ)
    (h : ShellReading m T s a) : ShellReading m (fun ε p => z • T ε p) (z * s) (z * a) := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨fun t => z * f t, ?_, by simp only [h2], h3.const_mul z⟩
  filter_upwards [h1] with t ht
  refine (ht.const_mul z).congr fun ε => ?_
  simp only [shellPart, mul_smul_comm, trace_smul, smul_eq_mul]
  ring

theorem RestReading.sum {m : ℝ} {ι : Type*} (S : Finset ι) {V : ι → ℝ → VertexFun} {s : ι → ℂ}
    (h : ∀ i ∈ S, RestReading m (V i) (s i)) :
    RestReading m (fun ε p' p μ => ∑ i ∈ S, V i ε p' p μ) (∑ i ∈ S, s i) := by
  refine (tendsto_finsetSum S h).congr fun ε => ?_
  rw [Finset.mul_sum, trace_sum, Finset.sum_div]

theorem RestReading.smul {m : ℝ} {V : ℝ → VertexFun} {s : ℂ} (z : ℂ) (h : RestReading m V s) :
    RestReading m (fun ε p' p μ => z • V ε p' p μ) (z * s) := by
  refine (Tendsto.const_mul z h).congr fun ε => ?_
  rw [mul_smul_comm, trace_smul, smul_eq_mul]
  ring

theorem ShellReading.of_eq {m : ℝ} {S T : ℝ → Momentum → Matrix Id Id ℂ} {s a s' a' : ℂ}
    (h : ShellReading m T s a) (e : ∀ ε p, S ε p = T ε p) (hs : s' = s) (ha : a' = a) :
    ShellReading m S s' a' := by
  rw [show S = T from funext fun ε => funext (e ε), hs, ha]
  exact h

theorem RestReading.of_eq {m : ℝ} {V W : ℝ → VertexFun} {s s' : ℂ} (h : RestReading m W s)
    (e : ∀ ε p' p μ, V ε p' p μ = W ε p' p μ) (hs : s' = s) : RestReading m V s' := by
  rw [show V = W from funext fun ε => funext fun p' => funext fun p => funext (e ε p' p), hs]
  exact h

/-! ### The change of a graph by the metric part -/

variable {X : Params} {D : Ct}

/-- The metric change of a graph, with the photon functions of the theory. -/
private theorem change_eq (x : LineGraph) (E U : Ct) (ε : ℝ) (p' p : Momentum) (μ : Id) :
    change x { X with ε := ε } E U (metricPhoton { X with ε := ε } D) p' p μ =
      ∑ k, x.amp X E (fun i => .scalar (Function.update (fun _ => lightFun X) k (metricFun X D) i))
          ε p' p μ +
        ∑ j ∈ x.ctSites, (x.raise j).amp X U (fun _ => .scalar (lightFun X)) ε p' p μ := by
  ext s t
  simp only [change, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    refine (x.amp_eq X E _ ε (fun i q a b => ?_) p' p (s, t, μ)).symm
    rcases eq_or_ne i k with rfl | hi
    · simp only [LineGraph.onPhoton, Function.update_self, metric_tensor]
    · simp only [LineGraph.onPhoton, Function.update_of_ne hi, light_tensor]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact ((x.raise j).amp_eq X U _ ε (fun i q a b => light_tensor X ε q a b) p' p (s, t, μ)).symm

private theorem change_two {n : ℕ} {st : Fin (n + 1) → Rows.Step 2} {E U : Ct}
    (hs : (⟨n, 2, st⟩ : LineGraph).ctSites = ∅) (ε : ℝ) (p' p : Momentum) (μ : Id) :
    change ⟨n, 2, st⟩ { X with ε := ε } E U (metricPhoton { X with ε := ε } D) p' p μ =
      LineGraph.amp ⟨n, 2, st⟩ X E (fun i : Fin 2 =>
          .scalar ((![metricFun X D, lightFun X] : Fin 2 → ℝ → ℂ → ℂ) i)) ε p' p μ +
        LineGraph.amp ⟨n, 2, st⟩ X E (fun i : Fin 2 =>
          .scalar ((![lightFun X, metricFun X D] : Fin 2 → ℝ → ℂ → ℂ) i)) ε p' p μ := by
  rw [change_eq, hs, Finset.sum_empty, add_zero]
  refine (Fin.sum_univ_two _).trans ?_
  congr 1

private theorem change_one {n : ℕ} {st st' : Fin (n + 1) → Rows.Step 1} {E U : Ct}
    {j : Fin (n + 1)} (hs : (⟨n, 1, st⟩ : LineGraph).ctSites = {j})
    (hr : Function.update st j (st j).raise = st') (ε : ℝ) (p' p : Momentum) (μ : Id) :
    change ⟨n, 1, st⟩ { X with ε := ε } E U (metricPhoton { X with ε := ε } D) p' p μ =
      LineGraph.amp ⟨n, 1, st⟩ X E (fun _ => .scalar (metricFun X D)) ε p' p μ +
        LineGraph.amp ⟨n, 1, st'⟩ X U (fun _ => .scalar (lightFun X)) ε p' p μ := by
  rw [change_eq, hs, Finset.sum_singleton]
  refine congrArg₂ (· + ·) ((Fin.sum_univ_one _).trans ?_)
    (congrArg (fun y : LineGraph => y.amp X U (fun _ => .scalar (lightFun X)) ε p' p μ)
      (congrArg (LineGraph.mk n 1) hr))
  congr 1
  funext i
  rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
  exact congrArg PhotonFun.scalar (Function.update_self (0 : Fin 1) _ _)

/-! ### The constants -/

private noncomputable def qL (X : Params) : ℂ := (1 / I) * (1 / (X.m : ℂ) ^ 2)

private noncomputable def qM (X : Params) : ℂ := (1 / I) * (4 * loopUnit X / (X.m : ℂ) ^ 2)

private theorem inv_I : (1 / I : ℂ) = -I := by simp

private theorem eq_inv_I {a b : ℂ} (h : I * a = b) : a = 1 / I * b := by
  rw [← h, one_div, inv_mul_cancel_left₀ I_ne_zero]

private theorem I_four : I ^ 4 = 1 := I_pow_four

private theorem norm_eq (n : ℕ) : (Mixed.norm n : ℂ) = ((2 * (Real.pi : ℂ)) ^ (4 * n))⁻¹ := by
  rw [Mixed.norm]; push_cast; rfl

section Constants

variable (hm : (X.m : ℂ) ≠ 0)

include hm

private theorem unitC_metric : unitC X (fun _ : Fin 1 => qM X) =
    (X.m : ℂ) ^ 2 * loopUnit X / (16 * (Real.pi : ℂ) ^ 4) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [unitC, norm_eq, qM, inv_I, Fin.prod_univ_one]
  field_simp
  linear_combination (-(16 * (X.m : ℂ) ^ 4 * Real.pi ^ 4 * loopUnit X)) * I_sq

private theorem unitC_light : unitC X (fun _ : Fin 1 => qL X) =
    (X.m : ℂ) ^ 2 / (64 * (Real.pi : ℂ) ^ 4) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [unitC, norm_eq, qL, inv_I, Fin.prod_univ_one]
  field_simp
  linear_combination (-(64 * (X.m : ℂ) ^ 4 * Real.pi ^ 4)) * I_sq

private theorem unitC_two (q : Fin 2 → ℂ) (hq : q 0 * q 1 = qL X * qM X) : unitC X q =
    (X.m : ℂ) ^ 4 * loopUnit X / (256 * (Real.pi : ℂ) ^ 8) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [unitC, norm_eq, Fin.prod_univ_two, hq, qL, qM, inv_I]
  field_simp
  linear_combination (256 * (X.m : ℂ) ^ 8 * Real.pi ^ 8 * loopUnit X) * I_four

private theorem coef_self : (I * (X.e : ℂ)) ^ 4 * ((1 / I) * (X.m : ℂ)⁻¹) ^ 3 =
    I * ((X.e : ℂ) ^ 2) ^ 2 / (X.m : ℂ) ^ 3 := by
  rw [inv_I]
  field_simp
  linear_combination (-(X.e : ℂ) ^ 4) * (I_sq + I ^ 2 * I_four)

private theorem coef_vertex : (I * (X.e : ℂ)) ^ 5 * ((1 / I) * (X.m : ℂ)⁻¹) ^ 4 =
    I * (X.e * ((X.e : ℂ) ^ 2) ^ 2) / (X.m : ℂ) ^ 4 := by
  rw [inv_I]
  field_simp
  linear_combination ((X.e : ℂ) ^ 5 * (I ^ 4 + 1)) * I_four

private theorem coef_line : I * (X.e : ℂ) * (I * X.e) * (-I * X.m) *
    ((1 / I) * (X.m : ℂ)⁻¹) ^ 2 = -I * (X.e : ℂ) ^ 2 / X.m := by
  rw [inv_I]
  field_simp
  linear_combination (-(X.e : ℂ) ^ 2) * I_four

private theorem coef_pair (d : ℂ) : I * d * X.e * (I * X.e) * ((1 / I) * (X.m : ℂ)⁻¹) =
    I * d * (X.e : ℂ) ^ 2 / X.m := by
  rw [inv_I]
  field_simp
  linear_combination (-(d * (X.e : ℂ) ^ 2)) * I_sq

private theorem coef_ext (d : ℂ) : I * d * X.e * (I * X.e) * (I * X.e) *
    ((1 / I) * (X.m : ℂ)⁻¹) ^ 2 = I * d * (X.e * (X.e : ℂ) ^ 2) / (X.m : ℂ) ^ 2 := by
  rw [inv_I]
  field_simp
  linear_combination (d * (X.e : ℂ) ^ 3) * I_four

private theorem coef_line_ext : I * (X.e : ℂ) * (I * X.e) * (-I * X.m) * (I * X.e) *
    ((1 / I) * (X.m : ℂ)⁻¹) ^ 3 = -I * (X.e * (X.e : ℂ) ^ 2) / (X.m : ℂ) ^ 2 := by
  rw [inv_I]
  field_simp
  linear_combination ((X.e : ℂ) ^ 3) * (I_sq + I ^ 2 * I_four)

end Constants

/-! ### The counterterms -/

private theorem level_zero_values (h : Physical X) (hd : lower X D) :
    ((X.e ^ (2 * (0 + 1)) * D.d₁ electron 0 : ℝ) : ℂ) =
        -((loopUnit X : ℂ) * oneW (plainWeight X) (ctF₁ 4)) ∧
      ((X.e ^ (2 * (0 + 1)) * D.d₂ electron 0 : ℝ) : ℂ) =
        -((loopUnit X : ℂ) * oneW (plainWeight X) (ctF₁ 4)) ∧
      ((X.e ^ (2 * (0 + 1)) * D.dm electron 0 : ℝ) : ℂ) -
          ((X.e ^ (2 * (0 + 1)) * D.d₂ electron 0 : ℝ) : ℂ) =
        -((loopUnit X : ℂ) * oneW (plainWeight X) (ctS₁ 4)) := by
  obtain ⟨a1, a2, a3⟩ : X.e ^ 2 * D.d₁ electron 0 = onShellδ₂ X ∧
      X.e ^ 2 * D.d₂ electron 0 = onShellδ₂ X ∧ X.e ^ 2 * D.dm electron 0 = onShellδm X :=
    level_zero (P₀ := X) h.he h.h₁ h.h₂ h.hγ h.hΛ h.ht hd
  obtain ⟨b1, b2⟩ := onShell_forms h h.he
  rw [← b1, ← b2, ← a1]
  refine ⟨rfl, congrArg _ (a2.trans a1.symm), ?_⟩
  exact congrArg₂ (fun x y : ℝ => (x : ℂ) - y) a3 (a2.trans a1.symm)

private theorem level_one_values (h : Physical X) (hd : lower X D) :
    ((X.e ^ (2 * (1 + 1)) * (metricLevel X D).d₁ electron 1 : ℝ) : ℂ) =
        -(4 * (loopUnit X : ℂ) ^ 2 * oneW (metricWeight X) (ctF₁ 4)) ∧
      ((X.e ^ (2 * (1 + 1)) * (metricLevel X D).d₂ electron 1 : ℝ) : ℂ) =
        -(4 * (loopUnit X : ℂ) ^ 2 * oneW (metricWeight X) (ctF₁ 4)) ∧
      ((X.e ^ (2 * (1 + 1)) * (metricLevel X D).dm electron 1 : ℝ) : ℂ) -
          ((X.e ^ (2 * (1 + 1)) * (metricLevel X D).d₂ electron 1 : ℝ) : ℂ) =
        -(4 * (loopUnit X : ℂ) ^ 2 * oneW (metricWeight X) (ctS₁ 4)) := by
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  obtain ⟨s1, s2, s3⟩ := levelOneFormula h h.he hd
  have e1 : (metricLevel X D).d₁ electron 1 =
      (dressedLineShare X D).1.1 - longShare X / X.e ^ 4 := by
    simp [metricLevel, metricShares, withLineShares, Graded.Counterterms.withLevel]
  have e2 : (metricLevel X D).d₂ electron 1 =
      (dressedLineShare X D).1.2.1 - longShare X / X.e ^ 4 := by
    simp [metricLevel, metricShares, withLineShares, Graded.Counterterms.withLevel]
  have e3 : (metricLevel X D).dm electron 1 =
      (dressedLineShare X D).1.2.2 - longShare X / X.e ^ 4 := by
    simp [metricLevel, metricShares, withLineShares, Graded.Counterterms.withLevel]
  rw [e1, e2, e3, s1]
  push_cast at s2 s3 ⊢
  have h2 : (X.e : ℂ) ^ (2 * (1 + 1)) * ((dressedLineShare X D).1.2.1 - longShare X / X.e ^ 4) =
      -(4 * (loopUnit X : ℂ) ^ 2 * oneW (metricWeight X) (ctF₁ 4)) := by
    have : (X.e : ℂ) ^ (2 * (1 + 1)) * (longShare X / X.e ^ 4) = longShare X :=
      mul_div_cancel₀ _ (pow_ne_zero 4 he)
    linear_combination s2 - this
  refine ⟨h2, h2, ?_⟩
  linear_combination s3

/-! ### The metric half -/

section Sum

variable {M : Type*} [AddCommMonoid M] (f : LineGraph → M)

private theorem sum_graphSelf : ∑ i, f (graphSelf i) = ∑ s, f ⟨3, 2, selfWord s⟩ +
    (f ⟨2, 1, ![out 0, line 0, back 0]⟩ + (f ⟨1, 1, ![outCt 0 0, back 0]⟩ +
      f ⟨1, 1, ![out 0, backCt 0 0]⟩)) := by
  rw [Fin.sum_univ_five, Fin.sum_univ_two, add_assoc, add_assoc]
  rfl

private theorem sum_graphTwo : ∑ i, f (graphTwo i) = ∑ s, ∑ j, f ⟨4, 2, vertexWord s j⟩ +
    ((f ⟨3, 1, ![out 0, line 0, .ext, back 0]⟩ + f ⟨3, 1, ![out 0, .ext, line 0, back 0]⟩) +
      (f ⟨2, 1, ![outCt 0 0, .ext, back 0]⟩ + (f ⟨2, 1, ![out 0, extCt 0, back 0]⟩ +
        f ⟨2, 1, ![out 0, .ext, backCt 0 0]⟩))) := by
  have e : ∑ i, f (graphTwo i) = (twoList.map f).sum := (Fin.sum_univ_fun_getElem twoList f)
  rw [e]
  simp only [twoList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Fin.sum_univ_two, Fin.sum_univ_three]
  change f ⟨4, 2, vertexWord 0 2⟩ + (f ⟨4, 2, vertexWord 0 1⟩ + (f ⟨4, 2, vertexWord 0 0⟩ +
    (f ⟨4, 2, vertexWord 1 2⟩ + (f ⟨4, 2, vertexWord 1 1⟩ + (f ⟨4, 2, vertexWord 1 0⟩ + _))))) = _
  abel

end Sum

section Pieces

variable {c : ℝ} {Φ : ℝ → ℂ → ℂ} {q : ℂ} {w : ℝ → ℝ} {β : Fin 1 → ℝ}

private theorem amp_some (E : Ct) (n : ℕ) : amp X E (some n) =
    I * ((X.e ^ (2 * (n + 1)) * E.d₁ electron n : ℝ) : ℂ) * X.e := by
  rw [amp, ofReal_mul, mul_assoc]

variable (h : Physical X) (hu : Units X c Φ q w) (hc : (X.mγ / 2 / X.m) ^ 2 < c)
  (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct) (n : ℕ)

include h hu hc hβ

/-- The self-energy graph with one photon and a vertex counterterm `d₁` at one of its ends. -/
private theorem pair_shell {st : Fin 2 → Rows.Step 1}
    (hs : st = ![outCt n 0, back 0] ∨ st = ![out 0, backCt n 0])
    (hx : (⟨1, 1, st⟩ : LineGraph).Fit) :
    ShellReading X.m (fun ε p => LineGraph.amp ⟨1, 1, st⟩ X E (fun _ => .scalar Φ) ε p p 0)
      (unitC X (fun _ : Fin 1 => q) * (I * ((X.e ^ (2 * (n + 1)) * E.d₁ electron n : ℝ) : ℂ) *
        X.e * (I * X.e) * ((1 / I) * (X.m : ℂ)⁻¹) * (4 * (Real.pi : ℂ) ^ 2 *
          (-(1 * oneW w (ctS₁ 4)) + 0 * oneW w (ctS₁' 4)))))
      (unitC X (fun _ : Fin 1 => q) * (I * ((X.e ^ (2 * (n + 1)) * E.d₁ electron n : ℝ) : ℂ) *
        X.e * (I * X.e) * ((1 / I) * (X.m : ℂ)⁻¹) * (-(X.m : ℂ)⁻¹ * (4 * (Real.pi : ℂ) ^ 2 *
          (1 * oneW w (ctF₁ 4) - 0 * oneW w (ctF₁' 4)))))) := by
  refine one_shell h hu hc hβ E hx fun u k _ => ?_
  rw [one_smul, zero_smul, add_zero]
  rcases hs with rfl | rfl
  · have e := lineSum_pair X E (some n) none u k 0
    rw [amp_some] at e
    exact e
  · have e := lineSum_pair X E none (some n) u k 0
    rw [amp_some, mul_comm (amp X E none)] at e
    exact e

/-- The vertex graph with one photon and one vertex counterterm `d₁`. -/
private theorem ext_rest {st : Fin 3 → Rows.Step 1}
    (hs : st = ![outCt n 0, .ext, back 0] ∨ st = ![out 0, extCt n, back 0] ∨
      st = ![out 0, .ext, backCt n 0])
    (hx : (⟨2, 1, st⟩ : LineGraph).Fit) :
    RestReading X.m (LineGraph.amp ⟨2, 1, st⟩ X E fun _ => .scalar Φ)
      (unitC X (fun _ : Fin 1 => q) * (I * ((X.e ^ (2 * (n + 1)) * E.d₁ electron n : ℝ) : ℂ) *
        X.e * (I * X.e) * (I * X.e) * ((1 / I) * (X.m : ℂ)⁻¹) ^ 2 *
          (4 * (Real.pi : ℂ) ^ 2 * oneW w (ctF₁ 4)))) := by
  refine one_rest h hu hc hβ E hx fun k => ?_
  have e0 : amp X E none = I * X.e := rfl
  rcases hs with rfl | rfl | rfl
  · have e := lineSum_ext X E (some n) none none sdUnitRestMomentum k 0
    rw [amp_some, e0] at e
    exact e
  · have e := lineSum_ext X E none none (some n) sdUnitRestMomentum k 0
    rw [amp_some, e0, mul_comm (I * (X.e : ℂ) * (I * X.e)), ← mul_assoc] at e
    exact e
  · have e := lineSum_ext X E none (some n) none sdUnitRestMomentum k 0
    rw [amp_some, e0, mul_comm (I * (X.e : ℂ)) (I * _ * _)] at e
    exact e

end Pieces

/-- **The metric half of the level-two share.** -/
theorem metricHalf (h : Physical X) (hd : lower X D) : MetricHalf X D := by
  obtain ⟨c, hr, hc⟩ := exists_rate_gt h
  have hm : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hm.ne'
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hx : (X.e : ℂ) ^ 2 = 16 * (Real.pi : ℂ) ^ 2 * loopUnit X := by
    rw [loopUnit]
    push_cast
    field_simp
  have hx0 : (loopUnit X : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hx
    exact pow_ne_zero 2 he hx
  have uL : Units X c (lightFun X) (qL X) (plainWeight X) :=
    ⟨decays_light h, photonWeight_plain h hr, by simp [qL, h.hm.ne'], fun z hz =>
      lightFun_unit h hr hz⟩
  have uM : Units X c (metricFun X D) (qM X) (metricWeight X) :=
    ⟨decays_metric h D, photonWeight_metric h hr, by simp [qM, h.hm.ne', hx0], fun z hz =>
      metricFun_unit h h.he hd hr hz⟩
  have hc0 := uL.weight.pos
  have hs : 0 < X.mγ / 2 / X.m := div_pos (half_pos h.hγ) h.hm
  obtain ⟨β, hβ⟩ := LineGraph.exists_lowShift (n := 1) hs
  obtain ⟨γ, hγ⟩ := LineGraph.exists_lowShift (n := 2) hs
  have hl := lowContour_of hγ hc
  have uA : ∀ i, Units X c ((![metricFun X D, lightFun X] : Fin 2 → ℝ → ℂ → ℂ) i)
      ((![qM X, qL X] : Fin 2 → ℂ) i)
        ((![metricWeight X, plainWeight X] : Fin 2 → ℝ → ℝ) i) := Fin.forall_fin_two.2 ⟨uM, uL⟩
  have uB : ∀ i, Units X c ((![lightFun X, metricFun X D] : Fin 2 → ℝ → ℂ → ℂ) i)
      ((![qL X, qM X] : Fin 2 → ℂ) i)
        ((![plainWeight X, metricWeight X] : Fin 2 → ℝ → ℝ) i) := Fin.forall_fin_two.2 ⟨uL, uM⟩
  have cA := unitC_two hm (![qM X, qL X] : Fin 2 → ℂ) (mul_comm _ _)
  have cB := unitC_two hm (![qL X, qM X] : Fin 2 → ℂ) rfl
  obtain ⟨d1, d2, d3⟩ := level_zero_values h hd
  obtain ⟨l1, l2, l3⟩ := level_one_values h hd
  rw [d2, sub_eq_iff_eq_add] at d3
  rw [l2, sub_eq_iff_eq_add] at l3
  -- the two-loop integrals
  have sA : ∑ s, ∫ ℓ, selfKern ![metricWeight X, plainWeight X] γ s ℓ = _ :=
    (selfTwo_value uM.weight uL.weight hl).2
  have sB : ∑ s, ∫ ℓ, selfKern ![plainWeight X, metricWeight X] γ s ℓ = _ :=
    (selfTwo_value uL.weight uM.weight hl).2
  have kern (w : Fin 2 → ℝ → ℝ) (s : Fin 2) (ℓ : Fin 2 → Fin 4 → ℝ) :
      ∑ j, chargeKern w γ s j ℓ = (∑ j, seCtChg s j (shiftPt I γ ℓ 0) (shiftPt I γ ℓ 1)) *
        (lineFun (photonOf (w 0)) (shiftPt I γ ℓ 0) *
          lineFun (photonOf (w 1)) (shiftPt I γ ℓ 1)) := by
    simp only [chargeKern, Finset.sum_mul]
  have vA : ∑ s, ∫ ℓ, ∑ j, chargeKern ![metricWeight X, plainWeight X] γ s j ℓ =
      4 * (Real.pi : ℂ) ^ 4 * twoW (metricWeight X) (plainWeight X) (ctF₂ 4) := by
    simp only [kern]
    exact (chargeTwo_value uM.weight uL.weight hl).2
  have vB : ∑ s, ∫ ℓ, ∑ j, chargeKern ![plainWeight X, metricWeight X] γ s j ℓ =
      4 * (Real.pi : ℂ) ^ 4 * twoW (plainWeight X) (metricWeight X) (ctF₂ 4) := by
    simp only [kern]
    exact (chargeTwo_value uL.weight uM.weight hl).2
  constructor
  · -- the self-energy
    have r1 := ShellReading.sum Finset.univ fun s (_ : s ∈ Finset.univ) =>
      (two_shell h uA hc0 hc hγ D s).add (two_shell h uB hc0 hc hγ D s)
    have r2 := (one_shell h uM hc hβ D (st := ![out 0, line 0, back 0]) (by decide +kernel)
      fun u k hD => lineSum_line_eq D 0 u k hD).add
        (one_shell h uL hc hβ (metricLevel X D) (st := ![out 0, line 1, back 0])
          (by decide +kernel) fun u k hD => lineSum_line_eq (metricLevel X D) 1 u k hD)
    have r3 := (pair_shell h uM hc hβ D 0 (.inl rfl) (by decide +kernel)).add
      (pair_shell h uL hc hβ (metricLevel X D) 1 (.inl rfl) (by decide +kernel))
    have r4 := (pair_shell h uM hc hβ D 0 (.inr rfl) (by decide +kernel)).add
      (pair_shell h uL hc hβ (metricLevel X D) 1 (.inr rfl) (by decide +kernel))
    have r := (r1.add (r2.add (r3.add r4))).smul (1 / I)
    rw [Fin.sum_univ_two] at sA sB vA vB
    refine r.of_eq (fun ε p => ?_) ?_ ?_
    · rw [selfChange, sum_graphSelf fun x => change x { X with ε := ε } D (metricLevel X D)
        (metricPhoton { X with ε := ε } D) p p 0]
      simp only [change_two (X := X) (D := D) (show (⟨3, 2, selfWord _⟩ : LineGraph).ctSites = ∅
        from (by decide +kernel : ∀ s, (⟨3, 2, selfWord s⟩ : LineGraph).ctSites = ∅) _)]
      rw [change_one (X := X) (D := D) (j := 1) (st' := ![out 0, line 1, back 0])
          (by decide +kernel) (by decide +kernel),
        change_one (X := X) (D := D) (j := 0) (st' := ![outCt 1 0, back 0])
          (by decide +kernel) (by decide +kernel),
        change_one (X := X) (D := D) (j := 1) (st' := ![out 0, backCt 1 0])
          (by decide +kernel) (by decide +kernel)]
    · refine eq_inv_I ?_
      simp only [Fin.sum_univ_two, cA, cB, unitC_metric hm, unitC_light hm, coef_self hm,
        coef_line hm, coef_pair hm, d1, d2, d3, l1, l2, l3, hx, massTwo]
      linear_combination (norm := skip) (-(I * (X.m * (loopUnit X : ℂ) ^ 3 / Real.pi ^ 4))) *
        (sA + sB)
      field_simp
      ring
    · refine eq_inv_I ?_
      simp only [Fin.sum_univ_two, cA, cB, unitC_metric hm, unitC_light hm, coef_self hm,
        coef_line hm, coef_pair hm, d1, d2, d3, l1, l2, l3, hx, chargeTwo]
      linear_combination (norm := skip) (I * ((loopUnit X : ℂ) ^ 3 / Real.pi ^ 4)) * (vA + vB)
      field_simp
      ring
  · -- the vertex
    have t (w : Fin 2 → ℝ → ℝ) (hw : ∀ s j, Integrable (chargeKern w γ s j)) (s : Fin 2) :
        ∫ ℓ, ∑ j, chargeKern w γ s j ℓ = ∑ j, ∫ ℓ, chargeKern w γ s j ℓ :=
      integral_finsetSum _ fun j _ => hw s j
    have r1 := RestReading.sum Finset.univ fun s (_ : s ∈ Finset.univ) =>
      RestReading.sum Finset.univ fun j (_ : j ∈ Finset.univ) =>
        (two_rest h uA hc0 hc hγ D s j h.he).2.add (two_rest h uB hc0 hc hγ D s j h.he).2
    have r2 := (line_rest h uM hc hβ D 0 (by decide +kernel) (by decide +kernel)).add
      (line_rest h uL hc hβ (metricLevel X D) 1 (by decide +kernel) (by decide +kernel))
    have r3 := (ext_rest h uM hc hβ D 0 (.inl rfl) (by decide +kernel)).add
      (ext_rest h uL hc hβ (metricLevel X D) 1 (.inl rfl) (by decide +kernel))
    have r4 := (ext_rest h uM hc hβ D 0 (.inr (.inl rfl)) (by decide +kernel)).add
      (ext_rest h uL hc hβ (metricLevel X D) 1 (.inr (.inl rfl)) (by decide +kernel))
    have r5 := (ext_rest h uM hc hβ D 0 (.inr (.inr rfl)) (by decide +kernel)).add
      (ext_rest h uL hc hβ (metricLevel X D) 1 (.inr (.inr rfl)) (by decide +kernel))
    have r := (r1.add (r2.add (r3.add (r4.add r5)))).smul (1 / I)
    simp only [t _ fun s j => (two_rest h uA hc0 hc hγ D s j h.he).1] at vA
    simp only [t _ fun s j => (two_rest h uB hc0 hc hγ D s j h.he).1] at vB
    simp only [Fin.sum_univ_two, Fin.sum_univ_three] at vA vB
    refine r.of_eq (fun ε p' p μ => ?_) ?_
    · rw [vertexChange, sum_graphTwo fun x => change x { X with ε := ε } D (metricLevel X D)
        (metricPhoton { X with ε := ε } D) p' p μ]
      simp only [change_two (X := X) (D := D)
        (show (⟨4, 2, vertexWord _ _⟩ : LineGraph).ctSites = ∅ from
          (by decide +kernel : ∀ s j, (⟨4, 2, vertexWord s j⟩ : LineGraph).ctSites = ∅) _ _)]
      rw [change_one (X := X) (D := D) (j := 1) (st' := ![out 0, line 1, .ext, back 0])
          (by decide +kernel) (by decide +kernel),
        change_one (X := X) (D := D) (j := 2) (st' := ![out 0, .ext, line 1, back 0])
          (by decide +kernel) (by decide +kernel),
        change_one (X := X) (D := D) (j := 0) (st' := ![outCt 1 0, .ext, back 0])
          (by decide +kernel) (by decide +kernel),
        change_one (X := X) (D := D) (j := 1) (st' := ![out 0, extCt 1, back 0])
          (by decide +kernel) (by decide +kernel),
        change_one (X := X) (D := D) (j := 2) (st' := ![out 0, .ext, backCt 1 0])
          (by decide +kernel) (by decide +kernel),
        add_add_add_comm (LineGraph.amp ⟨3, 1, ![out 0, line 0, .ext, back 0]⟩ X D _ ε p' p μ)]
    · refine eq_inv_I ?_
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, cA, cB, unitC_metric hm, unitC_light hm,
        coef_vertex hm, coef_ext hm, coef_line_ext hm, d1, d2, d3, l1, l2, l3, hx, chargeTwo]
      linear_combination (norm := skip) (-(I * (X.e * (loopUnit X : ℂ) ^ 3 / Real.pi ^ 4))) *
        (vA + vB)
      field_simp
      ring

/-- **The level-two share of group III** follows from the longitudinal half alone. -/
theorem levelTwo_of_long (h : Physical X) (hd : lower X D) (hL : LongHalf X D) :
    LevelTwoFormula X D := levelTwo_of_halves h hd (metricHalf h hd) hL

end QED.FourLoop.SetThree

end
