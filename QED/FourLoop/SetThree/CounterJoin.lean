/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterJoinRows
public import QED.FourLoop.SetThree.CounterJoinShare
public import QED.FourLoop.SetThree.CounterJoinWeight
import Mathlib.Tactic.LinearCombination

/-!
# The metric part of the counterterm graphs from its parts

`counterFormula` proves `CounterFormula X D`, the value of the metric part of the 71 counterterm
graphs of group III, from three statements that are hypotheses here: the values of the three kinds
of graphs for free counterterms (`CounterVertexFormula X D`) and the values of the two shares
(`LevelOneFormula X D`, `LevelTwoFormula X D`). These are proved as `Rows.counterVertexFormula`
(CounterVertexAssembly.lean), `levelOneFormula` (ShareOne.lean), and `levelTwo_of_long`
(MetricShare.lean) with `longHalf` (LevelLongRest.lean).

The rows are sums of rows of the three kinds (`CounterJoinRows`), the values at the rest pair add
(`HasRestValue.join`), the counterterms of the rows are known (`CounterJoinShare`), and the integral
of the counterterm density with three weights is a polynomial in the integrals of its factors
(`CounterJoinWeight`). The remaining identity of polynomials is checked by `linear_combination`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open QED.WickModel QED.OrderNine QED.ThreeLoopE
open QED.ChainProof.SetEFixed (VertexFun EntryLim)
open QED.ChainProof.SetECtNumLink (linkProj LinkDiff axis)
open QED.ChainProof.SetECtProj (seLin linkProj_eq_seLin ProjIx)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth)
open QED.FourLoop.Rows
open QED.FourLoop.Shares (withLineShares)
open QED.ThreeLoop (noLoopRemainder)

namespace QED.FourLoop.SetThree

/-! ### Values at the rest pair are linear -/

/-- The projection of a combination of two differentiable vertex functions. -/
theorem linkProj_comb {m : ℝ} {V W : VertexFun} (hV : LinkDiff m V) (hW : LinkDiff m W) (z : ℂ) :
    linkProj m (fun p' p μ => V p' p μ + z • W p' p μ) = linkProj m V + z * linkProj m W := by
  let P := restMomentum m
  let jet : VertexFun → ProjIx → ℂ := fun A => Sum.elim (fun k => A P P k.1 k.2.1 k.2.2) fun k =>
    (m : ℂ) * deriv (fun t : ℝ => A (P + (t / 2) • axis k.1) (P - (t / 2) • axis k.1) k.2.1
      k.2.2.1 k.2.2.2) 0
  have hd : ∀ {A : VertexFun}, LinkDiff m A → ∀ (a : Fin 3) μ i j, DifferentiableAt ℝ
      (fun t : ℝ => A (P + (t / 2) • axis a) (P - (t / 2) • axis a) μ i j) 0 := by
    intro A hA a μ i j
    refine DifferentiableAt.comp (g := fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => A x.1 x.2 μ i j)
      (f := fun t : ℝ => (P + (t / 2) • axis a, P - (t / 2) • axis a)) (0 : ℝ) ?_ (by fun_prop)
    simpa using hA μ i j
  have h : ∀ A : VertexFun, linkProj m A = seLin (jet A) := fun A =>
    linkProj_eq_seLin (fun _ _ _ => rfl) fun _ _ _ _ => rfl
  rw [h, h, h, ← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  funext k
  rcases k with ⟨μ, i, j⟩ | ⟨a, μ, i, j⟩
  · simp [jet]
  · have := ((hd hV a μ i j).hasDerivAt.add ((hd hW a μ i j).hasDerivAt.const_mul z)).deriv
    simp only [jet, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.smul_apply]
    refine (congrArg _ this).trans ?_
    ring

namespace HasRestValue

variable {X : Params} {Y Z : ℝ → VertexFun} {v w : ℂ}

theorem comb (h : HasRestValue X Y v) (h' : HasRestValue X Z w) (z : ℂ) :
    HasRestValue X (fun ε p' p μ => Y ε p' p μ + z • Z ε p' p μ) (v + z * w) := by
  obtain ⟨V, hV, hY, rfl⟩ := h
  obtain ⟨W, hW, hZ, rfl⟩ := h'
  refine ⟨fun p' p μ => V p' p μ + z • W p' p μ, fun μ i j => ?_, ?_, ?_⟩
  · exact (hV μ i j).add ((hW μ i j).const_mul z)
  · filter_upwards [hY, hZ] with x h1 h2 μ i j
    exact (h1 μ i j).add ((h2 μ i j).const_mul z)
  · rw [linkProj_comb hV hW]
    ring

theorem join (h : HasRestValue X Y v) (h' : HasRestValue X Z w) :
    HasRestValue X (fun ε p' p μ => Y ε p' p μ + Z ε p' p μ) (v + w) := by
  simpa using h.comb h' 1

theorem sub (h : HasRestValue X Y v) (h' : HasRestValue X Z w) :
    HasRestValue X (fun ε p' p μ => Y ε p' p μ - Z ε p' p μ) (v - w) := by
  simpa [sub_eq_add_neg] using h.comb h' (-1)

/-- Only the values for `ε > 0` matter. -/
theorem congr_join (h : HasRestValue X Y v) (e : ∀ ε, 0 < ε → ∀ p' p μ, Z ε p' p μ = Y ε p' p μ)
    (hv : v = w) : HasRestValue X Z w := by
  obtain ⟨V, hV, hY, rfl⟩ := h
  refine ⟨V, hV, hY.mono fun x hx μ i j => (hx μ i j).congr' ?_, hv⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [e ε hε]

end HasRestValue

/-! ### The counterterms of the raised rows -/

section Parts

variable (X : Params) (E F : Ct) (l : ℕ)

theorem parts_shift : kineticPart X (shiftCt X.e E) l = kineticPart X E (l + 1) ∧
    massPart X (shiftCt X.e E) l = massPart X E (l + 1) := by
  constructor <;> simp only [kineticPart, massPart, shiftCt] <;> ring

theorem massPart_add : massPart X (addCt E F) l = massPart X E l + massPart X F l := by
  simp only [massPart, addCt]; ring

end Parts

/-- The rows of group III on the counterterm graphs, sorted by the three kinds, for `ε > 0`. -/
theorem metricRows_split (X : Params) (D : Ct) {ε : ℝ} (hε : 0 < ε) (p' p : Momentum)
    (μ : Fin 4) :
    let E := noLoopRemainder D (dressedLineShare X D).1
    let F := withLineShares D (metricShares X D).1 (metricShares X D).2
    metricRows counterGraphs X D ε p' p μ =
      markedRows pairGraphs X D E ε p' p μ +
          (markedRows innerGraphs X D E ε p' p μ + markedRows doubleGraphs X D E ε p' p μ) +
        (plainRows pairGraphs X (shiftCt X.e F) ε p' p μ +
          (plainRows innerGraphs X (shiftCt X.e F) ε p' p μ +
            (plainRows doubleGraphs X (addCt F (shiftCt X.e F)) ε p' p μ -
              (plainRows doubleGraphs X F ε p' p μ +
                plainRows doubleGraphs X (shiftCt X.e F) ε p' p μ)))) := by
  intro E F
  obtain ⟨⟨k, k1, k2⟩, -, u1, u2, -⟩ := counterGraphs_kinds
  change markedRows counterGraphs X D E ε p' p μ + raisedRows counterGraphs X F ε p' p μ = _
  rw [k, (rows_union X D E k1 ε p' p μ).1, (rows_union X D E k2 ε p' p μ).1,
    (rows_union X D F k1 ε p' p μ).2, (rows_union X D F k2 ε p' p μ).2,
    raisedRows_one X F fun i hi => (u1 i hi).2, raisedRows_one X F fun i hi => (u2 i hi).2.1,
    raisedRows_double X F hε]

/-- **`CounterFormula` from its parts.** The values of the three kinds of counterterm graphs for
free counterterms and the values of the two shares are hypotheses; the head of this file names
their proofs. -/
theorem counterFormula {X : Params} {D : Ct} (h : Physical X) (hd : lower X D)
    (hC : CounterVertexFormula X D) (h1 : LevelOneFormula X D) (h2 : LevelTwoFormula X D) :
    CounterFormula X D := by
  have hr := fun ε hε p' p μ => metricRows_split X D (ε := ε) hε p' p μ
  obtain ⟨⟨c0, c1⟩, z0, y0, z1, y1⟩ := remainder_levels h hd
  obtain ⟨⟨d0, d1, d2⟩, ⟨-, s0⟩, ⟨r1, s1⟩, r2, s2⟩ := share_levels h hd h1 h2
  simp only at hr c0 c1 z0 y0 z1 y1 d0 d1 d2 s0 r1 s1 r2 s2
  generalize noLoopRemainder D (dressedLineShare X D).1 = E at hr c0 c1 z0 y0 z1 y1
  generalize withLineShares D (metricShares X D).1 (metricShares X D).2 = F
    at hr d0 d1 d2 s0 r1 s1 r2 s2
  have e0 : (shiftCt X.e F).d₁ electron 0 = (shiftCt X.e F).d₂ electron 0 := by
    simp only [shiftCt, zero_add, d1]
  have e1 : (shiftCt X.e F).d₁ electron 1 = (shiftCt X.e F).d₂ electron 1 := by
    simp only [shiftCt, Nat.reduceAdd, d2]
  have e2 : (addCt F (shiftCt X.e F)).d₁ electron 0 =
      (addCt F (shiftCt X.e F)).d₂ electron 0 := by simp only [addCt, d0, e0]
  obtain ⟨⟨-, a1⟩, -, a3⟩ := (hC E).1 c0
  obtain ⟨-, a2⟩ := (hC E).2 c1
  obtain ⟨⟨b1, -⟩, b3, -⟩ := (hC (shiftCt X.e F)).1 e0
  obtain ⟨b2, -⟩ := (hC (shiftCt X.e F)).2 e1
  obtain ⟨-, b4, -⟩ := (hC F).1 d0
  obtain ⟨-, b5, -⟩ := (hC (addCt F (shiftCt X.e F))).1 e2
  refine ((a1.join (a2.join a3)).join (b1.join (b2.join (b5.sub (b4.join b3))))).congr_join hr ?_
  have z1' := (eq_div_iff (two_ne_zero' ℂ)).2 ((mul_comm _ _).trans z1)
  have y1' := (eq_div_iff (two_ne_zero' ℂ)).2 ((mul_comm _ _).trans y1)
  rw [sum_integral_ctDens h, massPart_add]
  simp only [(parts_shift X F _).1, (parts_shift X F _).2, zero_add, Nat.reduceAdd, ofReal_add,
    z0, y0, z1', y1', s0, r1, s1, r2, s2, chargeTwo, massTwo, densW]
  ring

end QED.FourLoop.SetThree

end
