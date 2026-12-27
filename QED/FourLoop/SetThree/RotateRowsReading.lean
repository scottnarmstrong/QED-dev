/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateRowsLimit
public import QED.FourLoop.SetThree.RowsShares

/-!
# The readings of the level-two share as rotated integrals

The level-`2` share of group III is fixed by the readings of the selected graphs `selfThree` and
`vertexThree`, with the electron counterterms of level `1` equal to a triple `s` and all
counterterms of level `2` equal to zero (`shareCt D s`; see `Shares.share_iff`).

* `selfReading_graphs`: the value and the slope of the self-energy are sums of rotated integrals
  over the five graphs `graphSelf`;
* `chargeReading_graphs`: the charge of the vertex is the sum over the eleven graphs `graphTwo`.

The regulators satisfy `Physical X`, the counterterms `lower X D`, and `s` is arbitrary.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.RepsIntBB
open QED.ChainProof.SetEFixed (VertexFun EntryLim)
open QED.ChainProof.SetECtProj QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtSmooth
open QED.TwoLoop.PauliZero (restMomentum)
open QED.GradedProof.X1D (pairY)
open QED.FourLoop.Link QED.FourLoop.Rows
open QED.FourLoop.Shares
open QED.Numerical.Level
open QED.PowerCounting (clear_lower)
open QED.FourLoop.Ring (renormalizedPhoton)
open QED.ThreeLoop (noLoopRemainder)

namespace QED.FourLoop.SetThree

/-- The counterterms of the readings: `D` with the electron counterterms of level `1` replaced by
`s`, and with all counterterms of level `2` equal to zero. -/
noncomputable abbrev shareCt (D : Ct) (s : ℝ × ℝ × ℝ) : Ct :=
  cleared (D.withLevel 1 (fun _ => s) (D.d₃ 1)) 2

theorem shareCt_eq (D : Ct) (s : ℝ × ℝ × ℝ) :
    withLineShares (cleared D 2) s 0 = shareCt D s := by
  have e (g g' : Fields → ℕ → ℝ) (h : ∀ f k, g f k = g' f k) : g = g' :=
    funext fun f => funext fun k => h f k
  unfold withLineShares shareCt cleared replaceAt Graded.Counterterms.withLevel
  congr 1
  all_goals first
    | (refine e _ _ fun f k => ?_; by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h1, h2])
    | (funext k; by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h1, h2])

private theorem line_cleared (X : Params) (D : Ct) :
    Part.full.line X (cleared D 2) = ⟨metricFun X D, gaugeFun X D⟩ := by
  have h : transC X (cleared D 2) = transC X D := by
    funext ε s
    simp [transC, cleared, replaceAt, Graded.Counterterms.withLevel]
  have h1 : metricFun X (cleared D 2) = metricFun X D := by
    funext ε s
    simp only [metricFun, gainC, h]
  have h2 : gaugeFun X (cleared D 2) = gaugeFun X D := by
    funext ε s
    simp only [gaugeFun, h]
  simp only [Part.line, h1, h2]

variable {X : Params} {D : Ct}

private theorem uniform_shareCt (hd : lower X D) (s : ℝ × ℝ × ℝ) :
    PowerCounting.Uniform (flavors X) (shareCt D s) 2 :=
  shareCt_eq D s ▸ withLineShares_uniform (PowerCounting.uniform (clear_lower hd) _) s 0

/-- **The self-energy reading** of the level-`2` share: the graphs `selfThree` have the reading
`(v, a)`, and value `v` and slope `a` are sums of rotated integrals over the five graphs of order
`e⁴` with the renormalized photon on one photon line, or with one raised counterterm. -/
theorem selfReading_graphs (h : Physical X) (hd : lower X D) (s : ℝ × ℝ × ℝ)
    {b : ∀ i, Fin (graphSelf i).c → ℝ} (hb : ∀ i, LowShift (X.mγ / 2 / X.m) (b i)) :
    let k := fun i ℓ p => (graphSelf i).changeKer X (shareCt D s) (shareCt D s)
      ⟨metricFun X D, gaugeFun X D⟩ 0 (lowPt X.m (b i) ℓ) p p 0
    ∃ v a : ℝ, SelfReading X (flavors X) (shareCt D s) selfThree electron v a ∧
      (v : ℂ) = ∑ i, 1 / I * I ^ (graphSelf i).c * ∫ ℓ, shellPart (k i ℓ) (-X.m) ∧
      (a : ℂ) = ∑ i, 1 / I * I ^ (graphSelf i).c * ∫ ℓ, deriv (shellPart (k i ℓ)) (-X.m) := by
  have hr := Shares.Weak.self_reading h.toRegulated (uniform_shareCt hd s)
    selfThree_proper.irreducible
  have hl := limit_self .full h (clear_lower hd) (shareCt D s) (shareCt D s) Finset.univ
    fun i _ => hb i
  rw [line_cleared] at hl
  refine ⟨_, _, hr, hl.selfReading h.hm rfl hr 0 fun ε hε p α β => ?_⟩
  have h1 := selfThree_eq_varied h (clear_lower hd) hε.1 hε.2 s 0 p α β
  rw [shareCt_eq] at h1
  refine h1.trans ?_
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, ofReal_zero, add_zero, neg_zero,
    zero_add]
  rfl

/-- **The charge reading** of the level-`2` share: the graphs `vertexThree` have the charge `c` at
zero momentum transfer, and `c` is a sum of rotated integrals over the eleven graphs of order
`e⁵`. -/
theorem chargeReading_graphs (h : Physical X) (hd : lower X D) (s : ℝ × ℝ × ℝ)
    {b : ∀ i, Fin (graphTwo i).c → ℝ} (hb : ∀ i, LowShift (X.mγ / 2 / X.m) (b i)) :
    ∃ c : ℝ, ChargeReading X (flavors X) (shareCt D s) vertexThree electron c ∧
      (c : ℂ) = ∑ i, 1 / I * I ^ (graphTwo i).c * ∫ ℓ, restCharge X.m
        ((graphTwo i).changeKer X (shareCt D s) (shareCt D s) ⟨metricFun X D, gaugeFun X D⟩ 0
          (lowPt X.m (b i) ℓ) (restMomentum X.m) (restMomentum X.m)) := by
  have hr := Shares.Weak.charge_reading h.toRegulated (uniform_shareCt hd s)
    vertexThree_proper.irreducible
  have hl := limit_two .full h (clear_lower hd) (shareCt D s) (shareCt D s) Finset.univ
    fun i _ => hb i
  rw [line_cleared] at hl
  refine ⟨_, hr, hl.chargeReading h.hm rfl hr fun ε hε p μ => ?_⟩
  ext α β
  have h1 := vertexThree_eq_varied h (clear_lower hd) hε.1 hε.2 s 0 p p μ α β
  rw [shareCt_eq] at h1
  refine h1.trans ?_
  simp only [Prod.fst_zero, mul_zero, zero_mul, ofReal_zero, zero_add]
  rfl

end QED.FourLoop.SetThree

end
