/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetEThreeDiffDiag, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenExternalPoly

/-!
# Differentiation in both external momenta and the positive-transfer family
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open QED.Dirac QED.TwoLoop.LimitCovariance
open Function
variable {A : LiftMat} {S T : Spin}

variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)

open SetEFixed (VertexFun EntryLim)
variable {t : ℕ} (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool)
variable (e : Fin (t+1) ≃ Fields n L)

open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.GradedProof.X1D SetECtSmooth

theorem diff (h : Standard C) (ho : O.phot = d) (hl : 0 < L) {y₀ : PairArgs}
    {c : ℝ} (hc : 0 < c) (hv : Pos O Q d side e (y₀ 0) (y₀ 1) c) (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun y : PairArgs => value O Q U d side e (y 0) (y 1) μ i j) y₀ := by
  let B := sys O Q d side e
  have hs := span O Q d side e ho
  refine SetEThree.differentiableAt_pvL B.α B.M (linear_offset side e)
    (shifted_poly O Q U d side e μ i j) hs hc hv fun y => ?_
  let W := Motion.shifted O Q (row d) side (y 0) (y 1)
  exact eucl_majorant (sorted W e) (grows O Q U W e μ i j)
    (count O W e (h.power d O Q side ho hl)) hs hc

theorem at_rest (h : Standard C) (ho : O.phot = d) {b : Fin L → ℝ} (hb : Safe Q b) :
    ∃ c, 0 < c ∧ Pos O Q d side e (restMomentum Q.m) (restMomentum Q.m) c := by
  obtain ⟨c,hc,hv⟩ := uniform O Q d side e h ho hb
  refine ⟨c,hc,fun x hx => ?_⟩
  have hz := simplexPoint_mem_stdSimplex hx
  have hr : Minkowski.dot (restMomentum Q.m) (restMomentum Q.m) = -Q.m ^ 2 := by
    simp [restMomentum,Minkowski.dot_eq,pow_two]
  exact hv _ _ hr hr (by simp [Minkowski.dot_eq]) _ hz.1 hz.2

variable {ext : Line C → Fin 2 → ℤ}

theorem smooth (h : Standard C) (ho : O.phot = d) (hl : 0 < L)
    (r : Route O ext side) {b : Fin L → ℝ} (hb : Safe Q b) :
    SmoothVertex Q.m (Motion.inputs O Q U (row d) ext) := by
  let e := (Fintype.equivFinOfCardEq (α:=Fields n L)
    (show Fintype.card (Fields n L) = (n + L*2 - 1) + 1 by simp [Fields]; omega)).symm
  let B := sys O Q d side e
  let y₀ := pairY (restMomentum Q.m) (restMomentum Q.m)
  obtain ⟨c,hc,hv⟩ := at_rest O Q d side e h ho hb
  intro μ i j
  refine ⟨fun y => value O Q U d side e (y 0) (y 1) μ i j,?_,
    diff O Q U d side e h ho hl (y₀:=y₀) hc hv μ i j⟩
  filter_upwards [SetEThree.eventually_le_symanzikV B.α B.M (linear_offset side e)
    (y₀:=y₀) hc hv] with y hy
  exact entry O Q U d side e h ho hl r (p':=y 0) (p:=y 1) (half_pos hc) hy μ i j

end Shell

end
end QED.OpenCatalogue.Routing
end
