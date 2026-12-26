/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetEThreeCov, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenPolynomialMap

/-!
# Covariance of the actual ordered prescription limits on the mass shell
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

theorem value_map (h : Standard C) (ho : O.phot = d) (hl : 0 < L)
    (hS : IsSpinLift A S T) {p' p : Vec}
    {c c' : ℝ} (hc : 0 < c) (hv : Pos O Q d side e p' p c)
    (hc' : 0 < c') (hv' : Pos O Q d side e (A *ᵥ p') (A *ᵥ p) c') (μ : Fin 4) :
    S * value O Q U d side e (A *ᵥ p') (A *ᵥ p) μ * T =
    vecAct A (value O Q U d side e p' p) μ := by
  let B := sys O Q d side e
  ext s u
  have hx := SetEThree.pvL_sum_map hS B.α (offset side e p' p) B.M (span O Q d side e ho)
    (fun x hx hU => hc.trans_le (hv x hx hU)) (d := ∑ i, (projDeg κ O ∘ e) i)
    (P := fun x : Fin 4 × Fin 4 => P O Q U d side (A *ᵥ p') (A *ᵥ p) μ x.1 x.2)
    (Q := fun a => P O Q U d side p' p a s u) (strict O e h hl)
    (fun x => (grows O Q U (Motion.shifted O Q (row d) side (A *ᵥ p') (A *ᵥ p)) e μ x.1 x.2).1)
    (fun x => by
      rw [← map_offset]
      exact kernel O Q U d side e h ho hl hc' hv' μ x.1 x.2)
    (fun a => kernel O Q U d side e h ho hl hc hv a s u)
    (fun x => S s x.1 * T x.2 u) (fun a => (A μ a : ℂ)) fun k => by
      have hy := congrFun (congrFun (poly_map O Q U d side h hS p' p μ k) s) u
      simp only [Matrix.mul_apply,vecAct,Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,
        smul_eq_mul,Finset.sum_mul] at hy
      rw [← hy,Fintype.sum_prod_type,Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← map_offset,Fintype.sum_prod_type,Finset.sum_comm] at hx
  simp only [Matrix.mul_apply,vecAct,Matrix.sum_apply,Matrix.smul_apply,value,Matrix.of_apply,
    smul_eq_mul,Finset.sum_mul]
  rw [← hx]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {ext : Line C → Fin 2 → ℤ}

theorem cov (h : Standard C) (ho : O.phot = d) (hl : 0 < L) (hm : 0 < Q.m)
    (r : Route O ext side) {b : Fin L → ℝ} (hb : Safe Q b) :
    CovFamily Q.m (EntryLim (Motion.inputs O Q U (row d) ext)) := by
  let e := (Fintype.equivFinOfCardEq (α:=Fields n L)
    (show Fintype.card (Fields n L) = (n + L*2 - 1) + 1 by simp [Fields]; omega)).symm
  refine SetEFixed.covFamily_entryLim hm ?_ ?_
  · intro p' p hp
    obtain ⟨c,hc,hv⟩ := gap O Q d side e h ho hb hp
    exact ⟨_,entry O Q U d side e h ho hl r hc hv⟩
  · intro A S T hS p' p hp hp' hp₀ V W hV hW μ
    obtain ⟨c,hc,hv⟩ := gap O Q d side e h ho hb hp
    obtain ⟨c',hc',hv'⟩ := gap O Q d side e h ho hb (isPairQ_map hS hp hp' hp₀)
    rw [hV.unique (entry O Q U d side e h ho hl r hc hv),
      hW.unique (entry O Q U d side e h ho hl r hc' hv')]
    exact value_map O Q U d side e h ho hl hS hc hv hc' hv' μ

end Shell

end
end QED.OpenCatalogue.Routing
end
