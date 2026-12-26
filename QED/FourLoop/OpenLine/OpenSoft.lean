/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetECtProjGraph, for vertex-dependent parameters.
-/
module


public import QED.FourLoop.OpenLine.OpenLimit

/-!
# Transfer derivatives and soft projection with independent vertex parameters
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
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV slashV)
open QED.TwoLoop.Insertion (photonScalar)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

namespace Motion
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
  (ρ : Line C → Fin L → ℤ) (ext : Line C → Fin 2 → ℤ) (side : Fin n → Bool)

open SetEFixed (VertexFun EntryLim)

def Differentiated (m : ℝ) (A : VertexFun) : Prop :=
  ∀ (a : Fin 3) (μ i j : Lor), DifferentiableAt ℝ (fun t : ℝ =>
    A (restMomentum m + (t/2) • axis a) (restMomentum m - (t/2) • axis a) μ i j) 0

def bundle (w : Fin L → Fin 4 → ℂ) : ProjIx → ℂ :=
  let S := projLines O Q ρ side
  let P := poly O Q U S
  Sum.elim (fun k => S.ratF 0 (P 0 k.1 k.2.1 k.2.2) 0 0 w)
    fun k => Q.m * S.dratF k.1 (P k.1 k.2.1 k.2.2.1 k.2.2.2) w

def projected (w : Fin L → Fin 4 → ℂ) : ℂ := seLin (bundle O Q U ρ side w)

variable {O Q ρ side ext} {b : Fin L → ℝ}
theorem soft (T : Route O ext side)
    (hd : (projLines O Q ρ side).PowerCount (projDeg κ O))
    (hb : (projLines O Q ρ side).Gap b) :
    let A := limit (inputs O Q U ρ ext)
    Differentiated Q.m A ∧ (Integrable fun ℓ => projected O Q U ρ side (shiftPt I b ℓ)) ∧
    linkProj Q.m A = I ^ L * ∫ ℓ, projected O Q U ρ side (shiftPt I b ℓ) := by
  intro A
  let S := projLines O Q ρ side
  let P := poly O Q U S
  let p := restMomentum Q.m
  have hA := removed U T hd hb
  have hj (a : Fin 3) (μ i j : Lor) :
      (fun t : ℝ => A (p + (t/2) • axis a) (p - (t/2) • axis a) μ i j) =ᶠ[𝓝 0]
      (fun t : ℝ => I ^ L * ∫ ℓ, S.ratF a (P a μ i j) 0 t (shiftPt I b ℓ)) := by
    have hc : Tendsto (fun t : ℝ => (p + (t / 2) • axis a,p - (t / 2) • axis a)) (𝓝 0)
        (𝓝 (p,p)) := by
      have : Continuous fun t : ℝ => (p + (t / 2) • axis a,p - (t / 2) • axis a) := by fun_prop
      simpa using this.tendsto 0
    have hn := ProjLines.tendsto_ratF (numer O Q U S a μ i j) hd hb
    filter_upwards [hc.eventually hA,hn] with t hx hy
    refine tendsto_nhds_unique (hx μ i j) (hy.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [inputs,Matrix.of_apply]
    congr 1
    funext ℓ
    have hr := rational Q U p p T a ε t ℓ μ i j
      (nonzero (shifted O Q ρ side p p) a ε t hε ℓ)
    simp only [p,atRest] at hr
    exact hr.symm
  have hder := fun (a : Fin 3) (μ i j : Lor) =>
    ProjLines.hasDerivAt_ratF (numer O Q U S a μ i j) hd hb
  have hh := fun a μ i j =>
    ((hder a μ i j).2.2.const_mul (I ^ L)).congr_of_eventuallyEq (hj a μ i j)
  have hint : ∀ k, Integrable fun ℓ => bundle O Q U ρ side (shiftPt I b ℓ) k := by
    rintro (⟨μ, i, j⟩ | ⟨a, μ, i, j⟩)
    · exact (hder 0 μ i j).1
    · exact (hder a μ i j).2.1.const_mul _
  refine ⟨fun a μ i j => (hh a μ i j).differentiableAt,?_,?_⟩
  · simp only [projected,seLin_eq_sum (bundle _ _ _ _ _ _)]
    exact integrable_finsetSum _ fun k _ => (hint k).mul_const _
  · unfold projected
    rw [← seLin_integral hint,← smul_eq_mul,← map_smul]
    refine linkProj_eq_seLin (fun μ i j => ?_) fun a μ i j => ?_
    · have h := (hj 0 μ i j).eq_of_nhds
      simpa [bundle,p,P,S] using h
    · rw [(hh a μ i j).deriv]
      simp only [bundle,Pi.smul_apply,Sum.elim_inr,smul_eq_mul,integral_const_mul,S]
      ring

end Motion

end
end QED.OpenCatalogue.Routing
end
