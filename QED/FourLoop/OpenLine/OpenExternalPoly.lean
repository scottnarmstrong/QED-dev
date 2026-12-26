/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetEThreeDiffDiag, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenValueMap
public import QED.ChainProof.SetEThreeDiffDiag

/-!
# Polynomial dependence on both external momenta after the Feynman shift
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

abbrev PairArgs := Fin 2 → Vec

theorem linear_offset (i : Fin (t+1)) (μ : Fin 4) :
    IsLoopPoly 2 1 (fun y : PairArgs => (offset side e (y 0) (y 1) i μ : ℂ)) := by
  unfold offset
  rcases e i with u|v
  · simp only [Sum.elim_inl]
    split_ifs
    · exact .coord _ _ le_rfl
    · exact .coord _ _ le_rfl
  · simpa using IsLoopPoly.const 0

theorem linear_site (x y : ℂ) {g : PairArgs → Fin 4 → ℂ}
    (hg : ∀ μ, IsLoopPoly 2 1 (fun k => g k μ)) :
    IsLoopPolyMat 2 1 (fun k => x • slashV (g k) + y • 1) := by
  intro i j
  simp only [slashV,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  refine (IsLoopPoly.const_mul _ (.sum _ fun μ _ => ?_)).add (.const _)
  simp only [mul_comm _ (gamma _ _ _)]
  exact .const_mul _ (.sum _ fun ν _ => (hg ν).const_mul _)

def bound := ∑ i, projDeg κ O i

theorem poly_line : ∀ (n : ℕ) {G : PairArgs → Fin (n+1) → Spin}
    {E : PairArgs → Fin n → Spin} {w : Fin (n+1) → ℕ},
    (∀ i, IsLoopPolyMat 2 (w i) (fun y => G y i)) →
    (∀ i, IsLoopPolyMat 2 1 (fun y => E y i)) →
    IsLoopPolyMat 2 (∑ i, w i + n) (fun y => lineProd n (G y) (E y))
  | 0,_,_,_,hg,_ => by simpa [lineProd] using hg 0
  | n+1,_,_,w,hg,he => by
    rw [Fin.sum_univ_succ,show w 0 + (∑ i : Fin (n+1), w i.succ) + (n+1) =
      (∑ i : Fin (n+1), w i.succ) + n + 1 + w 0 by omega]
    exact ((poly_line n (fun i => hg i.succ) (fun i => he i.succ)).mul (he 0)).mul (hg 0)

theorem shifted_poly (μ i j : Fin 4) (x : Fin t → ℝ) (ℓ : Fin L → Vec) :
    let a := (sys O Q d side e).α
    IsLoopPoly 2 (bound O) fun y : PairArgs =>
      MvPolynomial.eval (fun z => wickArg ℓ z -
        (loopParamShift a (offset side e (y 0) (y 1)) x z.1 z.2 : ℂ))
          (P O Q U d side (y 0) (y 1) μ i j) := by
  intro a
  let W (y : PairArgs) := Motion.shifted O Q (row d) side (y 0) (y 1)
  let z (y : PairArgs) : Moment L := fun i j =>
    wickArg ℓ (i,j) - (loopParamShift a (offset side e (y 0) (y 1)) x i j : ℂ)
  let k (y : PairArgs) (l : Fin n) := (W y).qx 0 0 (z y) (.inl l)
  have hz (r ν) : IsLoopPoly 2 1 fun y => z y r ν :=
    (IsLoopPoly.const _).sub (SetEThree.isLoopPoly_loopParamShift a (linear_offset side e) x r ν)
  have hk (l ν) : IsLoopPoly 2 1 fun y => k y l ν := by
    simp only [k,ProjLines.qx,zero_mul,add_zero,W,Motion.shifted,Sum.elim_inl]
    refine (IsLoopPoly.sum _ fun r _ => (hz r ν).const_mul _).add ?_
    split_ifs <;> exact .coord _ _ le_rfl
  change IsLoopPoly 2 (bound O) fun y : PairArgs => MvPolynomial.eval (Function.uncurry (z y))
    (polynomial O Q U (W y) μ i j)
  simp only [evaluate,Motion.poly]
  refine IsLoopPoly.const_mul _ (.sum _ fun r _ => .const_mul _ ?_)
  let w : Fin (n+1) → ℕ := Fin.cases 0 (fun l => if κ (O.ord l.succ) = .fermionCt then 1 else 0)
  have hw : bound O = ∑ i, w i + n := by
    rw [bound,Fintype.sum_sum_type,Fin.sum_univ_succ]
    simp [w,projDeg,Finset.sum_add_distrib,add_comm]
  rw [hw]
  refine poly_line _ (w:=w) ?_ (fun l => linear_site _ _ (hk l)) i j
  intro l
  refine Fin.cases ?_ (fun l => ?_) l
  · have h := O.h0
    unfold vtxC
    split
    · exact fun _ _ => IsLoopPoly.const _
    · exact fun _ _ => IsLoopPoly.const _
    · exact absurd ‹_› h
    · exact fun _ _ => IsLoopPoly.const _
  · simp only [w,Fin.cases_succ]
    generalize κ (O.ord l.succ) = u
    cases u
    · exact fun _ _ => IsLoopPoly.const _
    · exact fun _ _ => IsLoopPoly.const _
    · simp only [ite_true]
      exact linear_site _ _ (hk l)
    · exact fun _ _ => IsLoopPoly.const _

end Shell

end
end QED.OpenCatalogue.Routing
end
