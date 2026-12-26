/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSlope
public import QED.FourLoop.Quadrature.HeightDenominator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower scales from the two photon masses and the charged mass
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

open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.GradedProof.X1D
open QED.TwoLoop.PauliZeroLimit (node lbasis node_injOn)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open SetEFixed (EntryLim VertexFun)
variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
variable (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L)

open QFT.PowerSimplex



open QFT.Slopes (IntegralRows Floor baseF level u v)

def weakest (Q : Params) := min (Q.mγ^2) (Q.Λ^2)

theorem integral_rows : IntegralRows (Matrix.of (sys O Q d side e).α) := by
  intro i j
  exact ⟨(sys O Q d side e).row i j,rfl⟩

theorem integral_b (i : Fin (t+1)) : ∃ z : ℤ, mu e i=z := ⟨mean n L (e i),rfl⟩

theorem lightest (i : Fin (t+1)) :
    (sys O Q d side e).M i^2 - Q.m^2*mu e i^2 = 0 ∨
    weakest Q ≤ (sys O Q d side e).M i^2 - Q.m^2*mu e i^2 := by
  simp only [mu,mean,sys,lines,Motion.shifted,projLines,Function.comp_apply]
  rcases e i with i|j
  · simp
  · right
    cases j with
    | mk a b =>
      cases b
      · simp [weakest]
      · simp [weakest]

theorem common_floor (hm : 0 < Q.m) (hg : 0 < Q.mγ) (hu : 0 < Q.Λ)
    (h : Standard C) (ho : O.phot = d) :
    Floor (numDegree O+(t+1)) (level L (bound O) n Q.m (weakest Q)) (common O Q d side e) := by
  have hh := (profile O Q d side e h ho (tilt_safe Q hm hg hu _)).U.pos
  have h₀ : 0 < weakest Q := lt_min (pow_pos hg _) (pow_pos hu _)
  have hv (x : Point t) (_ : x ∈ inside t) :
      v (sys O Q d side e).α (atPair side e (base Q.m)) (sys O Q d side e).M x =
        (∑ i, simplexPoint x i * (sys O Q d side e).M i^2)
        - Q.m^2 * remainder (sys O Q d side e).α (simplexPoint x) (mu e) := by
    rw [v,rest_pair O Q d side e,off_rest,sd_symanzikV_split _ _ _ _ _ (by simp [Minkowski.dot_eq]),
      show Minkowski.dot (restMomentum Q.m) (restMomentum Q.m) = -Q.m ^ 2 by
        simp [restMomentum,Minkowski.dot_eq,pow_two],
      show Minkowski.dot (0:Vec) 0 = 0 by simp [Minkowski.dot_eq]]
    ring
  have hr := integral_rows O Q d side e
  have hf := QFT.Slopes.second_floor hr (integral_b e) hh
    (arbitrary_signs O Q d side e h ho) hm h₀ (lightest O Q d side e) hv
  have hB := QFT.Slopes.den_floor (bound O) n hr hf
  rw [dimension_eq e] at hB
  exact hB

end Shell

end
end QED.OpenCatalogue.Routing
end
