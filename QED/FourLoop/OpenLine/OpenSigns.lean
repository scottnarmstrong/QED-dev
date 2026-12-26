/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeSymanzik
public import QED.FourLoop.OpenLine.OpenCube
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Column signs on arbitrary ordered tuples of open-line rows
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



open QFT.Slopes (SignTest copies plusOne Valid u v)

def toggle (f : Col L → copies t) : Matrix (Col L) (Col L) ℤ :=
  Matrix.of fun j => Sum.elim ((projLines O Q (row d) side).row (e (f j).1)) fun _ =>
    if (f j).2 then mean n L (e (f j).1) else -mean n L (e (f j).1)

theorem arbitrary_signs (h : Standard C) (ho : O.phot = d) :
    SignTest (sys O Q d side e).α (mu e) := by
  intro f
  let g : Col L → Fields n L := fun i => e (f i).1
  let B := mat O Q d side g (mean n L)
  let D := toggle O Q d side e f
  have hv (c : Col L) : left d c ≤ right d c := by
    rcases c with j|j
    · simpa [left,right] using (h.ordered (d j)).le
    · exact Fin.zero_le _
  have hm : B.det^2 ≤ D.det^2 := by
    apply Intervals.parity (left d) (right d) hv _ _ _ (agrees O d side Q g ho)
    intro i c
    rcases c with c|c
    · rfl
    · simp only [D,g,mat,toggle,Matrix.of_apply,Sum.elim_inr]
      rcases e (f i).1 with b|b
      · simp only [mean,Sum.elim_inl]
        split_ifs <;> rfl
      · simp [mean]
  have h₁ : ((QFT.Slopes.same (sys O Q d side e).α (mu e)).submatrix f id).det =
      (B.det:ℝ) := by
    apply Intervals.cast_det
    intro i c
    rcases c with c|c <;> rfl
  have h₂ : ((QFT.Slopes.signs (sys O Q d side e).α (mu e)).submatrix f id).det =
      (D.det:ℝ) := by
    apply Intervals.cast_det
    intro i c
    rcases c with c|c
    · rfl
    · simp only [D,toggle,Matrix.of_apply,Matrix.submatrix_apply,id_eq,QFT.Slopes.signs,mu,
        Sum.elim_inr]
      split_ifs <;> simp
  rw [h₁,h₂]
  exact_mod_cast hm

theorem rest_sq (i : Fin (t+1)) : Q.m^2 * mu e i^2 ≤ (sys O Q d side e).M i^2 := by
  simp only [mu,mean,sys,lines,Motion.shifted,projLines,Function.comp_apply]
  rcases e i with i|j
  · simp
  · simp
    positivity

theorem rest_pair : atPair side e (base Q.m) = (sys O Q d side e).q := by
  funext i
  rw [same]
  simp only [atPair,offset,base,pairY,resting,projLines]
  rcases e i with j|j
  · simp
  · rfl

theorem profile (h : Standard C) (ho : O.phot = d) {b : Fin L → ℝ} (hb : Safe Q b) :
    Valid (sys O Q d side e).α (atPair side e (base Q.m)) (sys O Q d side e).M := by
  have hs : ∀ x ∈ inside t, 0 < u (sys O Q d side e).α x :=
    fun _ hx => (posDef_symanzikMatrix _ (fun i => hx i) (span O Q d side e ho)).det_pos
  apply Valid.of_test _ _ _ _ hs (arbitrary_signs O Q d side e h ho) Q.m
    (rest_sq O Q d side e)
  · intro x _
    rw [v,rest_pair O Q d side e,off_rest,sd_symanzikV_split _ _ _ _ _ (by simp [Minkowski.dot_eq]),
      show Minkowski.dot (restMomentum Q.m) (restMomentum Q.m) = -Q.m ^ 2 by
        simp [restMomentum,Minkowski.dot_eq,pow_two],
      show Minkowski.dot (0:Vec) 0 = 0 by simp [Minkowski.dot_eq]]
    ring
  · obtain ⟨c,hc,hv⟩ := at_rest O Q d side e h ho hb
    exact fun x hx => hc.trans_le (hv x (subset hx) (hs x hx).ne')

end Shell

end
end QED.OpenCatalogue.Routing
end
