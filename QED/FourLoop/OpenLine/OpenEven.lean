/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenPanelClosed

/-!
# The denominator has zero derivative at the symmetric transfer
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

def atPair (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L) (y : PairArgs) :=
  offset side e (y 0) (y 1)

def base (m : ℝ) := pairY (restMomentum m) (restMomentum m)

theorem split_path (m : ℝ) (a : Fin 3) (s : ℝ) :
    atPair side e (path m a s) =
    fun i => mu e i • restMomentum m + sign side e i • ((s/2) • axis a) := by
  rw [atPair,off_split]
  have ha : (1/2:ℝ) • (path m a s 0 + path m a s 1) = restMomentum m := by
    funext μ
    simp [path,pairY]
    ring
  have hb : (1/2:ℝ) • (path m a s 0 - path m a s 1) = (s/2) • axis a := by
    funext μ
    simp [path,pairY]
    ring
  rw [ha,hb]

theorem evenV (A : Fin (t+1) → Fin L → ℝ) (M z : Fin (t+1) → ℝ)
    (m : ℝ) (a : Fin 3) (s : ℝ) :
    symanzikV A (atPair side e (path m a (-s))) M z =
    symanzikV A (atPair side e (path m a s)) M z := by
  have hu (v : ℝ) : Minkowski.dot (restMomentum m) ((v/2) • axis a) = 0 := by
    simp [axis,restMomentum,Minkowski.dot_eq]
  rw [split_path,split_path,sd_symanzikV_split _ _ _ _ _ (hu _),
    sd_symanzikV_split _ _ _ _ _ (hu _)]
  simp [Minkowski.dot_eq,neg_div]

theorem path_diff (m : ℝ) (a : Fin 3) : DifferentiableAt ℝ (path m a) 0 := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp [path,pairY]

theorem held_deriv (A : Fin (t+1) → Fin L → ℝ) (M : Fin (t+1) → ℝ)
    (p : Fin (t+1) → Vec) (R : PSpace L) (m : ℝ) (a : Fin 3)
    (hd : DifferentiableAt ℝ (fun y => panel A M (atPair side e y) p R) (base m)) :
    HasDerivAt (fun s => panel A M (atPair side e (path m a s)) p R) 0 0 := by
  apply stationary
  · rw [show base m = path m a 0 from (path_zero _ _).symm] at hd
    exact hd.comp 0 (path_diff _ _)
  · intro s
    simp only [panel,kernelFn,evenV]

end Shell

end
end QED.OpenCatalogue.Routing
end
