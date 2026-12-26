/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenControl

/-!
# Regularize every open-line term, keeping its dimension and exact normalization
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
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound
open SetEFixed (VertexFun EntryLim)
variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)

open QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet)

namespace Grades

def exponent (s : NonTree) := 2 * Shell.reserve (dimension s)
theorem exponent_le (s : NonTree) : exponent s = 8 * (dimension s + 1) ∧ exponent s ≤ 128 := by
  have h := (sizes s).1
  unfold exponent Shell.reserve
  omega

def bounded (s : NonTree) := pull (exponent s) (contribution P Φ D s)
def cubes := ∑ s : NonTree, ∫ x in cube (dimension s), bounded P Φ D s x

variable (hm : 0 < Φ.mass Φ.openLine) (hg : 0 < P.mγ) (hu : 0 < P.Λ)
include hm hg hu

omit [Fintype F] [DecidableEq F] in
theorem faces (s : NonTree) :
    Controlled (Shell.reserve (dimension s)) (contribution P Φ D s) := by
  let hn := Nat.succ_pos s.1.val
  let h := std s.2
  let O := layout hn s.2
  let Q := Index.physical P Φ
  have ha := Shell.pauli_estimate O Q (Levels.localParams P Φ D (item s.2).grad)
    h.numbering (h.side O) (indices hn s.2) h (layout_phot hn s.2) (h.loop_pos hn)
    (tilt_safe Q hm hg hu _)
  exact ((ha.mul_left (1/I)).mul_left unit4).div _

omit [Fintype F] [DecidableEq F] in
theorem regular_cube (s : NonTree) :
    Continuous (bounded P Φ D s) ∧
    (∀ x ∉ inside (dimension s), bounded P Φ D s x = 0) ∧
    (∫ x in simplexSet (dimension s), contribution P Φ D s x) =
    ∫ x in cube (dimension s), bounded P Φ D s x :=
  regularized (Shell.reserve_pos _) (faces P Φ D hm hg hu s)

theorem on_cubes (he : P.e ≠ 0) :
    result P Φ D = cubes P Φ D := by
  rw [formula P Φ D hm hg hu he,combined,cubes]
  exact Finset.sum_congr rfl fun i _ => (regular_cube P Φ D hm hg hu i).2.2

end Grades

end
end QED.OpenCatalogue.Routing
end
