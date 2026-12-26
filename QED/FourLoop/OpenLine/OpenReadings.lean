/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenHeight
public import QED.FourLoop.Quadrature.HeightSamples
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite point evaluations suffice to set a rigorous radius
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



open QFT.Slopes (Grid active datum envelope starts height height_nn)

abbrev Readings (s : NonTree) := Grid (dimension s) (nDeg s) → ℝ

def Readings.Valid (s : NonTree) (R : Readings s) :=
  ∀ z ∈ active (dimension s) (nDeg s),
    ‖datum (denom P Φ s) (contribution P Φ D s) z‖ ≤ R z

def exactReadings (s : NonTree) : Readings s :=
  fun z => ‖datum (denom P Φ s) (contribution P Φ D s) z‖

omit [Fintype F] [DecidableEq F] in
theorem exact_valid (s : NonTree) :
    Readings.Valid P Φ D s (exactReadings P Φ D s) := fun _ _ => le_rfl

variable (hm : 0 < Φ.mass Φ.openLine) (hg : 0 < P.mγ) (hu : 0 < P.Λ)
include hm hg hu

omit [Fintype F] [DecidableEq F] in
theorem of_readings (s : NonTree) {R : Readings s} (hr : Readings.Valid P Φ D s R) :
    0 ≤ envelope starts R ∧
    Estimate (Shell.reserve (dimension s)) (contribution P Φ D s)
      (allowance P Φ s (envelope starts R)) ∧
    ∀ x y, ‖bounded P Φ D s x - bounded P Φ D s y‖ ≤
      modulus P Φ s (envelope starts R) * ‖x-y‖ := by
  obtain ⟨p,hp,h⟩ := QFT.Slopes.reconstructed (algebra P Φ D hm hg hu s).2 hr
  exact ⟨(height_nn p).trans h,estimate_explicit P Φ D hm hg hu s hp h,
    modulus_spec P Φ D hm hg hu s hp h⟩

end Grades

end
end QED.OpenCatalogue.Routing
end
