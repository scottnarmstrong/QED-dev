/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenFloor
public import QED.FourLoop.Quadrature.HeightExplicit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit constants for the entire open-line sum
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



open QFT.Slopes (Identity Terms height height_nn cost Floor level)

def lower (s : NonTree) :=
  let Q := Index.physical P Φ
  level (loopCount (item s.2).rep) (Shell.bound (layout (Nat.succ_pos _) s.2))
    (s.1.val+1) Q.m (Shell.weakest Q)

def allowance (s : NonTree) (H : ℝ) := QFT.Slopes.cost (dimension s) (lower P Φ s) H

def modulus (s : NonTree) (H : ℝ) := price s (allowance P Φ s H)

abbrev Witness (s : NonTree) := Identity (nDeg s) (denom P Φ s) (contribution P Φ D s)

variable (hm : 0 < Φ.mass Φ.openLine) (hg : 0 < P.mγ) (hu : 0 < P.Λ)
include hm hg hu

omit [Fintype F] [DecidableEq F] in
theorem floor (s : NonTree) : Floor (dDeg s) (lower P Φ s) (denom P Φ s) := by
  have hn := Nat.succ_pos s.1.val
  let h := std s.2
  let O := layout hn s.2
  exact Shell.common_floor O (Index.physical P Φ) h.numbering (h.side O) (indices hn s.2)
    hm hg hu h (layout_phot hn s.2)

omit [Fintype F] [DecidableEq F] in
theorem allowance_nn (s : NonTree) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ allowance P Φ s H :=
  div_nonneg (mul_nonneg hH (by positivity)) (floor P Φ hm hg hu s).pos.le

omit [Fintype F] [DecidableEq F] in
theorem modulus_nn (s : NonTree) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ modulus P Φ s H :=
  QFT.Slopes.global_nn _ _ _ (allowance_nn P Φ hm hg hu s hH)

omit [Fintype F] [DecidableEq F] in
theorem estimate_explicit (s : NonTree) {p : Terms (dimension s)} {H : ℝ}
    (hp : Witness P Φ D s p) (hb : height p ≤ H) :
    Estimate (Shell.reserve (dimension s)) (contribution P Φ D s) (allowance P Φ s H) := by
  have h := floor P Φ hm hg hu s
  have he := QFT.Slopes.explicit hp (algebra P Φ D hm hg hu s).1.pos h
    (show dimension s+1 ≤ Shell.reserve (dimension s) by unfold Shell.reserve;omega) (faces P Φ D hm hg hu s)
  intro x hx
  exact (he _ hx).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) h.pos.le)
    (Real.rpow_nonneg (product_pos hx).le _))

omit [Fintype F] [DecidableEq F] in
theorem modulus_spec (s : NonTree) {p : Terms (dimension s)} {H : ℝ}
    (hp : Witness P Φ D s p) (hb : height p ≤ H) (x y : Point (dimension s)) :
    ‖bounded P Φ D s x - bounded P Φ D s y‖ ≤ modulus P Φ s H * ‖x-y‖ :=
  rate P Φ D hm hg hu s (allowance_nn P Φ hm hg hu s ((height_nn p).trans hb))
    (estimate_explicit P Φ D hm hg hu s hp hb) x y

end Grades

end
end QED.OpenCatalogue.Routing
end
