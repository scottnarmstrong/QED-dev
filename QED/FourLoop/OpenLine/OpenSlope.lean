/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenDegree
public import QED.FourLoop.Quadrature.SlopePower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree and variation of the full open-line coefficients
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



open QFT.Slopes (Numerator Denominator Edge RationalOn)
open QED.Integration.Feynman (simplexPoint)

def nDeg (s : NonTree) := Shell.numDegree (layout (Nat.succ_pos _) s.2)
def dDeg (s : NonTree) := nDeg s + (dimension s+1)
def effective (s : NonTree) := dDeg s * exponent s

theorem degrees (s : NonTree) : nDeg s ≤ 64 ∧ dDeg s ≤ 80 ∧ effective s ≤ 10240 := by
  have hn := Nat.succ_pos s.1.val
  have hg := deg_le hn s.2
  have hf := Shell.few (layout hn s.2) (std s.2)
  have hl : loopCount (item s.2).rep ≤ 4 := by omega
  have hv : nDeg s ≤ 64 := Nat.mul_le_mul (Nat.add_le_add hg (by omega : s.1.val+1 ≤ 8)) hl
  have hd : dDeg s ≤ 80 := Nat.add_le_add hv (Nat.succ_le_succ (sizes s).1)
  exact ⟨hv,hd,Nat.mul_le_mul hd (exponent_le s).2⟩

def denom (s : NonTree) :=
  let hn := Nat.succ_pos s.1.val
  let H := std s.2
  let O := layout hn s.2
  Shell.common O (Index.physical P Φ) H.numbering (H.side O) (indices hn s.2)

def divisor (s : NonTree) :=
  QFT.Slopes.major (exponent s) (dDeg s) (denom P Φ s)

def price (s : NonTree) (K : ℝ) :=
  QFT.Slopes.global (dimension s) (Shell.reserve (dimension s)) (nDeg s) K

variable (hm : 0 < Φ.mass Φ.openLine) (hg : 0 < P.mγ) (hu : 0 < P.Λ)
include hm hg hu

omit [Fintype F] [DecidableEq F] in
theorem algebra (s : NonTree) :
    Denominator (dDeg s) (denom P Φ s) ∧
    Numerator (nDeg s) (denom P Φ s) (contribution P Φ D s) := by
  have hn := Nat.succ_pos s.1.val
  let h := std s.2
  let O := layout hn s.2
  let Q := Index.physical P Φ
  have hb := tilt_safe Q hm hg hu (loopCount (item s.2).rep)
  have ha := Shell.pauli_polynomial O Q (Levels.localParams P Φ D (item s.2).grad)
    h.numbering (h.side O) (indices hn s.2) h (layout_phot hn s.2) hb (h.loop_pos hn)
  exact ⟨Shell.common_positive O Q h.numbering (h.side O) (indices hn s.2)
    h (layout_phot hn s.2) hb,((ha.left (1/I)).left unit4).div _⟩

omit [Fintype F] [DecidableEq F] in
theorem quotient (s : NonTree) :
    RationalOn (effective s) (bounded P Φ D s) (divisor P Φ s) := by
  obtain ⟨h,k⟩ := algebra P Φ D hm hg hu s
  exact QFT.Slopes.raised_ratio _ h k

omit [Fintype F] [DecidableEq F] in
theorem rate (s : NonTree) {K : ℝ} (hk : 0 ≤ K)
    (he : Estimate (Shell.reserve (dimension s)) (contribution P Φ D s) K)
    (x y : Point (dimension s)) :
    ‖bounded P Φ D s x - bounded P Φ D s y‖ ≤ price s K * ‖x-y‖ := by
  obtain ⟨h,k⟩ := algebra P Φ D hm hg hu s
  exact QFT.Slopes.global_bound (Shell.reserve_pos _) hk he h k x y

omit [Fintype F] [DecidableEq F] in
theorem lipschitz (s : NonTree) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖bounded P Φ D s x - bounded P Φ D s y‖ ≤ price s K * ‖x-y‖ := by
  obtain ⟨K,hK,h⟩ := (faces P Φ D hm hg hu s).2
  exact ⟨K,hK,rate P Φ D hm hg hu s hK h⟩

end Grades

end
end QED.OpenCatalogue.Routing
end
