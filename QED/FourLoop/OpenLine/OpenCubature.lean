/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenReadings
public import QED.FourLoop.Quadrature.CubatureFormula
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint moment approximations for every open-line Pauli term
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



open QFT.Slopes (Terms height height_nn edgeCost edge_pull)
open QFT.Cubature (DenIdentity Box Cell)

/-- These two polynomial identities can be checked independently of
the quadrature and reused at every accuracy. -/
structure Data (s : NonTree) where
  num : Terms (dimension s)
  den : Terms (dimension s)
  num_deg : num.totalDegree ≤ nDeg s
  den_deg : den.totalDegree ≤ dDeg s
  numerator : Witness P Φ D s num
  denominator : DenIdentity (dDeg s) (denom P Φ s) den

abbrev Inputs := ∀ s, Data P Φ D s

variable {P Φ D} {s : NonTree} (A : Data P Φ D s)

def Data.bound := edgeCost (dimension s) (Shell.reserve (dimension s))
  (allowance P Φ s (height A.num))

def Data.value (m : ℕ) := QFT.Cubature.center (dDeg s) (exponent s) m A.num A.den

omit [Fintype F] [DecidableEq F] in
theorem Data.sizes (m : ℕ) (S : Box (dimension s)) :
    (QFT.Cubature.localTerms m A.num A.den S).totalDegree ≤ 64+(m-1)*80 ∧
    Fintype.card (Cell (dimension s) (dDeg s) (exponent s) m) ≤ (41472*(m+1))^15 := by
  have hd := degrees s
  refine ⟨QFT.Cubature.degree _ _ (A.num_deg.trans hd.1) (A.den_deg.trans hd.2.1),?_⟩
  rw [QFT.Cubature.cell_count]
  refine (Nat.pow_le_pow_left ?_ (dimension s)).trans
    (Nat.pow_le_pow_right (by positivity : 0 < 41472*(m+1)) (Grades.sizes s).1)
  have ht : 4*(dDeg s + 1)*exponent s ≤ 4*(80+1)*128 := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hd.2.1 1)) (exponent_le s).2
  exact Nat.mul_le_mul ht (Nat.le_succ _)

variable (P Φ D) (hm : 0 < Φ.mass Φ.openLine) (hg : 0 < P.mγ) (hu : 0 < P.Λ)
include hm hg hu

omit [Fintype F] [DecidableEq F] in
theorem data_exists : Nonempty (Inputs P Φ D) := by
  have hh (s : NonTree) : Nonempty (Data P Φ D s) := by
    obtain ⟨ha,p,hp,h⟩ := algebra P Φ D hm hg hu s
    obtain ⟨q,hq,hq'⟩ := QFT.Cubature.denominator_exists ha
    exact ⟨p,q,hp,hq,h,hq'⟩
  exact ⟨fun s => Classical.choice (hh s)⟩

theorem contribution_bound (A : Data P Φ D s) (m : ℕ) :
    ‖(∫ x in simplexSet (dimension s), contribution P Φ D s x) - A.value m‖ ≤
      (1/2:ℝ)^m * A.bound := by
  have hh := allowance_nn P Φ hm hg hu s (height_nn A.num)
  have hv := estimate_explicit P Φ D hm hg hu s A.numerator le_rfl
  have hr : 0 < Shell.reserve (dimension s) := by unfold Shell.reserve; positivity
  exact QFT.Cubature.center_bound m (Nat.mul_pos (by decide) hr) (edge_pull hr hh hv)
    (integrable P Φ D hm hg hu s) (algebra P Φ D hm hg hu s).1 A.numerator A.denominator rfl

def priceSum (A : Inputs P Φ D) := ∑ s : NonTree, (A s).bound
def estimateSum (A : Inputs P Φ D) (m : ℕ) := ∑ s : NonTree, (A s).value m

theorem cubature (he : P.e ≠ 0) (A : Inputs P Φ D) (m : ℕ) :
    ‖result P Φ D - estimateSum P Φ D A m‖ ≤ (1/2:ℝ)^m * priceSum P Φ D A := by
  rw [formula P Φ D hm hg hu he,combined,estimateSum,← Finset.sum_sub_distrib,
    priceSum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ =>
    contribution_bound P Φ D hm hg hu (A s) m)

theorem at_tolerance (he : P.e ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ (A : Inputs P Φ D) (m : ℕ), ‖result P Φ D - estimateSum P Φ D A m‖ < η := by
  obtain ⟨A⟩ := data_exists P Φ D hm hg hu
  obtain ⟨m,hm'⟩ := QFT.Cubature.fits_tolerance hη (priceSum P Φ D A)
  exact ⟨A,m,(cubature P Φ D hm hg hu he A m).trans_lt hm'⟩

end Grades

end
end QED.OpenCatalogue.Routing
end
