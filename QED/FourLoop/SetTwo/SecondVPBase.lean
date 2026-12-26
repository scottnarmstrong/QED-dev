/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixControl
public import QED.FourLoop.SetTwo.TubeDevice
public import QED.FourLoop.SetOne.MixSingleReal
public import QED.FourLoop.SetOne.MixDoubleReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A massive reference propagator for the zero-prescription two-loop insertion
-/

@[expose] public section
open QED.WickModel MeasureTheory Filter Topology Complex
open QED.ChainProof.RepsIntBB QED.Dirac QED.OrderNine
open QED.ChainPilot.Mixed QED.TwoLoop QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Marked.Coil.Tube.Second
noncomputable section
open QED.ChainPilot.Energy (Mom)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P : Params} {D : Ct} {m M : ℝ}
variable {Y : Type} {S R : Radius Y} {q : Y → Mom} {ε : Y → ℝ}

/-- The lower bound on masses only has to cover the particles that
occur in the loop. This leaves the massless pole at q = 0 out of
the estimate. The prescription may be zero or vary along the family. -/
structure Bounds (m : ℝ) (ε : Y → ℝ) (S : Radius Y) (q : Y → Mom) : Prop where
  positive : 0 < m
  nz : ∀ M ≥ m, ∀ y, denC M (ε y) (q y) ≠ 0
  coord : ∃ C : ℝ, 0 ≤ C ∧ ∀ y i, ‖q y i‖ ≤ C * S.u y
  inv : ∀ M ≥ m, Uniform (fun y => S.val y ^ 2 * (denC M (ε y) (q y))⁻¹)

def basic (ε : Y → ℝ) (S : Radius Y) (q : Y → Mom) (m : ℝ) (y : Y) :=
  S.val y^2 * (denC m (ε y) (q y))⁻¹

def tail (m : ℝ) (ε : Y → ℝ) (S : Radius Y) (q : Y → Mom) (M : ℝ) (y : Y) :=
  if m ≤ |M| then (((m:ℂ)^2 - (M:ℂ)^2) / (M:ℂ)^2)^2 * basic ε S q M y else 0

/-- Extend the massive resolvent by a quadratic in the mass on the
unused range. The even extension is only used for ultraviolet power
counting, and agrees identically at every physical mass. -/
def regular (m : ℝ) (ε : Y → ℝ) (S : Radius Y) (q : Y → Mom) (M : ℝ) (y : Y) :=
  let b := basic ε S q m y
  b + S.part m y ^ 2 * b ^ 2 + S.part M y ^ 2 * (- b ^ 2) +
    S.part M y ^ 4 * (b^2 * tail m ε S q M y)

theorem basic_neg (ε : Y → ℝ) (S : Radius Y) (q : Y → Mom) (M : ℝ) (y : Y) :
    basic ε S q (-M) y = basic ε S q M y := by simp only [basic,denC,ofReal_neg,neg_sq]

theorem regular_neg (m : ℝ) (ε : Y → ℝ) (S : Radius Y) (q : Y → Mom) (M : ℝ) (y : Y) :
    regular m ε S q (-M) y = regular m ε S q M y := by
  simp only [regular,Radius.part,tail,abs_neg,basic_neg,ofReal_neg,neg_sq,neg_div,
    show ∀ z : ℂ, (-z)^4 = z^4 from fun z => by ring]

theorem Bounds.tail (h : Bounds m ε S q) (M : ℝ) : Uniform (Second.tail m ε S q M) := by
  unfold Second.tail
  by_cases hm : m ≤ |M|
  · have hh : basic ε S q M = basic ε S q |M| := by
      rcases le_total 0 M with hu|hu
      · rw [abs_of_nonneg hu]
      rw [abs_of_nonpos hu]
      exact funext fun y => (basic_neg ε S q M y).symm
    simp only [ite_eq_left hm,hh]
    exact (Uniform.const _).mul (h.inv _ hm)
  simp only [ite_eq_right hm]
  exact Uniform.const _
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
