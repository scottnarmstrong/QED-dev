/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ThirdFace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact transfer of the full marked radial line to a single spectral mass
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same.Third
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.Chain.ChainB QED.TwoLoop.UnitVPLink
open QFT.Corner (J inside)

variable {a b q T m s t x : ℝ}

open Folded
open QFT.Corner (Has square)
open QFT.Fold

/-- The square of the bubble when each of the three photon factors is still
present. The variable s has dimensions of mass squared. -/
def radial (m a b T s : ℝ) := s * photonD a b s * vpPhotonT m a b T s

theorem shape (m a b T s : ℝ) :
    radial m a b T s = (s * photonD a b s)^3 / (s + T*m^2) := by
  unfold radial vpPhotonT
  ring

variable (R : PV)

theorem fold_has (hq : 0 ≤ q) :
    Has square (applyTo (mixed R) (QFT.Fold.resolvent q)) (pol R q ^ 2) := by
  have hh := (bubble_has le_rfl hq).add (((bubble_has R.ha hq).mul R.c).add
    ((bubble_has R.hb hq).mul R.d))
  have ht : Has μ (integrand (mixed R) q) (pol R q) := by
    refine hh.eq ?_ ?_
    · intro z
      unfold integrand mixed
      ring
    · simp [pol]
  obtain ⟨hi,he⟩ := square_formula (signed_profile R) hq
  exact ⟨hi,he.trans (congrArg (· ^ 2) ht.2)⟩

theorem smallK (hq : 0 ≤ q) (u : ℝ) :
    QFT.Fold.resolvent q u = q/(q+Folded.mass u)/u^2 := by
  by_cases hu : u = 0
  · simp [hu,QFT.Fold.resolvent]
  have h : 0 < u^4 := by positivity
  unfold QFT.Fold.resolvent Folded.mass
  field_simp

/-- Single spectral measure, with the full regulation on the radial kernel.
The statement includes absolute integrability at each q. -/
theorem transfer (hq : 0 < q) (a b : ℝ) :
    Has square (applyTo (mixed R) (factor (radial 1 a b · q))) (line R 3 a b q) := by
  refine ((fold_has R hq.le).mul ((q * photonD a b q)^3/q)).eq ?_ (by unfold line;ring)
  intro z
  rw [applyTo,applyTo,factor,shape,smallK hq.le,one_pow,mul_one]
  field_simp

theorem double (hq : 0 < q) (a b : ℝ) :
    Has square (applyTo (mixed R) (factor (vpPhotonT 1 a b · q))) (line R 2 a b q) := by
  refine ((fold_has R hq.le).mul ((q * photonD a b q)^2/q)).eq ?_ (by unfold line;ring)
  intro z
  rw [applyTo,applyTo,factor,vpPhotonT,smallK hq.le,one_pow,mul_one]
  field_simp

theorem price (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b) :
    |fold (mixed R) (factor (radial 1 a b · q)) -
      fold (mixed R) (factor (vpPhotonT 1 a b · q))| ≤ (16*a+64/√b)/√q := by
  have h := correction R hq ha hab 2
  rw [fold,fold,(transfer R hq a b).2,(double R hq a b).2,abs_sub_comm,abs_of_nonneg h.1]
  exact h.2

end
end QED.ChainPilot.Same.Third
end
