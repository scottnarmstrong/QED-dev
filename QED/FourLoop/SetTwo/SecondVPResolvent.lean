/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All four orders of the uniform expansion without evaluating the massless denominator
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

theorem resolvent_eq {a b s x y : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (hy : y ≠ 0)
    (he : b = a + y^2 - x^2) :
    let r := s^2 * a⁻¹
    r + (x/s)^2 * r^2 + (y/s)^2 * (- r^2) +
      (y/s)^4 * (r^2 * (((x^2-y^2)/y^2)^2 * (s^2*b⁻¹))) = s^2*b⁻¹ := by
  intro r
  unfold r
  field_simp
  rw [he]
  ring

theorem Bounds.exact (h : Bounds m ε S q) (hm : m ≤ M) (y : Y) :
    regular m ε S q M y = basic ε S q M y := by
  have hx := h.positive.trans_le hm
  simp only [regular,Second.tail,abs_of_pos hx,ite_eq_left hm]
  refine resolvent_eq (x:=m) (h.nz _ le_rfl y) (h.nz _ hm y) (S.ne y) (ofReal_ne_zero.mpr hx.ne') ?_
  unfold denC
  ring

theorem Bounds.jet (h : Bounds m ε S q) (hr : ∀ y, R.u y ≤ S.u y) :
    Jet R 4 (regular m ε S q) := by
  have hi : Uniform (basic ε S q m) := h.inv m le_rfl
  have hb := hi.mul hi
  have ht := S.bound m
  have hu := Radius.ratio hr
  have hv := hu.mul hu
  have hk := hi.add ((ht.mul ht).mul hb)
  have h₂ := hv.mul ((Uniform.const (-1:ℂ)).mul hb)
  have h₄ : Jet R 0 (fun M y => ((R.val y / S.val y) * (R.val y / S.val y)) *
      ((R.val y / S.val y) * (R.val y / S.val y)) *
      (basic ε S q m y * basic ε S q m y * Second.tail m ε S q M y)) :=
    fun M => (hv.mul hv).mul (hb.mul (h.tail M))
  have j₂ := Jet.times (Jet.times (Jet.fixed (n:=2) (R:=R) h₂))
  refine (((Jet.fixed hk).add j₂).add h₄.times.times.times.times).congr fun M y => ?_
  simp only [regular,Radius.part,smul_eq_mul]
  have := R.ne y
  have := S.ne y
  field_simp
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
