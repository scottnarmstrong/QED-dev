/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPResolvent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Parity and growth for a moving prescription and the actual massive propagators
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

open QED.ChainProof.SetALinkV

def prop (m : ℝ) (ε : Y → ℝ) (S : Radius Y) (q : Y → Mom) (M : ℝ) (y : Y) :=
  (regular m ε S q M y / S.val y^2) • numC M (q y)

theorem Bounds.prop_eq (h : Bounds m ε S q) (hm : m ≤ M) (y : Y) :
    prop m ε S q M y = epC M (ε y) (q y) := by
  rw [prop,h.exact hm,basic,mul_div_cancel_left₀ _ (pow_ne_zero _ (S.ne y)),epC]

theorem Bounds.slash (h : Bounds m ε S q) : Uniform (fun y => (S.val y)⁻¹ • slashC (q y)) := by
  obtain ⟨C,hC,hc⟩ := h.coord
  have := gammaBound_nonneg
  refine ⟨4 * gammaBound * (4*C), by positivity,fun y => ?_⟩
  rw [norm_smul,norm_inv,S.norm,inv_mul_le_iff₀ (S.pos _)]
  exact (norm_slashC_le (hc y)).trans_eq (by ring)

theorem Bounds.spin (h : Bounds m ε S q) (hr : ∀ y, R.u y ≤ S.u y) :
    OddJet R S.val (prop m ε S q) := by
  constructor
  · have hn := Estimates.mass hr 1
    have hs := (Uniform.const (-1:ℂ)).smul h.slash
    refine ((h.jet hr).smul (hn.add (Jet.fixed hs))).congr (fun M y => ?_)
    simp only [one_mul,neg_one_smul,prop,numC,← sub_eq_add_neg,← smul_sub]
    rw [smul_smul,smul_smul]
    have := S.ne y
    congr 1
    field_simp
  · intro M y
    simp only [prop,regular_neg,numC,ofReal_neg,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,gamma5_mul_gamma5,slash_odd,
      neg_smul,←smul_neg,neg_sub,sub_neg_eq_add]
    simp only [smul_neg,sub_neg_eq_add,add_comm]

theorem Bounds.current (h : Bounds m ε S q) (hr : ∀ y, R.u y ≤ S.u y) (a : Id) :
    EvenJet R S.val (fun M y => gamma a * prop m ε S q M y) := by
  simpa only [one_mul] using (OddJet.gamma R a).times (h.spin hr)

theorem Bounds.kinetic (h : Bounds m ε S q) (hr : ∀ y, R.u y ≤ S.u y) (a b : ℝ) :
    EvenJet R (fun _ => 1) (fun M y => kinC a b M (q y) * prop m ε S q M y) := by
  have hk : OddJet R (fun y => (S.val y)⁻¹) (fun M y => kinC a b M (q y)) := by
    have hs := (Uniform.const (a:ℂ)).smul h.slash
    refine ⟨((Jet.fixed hs).add (Estimates.mass hr b)).congr (fun M y => ?_),fun M y => kin_odd ..⟩
    simp only [kinC,ofReal_mul,smul_add]
    rw [smul_comm (a:ℂ)]
  simpa only [inv_mul_cancel₀ (S.ne _)] using hk.times (h.spin hr)
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
