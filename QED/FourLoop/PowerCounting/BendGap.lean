/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How much clearance each line needs from the mass shell
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

/-- A quantitative condition on the real part of a shifted energy at t=0.
The floor m is common to all labels used on this line. -/
structure Gap (a : Row L) (q : Vec) (θ : Shift L) (m δ : ℝ) : Prop where
  positive : 0 < δ
  small : δ ≤ 1
  margin : ∀ v, δ * (1 + ‖reading a v‖^2) ≤
    sq3 (reading a v + Fin.tail q) + m^2 - offset a q θ v ^ 2

namespace Gap
variable {a : Row L} {q : Vec} {θ : Shift L} {m δ M ε : ℝ}
variable (h : Gap a q θ m δ)
include h

theorem strict (hm : m^2 ≤ M^2) (v : Spaces L) :
    offset a q θ v ^ 2 < sq3 (reading a v + Fin.tail q) + M^2 := by
  have hδ := h.positive
  linarith only [hm,h.margin v,show 0 < δ * (1 + ‖reading a v‖^2) by positivity]

theorem rect (hm : m^2 ≤ M^2) (hε : 0 < ε) (v : Spaces L) (τ : Times L)
    {z : ℂ} (hz : z ∈ rotRect 1) :
    denC M ε (lc a q (move θ z τ v)) ≠ 0 := by
  rw [move_line,pole_eq]
  exact inner_nz hz hε (h.strict hm v) _

theorem final_ne (hm : m^2 ≤ M^2) (hε : 0 ≤ ε) (x : Loops L) :
    denC M ε (lc a q (bent θ x)) ≠ 0 := by
  rw [bent,move_line]
  exact outer_nz h.positive h.small (h.margin _) hε hm _

variable {d : ℕ} {N : CVec → ℂ} {C : ℝ} {l : List ℝ}

theorem inner (hC : 0 ≤ C) (hN : ∀ w, ‖N w‖ ≤ C * (1 + ‖w‖)^d)
    (hd : d ≤ 2*l.length) (hl : ∀ M ∈ l, m^2 ≤ M^2) (hε : 0 < ε) (v : Spaces L) :
    ∃ A, ∀ z ∈ rotRect 1, ∀ τ,
      let w := lc a q (move θ z τ v)
      ‖N w * dProdC ε l w‖ ≤ A * (nu (reading a τ) ^ (2*l.length-d))⁻¹ := by
  obtain ⟨A,hA⟩ := fixed_space hC hN hd hε _ (fun M hM => h.strict (hl M hM) v)
  refine ⟨A,fun z hz τ => ?_⟩
  simp only [move_line,nu,Real.norm_eq_abs]
  exact hA z hz _

theorem final (hC : 0 ≤ C) (hN : ∀ w, ‖N w‖ ≤ C * (1 + ‖w‖)^d)
    (hd : d ≤ 2*l.length) (hl : ∀ M ∈ l, m^2 ≤ M^2) (hε : 0 ≤ ε) (x : Loops L) :
    let w := lc a q (bent θ x)
    ‖N w * dProdC ε l w‖ ≤ prices C (7+|m|+3*‖Fin.tail q‖) d l (fun _ => 18/δ) *
      (nu (reading a x) ^ (2*l.length-d))⁻¹ := by
  simp only [bent,move_line,nu,time_space (x:=x)]
  exact all_space hC hN hd h.positive h.small hl _ _ (h.margin _) hε _

end Gap

end
end QED.PowerCounting
end
