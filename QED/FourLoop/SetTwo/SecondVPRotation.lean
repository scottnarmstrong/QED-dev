/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPSteer
public import QED.FourLoop.SetOne.MixMatch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Rotate the real two-loop input term by term at positive prescription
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
open QED.PowerCounting (Vec Space pack zeta)
open QED.ChainProof.RepsIntBB (mk)
variable {V : ℝ} {x : Y → Vec}
variable {z : Y → ℂ} {u : Space} {k : Y → Mom}
variable {d : ℕ} {w : Y → E d}
open QED.PowerCounting.Frame (Continues prescriptionAt axis_entire axis_inv)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink
variable {k' l : Mom} {e : ℝ}
open QED.PowerCounting (CLoops Times Spaces move bent deform)
open QED.Integration.ThreeLoop QED.OneLoop
variable {b : ℝ}
open QED.PowerCounting (pole_eq inner_nz linear_inner time_bound inverse_rule innerCost innerCost_pos)
variable {v : Spaces d} {t : Y → Times d}
open QED.ChainPilot

theorem rotate (hp : Regulated P) (hd : OrderNine.lower P D) (he : 0 < e)
    (hb : |b| < threshold P/2) (u : Space) (A : Piece) (a : Duo) :
    value P D e A (mk b u) a = I * input {P with ε:=e} D (pack b u) A a := by
  let G : CLoops A.d → ℂ := fun q => I * leg {P with ε:=e} D a A (mk b u) q
  have hh (v : Spaces A.d) (τ : Times A.d) (ζ : ℂ) (hz : ζ ∈ rotRect 1) :
      DifferentiableAt ℂ G (move 0 ζ τ v) :=
    (moving (P:=P) (b:=b) (ζ:=ζ) ⟨hp,he,hb,fun _ => hz⟩ D a A u τ v).const_mul I
  have hb' (v : Spaces A.d) :
      ∃ C, ∀ ζ ∈ rotRect 1, ∀ τ, ‖G (move 0 ζ τ v)‖ ≤ C * majorTime A τ := by
    let J := (rotRect 1) × Times A.d
    have f : Flight P e b (fun j : J => j.1.1) := ⟨hp,he,hb,fun j => j.1.2⟩
    obtain ⟨C,_,hc⟩ := (cap_time f D a A (fun j => j.2) v u).mul I
    exact ⟨C,fun ζ hz τ => hc (⟨ζ,hz⟩,τ)⟩
  have hi : Integrable (fun x => G (bent 0 x)) := integrable hp D A a he.le (on_real hb) u
  refine (deform 0 G hh (integrable_time A) hb' hi).2.symm.trans ?_
  have hx (q : PowerCounting.Loops A.d) :
      G (fun i => cv (q i)) = I * Mixed.inner {P with ε:=e} D A (pack b u) q a := by
    have h := unrotated (P:={P with ε:=e}) (QED.PowerCounting.uniform hd _) a A
    have hv := congrFun (congrFun h (pack b u)) q
    unfold G
    rw [← cv_cons]
    exact congrArg (I * ·) hv.symm
  simp_rw [hx]
  simp only [input,jointEnergyFirstIntegral,integral_const_mul]

theorem matches_real (hp : KS.Physical P) (hd : OrderNine.lower P D)
    (he : 0 < e) (ht : e ≤ 1) (hb : |b| < threshold P/2) (u : Space) (a : Duo) :
    second P D e (mk b u) a = I * KS.vp P D 2 e (pack b u) a.1 a.2 := by
  have h : KS.Physical {P with ε:=e} := ⟨⟨hp.he,hp.hm,hp.hγ,hp.hΛ,hp.h₁,hp.h₂,hp.ha,hp.hb⟩,
    hp.hL,hp.ht⟩
  unfold second Panel.high
  simp only [rotate hp.toRegulated hd he hb,← Finset.mul_sum]
  exact congrArg (I * ·) (second_sum h hd he ht (pack b u) a)
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
