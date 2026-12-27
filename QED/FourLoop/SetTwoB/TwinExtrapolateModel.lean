/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolateOrigin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The uniform third-order error against a regular realization of the exact line
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Nodes.Taylor
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Share (one)
open Difference (Range)
variable {h : ℝ}

variable {f g : ℝ → ℝ} {d k u v w ε : ℝ}

open QED.ChainPilot.Marked.Coil.Panel
open Ports.Single.TraceLine
open SpectralLift.Damped.Ray (Ready)
open QED.OrderNine (Regulated)
open QED.ChainProof.SetCRegDisp (vpPhotonT)
open QED.TwoLoop.UnitVPLink (photonD)

structure Model (A B T : ℝ) (R : ℝ → ℝ) : Prop extends Regular R where
  size : Small (3*(1/√T)) R
  eq : EqOn R (product A B T 0) (Ioi (0:ℝ))

theorem model (hp : Regulated P) (r : Range (Photon.small P) (Photon.large P)) (ht : 4 ≤ T) :
    Model (Photon.small P) (Photon.large P) T (Share.weight P T) := by
  have h := Height.ready hp ht
  exact ⟨⟨h.meas,h.decay⟩,ready_small h ht,fun _ hs => unshifted hp r T hs⟩

theorem exists_model (r : Range A B) (ht : 4 ≤ T) : ∃ R, Model A B T R := by
  let D : Params := {OrderNine.unit with
    mγ := √A, Λ := √B, M₁ := 2, M₂ := 3, c₁ := -8/5, c₂ := 3/5}
  have hp : Regulated D := by
    refine ⟨one_ne_zero,zero_lt_one,sqrt_pos.mpr r.pos,sqrt_pos.mpr r.upper,
      ?_,?_,?_,?_⟩ <;> norm_num [D,OrderNine.unit]
  have ha : Photon.small D = A := by
    change (√A/1)^2 = A
    rw [div_one,sq_sqrt r.pos.le]
  have hb : Photon.large D = B := by
    change (√B/1)^2 = B
    rw [div_one,sq_sqrt r.upper.le]
  have h : Range (Photon.small D) (Photon.large D) := by rwa [ha,hb]
  have he := model hp h ht
  rw [ha,hb] at he
  exact ⟨_,he⟩

theorem Window.small (w : Window A B T h) (m : Model A B T R) :
    Small (toll*h^3*(1/√T)) ((pack A B T h).line-R) := by
  have := toll_pos
  have := w.pos
  refine ⟨by positivity,fun s hs => ?_,fun s hs => ?_⟩
  · rw [Pi.sub_apply,m.eq hs]
    exact w.value_error hs
  have he : R =ᶠ[𝓝 s] product A B T 0 := (lt_mem_nhds hs).mono fun _ hx => m.eq hx
  rw [deriv_sub (w.regular.smooth hs) (m.smooth hs),mul_sub,he.deriv_eq]
  exact w.slope_error hs
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end
