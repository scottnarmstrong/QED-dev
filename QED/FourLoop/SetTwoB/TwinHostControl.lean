/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control of a metric insertion with one extra factor
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

def factors (C : Plate n r s) (P : Params) (F : CVec → ℂ) (A : Factor (s+1)) (D : Ct)
    (t : Ends) (l : Fin r → Id) (x : Drive.Paint n) :
    Slot n s → Factor (s+1) :=
  Sum.elim (segment C P D t l x) <| Sum.elim
    (fun i => ordinary P (C.other i).1 (l (C.other i).2.1) (l (C.other i).2.2))
    (Sum.elim (fun _ => heavy P F C.j (l C.a) (l C.b)) (fun _ => A))

variable (D : Ct) (t : Ends) (l : Fin r → Id) (x : Drive.Paint n)

theorem paid (h : Drive.Sound C) (P : Params) (F : CVec → ℂ) (A : Factor (s+1)) :
    Pays (fun i => Drive.part (factors C P F A D t l x i).u)
      (Factor.power ∘ factors C P F A D t l x) (onSpin C) onLight := by
  have hh := h.pay (P:=P) D t l x A
  have he : (fun i => Drive.part (factors C P F A D t l x i).u) =
      (fun i => Drive.part (whole C P D t l x A i).u) := by
    funext i
    rcases i with i|i|i|i <;> rfl
  rw [he]
  refine ⟨hh.1,hh.2.1,?_⟩
  rintro (i|i|i|i)
  · exact hh.2.2 (.inl i)
  · exact hh.2.2 (.inr (.inl i))
  · exact (by decide : 0 + 4 ≤ 4)
  · exact Nat.zero_le _

theorem valid (h : Drive.Sound C) (hp : Regulated P) (hf : Growth 2 F) (ha : Factor.Valid P A) :
    ∀ i, Factor.Valid P (factors C P F A D t l x i) := by
  rintro (i|i|i|i)
  · exact segment_ok C D t l x hp i (h.rows i)
  · exact ordinary_ok _ _ _ hp
  · exact heavy_ok hp hf _ _ _
  exact ha

theorem controlled (h : Drive.Sound C) (hp : Regulated P) (hf : Growth 2 F)
    (ha : Factor.Valid P A) :
    Drive.Controlled P (fun p' p ε w =>
      first C P D p' p t ε w * F (w C.j) * A.eval p' p ε w) := by
  have he (l x) := Factor.product (valid D t l x h hp hf ha)
    (paid D t l x h P F A) (Drive.start C P D t l x)
  have hh := (Drive.Controlled.sum (F:=fun l p' p ε w =>
    ∑ x, Drive.start C P D t l x * ∏ i, (factors C P F A D t l x i).eval p' p ε w)
    (fun l => Drive.Controlled.sum (F:=fun x p' p ε w =>
      Drive.start C P D t l x * ∏ i, (factors C P F A D t l x i).eval p' p ε w) (he l))).scalar
        (QED.ChainPilot.Mixed.norm (s+1))
  refine hh.congr hp fun p' p ε w hw => ?_
  simp only [first,Drive.spin C P D t _ h.first,Plate.spectators,factors,
    Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.prod_unique,ordinary_apply _ _ _ hw,
    heavy_apply _ _ _ hw,mul_assoc,Finset.sum_mul,Finset.mul_sum]
end
end QED.ChainPilot.Twin.Ward.Host
end
