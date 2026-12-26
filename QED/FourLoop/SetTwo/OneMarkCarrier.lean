/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkSum
public import QED.FourLoop.SetTwo.DriveSpans
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A host bound that permits a full power of momentum squared on the marked photon
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.Integration.ThreeLoop QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
open Drive
open scoped Classical
variable {L : ℕ} {C : Plate n r s}

def bridge (P : Params) (z : ℂ) := ((4*Tube.Second.threshold P ^ 2:ℝ):ℂ) + z

def heavy (P : Params) (i : Fin L) (a b : Id) : Factor L :=
  {marked P i a b with
    N := fun k => (marked P i a b).N k * bridge P (dotC k k)
    d := 4}

theorem heavy_ok (hp : Regulated P) (i : Fin L) (a b : Id) : Factor.Valid P (heavy P i a b) := by
  have h := marked_ok i a b hp
  exact ⟨h.active,h.lower,h.avoids,(by decide : 4 ≤ 8),
    h.growth.mul (((Growth.const _).up (by decide : 0 ≤ 2)).add Growth.square)⟩

theorem heavy_apply {w : CLoops L} (i : Fin L) (a b : Id) (h : Drive.Safe P ε w) (p' p : Vec) :
    (heavy P i a b).eval p' p ε w =
      singly P ε (w i) a b * bridge P (dotC (w i) (w i)) := by
  rw [← marked_apply i a b h p' p]
  simp only [Factor.eval,heavy,marked,apply_basis]
  ring

def factors (C : Plate n r s) (P : Params) (D : Ct) (t : Ends) (l : Fin r → Id) (x : Drive.Paint n) :
    Slot n s → Factor (s+1) :=
  Sum.elim (segment C P D t l x) <| Sum.elim
    (fun i => ordinary P (C.other i).1 (l (C.other i).2.1) (l (C.other i).2.2))
    (Sum.elim (fun _ => heavy P C.j (l C.a) (l C.b)) (fun _ => unitFactor P C.j))

variable (D : Ct) (t : Ends) (l : Fin r → Id) (x : Drive.Paint n)

theorem paid (h : Drive.Sound C) (P : Params) :
    Pays (fun i => Drive.part (factors C P D t l x i).u)
      (Factor.power ∘ factors C P D t l x) (onSpin C) onLight := by
  have hh := h.pay (P:=P) D t l x (unitFactor P C.j)
  have he : (fun i => Drive.part (factors C P D t l x i).u) =
      (fun i => Drive.part (whole C P D t l x (unitFactor P C.j) i).u) := by
    funext i
    rcases i with i|i|i|i <;> rfl
  rw [he]
  refine ⟨hh.1,hh.2.1,?_⟩
  rintro (i|i|i|i)
  · exact hh.2.2 (.inl i)
  · exact hh.2.2 (.inr (.inl i))
  · exact (by decide : 0 + 4 ≤ 4)
  · exact Nat.zero_le _

theorem valid (h : Drive.Sound C) (hp : Regulated P) :
    ∀ i, Factor.Valid P (factors C P D t l x i) := by
  rintro (i|i|i|i)
  · exact segment_ok C D t l x hp i (h.rows i)
  · exact ordinary_ok _ _ _ hp
  · exact heavy_ok hp _ _ _
  exact ⟨one_pos,by simp [factors,unitFactor],
    fun _ => photon_at hp _ _ _ (photon_bounds hp).1,le_rfl,Growth.const 1⟩
theorem controlled (h : Drive.Sound C) (hp : Regulated P) :
    Drive.Controlled P (fun p' p ε w =>
      C.first P D p' p t ε w * bridge P (dotC (w C.j) (w C.j))) := by
  have he (l x) := Factor.product (valid D t l x h hp)
    (paid D t l x h P) (Drive.start C P D t l x)
  have hh := (Drive.Controlled.sum (F:=fun l p' p ε w =>
    ∑ x, Drive.start C P D t l x * ∏ i, (factors C P D t l x i).eval p' p ε w)
    (fun l => Drive.Controlled.sum (F:=fun x p' p ε w =>
      Drive.start C P D t l x * ∏ i, (factors C P D t l x i).eval p' p ε w) (he l))).scalar
        (QED.ChainPilot.Mixed.norm (s+1))
  refine hh.congr hp fun p' p ε w hw => ?_
  have hu : (unitFactor P C.j).eval p' p ε w = 1 := by simp [Factor.eval,unitFactor,dProdC]
  simp only [Plate.first,Drive.spin C P D t _ h.first,Plate.spectators,factors,
    Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.prod_unique,ordinary_apply _ _ _ hw,
    heavy_apply _ _ _ hw,hu,mul_one,mul_assoc,Finset.sum_mul,Finset.mul_sum]

end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
