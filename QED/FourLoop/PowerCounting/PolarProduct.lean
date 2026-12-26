/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The primary trace and the factors independent of its momentum
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof

variable (P : Params) (D : Ct) (B : Env t G d s) (w : Word t G)
    (r : Loops t) (v : Vec) (u : Paint s) (y : Gauge G)

def packet (f : Fields) (p : Option (Port G)) (k : Vec) :=
  insertion P D f y (rotate k) p * prop P 0 f (rotate k)

def link (e : Step t G) :=
  packet P D y (u (.inl ())) e.port (v + realize r e.offset)

def primary := (w.map (link P D r v u y)).prod

def passive (j : Fin s × Fin 2) :=
  packet P D y (u (.inr j.1)) (some (B.bubble j)) (realize r (B.second j))

def fixed :=
  trees P D B rotate (Fin.cons (0:Vec) r) y * wires P 0 B rotate (Fin.cons (0:Vec) r) y *
    ∑ a : Fin s × Fin 2 → Idx, ∏ j, passive P D B r u y j (a j) (a (j.1,advance j.2))

def total (x : Loops (t+1)) :=
  ∑ u, coefficient P u * ∑ y : Lor G, fixed P D B (Fin.tail x) u y.1 *
    (primary P D w (Fin.tail x) (x 0) u y.1).trace

variable (x : Loops (t+1))

theorem combine_spin (a : Indices w.length s) :
    (∑ b, component P D 0 B w rotate x u y a b) =
      (trees P D B rotate x y * wires P 0 B rotate x y) *
      ∏ i, (V P D B w rotate x u y i * S P 0 B w rotate x u i) (a i) (a (nextSlot i)) := by
  simp only [component,Matrix.mul_apply]
  rw [Fintype.prod_sum,Finset.mul_sum]


theorem slot_sum {s : ℕ} (w : Word t G) (hl : 0 < w.length)
    (M : Slot w.length s → Mat) (K : Step t G → Mat) (R : Fin s × Fin 2 → Mat)
    (ha : ∀ i, M (.inl i) = K (w.get i)) (hb : ∀ j, M (.inr j) = R j) :
    (∑ a : Indices w.length s, ∏ i, M i (a i) (a (nextSlot i))) =
      (∑ b : Fin s × Fin 2 → Idx, ∏ j, R j (b j) (b (j.1,advance j.2))) *
      (w.map K).prod.trace := by
  let H := Equiv.sumArrowEquivProdArrow (Fin w.length) (Fin s × Fin 2) Idx
  rw [← H.symm.sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type,ha,hb]
  change (∑ a : Fin w.length → Idx, ∑ b : Fin s × Fin 2 → Idx,
    (∏ i, K (w.get i) (a i) (a (advance i))) *
    ∏ j, R j (b j) (b (j.1,advance j.2))) = _
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [cycle_trace K w hl,mul_comm]

theorem split_active (hl : 0 < w.length) :
    (∑ a, ∑ b, component P D 0 B w rotate x u y a b) =
      fixed P D B (Fin.tail x) u y * (primary P D w (Fin.tail x) (x 0) u y).trace := by
  simp only [combine_spin,← Finset.mul_sum]
  rw [slot_sum w hl _ (link P D (Fin.tail x) (x 0) u y)
    (passive P D B (Fin.tail x) u y) (fun _ => rfl) (fun _ => rfl),← mul_assoc]
  rfl

theorem contracted (hl : 0 < w.length) :
    expanded P D 0 B w rotate x = total P D B w x := by
  unfold expanded total
  simp only [split_active P D B w _ _ _ hl]

end
end QED.PowerCounting.Polarization
end
