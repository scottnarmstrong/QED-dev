/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsSpin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exterior spin factor is independent of every inserted photon port
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}

def node (P : Params) (D : Ct) (l : Fin r → Id) (t : Ends) (k : CVec) (a : Rule r) : Mat :=
  Matrix.of fun i j => event P D (.inl 0) (fun v => v.elim t.2.2 l) k i j a

def channel (P : Params) (D : Ct) (p : CVec) (t : Ends) (l : Fin r → Id)
    (a : Fin (n+1) → Rule r) (k : Fin n → CVec) :=
  lineProd n (fun i => node P D l t ((Fin.cons p k : Fin (n+1) → CVec) i) (a i))
    (fun i => Matrix.of (electron P.m (k i))) t.1 t.2.1

def spinVal (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (S : Outer r)
    (x : E S.s) (l : Fin S.b → Id) :=
  channel P D (cv p) t l S.rule (applyRow p' p (mainLine P S.s x) ∘ S.electron)

def linkVal (P : Params) (p' p : Vec) (S : Outer r) (x : E S.s) (d : Keys S.plain) :=
  ∏ i, wire P (applyRow p' p (mainLine P S.s x) (S.light i))
    (atTip d (S.start i)) (atTip d (S.stop i))

theorem separate_core (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (S : Outer r)
    (x : E S.s) (d : Keys S.plain) :
    core P D S.plain p' p t x d =
      QED.ChainPilot.Mixed.norm S.s * (spinVal P D p' p t S x d.1 * linkVal P p' p S x d) := by
  rw [core,← Finset.sum_mul,spinVal,channel,← contract]
  rfl

theorem separate_body (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (S : Outer r)
    (W : Link) (x : E S.s) :
    body P D p' p t S W x =
      QED.ChainPilot.Mixed.norm S.s * ∑ l, spinVal P D p' p t S x l *
        ∑ d, linkVal P p' p S x (l,d) * ∏ i, W (mark P S.plain p' p x i) (d i) := by
  unfold body
  rw [Fintype.sum_prod_type]
  simp only [separate_core,mul_assoc,Finset.mul_sum]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
