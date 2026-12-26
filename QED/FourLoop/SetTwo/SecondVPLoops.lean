/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds on the two-site and four-site polarizations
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

def extra (m : ℝ) (ε : Y → ℝ) (S : Radius Y) (q : Y → Mom) (c : Extra) (M : ℝ) (y : Y) :=
  match c with
  | none => (1:Mat)
  | some (a,b) => kinC a b M (q y) * prop m ε S q M y

theorem two {T : Radius Y} {x y : Y → Mom} (hp : Regulated P)
    (hx : Bounds (threshold P) ε S x) (hy : Bounds (threshold P) ε T y)
    (hr : ∀ j, R.u j ≤ S.u j) (ht : ∀ j, R.u j ≤ T.u j) (a : Duo) (c : Extra) :
    Uniform (fun j => R.val j^4 * (S.val j * T.val j) *
      twoC {P with ε:=ε j} a c (x j) (y j)) := by
  have he : EvenJet R (fun _ => 1) (extra (threshold P) ε T y c) := by
    rcases c with _|⟨b,d⟩
    · exact ⟨Jet.const ((1:ℂ) • (1:Mat)),fun _ _ => by rw [extra,Matrix.mul_one,gamma5_mul_gamma5];rfl⟩
    · exact hy.kinetic ht b d
  have hj := ((hx.current hr a.1).times (hy.current ht a.2)).times he
  have hh := trace_bound (H:=fun j M =>
    (pairC {P with ε:=ε j} M a.1 (x j) * pairC {P with ε:=ε j} M a.2 (y j) *
      extraC {P with ε:=ε j} M (y j) c).trace) hp hj (by
        intro j i
        simp only [hx.prop_eq (below hp i),hy.prop_eq (below hp i),pairC]
        cases c <;> simp only [extra,extraC,hy.prop_eq (below hp i)])
  refine hh.congr (fun j => ?_)
  rw [mul_one,mul_assoc (R.val j^4)]
  rfl

theorem four {S : Id → Radius Y} {T : Radius Y}
    {x : Y → Id → Mom} {y : Y → Mom} (hp : Regulated P)
    (hx : ∀ i, Bounds (threshold P) ε (S i) (fun j => x j i)) (hy : Bounds (threshold P) ε T y)
    (hr : ∀ i j, R.u j ≤ (S i).u j) (a : Id → Id → Id → Id) :
    Uniform (fun j => R.val j^4 * scale4 S j * T.val j^4 *
      fourC {P with ε:=ε j} a (x j) (y j)) := by
  simp only [fourC,Finset.mul_sum]
  refine Uniform.sum _ fun u => Uniform.sum _ fun v => ?_
  let z (j : Y) (M : ℝ) (i : Id) := pairC {P with ε:=ε j} M (a u v i) (x j i)
  have hj := ((((hx 0).current (hr 0) (a u v 0)).times ((hx 1).current (hr 1) (a u v 1))).times
    ((hx 2).current (hr 2) (a u v 2))).times ((hx 3).current (hr 3) (a u v 3))
  have hh := trace_bound (H:=fun j M => (z j M 0 * z j M 1 * z j M 2 * z j M 3).trace)
    hp hj (fun j i => by simp only [z,pairC,fun t => (hx t).prop_eq (below hp i)])
  refine ((photon hy u v).mul hh).congr (fun j => ?_)
  change _ = _ * (_ * pv P (fun M => (z j M 0 * z j M 1 * z j M 2 * z j M 3).trace))
  unfold scale4
  ring
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
