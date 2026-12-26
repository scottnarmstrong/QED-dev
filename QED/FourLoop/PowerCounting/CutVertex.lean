/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Net momentum across each cut of a proper QED vertex
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec} {S : Finset (Fin N)}
variable {B : Contraction 1 1 κ}

theorem photon_end (hc : ExternalsAttached B) :
    ∃ z : Wick.PhotonSlot κ, B.1.2 (.inl 0) = .inr z := by
  cases he : B.1.2 (.inl 0) with
  | inl i => exact absurd he (hc.2 _ _)
  | inr z => exact ⟨z,rfl⟩

theorem vertex_out (e : Ends B) {z : Wick.PhotonSlot κ} (hz : B.1.2 (.inl 0) = .inr z)
    (p' p : Vec) (S : Finset (Fin N)) :
    outward B (fun _ => p') (fun _ => p) (fun _ => p'-p) S =
      -((if e.source.1 ∈ S then p else 0) + (if z.1 ∈ S then p'-p else 0) -
        (if e.target.1 ∈ S then p' else 0)) := by
  have hin (v : Fin N) : (∃ s : Wick.FermionVertex κ, s.1 = v ∧ B.1.1 (.inr s) = .inl 0) ↔
      e.source.1 = v := by
    refine ⟨fun ⟨s,hs,h⟩ => ?_, fun h => ⟨_,h,e.enter⟩⟩
    rwa [Sum.inr.inj (B.1.1.injective (e.enter.trans h.symm))]
  have hout (v : Fin N) : (∃ s : Wick.FermionVertex κ, s.1 = v ∧ B.1.1 (.inl 0) = .inr s) ↔
      e.target.1 = v := by
    refine ⟨fun ⟨s,hs,h⟩ => ?_, fun h => ⟨_,h,e.leave⟩⟩
    rwa [Sum.inr.inj (e.leave.symm.trans h)]
  have hq (v : Fin N) : (∃ a : Wick.PhotonSlot κ, a.1 = v ∧ B.1.2 (.inl 0) = .inr a) ↔
      z.1 = v := by
    refine ⟨fun ⟨s,hs,h⟩ => ?_,fun hx => ⟨_,hx,hz⟩⟩
    rwa [Sum.inr.inj (hz.symm.trans h)]
  simp only [outward,externalMomentum,hin,hout,hq,Fin.sum_univ_one,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_ite_eq]

def VertexRegion (P : Params) (p' p : Vec) :=
  -(P.m + lightRadius P)^2 < dot p' p' ∧ -(P.m + lightRadius P)^2 < dot p p ∧
  -(2*lightRadius P)^2 < dot (p'-p) (p'-p)

theorem stronger {x : Vec} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : -a^2 < dot x x) :
    -b^2 < dot x x := (neg_le_neg (pow_le_pow_left₀ ha.le hab 2)).trans_lt hx

theorem neg_dot (x : Vec) : dot (-x) (-x) = dot x x := by simp [dot_eq]

theorem VertexRegion.below (h : VertexRegion P p' p) (hp : Regulated P) (hc : IsOnePI B) :
    Below P B (fun _ => p') (fun _ => p) (fun _ => p'-p) := by
  obtain ⟨e⟩ := endpoints hc.1
  obtain ⟨z,hz⟩ := photon_end hc.1
  intro S
  dsimp only
  rw [vertex_out e hz]
  have hr := radius_pos hp
  have hm := add_pos hp.hm hr
  have hs (hb : bit S e.source.1 ≠ bit S e.target.1) :=
    And.intro (stronger hm (spin_bound hp hc e hb) h.1)
      (stronger hm (spin_bound hp hc e hb) h.2.1)
  have ht (hb : bit S e.source.1 ≠ bit S z.1) :=
    stronger (by linarith only [hr]) (pair_bound hp hc hb) h.2.2
  by_cases hi : e.source.1 ∈ S <;> by_cases ho : e.target.1 ∈ S <;> by_cases hq : z.1 ∈ S <;>
    simp only [hi,ho,hq,ite_true,ite_false,zero_add,add_zero,sub_zero,zero_sub,
      add_sub_cancel,show (p'-p)-p' = -p by abel,sub_self,neg_zero,
      neg_neg,neg_dot,true_or]
  all_goals first
    | exact .inr (hs (by simp [bit,hi,ho])).1
    | exact .inr (hs (by simp [bit,hi,ho])).2
    | exact .inr (ht (by simp [bit,hi,hq]))
    | exact .inr (by rw [show p-p' = -(p'-p) by abel,neg_dot];exact ht (by simp [bit,hi,hq]))

theorem VertexRegion.clear (h : VertexRegion P p' p) (hp : Regulated P) (hc : IsOnePI B) :
    ∃ θ, Clear P (OrderNine.flavors P) (fun _ => p') (fun _ => p) (fun _ => p'-p) B θ :=
  (h.below hp hc).clear hp (.of_one hc (by decide)) (by simp)

theorem spacelike (hp : Regulated P) (ho : dot p' p' = -P.m^2) (hi : dot p p = -P.m^2)
    (hs : 0 ≤ dot (p'-p) (p'-p)) : VertexRegion P p' p := by
  have hr := radius_pos hp
  have ht : -(P.m + lightRadius P)^2 < -P.m^2 := by nlinarith [hp.hm]
  exact ⟨ho.symm ▸ ht,hi.symm ▸ ht,lt_of_lt_of_le (by nlinarith) hs⟩

end
end QED.PowerCounting.Network
end
