/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendVirtual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A contour for the two-photon proper function, including the full light cone
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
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

variable {B : Contraction 0 2 κ}

theorem photon_slot (hc : ExternalsAttached B) (j : Fin 2) :
    ∃ a, B.1.2 (.inl j) = .inr a := by
  cases he : B.1.2 (.inl j) with
  | inl i => exact absurd he (hc.2 _ _)
  | inr a => exact ⟨a,rfl⟩

theorem photon_port {j : Fin 2} {a : Wick.PhotonSlot κ}
    (ha : B.1.2 (.inl j) = .inr a) (v : Fin N) :
    (∃ d : Wick.PhotonSlot κ, d.1 = v ∧ B.1.2 (.inl j) = .inr d) ↔ a.1 = v := by
  refine ⟨fun ⟨d,hd,he⟩ => ?_,fun h => ⟨_,h,ha⟩⟩
  rwa [Sum.inr.inj (ha.symm.trans he)]

theorem photon_supply {a b : Wick.PhotonSlot κ}
    (ha : B.1.2 (.inl 0) = .inr a) (hb : B.1.2 (.inl 1) = .inr b)
    {f : Line B → ℝ} (hf : UnitPath ∅ a.1 b.1 f) (p : Vec) (u : Space) :
    supplies ![] ![] ![p,-p] B u (residual u p • f) := by
  intro v
  rw [map_smul,hf.1]
  simp only [externalMomentum,Finset.univ_eq_empty,Finset.sum_empty,Fin.sum_univ_two,
    photon_port ha,photon_port hb,Matrix.cons_val_zero,Matrix.cons_val_one,
    Pi.smul_apply,smul_eq_mul,Pi.sub_apply,delta,zero_add,sub_zero]
  split_ifs <;> simp

def lightRadius (P : Params) := min P.m (min P.mγ P.Λ)

theorem radius_pos (hp : Regulated P) : 0 < lightRadius P := lt_min hp.hm (lt_min hp.hγ hp.hΛ)

theorem radius_le (P : Params) (i : Line B) : lightRadius P ≤ threshold P i := by
  rcases i with f|g
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem photon_clear (hp : Regulated P) (hc : IsOnePI B) (h : -(lightRadius P)^2 < dot p p) :
    ∃ θ, Clear P (OrderNine.flavors P) ![] ![] ![p,-p] B θ := by
  have ha := sq_pos_of_pos (radius_pos hp)
  let u := adapted ((lightRadius P)^2) p
  obtain ⟨a,he⟩ := photon_slot hc.1 0
  obtain ⟨b,hb⟩ := photon_slot hc.1 1
  obtain ⟨f,hf⟩ := path (hc.2.1 a.1 b.1)
  have hw : Feasible P ![] ![] ![p,-p] B u (residual u p • f) := by
    refine ⟨photon_supply he hb hf p u, fun i => ?_⟩
    have ht : f i ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf.2.2 i) 2
    rw [Pi.smul_apply,smul_eq_mul,mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) ht).trans_lt ((virtual_slack ha h).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_pos hp).le (radius_le P i) _)
        (adapted_future ha h).le))
  exact hw.admits hp (.of_one hc (by decide)) (by simp [Fin.sum_univ_two])

end
end QED.PowerCounting
end
