/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameWires
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact covariance of the frozen graded real-momentum amplitude
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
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
variable {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (φ : Flavoring F κ) (g : Grading κ)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (k : Line C → Vec)

variable (H : Legs C) (a b : Fin nf → Idx) (u : Fin na → Idx)

theorem pinned (x : Index κ) :
    ((∀ i t, C.1.1 (.inl i) = .inr t → x.1 t = a i) ∧
     (∀ t i, C.1.1 (.inr t) = .inl i → x.2.1 t = b i) ∧
     (∀ j c, C.1.2 (.inl j) = .inr c → x.2.2 c = u j)) ↔
      pins H x = (a,b,u) := by
  constructor
  · rintro ⟨h,h',h''⟩
    exact Prod.ext (funext fun i => h _ _ (H.out_eq i)) (Prod.ext
      (funext fun i => h' _ _ (H.in_eq i)) (funext fun i => h'' _ _ (H.vec_eq i)))
  · intro h
    simp only [pins,Prod.mk.injEq] at h
    refine ⟨fun i t e => ?_,fun t i e => ?_,fun j c e => ?_⟩
    · rw [H.out_eq] at e
      rw [← Sum.inr.inj e]
      exact congrFun h.1 i
    · rw [← H.in_eq] at e
      rw [Sum.inr.inj (C.1.1.injective e)]
      exact congrFun h.2.1 i
    · rw [H.vec_eq] at e
      rw [← Sum.inr.inj e]
      exact congrFun h.2.2 j

theorem identify :
    Graded.contractionAmplitude P Φ D C φ g pIn qIn k a b u =
      diagram P Φ D φ g pIn qIn k H (a,b,u) := by
  rw [Graded.contractionAmplitude,diagram,network,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro β _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hx : pins H (α,β,l) = (a,b,u)
  · rw [ite_eq_left ((pinned H a b u (α,β,l)).mpr hx),ite_eq_left hx,one_mul]
    simp only [lines,spinLines,lightLines,Matrix.smul_apply,
      Matrix.of_apply,smul_eq_mul,mul_assoc]
    rfl
  · rw [ite_eq_right (mt (pinned H a b u (α,β,l)).mp hx),zero_mul,ite_eq_right hx]

def indexed (e : Pins nf na) :=
  Graded.contractionAmplitude P Φ D C φ g pIn qIn k e.1
    e.2.1 e.2.2

theorem wick (hc : ExternalsAttached C) (h : IsSpinLift M S T) (e : Pins nf na) :
    indexed P Φ D φ g (act M pIn) (act M qIn) (act M k) e =
      ∑ p, outer M S T e p * indexed P Φ D φ g pIn qIn k p := by
  obtain ⟨H⟩ := nonempty_legs hc
  simp only [indexed,identify P Φ D φ g _ _ _ H]
  exact move P Φ D φ g pIn qIn k H h e

end
end QED.PowerCounting.Frame
end
