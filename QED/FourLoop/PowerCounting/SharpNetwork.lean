/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpLines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the phases of a connected contracted graph
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.RealForm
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
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
open Plane
open QED.GradedProof.SE2Real
open scoped ComplexConjugate
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (φ : Flavoring F κ) (g : Grading κ)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (k : Line C → Vec)

theorem degree (hc : External C) :
    (-1:ℂ)^N * ((-1:ℂ)^Fintype.card (FermionLine C) * (-1:ℂ)^Fintype.card (PhotonLine C)) =
      (-1:ℂ)^(n C+1) := by
  have hn : 0 < N := by
    rcases hc.some_leg with ⟨i,t,_⟩|⟨j,a,_⟩
    · exact t.1.pos
    · exact a.1.pos
  have hh := LoopBoundTwo.loopCount_add_eq hc.connected hn
  change n C + N = Nat.card (FermionLine C ⊕ PhotonLine C) + 1 at hh
  rw [Nat.card_eq_fintype_card,Fintype.card_sum] at hh
  rw [← pow_add,← pow_add]
  apply mul_left_cancel₀ (show (-1:ℂ) ≠ 0 by norm_num)
  rw [← pow_succ',← pow_succ',
    show (N + (Fintype.card (FermionLine C)+Fintype.card (PhotonLine C)))+1 =
      n C + 2*N by omega,pow_add,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow,mul_one,
    show n C+1+1 = n C+2 by omega,pow_add,show (-1:ℂ)^2=1 by norm_num,mul_one]

theorem phase (hc : External C) (H : Legs C) (U : Index κ → ℂ)
    (X : FermionLine C → Mat) (Y : PhotonLine C → Mat) (e : Pins nf na) :
    network H (fun x => (-1:ℂ)^N * U x) (fun f => -X f) (fun g => -Y g) e =
      (-1:ℂ)^(n C+1) * network H U X Y e := by
  unfold network
  rw [← degree hc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · simp only [Frame.lines,Matrix.neg_apply,Finset.prod_neg,Finset.card_univ]
    ring
  · rw [mul_zero]

theorem network_conj (H : Legs C) (U : Index κ → ℂ)
    (X : FermionLine C → Mat) (Y : PhotonLine C → Mat) (e : Pins nf na) :
    network H (fun x => conj (U x)) (fun f => (X f).map conj) (fun g => (Y g).map conj) e =
      conj (network H U X Y e) := by
  simp [network,Frame.lines,map_prod,apply_ite (conj : ℂ → ℂ)]

theorem diagram_reality (hc : External C) (H : Legs C) (e : Pins nf na) :
    (-1:ℂ)^(n C+1) * diagram (reverse P) Φ D φ g pIn qIn k H e =
      ∑ b, mirror e b * conj (diagram P Φ D φ g pIn qIn k H b) := by
  unfold diagram mirror
  rw [← phase hc]
  simp_rw [← network_conj]
  exact contract H (all_sites P Φ D φ g pIn qIn k) (wire_spin P Φ φ k) (wire_light P k) e

variable [Fintype F] [DecidableEq F]

theorem real (hc : External C) (e : Pins nf na) :
    (-1:ℂ)^(n C+1) * Frame.weighted (reverse P) Φ D g pIn qIn k e =
      ∑ b, mirror e b * conj (Frame.weighted P Φ D g pIn qIn k b) := by
  obtain ⟨H⟩ := nonempty_legs hc.attached
  unfold Frame.weighted Graded.regulatedAmplitude
  simp only [map_sum,map_mul,conj_ofReal,Finset.mul_sum,identify _ Φ D _ g _ _ _ H]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [mul_left_comm,diagram_reality P Φ D ψ g pIn qIn k hc H,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end
end QED.PowerCounting.RealForm
end
