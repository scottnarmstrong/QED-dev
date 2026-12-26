/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SoftUniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Covariance, reflection and reality for differences of auxiliary amplitudes
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Soft
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}
open QED.PowerCounting QED.ChainProof.SetEFixed QED.Dirac QED.Graded
open QED.ChainProof.SetCMainB QED.ChainProof.SetCPauli QED.OneLoop
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.LimitCovariance
open Matrix QED.ChainProof.RepsIntBB
variable {Y : Amplitude} {Z : ℂ}
open QED.ChainPilot.Marked.Coil.Panel.Ports

variable {X : Amplitude}

theorem sub {V W} (hx : relation X P D p' p V) (hy : relation Y P D p' p W) :
    relation (X - Y) P D p' p (V - W) :=
  fun μ i j => (hx μ i j).sub (hy μ i j)

theorem Law.sub (H : Law X P D) (G : Law Y P D) : Law (X - Y) P D := by
  have e {p' p} (hs : IsPairQ P.m p' p) := Soft.sub (H.has hs) (G.has hs)
  refine ⟨⟨H.cov.pos,fun _ _ hs => ⟨_,e hs⟩,fun _ _ _ _ _ h k => unique h k,?_⟩,?_,?_⟩
  · intro M S T hM p' p hs ho hi V W hv hw μ
    have ht := Joint.lift_pair hM hs ho hi
    rw [unique hv (e hs),unique hw (e ht),Pi.sub_apply,mul_sub,sub_mul,
      H.cov.cov _ _ _ hM _ _ hs ho hi _ _ (H.has hs) (H.has ht),
      G.cov.cov _ _ _ hM _ _ hs ho hi _ _ (G.has hs) (G.has ht)]
    simp only [vecAct,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]
  · intro p' p hs V W hv hw μ
    have ht := isPairQ_swap hs
    rw [unique hv (e hs),unique hw (e ht),Pi.sub_apply,Pi.sub_apply,transpose_sub,
      mul_sub,sub_mul,mul_sub,sub_mul,
      H.mirror _ _ hs _ _ (H.has hs) (H.has ht),G.mirror _ _ hs _ _ (G.has hs) (G.has ht)]
  · intro p' p hs V hv μ
    rw [unique hv (e hs),Pi.sub_apply,QED.GradedProof.SE2Real.sharp_sub,
      H.fixed _ _ hs _ (H.has hs),G.fixed _ _ hs _ (G.has hs)]

theorem on_job (hp : Regulated P) (hd : QED.PowerCounting.Uniform (OrderNine.flavors P) D 2)
    {j : Job} (hj : j ≠ .unassigned) (hv : j ≠ .V) :
    Law (raw (lookup roster) j) P D := by
  rw [raw,ite_eq_right hv,add_zero,assigned _ _ hj]
  exact law_uniform hp hd _ (fun _ _ hs => Mirror.grade (T:=roster) Mirror.checked hs)
    (fun _ _ hs => (included _ hs).1.1.1.1)
end
end QED.OrderNine.Campaign.Soft
end
