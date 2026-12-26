/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSigns
public import QED.FourLoop.Quadrature.SlopeFinished
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single homogeneous denominator for all spin and momentum samples
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.GradedProof.X1D
open QED.TwoLoop.PauliZeroLimit (node lbasis node_injOn)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open SetEFixed (EntryLim VertexFun)
variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
variable (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L)

open QFT.PowerSimplex



open QFT.Slopes (Denominator Numerator)
open QED.ChainProof.SetDModel

def numDegree := (bound O+n)*L

def common :=
  let B := sys O Q d side e
  QFT.Slopes.den B.α (atPair side e (base Q.m)) B.M (bound O) n

theorem dimension_eq (e : Fin (t+1) ≃ Fields n L) : 2*L+n = t+1 := by
  have h := Fintype.card_congr e
  simp [Fields] at h
  omega

variable (h : Standard C) (ho : O.phot = d) {b : Fin L → ℝ} (hb : Safe Q b)
include h ho hb

theorem regular :
    QFT.Slopes.Regular (sys O Q d side e).α (atPair side e (base Q.m)) (sys O Q d side e).M := by
  have hp := profile O Q d side e h ho hb
  obtain ⟨c,hc,hv⟩ := at_rest O Q d side e h ho hb
  exact ⟨hp,fun _ hx => posDef_symanzikMatrix _ (fun i => hx i) (span O Q d side e ho),
    fun x hx => hc.trans_le (hv x (subset hx) (hp.U.pos _ hx).ne')⟩

theorem common_positive : Denominator (numDegree O + (t+1)) (common O Q d side e) := by
  have hp := (profile O Q d side e h ho hb).denominator (bound O) n
  rw [dimension_eq e] at hp
  exact hp

variable (hl : 0 < L)
include hl

theorem density_polynomial (μ i j : Fin 4) (w : PairArgs) :
    Numerator (numDegree O) (common O Q d side e) (density O Q U d side e μ i j w) := by
  have hp := regular O Q d side e h ho hb
  have hk := strict O e h hl
  simp only [Function.comp_apply,e.sum_comp] at hk
  change bound O + 4*L < 2*(t+1) at hk
  let R := P O Q U d side (w 0) (w 1) μ i j
  have hd : R.totalDegree ≤ bound O := (formal O Q U _ μ i j).choose_spec.1
  have hb' : bound O < 2*n := by
    have := dimension_eq e
    omega
  have hm := QFT.Slopes.polynomial hp (atPair side e w) (bound O) n hb' R hd
  refine QFT.Slopes.MomentForm.congr hm ?_
  intro x hx
  have hL := hp.pd x hx
  have hv := hp.pos x hx
  have hd' := QFT.Slopes.trans_degree (loopParamShift (sys O Q d side e).α (atPair side e w) x) R
  have hsize : R.totalDegree + 4*L < 2*(t+1) := (Nat.add_le_add_right hd _).trans_lt hk
  rw [QFT.Slopes.moment,dimension_eq e,sdModel_wickIntegral_eq_closed_of_pos hL hv _
    (show _ < R.totalDegree+1 from Nat.lt_succ_of_le hd') (by omega)]
  rfl

theorem array_polynomial (k : ProjIx) :
    Numerator (numDegree O) (common O Q d side e) (fun x => array O Q U d side e x k) := by
  have he := density_polynomial O Q U d side e h ho hb hl
  rcases k with ⟨μ,i,j⟩|⟨a,μ,i,j⟩
  · exact (he μ i j (base Q.m)).left _
  · simp only [array,Sum.elim_inr]
    apply Numerator.left
    apply Numerator.left
    exact Numerator.sum _ fun r _ => (he μ i j (grid O Q.m a r)).left _

theorem pauli_polynomial :
    Numerator (numDegree O) (common O Q d side e) (pauli O Q U d side e) := by
  unfold pauli
  simp only [seLin_eq_sum (array O Q U d side e _)]
  exact Numerator.sum _ fun k _ => (array_polynomial O Q U d side e h ho hb hl k).right _

end Shell

end
end QED.OpenCatalogue.Routing
end
