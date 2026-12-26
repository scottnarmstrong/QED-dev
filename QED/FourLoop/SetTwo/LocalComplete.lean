/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalFive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All seventeen II(c) hosts at a single spectral scale
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}
open QED.ChainProof.HCBB2 QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalfAtAssembly
open QED.OneLoop.VertexLimit
open QED.Integration (feynmanMeasure)
open scoped Real
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open QED.ChainPilot.Cubic (charge)

def fixed (P : Params) (T : ℝ) := 1/I *
  ((∑ i, uBD P i P.mγ P.Λ T) + both P T)

def atScale (P : Params) (D : Ct) (T : ℝ) : Unity.VFn :=
  fun p' p => Ports.total P D p' p T

theorem atScale_pauli (hp : Physical P) (ht : Photon.admits P T) (hd : lower P D) :
    PiecePauli P.m (atScale P D T) (Unity.divisor P * fixed P T) := by
  have hg := PiecePauli.sum (fun i => Unity.barePauli hp ht i D)
  have hc := PiecePauli.sum (fun i => current_pauli hp.toRegulated ht hd i)
  have hm := PiecePauli.sum (fun i => kinetic_pauli hp.toRegulated ht hd i)
  have he := (hg.add (hc.add hm)).smul (1/I)
  simp only [← Finset.mul_sum,← mul_add,aggregate] at he
  rw [fixed,mul_left_comm]
  convert he using 1
  funext p' p μ
  ext a b
  simp only [atScale,Ports.total,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.add_apply,Matrix.sum_apply,Unity.read]

def image (P : Params) (T : ℝ) :=
  Photon.alpha P * (Unity.divisor P * Ports.extra P T (fixed P))

def sample (P : Params) (D : Ct) (T : ℝ) : Unity.VFn := fun p' p => Photon.sampled P D p' p T

theorem sample_pauli (hp : Physical P) (h : Regular P T) (hd : lower P D) :
    PiecePauli P.m (sample P D T) (image P T) := by
  have hx : PiecePauli P.m (Unity.differences P T (atScale P D))
      (Ports.extra P T (fun t => Unity.divisor P * fixed P t)) :=
    Unity.diff_pauli hp.toRegulated h.spectral (fun ht => atScale_pauli hp ht hd)
  rw [extra_mul] at hx
  refine Unity.congr_near (hx.smul (Photon.alpha P)) ?_
  filter_upwards [Unity.nearby hp.toRegulated] with v hv
  funext μ
  ext a b
  simp only [Unity.differences,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,sample,atScale]
  exact (Drive.pulled hp.toRegulated hv.1 h D μ a b).symm

def shell (P : Params) (T : ℝ) := 1/I * ∑ i, uSC P i P.mγ P.Λ T

theorem complete (hp : Regulated P) (T : ℝ) :
    QED.ChainPilot.Cubic.complete P P.mγ P.Λ T =
      64*π^6/P.e^6 * (fixed P T + shell P T).re := by
  have h := lift_norm hp (vertexTerm P T - massTerm P T)
  rw [← both] at h
  unfold QED.ChainPilot.Cubic.complete
  change kerRe _ _ _ _ _ _ _ + vertexTerm P T - massTerm P T = _
  rw [add_sub_assoc,← h]
  simp only [fixed,shell,kerRe,kerNorm,Finset.sum_const_zero,add_zero,mul_add,Complex.add_re]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
