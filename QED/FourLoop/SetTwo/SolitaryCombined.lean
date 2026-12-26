/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryFive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Single spectral formula at fixed cutoffs for all fifteen placements
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel.Solitary
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
open QED.OrderNine.VertexReduction (Core)
open QED.OrderNine.Campaign.Spectator (up bills price)
variable {c : Core}
open Photon (plain vp feed_eq)
open QED.ChainPilot.KS (Physical)
variable {i : Fin 5} {S : Outer 1}
open QFT.Corner (J μ inside)
open Photon.Distinct (part density)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QFT.Fold.Extension (region)
open QFT.Fold.Extension QFT.Fold
open QED.ChainPilot.Same.Folded
open Photon (scale scalar)
open Photon.Distinct (weight_int part_eq)
open QED.ChainProof.SetANest
variable {u T : ℝ}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB

def sample (P : Params) (D : Ct) (p' p : Vec) (T : ℝ) : Vertex :=
  (1/I) • ((∑ k, Unity.read (current k) P D T p' p) + ∑ k, Unity.read (kinetic k) P D T p' p)

def weighted (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (u : ℝ) :=
  (Photon.Distinct.density P u:ℂ) * sample P D p' p (mass u) t.2.2 t.1 t.2.1

def result (P : Params) (D : Ct) : Unity.VFn := fun p' p m =>
  Matrix.of fun i j => ∫ u, weighted P D p' p (i,j,m) u ∂μ

theorem expand_weight (P : Params) (D : Ct) (p' p : Vec) (t : Ends) :
    weighted P D p' p t =ᵐ[μ] fun u => (1/I) * ∑ i, site P D p' p t (shapes i) u := by
  filter_upwards [inside] with u hu
  rw [collect (fun S => site P D p' p t S u)]
  simp only [weighted,sample,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Pi.add_apply,Matrix.add_apply,
    Finset.sum_apply,Matrix.sum_apply,Unity.read,Matrix.of_apply,fun C => identify P D p' p t C hu,
    ← Finset.mul_sum,← mul_add]
  exact mul_left_comm _ _ _

theorem shift_one (hp : Physical P) (hd : OrderNine.lower P D) {G : Ct}
    (hg : QED.PowerCounting.Uniform (flavors P) G 2) (hb : band P p' p) (t : Ends) (i : Fin 5) :
    Integrable (site P G p' p t (shapes i)) μ ∧
    (∫ u, site P G p' p t (shapes i) u ∂μ) =
      zeta^(shapes i).s * ∫ x, body P G p' p t (shapes i) (vp P) x := by
  have hi := joint hp hd hg hb t i
  refine ⟨hi.integral_prod_right.const_mul _,?_⟩
  unfold site
  rw [integral_const_mul]
  refine congrArg (_ * ·) ((integral_prod_symm _ hi).symm.trans ((integral_prod _ hi).trans ?_))
  exact integral_congr_ae (.of_forall fun x => point hp hd G p' p t i x)

theorem resolved (hp : Physical P) (hd : Compatible P D) (hb : band P p' p) :
    let G := Spectator.offset P D
    (∀ t, Integrable (weighted P G p' p t) μ) ∧
    Approaches (Spectator.borrowed P D p' p) (result P G p' p) := by
  intro G
  obtain ⟨A,ha,_⟩ := hd.photon
  have hh := shift_one hp ha (offset_shared P hd.shared) hb
  refine ⟨fun t => ((integrable_finsetSum _ fun i _ => (hh t i).1).const_mul (1/I)).congr
    (expand_weight P G p' p t).symm,?_⟩
  have he : result P G p' p = assembledBody shapes P G p' p (vp P) := by
    funext μ
    ext i j
    rw [result,Matrix.of_apply,integral_congr_ae (expand_weight P G p' p (i,j,μ))]
    simp only [G,assembledBody,Matrix.of_apply,integral_const_mul,
      integral_finsetSum _ (fun k _ => (hh (i,j,μ) k).1),fun k => (hh (i,j,μ) k).2]
  rw [he]
  exact physical hp hd hb
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
