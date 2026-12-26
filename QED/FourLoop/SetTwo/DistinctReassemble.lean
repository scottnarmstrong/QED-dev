/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctFraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact two-mass representation of all six raw terms
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

open QFT.Corner (one_has)
open QED.ChainProof.SetALinkV QED.ChainProof.SetANest QED.PowerCounting.Detour
open QED.OrderNine.Campaign.Ledger
variable {N : ℕ} {H : Host}
variable {q : ℂ} {u : ℝ} {i : Fin 6}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB

open Metric
variable {v : ℝ × ℝ}

theorem read (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (i : Fin 6) (hv : v.1 ∈ J ∧ v.2 ∈ J) :
    outside P D p' p t i v = (weight P v : ℂ) *
      hostValue P D p' p t (bare (id₀ i)) (masses v) := by
  let C := bare (id₀ i)
  have hj (x : E 2) :
      mark P (expand C).plain p' p x 0 = mainLine P 2 x C.j :=
    feed_eq (S:=expand C) (j:=C.j) P p' p x 0 rfl
  have hk (x : E 2) :
      mark P (expand C).plain p' p x 1 = mainLine P 2 x (C.other 0).1 :=
    feed_eq (S:=expand C) (j:=(C.other 0).1) P p' p x 1 rfl
  unfold outside integrand argument
  rw [menu i,hostValue,mul_left_comm,← integral_const_mul (weight P v : ℂ)]
  refine congrArg (zeta^2 * ·) (integral_congr_ae (.of_forall fun x => ?_))
  dsimp only
  erw [part_eq _ _ hv.1,part_eq _ _ hv.2,weight,ofReal_mul (density P v.1) (density P v.2)]
  have h := compress C P D p' p t x
  erw [hj x,hk x,h]
  unfold twin Ports.Uniform.fraction masses
  simp only [C]
  ac_rfl

def sample (P : Params) (D : Ct) (p' p : Vec) (T : ℝ × ℝ) : Vertex := fun μ =>
  Matrix.of fun i j => (1/I) * ∑ k, hostValue P D p' p (i,j,μ) (bare (id₀ k)) T

def weighted (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (v : ℝ × ℝ) :=
  (weight P v : ℂ) * sample P D p' p (masses v) t.2.2 t.1 t.2.1

def result (P : Params) (D : Ct) : Unity.VFn := fun p' p μ =>
  Matrix.of fun i j => ∫ v, weighted P D p' p (i,j,μ) v ∂square

theorem resolved (hp : Physical P) (hd : QED.OrderNine.lower P D)
    (hb : band P p' p) :
    (∀ t, Integrable (weighted P D p' p t) square) ∧
    Approaches (Campaign.raw (lookup roster) .IIb P D p' p) (result P D p' p) := by
  have he (t) : total P D p' p t =ᵐ[square] weighted P D p' p t := by
    filter_upwards [QFT.Corner.both] with v hv
    simp only [total,weighted,sample,Matrix.of_apply,fun i => read P D p' p t i hv,
      ← Finset.mul_sum]
    rw [mul_left_comm]
  obtain ⟨ha,hb⟩ := exchange hp hd hb
  have h : assembled P D p' p = result P D p' p := by
    funext μ
    ext i j
    exact integral_congr_ae (he (i,j,μ))
  rw [← h]
  exact ⟨fun t => (ha t).congr (he t),hb⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
