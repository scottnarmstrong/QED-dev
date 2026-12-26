/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkJoin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact reduction to twelve bare and five local positions of the one-mark observable
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}

theorem collect (S : Outer 1 → ℂ) :
    ∑ i, S (shapesIIa i) = (∑ i, S (expand (bare i) (order i))) +
    ((∑ i, S (expand (current i) finSumFinEquiv)) +
      ∑ i, S (expand (kinetic i) finSumFinEquiv)) := by
  rw [← place.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i, S (shapesIIa (rawIndex i))) +
    ((∑ i, S (shapesIIa (currentIndex i))) + ∑ i, S (shapesIIa (kineticIndex i))) = _
  simp_rw [bare_eq,rows3,rows2]

def value (C : Plate n r s) (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (f : ℂ → ℂ) :=
  zeta^(s+1) * ∫ x, test C P D p' p t f x

def total (P : Params) (D : Ct) (f : ℂ → ℂ) (p' p : Vec) : Vertex := fun μ => Matrix.of fun a b =>
  1/I * ((∑ i, value (bare i) P D p' p (a,b,μ) f) +
    ((∑ i, value (current i) P D p' p (a,b,μ) f) +
      ∑ i, value (kinetic i) P D p' p (a,b,μ) f))

theorem total_eq (hp : Regulated P) (D : Ct) (p' p : Vec) (f : ℂ → ℂ) :
    assembledBody shapesIIa P D p' p (link f) = total P D f p' p := by
  funext μ
  ext i j
  let S := fun U : Outer 1 => zeta^U.s * ∫ x, body P D p' p (i,j,μ) U (link f) x
  have hc (n r s) (C : Plate n r s) (o) :
      S (expand C o) = value C P D p' p (i,j,μ) f := by
    simp only [S,compress C o hp]
    rfl
  change (1/I) * ∑ i, S (shapesIIa i) = _
  rw [collect]
  simp only [total,Matrix.of_apply,hc]

structure Summable (P : Params) (D : Ct) (f : ℂ → ℂ) (p' p : Vec) : Prop where
  raw : ∀ i t, Integrable (test (bare i) P D p' p t f)
  vertex : ∀ i t, Integrable (test (current i) P D p' p t f)
  mass : ∀ i t, Integrable (test (kinetic i) P D p' p t f)

open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger

theorem fixed (hp : QED.ChainPilot.KS.Physical P) (hd : OrderNine.lower P D)
    (hb : band P p' p) (h : Expansion (Tube.Second.threshold P) 1 f) (hf : Matches P f) :
    Summable P D f p' p ∧ Approaches
      (Campaign.raw (lookup roster) .IIa P D p' p)
      (total P D f p' p) := by
  obtain ⟨hi,hv⟩ := h.apply hf hp hd hb
  rw [total_eq hp.toRegulated] at hv
  refine ⟨⟨fun i t => ?_,fun i t => ?_,fun i t => ?_⟩,hv⟩
  · have hx := hi t (rawIndex i)
    rw [bare_eq,compress _ _ hp.toRegulated] at hx
    exact hx
  · have hx := hi t (currentIndex i)
    rw [rows3,compress _ _ hp.toRegulated] at hx
    exact hx
  · have hx := hi t (kineticIndex i)
    rw [rows2,compress _ _ hp.toRegulated] at hx
    exact hx
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
