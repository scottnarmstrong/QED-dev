/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsSamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All 17 sampled entries as differences of integrated singly marked hosts
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

variable (P : Params) (D : Ct) (p' p : Vec)

def total (T : ℝ) : Vertex := fun μ => Matrix.of fun a b =>
  1/I * ((∑ i, (bare i).value P D p' p (a,b,μ) T) +
    ((∑ i, (current i).value P D p' p (a,b,μ) T) +
      ∑ i, (kinetic i).value P D p' p (a,b,μ) T))

structure All : Prop where
  raw : ∀ i t, (bare i).Good P D p' p t
  ct : ∀ i t, (current i).Good P D p' p t
  mass : ∀ i t, (kinetic i).Good P D p' p t

theorem collect (S : Outer 2 → ℂ) :
    ∑ i, S (shapesIIc i) = (∑ i, S (bare i).expand) + ((∑ i, S (current i).expand) +
      ∑ i, S (kinetic i).expand) := by
  rw [← place.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i, S (shapesIIc (rawIndex i))) +
    ((∑ i, S (shapesIIc (currentIndex i))) + ∑ i, S (shapesIIc (kineticIndex i))) = _
  simp_rw [raw_eq,current_eq,kinetic_eq]

theorem extra_add (T : ℝ) (g f : ℝ → ℂ) :
    extra P T (fun u => g u + f u) = extra P T g + extra P T f := by
  unfold extra
  ring

variable {P D p' p} {T : ℝ}

theorem pull (hp : Regulated P) (hi : All P D p' p) (h : Regular P T) (μ a b : Id) :
    Photon.sampled P D p' p T μ a b =
      Photon.alpha P * extra P T (fun u => total P D p' p u μ a b) := by
  let t : Ends := (a,b,μ)
  have hb (i) := (bare i).integrate D p' p t hp h (hi.raw i t)
  have hc (i) := (current i).integrate D p' p t hp h (hi.ct i t)
  have hm (i) := (kinetic i).integrate D p' p t hp h (hi.mass i t)
  rw [Photon.sampled,Matrix.of_apply,collect (fun S => Photon.lineValue P D p' p t S T)]
  simp only [total,Matrix.of_apply,hb,hc,hm,extra_mul,extra_add,extra_sum,← Finset.mul_sum]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
