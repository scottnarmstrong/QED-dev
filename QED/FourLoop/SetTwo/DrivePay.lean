/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveControl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integrable majorant from two sets of spanning rows
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

variable {a : ι → Row L} {e : ι → ℕ} {u v : ι → Bool}

def select (u : ι → Bool) (a : ι → Row L) : ι → Row L :=
  fun i => if u i then a i else 0

def Pays (a : ι → Row L) (e : ι → ℕ) (u v : ι → Bool) : Prop :=
  Spans (select u a) ∧ Spans (select v a) ∧
    ∀ i, (if u i then 1 else 0) + (if v i then 4 else 0) ≤ e i

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Pays.bound (h : Pays a e u v) (x : Fin L → V) :
    ‖factorBound a e x‖ ≤ major (select u a) x + major (select v a) x := by
  rw [factorBound,Finset.prod_inv_distrib,Real.norm_of_nonneg
    (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => pow_nonneg (nu_pos _).le _))]
  apply fifth (product_pos _ _) (product_pos _ _)
  rw [product,product,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (nu_pos _).le
    (pow_nonneg (nu_pos _).le _)) fun i _ => ?_
  refine le_trans ?_ (pow_le_pow_right₀ (show 1 ≤ nu (reading (a i) x) by
    unfold nu; simp) (h.2.2 i))
  unfold select
  rw [pow_add]
  cases (u i) <;> cases (v i) <;> simp [read_zero,nu]

theorem Pays.both (h : Pays a e u v) :
    Integrable (factorBound (E:=ℝ) a e) ∧ Integrable (factorBound (E:=Vec) a e) := by
  exact ⟨((PowerCounting.energy h.1).add (PowerCounting.energy h.2.1)).mono'
    (continuous_bound _ _).aestronglyMeasurable (ae_of_all _ h.bound),
    ((euclidean h.1).add (euclidean h.2.1)).mono'
    (continuous_bound _ _).aestronglyMeasurable (ae_of_all _ h.bound)⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
