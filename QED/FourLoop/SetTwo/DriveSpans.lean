/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveActive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two independent electron readings for each bare plate and one for each local plate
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

def usable (C : Plate n r s) (r₀ : Row (s+1)) :=
  ∃ j, C.rule j.succ ≠ .kinetic ∧ ∀ i, part (C.row j) i = r₀ i

instance (C : Plate n r s) (r₀ : Row (s+1)) : Decidable (usable C r₀) := by
  unfold usable
  infer_instance

instance (C : Plate n r s) : Decidable (Covers C) := by
  unfold Covers
  infer_instance

theorem independent {C : Plate n r 1} (h₁ : usable C ![1,0]) (h₂ : usable C ![1,1]) :
    Separates C := by
  obtain ⟨i,hi,he⟩ := h₁
  obtain ⟨j,hj,hf⟩ := h₂
  intro x hx
  have h₀ := hx i hi
  have h₁ := hx j hj
  rw [funext he] at h₀
  rw [funext hf] at h₁
  simp [reading,Fin.sum_univ_two] at h₀ h₁
  funext k
  fin_cases k
  · exact h₀
  · simpa [h₀] using h₁

theorem single {C : Plate n r 0} (h : usable C ![1]) : Separates C := by
  obtain ⟨i,hi,he⟩ := h
  intro x hx
  have h₀ := hx i hi
  rw [funext he] at h₀
  funext k
  fin_cases k
  simpa [reading] using h₀

theorem raw_test : ∀ i, (bare i).rule 0 ≠ .kinetic ∧
    (∀ j, supported 2 ((bare i).row j)) ∧ Covers (bare i) ∧
      usable (bare i) ![1,0] ∧ usable (bare i) ![1,1] := by decide +kernel

theorem current_test : ∀ i, (current i).rule 0 ≠ .kinetic ∧
    (∀ j, supported 1 ((current i).row j)) ∧ Covers (current i) ∧
      usable (current i) ![1] := by decide +kernel

theorem kinetic_test : ∀ i, (kinetic i).rule 0 ≠ .kinetic ∧
    (∀ j, supported 1 ((kinetic i).row j)) ∧ Covers (kinetic i) ∧
      usable (kinetic i) ![1] := by decide +kernel

theorem raw (i : Fin 12) : Sound (bare i) := by
  obtain ⟨a,b,c,d,e⟩ := raw_test i
  exact ⟨a,b,c,independent d e⟩

theorem charge (i : Fin 3) : Sound (current i) := by
  obtain ⟨a,b,c,d⟩ := current_test i
  exact ⟨a,b,c,single d⟩

theorem mass_ct (i : Fin 2) : Sound (kinetic i) := by
  obtain ⟨a,b,c,d⟩ := kinetic_test i
  exact ⟨a,b,c,single d⟩

theorem valid (hp : Regulated P) (hb : band P p' p) (D : Ct) : All P D p' p where
  raw i t := (Drive.raw i).good D t hp hb
  ct i t := (charge i).good D t hp hb
  mass i t := (mass_ct i).good D t hp hb

theorem pulled (hp : Regulated P) (hb : band P p' p) {T : ℝ} (h : Regular P T)
    (D : Ct) (μ a b : Id) :
    Photon.sampled P D p' p T μ a b =
      Photon.alpha P * Ports.extra P T (fun u => total P D p' p u μ a b) :=
  pull hp (valid hp hb D) h μ a b
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
