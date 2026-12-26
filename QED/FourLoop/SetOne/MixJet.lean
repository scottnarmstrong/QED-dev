/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixBounded

/-!
# Exact finite mass expansions with a uniformly bounded last coefficient

An order n expansion is in the ratio m/R. The last coefficient may depend
on the mass. These are identities on the entire integration domain.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {Y E : Type} {n : ℕ}


variable {R : Radius Y}

section Expansion
variable [NormedAddCommGroup E] [NormedSpace ℂ E]

def Jet (R : Radius Y) : ℕ → (ℝ → Y → E) → Prop
  | 0,f => ∀ m, Uniform (f m)
  | n+1,f => ∃ (a : Y → E) (g : ℝ → Y → E),
    Uniform a ∧ Jet R n g ∧ ∀ m y, f m y = a y + R.part m y • g m y

namespace Jet
variable {f g : ℝ → Y → E}

theorem step {a : Y → E} (ha : Uniform a) (hg : Jet R n g)
    (he : ∀ m y, f m y = a y + R.part m y • g m y) :
    Jet R (n+1) f := ⟨a,g,ha,hg,he⟩

theorem bounded (hf : Jet R n f) (m : ℝ) : Uniform (f m) := by
  induction n generalizing f with
  | zero => exact hf m
  | succ n ih =>
    obtain ⟨a,g,ha,hg,he⟩ := hf
    exact (ha.add ((R.bound m).smul (ih hg))).congr (fun y => (he m y).symm)

theorem lower (hf : Jet R (n+1) f) : Jet R n f := by
  induction n generalizing f with
  | zero => exact fun m => hf.bounded m
  | succ n ih =>
    obtain ⟨a,g,ha,hg,he⟩ := hf
    exact step ha (ih hg) he

theorem add (hf : Jet R n f) (hg : Jet R n g) :
    Jet R n (fun m y => f m y + g m y) := by
  induction n generalizing f g with
  | zero => exact fun m => (hf m).add (hg m)
  | succ n ih =>
    obtain ⟨a,f',ha,hf',ef⟩ := hf
    obtain ⟨b,g',hb,hg',eg⟩ := hg
    refine step (ha.add hb) (ih hf' hg') (fun m y => ?_)
    rw [ef,eg,smul_add]
    abel

theorem fixed {a : Y → E} (ha : Uniform a) : Jet R n (fun _ => a) := by
  induction n generalizing a with
  | zero => exact fun _ => ha
  | succ n ih =>
    refine step ha (ih (Uniform.const (0 : E))) ?_
    simp

theorem const (a : E) : Jet R n (fun _ _ => a) :=
  fixed (Uniform.const a)

theorem times (hf : Jet R n f) :
    Jet R (n+1) (fun m y => R.part m y • f m y) :=
  step (Uniform.const 0) hf (by simp)

theorem congr (hf : Jet R n f) (hg : ∀ m y, f m y = g m y) : Jet R n g :=
  (funext fun m => funext (hg m)) ▸ hf

end Jet

end Expansion

namespace Jet

theorem mul {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {f g : ℝ → Y → A}
    (hf : Jet R n f) (hg : Jet R n g) : Jet R n (fun m y => f m y * g m y) := by
  induction n generalizing f g with
  | zero => exact fun m => (hf m).mul (hg m)
  | succ n ih =>
    have hl := hg.lower
    obtain ⟨a,f',ha,hf',ef⟩ := hf
    obtain ⟨b,g',hb,hg',eg⟩ := hg
    refine step (ha.mul hb) ((ih hf' hl).add (ih (fixed ha) hg')) (fun m y => ?_)
    rw [ef,add_mul,smul_mul_assoc,smul_add]
    conv_lhs => lhs; rw [eg,mul_add,mul_smul_comm]
    abel

theorem smul [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → Y → ℂ} {g : ℝ → Y → E}
    (hf : Jet R n f) (hg : Jet R n g) : Jet R n (fun m y => f m y • g m y) := by
  induction n generalizing f g with
  | zero => exact fun m => (hf m).smul (hg m)
  | succ n ih =>
    have hl := hg.lower
    obtain ⟨a,f',ha,hf',ef⟩ := hf
    obtain ⟨b,g',hb,hg',eg⟩ := hg
    refine step (ha.smul hb) ((ih hf' hl).add (ih (fixed ha) hg')) (fun m y => ?_)
    rw [ef,add_smul,smul_assoc,smul_add,smul_comm _ (a y)]
    conv_lhs => lhs; rw [eg,smul_add]
    abel

theorem trace {f : ℝ → Y → Mat} (hf : Jet R n f) :
    Jet R n (fun m y => (f m y).trace) := by
  induction n generalizing f with
  | zero => exact fun m => (hf m).trace
  | succ n ih =>
    obtain ⟨a,f',ha,hf',ef⟩ := hf
    refine step ha.trace (ih hf') (fun m y => ?_)
    rw [ef, Matrix.trace_add,Matrix.trace_smul]

end Jet
end

end QED.ChainPilot.Mixed
end
