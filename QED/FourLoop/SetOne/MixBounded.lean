/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixCombine
public import QED.FourLoop.SetOne.BubbleJoint

/-!
# Uniform bounds and scaling radii for a closed line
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


def Uniform {E : Type} [Norm E] (f : Y → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C

namespace Uniform

theorem const [SeminormedAddCommGroup E] (a : E) : Uniform (fun _ : Y => a) :=
  ⟨‖a‖,norm_nonneg _,fun _ => le_rfl⟩

theorem congr [Norm E] {f g : Y → E} (hf : Uniform f) (hg : ∀ y, f y = g y) :
    Uniform g := funext hg ▸ hf

theorem add [SeminormedAddCommGroup E] {f g : Y → E} (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun y => f y + g y) := by
  obtain ⟨A,hA,h⟩ := hf
  obtain ⟨B,hB,i⟩ := hg
  exact ⟨A+B,by positivity,fun y => (norm_add_le ..).trans (add_le_add (h y) (i y))⟩

theorem mul [SeminormedRing E] {f g : Y → E} (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun y => f y * g y) := by
  obtain ⟨A,hA,h⟩ := hf
  obtain ⟨B,hB,i⟩ := hg
  exact ⟨A*B,by positivity,fun y =>
    (norm_mul_le ..).trans (mul_le_mul (h y) (i y) (norm_nonneg _) hA)⟩

theorem smul [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Y → ℂ} {g : Y → E} (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun y => f y • g y) := by
  obtain ⟨A,hA,h⟩ := hf
  obtain ⟨B,hB,i⟩ := hg
  exact ⟨A*B,by positivity,fun y =>
    (norm_smul_le ..).trans (mul_le_mul (h y) (i y) (norm_nonneg _) hA)⟩

theorem sum [SeminormedAddCommGroup E] {ι : Type} (S : Finset ι) {F : ι → Y → E}
    (h : ∀ i, Uniform (F i)) : Uniform (fun y => ∑ i ∈ S, F i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Uniform.const (Y:=Y) (0:E))
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem trace {f : Y → Mat} (hf : Uniform f) : Uniform (fun y => (f y).trace) := by
  obtain ⟨A,hA,h⟩ := hf
  exact ⟨4*A, by positivity,fun y => (norm_trace_le _).trans
    (mul_le_mul_of_nonneg_left (h y) (by norm_num))⟩

end Uniform

structure Radius (Y : Type) where
  u : Y → ℝ
  one : ∀ y, 1 ≤ u y

namespace Radius

def val (R : Radius Y) (y : Y) : ℂ := (R.u y:ℂ)

theorem pos (R : Radius Y) (y : Y) : 0 < R.u y := zero_lt_one.trans_le (R.one y)

theorem norm (R : Radius Y) (y : Y) : ‖R.val y‖ = R.u y :=
  Complex.norm_of_nonneg (R.pos y).le

theorem ne (R : Radius Y) (y : Y) : R.val y ≠ 0 := by
  rw [← norm_pos_iff,norm]
  exact R.pos y

def part (R : Radius Y) (m : ℝ) (y : Y) := (m:ℂ) / R.val y

theorem bound (R : Radius Y) (m : ℝ) : Uniform (R.part m) := by
  refine ⟨‖(m:ℂ)‖, norm_nonneg _,fun y => ?_⟩
  rw [part,norm_div,norm]
  exact div_le_self (norm_nonneg _) (R.one y)

theorem ratio {R S : Radius Y} (h : ∀ y, R.u y ≤ S.u y) :
    Uniform (fun y => R.val y / S.val y) := by
  refine ⟨1,zero_le_one,fun y => ?_⟩
  rw [norm_div,norm,norm]
  exact (div_le_one (S.pos y)).mpr (h y)

end Radius

end

end QED.ChainPilot.Mixed
end
