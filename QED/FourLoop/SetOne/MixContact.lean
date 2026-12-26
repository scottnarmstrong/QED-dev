/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixControl

/-!
# Quadratic growth of a local photon insertion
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


namespace Estimates
variable {R : Radius Y} {q : Y → Mom} (h : Estimates P R q)
include h

theorem component (i : Id) : Uniform (fun y => q y i / R.val y) := by
  obtain ⟨C,hC,hq⟩ := h.coord
  refine ⟨C,hC,fun y => ?_⟩
  rw [norm_div,R.norm,div_le_iff₀ (R.pos _)]
  exact hq y i

theorem dot : Uniform (fun y => dotC (q y) (q y) / R.val y^2) := by
  simp only [dotC,Finset.sum_div]
  refine Uniform.sum _ fun i => Uniform.sum _ fun j => ?_
  refine (((Uniform.const (Minkowski.metric i j : ℂ)).mul (h.component i)).mul
    (h.component j)).congr (fun y => ?_)
  ring

theorem contact (D : Ct) (g : ℕ) (a : Duo) (Q : Y → Fin 0 → Mom) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖contactC P D g a (q y) (Q y)‖ ≤ C * R.u y ^ 2 := by
  let b : ℂ := (1/I)* (-(I/2) * ((P.e^(2*(g+1))*D.d₃ g:ℝ):ℂ))
  have hx := h.dot.mul (Uniform.const (Minkowski.metric a.1 a.2:ℂ))
  have hy := (Uniform.const (-1:ℂ)).mul ((h.component a.1).mul (h.component a.2))
  have hu : Uniform (fun y => contactC P D g a (q y) (Q y) / R.val y^2) := by
    refine ((Uniform.const b).mul (hx.add hy)).congr (fun y => ?_)
    unfold b contactC
    ring
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,fun y => ?_⟩
  have ht := h y
  rw [norm_div,norm_pow,R.norm,div_le_iff₀ (pow_pos (R.pos _) _)] at ht
  exact ht

end Estimates

theorem contact_control (P : Params) (D : Ct) (g : ℕ) (a : Duo) :
    Controlled P (contactC P D g a) := by
  intro X _ _ _ _ _ _ hd Y B k q K Q hk hq
  have hw : Weight (fun x : X => fun _ : Fin 0 → X => height x^2) := by
    refine ⟨by unfold Function.uncurry height;fun_prop,⟨1,zero_le_one,fun x => ?_⟩,
      fun _ _ => sq_nonneg _⟩
    rw [volume_pi,Measure.pi_of_empty (x:=Fin.elim0),integral_dirac,Real.norm_of_nonneg
      (sq_nonneg _),one_mul]
    refine ⟨integrable_const _,?_⟩
    rw [Real.rpow_two]
    exact le_rfl
  obtain ⟨C,hC,h⟩ := (B.est hk).contact D g a Q
  exact ⟨_,hw.scale hC,h⟩

end

end QED.ChainPilot.Mixed
end
