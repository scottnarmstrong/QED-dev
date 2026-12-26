/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixPV

/-!
# Exact resolvent recursion on a tilted energy contour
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

variable {S : Radius Y} {q : Y → Mom}

structure Estimates (P : Params) (S : Radius Y) (q : Y → Mom) : Prop where
  nz : ∀ m y, denC m P.ε (q y) ≠ 0
  coord : ∃ C : ℝ, 0 ≤ C ∧ ∀ y i, ‖q y i‖ ≤ C * S.u y
  inv : ∀ m, Uniform (fun y => S.val y ^ 2 * (denC m P.ε (q y))⁻¹)

def kinC (a b m : ℝ) (k : Mom) : Mat :=
  (a:ℂ) • slashC k + ((b*m:ℝ):ℂ) • (1 : Mat)

def resolvent (P : Params) (S : Radius Y) (q : Y → Mom) (m : ℝ) (y : Y) :=
  S.val y ^ 2 * (denC m P.ε (q y))⁻¹

namespace Estimates
variable (h : Estimates P S q)
include h

theorem slash : Uniform (fun y => (S.val y)⁻¹ • slashC (q y)) := by
  obtain ⟨C,hC,hc⟩ := h.coord
  have := gammaBound_nonneg
  refine ⟨4 * gammaBound * (4*C), by positivity,fun y => ?_⟩
  rw [norm_smul,norm_inv,S.norm,inv_mul_le_iff₀ (S.pos _)]
  exact (norm_slashC_le (hc y)).trans_eq (by ring)

theorem res_eq (R : Radius Y) (m : ℝ) (y : Y) :
    resolvent P S q m y = resolvent P S q 0 y + R.part m y •
      (R.part m y • (-((R.val y/S.val y)^2) * resolvent P S q 0 y * resolvent P S q m y)) := by
  have h0 := h.nz 0 y
  have hm := h.nz m y
  have hD : denC m P.ε (q y) = denC 0 P.ε (q y) + (m:ℂ)^2 := by
    simp only [denC,ofReal_zero];ring
  have := R.ne y
  have := S.ne y
  simp only [resolvent, Radius.part, smul_eq_mul]
  field_simp
  rw [hD]
  ring

theorem res_step (hr : ∀ y, R.u y ≤ S.u y)
    (h0 : Jet R n (resolvent P S q)) : Jet R (n+2) (resolvent P S q) := by
  have hu := Radius.ratio hr
  have ht : Uniform (fun y => -((R.val y/S.val y)^2)) := by
    refine ((Uniform.const (-1:ℂ)).mul (hu.mul hu)).congr ?_
    intro x
    rw [neg_one_mul,sq]
  have hv : Uniform (resolvent P S q 0) := h.inv 0
  refine ((Jet.fixed hv).add (((Jet.fixed (ht.mul hv)).mul h0).times.times)).congr ?_
  exact fun m y => (h.res_eq R m y).symm

theorem res_jet (hr : ∀ y, R.u y ≤ S.u y) : Jet R 4 (resolvent P S q) :=
  h.res_step hr (h.res_step hr (fun m => h.inv m))

omit h in
theorem mass (hr : ∀ y, R.u y ≤ S.u y) (b : ℂ) :
    Jet R 4 (fun m y => (S.val y)⁻¹ • ((b * (m:ℂ)) • (1:Mat))) := by
  have hB := (Radius.ratio hr).mul (Uniform.const b)
  refine (Jet.times (Jet.fixed (Y:=Y) (R:=R) (n:=3) (hB.smul (Uniform.const (1:Mat))))).congr ?_
  intro m y
  simp only [smul_smul,Radius.part]
  have := R.ne y
  have := S.ne y
  congr 1
  field_simp

theorem prop (hr : ∀ y, R.u y ≤ S.u y) :
    Jet R 4 (fun m y => S.val y • epC m P.ε (q y)) := by
  have hn := mass hr 1
  have hs := (Uniform.const (-1:ℂ)).smul h.slash
  refine ((h.res_jet hr).smul (hn.add (Jet.fixed hs))).congr (fun m y => ?_)
  simp only [one_mul, neg_one_smul, epC, numC,← sub_eq_add_neg,← smul_sub,resolvent]
  rw [smul_smul,smul_smul]
  have := S.ne y
  congr 1
  field_simp

theorem kinetic (hr : ∀ y, R.u y ≤ S.u y) (a b : ℝ) :
    Jet R 4 (fun m y => (S.val y)⁻¹ • kinC a b m (q y)) := by
  have hs := (Uniform.const (a:ℂ)).smul h.slash
  refine ((Jet.fixed hs).add (mass hr b)).congr (fun m y => ?_)
  simp only [kinC,ofReal_mul,smul_add]
  rw [smul_comm (a:ℂ)]

end Estimates
end

end QED.ChainPilot.Mixed
end
