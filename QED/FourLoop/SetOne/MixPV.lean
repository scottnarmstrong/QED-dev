/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixJet

/-!
# Four powers of improvement after the signed flavor sum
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

open QED.WickModel.VacuumPolarizationLimit

theorem Jet.four {f : ℝ → Y → ℂ} (h : Jet R 4 f) :
    ∃ a b c d : Y → ℂ, ∀ m : ℝ, Uniform (fun y =>
      R.val y ^ 4 * f m y - (a y + m * b y + (m:ℂ)^2*c y + (m:ℂ)^3*d y)) := by
  obtain ⟨a,g,_,⟨b,k,_,⟨c,l,_,⟨d,r,_,hr,hd⟩,hc⟩,hb⟩,ha⟩ := h
  refine ⟨fun y => R.val y^4 * a y,fun y => R.val y^3 * b y,
      fun y => R.val y^2*c y,fun y => R.val y*d y,fun m => ?_⟩
  refine ((Uniform.const ((m:ℂ)^4)).mul (hr m)).congr (fun y => ?_)
  rw [ha,hb,hc,hd]
  simp only [Radius.part,smul_eq_mul]
  have := R.ne y
  field_simp
  ring

theorem Jet.even {f : ℝ → Y → ℂ} (h : Jet R 4 f) (e : ∀ m y, f (-m) y = f m y) :
    ∃ a c : Y → ℂ, ∀ m : ℝ, Uniform (fun y =>
      R.val y ^ 4 * f m y - a y - (m:ℂ)^2*c y) := by
  obtain ⟨a,b,c,d,hf⟩ := h.four
  refine ⟨a,c,fun m => ?_⟩
  refine ((Uniform.const (1/2:ℂ)).mul ((hf m).add (hf (-m)))).congr (fun y => ?_)
  rw [e,ofReal_neg]
  ring

def pv (P : Params) (g : ℝ → ℂ) : ℂ :=
  ∑ i, (P.loopCoeff i : ℂ) * g (P.mass i)

theorem pv_linear (P : Params) (z : ℂ) (g : ℝ → ℂ) :
    pv P (fun m => z * g m) = z * pv P g := by
  rw [pv,pv,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Jet.gain {f : ℝ → Y → ℂ} (h : Jet R 4 f)
    (e : ∀ m y, f (-m) y = f m y) (hp : Energy.Regular P) :
    Uniform (fun y => R.val y^4 * pv P (fun m => f m y)) := by
  obtain ⟨a,c,hf⟩ := h.even e
  have hc : (∑ i, (P.loopCoeff i : ℂ)) = 0 := by
    exact_mod_cast sum_loopCoeff hp.pv₁
  have hm : (∑ i, (P.loopCoeff i : ℂ) * (P.mass i:ℂ)^2) = 0 := by
    exact_mod_cast sum_loopCoeff_mul_mass_sq hp.pv₂
  refine (Uniform.sum (ι:=Fin 3) Finset.univ
    (fun i => (Uniform.const (P.loopCoeff i:ℂ)).mul (hf (P.mass i)))).congr (fun y => ?_)
  simp only [mul_sub,Finset.sum_sub_distrib,pv]
  have h1 : ∑ i, (P.loopCoeff i : ℂ) * ((P.mass i:ℂ)^2 * c y) = 0 := by
    simp only [← mul_assoc,← Finset.sum_mul,hm,zero_mul]
  rw [h1,← Finset.sum_mul,hc,zero_mul,sub_zero,sub_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end

end QED.ChainPilot.Mixed
end
