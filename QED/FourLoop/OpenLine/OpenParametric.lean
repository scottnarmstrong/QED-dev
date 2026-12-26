/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenDenominators

/-!
# The spin polynomial divided by the 24 denominators is the projected integrand
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
open Families OpenPilot OpenPilot.Examples
variable {R : RepC 9} {a : Index}
open SetEFixed (VertexFun EntryLim)
open JointIntegralInvariance (matrixAct matrixAct_apply)
open QED.Integration.LoopParam (pvL)

namespace Index
variable (a : Index) (g u : ℝ)

theorem raw_eq (k : Fin 4 → Vec)
    (hd : ∀ i, (a.system g u).den 0 0 0 (fun s => cx (k s)) i ≠ 0) :
    (a.system g u).polyF (a.Pfull g u) (fun s => cx (k s)) = a.raw g u k := by
  let D := (a.system g u).den 0 0 0 (fun s => cx (k s))
  let z := (u:ℂ)^2-(g:ℂ)^2
  have hph (j : Fin 4) :
      photonScalar g u 0 (k j) = z * ∏ b, (D (ph j b))⁻¹ := by
    have h1 := hd (ph j 0)
    have h2 := hd (ph j 1)
    rw [Fin.prod_univ_two,mul_comm ((D (ph j 0))⁻¹)]
    simp only [D,sys_p] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    simpa [z] using (photonScalar_eq (mγ:=g) (Λ:=u) (ε:=0) (k:=k j)
      (by simpa using h1) (by simpa using h2))
  have he (i : Fin 8) : (∏ b, (D (en i b))⁻¹) = ((a.den k i)^2)⁻¹ := by
    simp [D,sys_e]
  have hv : ∏ i, (D i)⁻¹ = (a.denom k)⁻¹ * ∏ j, ∏ b, (D (ph j b))⁻¹ := by
    rw [← idx.prod_comp (fun i => (D i)⁻¹),Fintype.prod_sum_type,Fintype.prod_prod_type,
      Fintype.prod_prod_type]
    change (∏ i, ∏ b, (D (en i b))⁻¹) * (∏ j, ∏ b, (D (ph j b))⁻¹) = _
    simp only [he,Finset.prod_inv_distrib,Finset.prod_pow,denom]
  change MvPolynomial.eval (fun j => (k j.1 j.2:ℂ)) (a.Pfull g u) * (∏ i, (D i)⁻¹) = _
  rw [hv,Pfull,map_mul,MvPolynomial.eval_C,eval_P,raw]
  simp only [hph,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    div_eq_mul_inv,z]
  ring

def integral (g u : ℝ) :=
  pvL (a.system g u).α (a.system g u).q (a.system g u).M (a.Pfull g u)

def shiftedIntegrand (β : Fin 4 → ℝ) (x : Fin 4 → Vec) :=
  (a.system g u).polyF (a.Pfull g u) (shiftPt I β x)

end Index

end
end QED.OpenCatalogue.Routing
end
