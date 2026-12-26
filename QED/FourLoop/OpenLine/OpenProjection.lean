/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exact four-loop soft Pauli numerator for every regular point

The projection is of the integrand off its poles. No assertion here
moves the projection, differentiation or prescription across an integral.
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
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)

def propagatorUnit (Q : Params) := (1/I) * (Q.m:ℂ)⁻¹
def spinUnit (Q : Params) := (I * Q.e)^9 * (propagatorUnit Q)^8

namespace Match
variable {R : RepC 9} {a : Index}
variable (m : Match R a)
include m

theorem dual (Q : Params) (ℓ : Fin 4 → Vec) (hr : a.regular ℓ)
    (b : Fin 3) (μ : Lor) (r : Fin 4 → Lor) :
    m.data.dualLine Q (fun i => OpenData.coef (a.side i)) (a.q ℓ) b μ r =
      (spinUnit Q * (a.denom ℓ)⁻¹) • a.product ℓ b μ r := by
  have hu (i : Fin 8) :
      propagatorUnit Q • seCtProp (a.ct i) (a.v ℓ i) b =
      (propagatorUnit Q * ((a.den ℓ i)^2)⁻¹) • clearedProp (a.ct i) (a.v ℓ i) b := by
    rw [prop_clear _ _ _ (hr i),smul_smul]
    rfl
  unfold OpenData.dualLine
  simp only [m.gauge,m.order,m.label,vtxD,TrivSqZeroExt.inl_smul]
  change dualProd 8 (fun i => (I * Q.e) • a.vector μ r i)
    (fun i => propagatorUnit Q • seCtProp (a.ct i) (a.v ℓ i) b) = _
  simp only [hu]
  rw [scaled_line,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_inv_distrib,Finset.prod_pow]
  unfold Index.product Index.denom spinUnit
  rw [mul_assoc]

theorem project_eq (Q : Params) (ℓ : Fin 4 → Vec) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (hr : a.regular ℓ) :
    linkProj Q.m (a.amplitude Q fun i => Q.m • ℓ i) =
    factor 4 * (∏ j, (1/I) * photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ j)) *
      (spinUnit Q * (a.denom ℓ)⁻¹ * a.numerator ℓ) := by
  rw [← m.matrix,m.data.linkProj_integrand Q hm hε _ _ ℓ a.side (a.q ℓ) ℓ m.side_el
    (fun _ => rfl) (m.el_q ℓ) (m.pho_q ℓ) hr]
  simp only [m.dual Q ℓ hr]
  exact congrArg (fun v => factor 4 * (∏ j, (1/I) * photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ j)) * v)
    (project_smul _ (a.product ℓ))

end Match

def photonProduct4 (Q : Params) (ℓ : Fin 4 → Vec) :=
  ∏ j, photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ j)

theorem scale_four (Q : Params) (ℓ : Fin 4 → Vec) (x y : ℂ) :
    (1/I) * (factor 4 * (∏ j, (1/I) * photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ j)) *
        (spinUnit Q * y⁻¹ * x)) =
    factor 4 * (Q.e:ℂ)^9 * (Q.m:ℂ)⁻¹^8 * photonProduct4 Q ℓ * (x/y) := by
  have hp : (1/I)^4 = 1 := by rw [one_div,inv_pow,show 4 = 2*2 from rfl,pow_mul,I_sq];norm_num
  have he : (1/I)^8 = 1 := by rw [show 8=4*2 from rfl,pow_mul,hp,one_pow]
  have hv : I^9 = I := by
    rw [show 9=2*4+1 from rfl,pow_succ,pow_mul,I_sq]
    norm_num
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hp,
    spinUnit,propagatorUnit,mul_pow,mul_pow,hv,he,photonProduct4]
  field_simp

theorem pointwise (a : Index) (ha : a ∈ Index.catalogue)
    (Q : Params) (ℓ : Fin 4 → Vec) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (hr : a.regular ℓ) :
    (1/I) * linkProj Q.m (a.amplitude Q fun i => Q.m • ℓ i) =
    factor 4 * (Q.e:ℂ)^9 * (Q.m:ℂ)⁻¹^8 * photonProduct4 Q ℓ *
      (a.numerator ℓ / a.denom ℓ) := by
  obtain ⟨_,m⟩ := parent_match ha
  rw [m.project_eq Q ℓ hm hε hr]
  exact scale_four ..

end
end QED.OpenCatalogue.Routing
end
