/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenShifted

/-!
# Remove the electron mass and charge from the shifted integral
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

def unit4 : ℂ := 256 * (π:ℂ)^8
theorem unit4_ne : unit4 ≠ 0 := by
  unfold unit4
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero))

theorem norm_four : unit4 * unit4 * factor 4 = 1 := by
  unfold factor unit4
  push_cast
  have hn := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

def normalized (e : ℝ) (z : ℂ) := unit4 * ((1/I) * z) / (e:ℂ) ^ 9

def Index.raw (a : Index) (g u : ℝ) (ℓ : Fin 4 → Vec) :=
  (∏ j, photonScalar g u 0 (ℓ j)) * (a.numerator ℓ / a.denom ℓ)

theorem photon_scaled (m M : ℝ) (k : Vec) (hm : m ≠ 0) :
    ((Minkowski.dot (m • k) (m • k) + M^2:ℝ):ℂ) =
    (m:ℂ)^2 * ((Minkowski.dot k k + (M/m)^2:ℝ):ℂ) := by
  push_cast
  rw [dot_eq,dot_eq,ProjLines.dotV_self,ProjLines.dotV_self]
  simp only [cx,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  push_cast
  have := ofReal_ne_zero.mpr hm
  field_simp

theorem four_photons (Q : Params) (ℓ : Fin 4 → Vec) (hm : Q.m ≠ 0) :
    photonProduct4 Q ℓ = ((Q.m:ℂ)^8)⁻¹ *
      ∏ j, photonScalar (Q.mγ/Q.m) (Q.Λ/Q.m) 0 (ℓ j) := by
  have hs (k : Vec) :
      photonScalar Q.mγ Q.Λ 0 (Q.m • k) =
      ((Q.m:ℂ)^2)⁻¹ * photonScalar (Q.mγ/Q.m) (Q.Λ/Q.m) 0 k := by
    simp only [photonScalar,photon_scaled _ _ _ hm,ofReal_zero,zero_mul,sub_zero,mul_inv,mul_sub]
  simp only [photonProduct4,hs,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,inv_pow,← pow_mul]

theorem contour_mul {β : Fin L → ℝ} {R T : (Fin L → Vec) → ℂ} {v : ℂ}
    (h : ContourValue β R v) (z : ℂ) (hz : ∀ ℓ, z * R ℓ = T ℓ) :
    ContourValue β T (z * v) := by
  obtain ⟨F,hF,hf,hi,hv⟩ := h
  refine ⟨fun w => z * F w,fun x => ?_,fun x hx => ?_,hi.const_mul _,?_⟩
  · obtain ⟨δ,hδ,hh⟩ := hF x
    exact ⟨δ,hδ,fun a ha => analyticAt_const.mul (hh a ha)⟩
  · filter_upwards [hf x hx] with t ht
    rw [ht,hz]
  · rw [hv,integral_const_mul,mul_left_comm]

def scale (Q : Params) :=
  unit4 * unit4 * (Q.m:ℂ)^16 * (1/I) / (Q.e:ℂ)^9

theorem scaled (a : Index) (Q : Params) (ℓ : Fin 4 → Vec) (hm : Q.m ≠ 0) (he : Q.e ≠ 0) :
    scale Q * a.unscaled Q ℓ = a.raw (Q.mγ/Q.m) (Q.Λ/Q.m) ℓ := by
  rw [scale,div_mul_eq_mul_div,mul_assoc _ (1/I),Index.unscaled,scale_four,
    four_photons Q ℓ hm,Index.raw]
  have hn := norm_four
  have hmn := ofReal_ne_zero.mpr hm
  have hen := ofReal_ne_zero.mpr he
  rw [show factor 4 = (unit4*unit4)⁻¹ from eq_inv_of_mul_eq_one_left (by rwa [mul_comm])]
  have := unit4_ne
  field_simp

theorem normalize_contour {β : Fin 4 → ℝ} (ha : a ∈ Index.catalogue)
    (Q : Params) (he : Q.e ≠ 0) (hb : Safe Q (fun j => Q.m * β j)) :
    ContourValue β (a.raw (Q.mγ/Q.m) (Q.Λ/Q.m))
      (unit4 * normalized Q.e (linkProj Q.m (a.after Q))) := by
  obtain ⟨_,m⟩ := parent_match ha
  have h := contour_mul (m.along Q hb).2.2 (scale Q) (fun ℓ => scaled a Q ℓ hb.mass.ne' he)
  convert h using 1
  have := ofReal_ne_zero.mpr hb.mass.ne'
  rw [normalized,scale]
  field_simp


end
end QED.OpenCatalogue.Routing
end
