/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenInterior

/-!
# An estimate for a single polynomial entry before Gaussian contraction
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
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QFT.PowerSimplex QED.TwoLoop.LoopBound
variable {t : ℕ}

variable (S : ProjLines L (Fin (t+1))) (p : Fin (t+1) → Vec) (R : PSpace L)
variable {x : Point t}

variable (d : Fin (t+1) → ℕ)
def MomentumBound (K : ℝ) :=
  ∀ x ∈ inside t, symanzikU S.α (simplexPoint x) ≠ 0 →
    ∀ ℓ : Euclidean L, ‖component S.α S.q R (x,ℓ)‖ ≤
      K * ∏ i, nu (rowv (S.row i) ℓ) ^ d i

theorem moment_bound (hP : Grows S.α S.q d R) :
    ∃ K ≥ (0:ℝ), MomentumBound S R d K := by
  obtain ⟨-,K,hk,hh⟩ := hP
  obtain ⟨C,hc,hf⟩ := eucl_growth S.row S.q
  have := zero_le_one.trans hc
  refine ⟨K * ∏ i, C ^ d i,by positivity,fun x hx hu ℓ => ?_⟩
  have h := hh _ _ (fun i => one_le_mul_of_one_le_of_one_le hc (one_le_nu _))
    (hf x (fun i => (hx i).le) hu ℓ)
  simpa only [mul_pow,Finset.prod_mul_distrib,mul_assoc] using! h

theorem combine_radial (ℓ : Euclidean L) (D : ℝ) (x : Point t) :
    S.maj d ℓ * ratio S x ℓ D =
      (∏ i, nu (rowv (S.row i) ℓ) ^ d i) * product x / D^(t+1) := by
  have he : S.maj d ℓ =
      (∏ i, nu (rowv (S.row i) ℓ) ^ d i) * (∏ i, radii S ℓ i)⁻¹ := by
    simp only [ProjLines.maj,Finset.prod_mul_distrib,Finset.prod_inv_distrib,radii,nu]
  have hp := (Finset.prod_pos (s:=Finset.univ) fun i _ => radii_pos S ℓ i).ne'
  rw [he,ratio]
  simp only [div_eq_mul_inv]
  field_simp

theorem core_bound {K B c : ℝ} (hk : 0 ≤ K) (hm : MomentumBound S R d K)
    (hc : 0 < c) (hf : ∀ ℓ : Euclidean L,
      S.maj d ℓ * nu ℓ ^ (1/2:ℝ) ≤ B * envelope ℓ)
    (hx : x ∈ inside t) (hu : symanzikU S.α (simplexPoint x) ≠ 0)
    (hv : c ≤ symanzikV S.α p S.M (simplexPoint x)) (ℓ : Euclidean L) :
    ‖core S p R x ℓ‖ * product x ≤
      (K * B * loss S c ^ (t+1)) * product x ^ (reserve t : ℝ)⁻¹ * envelope ℓ := by
  let D := raw S x ℓ + symanzikV S.α p S.M (simplexPoint x)
  have hd : 0 < D := add_pos_of_nonneg_of_pos (raw_nn S hx ℓ) (hc.trans_le hv)
  have hp := product_pos hx
  have hj := loss_pos S hc
  simp only [core,kernelFn,norm_div,norm_pow,← ofReal_add,norm_real,Real.norm_eq_abs]
  change ‖component S.α S.q R (x,ℓ)‖ / |D| ^ (t+1) * product x ≤ _
  rw [abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (hm x hx hu ℓ) (pow_pos hd _).le) hp.le).trans ?_
  calc
    _ = K * (S.maj d ℓ * ratio S x ℓ D) := by rw [combine_radial]; ring
    _ ≤ K * (S.maj d ℓ * (loss S c ^ (t+1) *
        product x ^ (reserve t : ℝ)⁻¹ * nu ℓ ^ (1/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (extracted S hc hv hx ℓ)
        (ProjLines.maj_nonneg ..)) hk
    _ = K * (loss S c ^ (t+1) * product x ^ (reserve t : ℝ)⁻¹) *
        (S.maj d ℓ * nu ℓ ^ (1/2:ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hf ℓ) (by positivity)).trans_eq (by ring)
end Shell

end
end QED.OpenCatalogue.Routing
end
