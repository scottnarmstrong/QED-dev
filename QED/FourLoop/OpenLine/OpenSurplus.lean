/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSimplex
public import QED.FourLoop.Quadrature.PowerLinear

/-!
# Two independent estimates on a common denominator leave a power for every face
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

def reserve (t : ℕ) := 4*(t+1)

theorem reserve_pos (t : ℕ) : 0 < reserve t := by unfold reserve; omega

theorem interpolate_bounds {s z u C : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hs : 0 ≤ s) (h0 : s ≤ C) (h1 : s ≤ z * (C * (u^2)^(t+1))) :
    s ≤ C * z ^ (reserve t : ℝ)⁻¹ * u ^ (1/2:ℝ) := by
  have hr := reserve_pos t
  have hx : (u ^ (1/2:ℝ)) ^ reserve t = (u^2) ^ (t+1) := by
    rw [reserve,pow_mul,← Real.rpow_mul_natCast hu]
    norm_num
  apply le_of_pow_le_pow_left₀ hr.ne' (by positivity)
  rw [mul_pow,mul_pow,Real.rpow_inv_natCast_pow hz hr.ne',hx]
  calc
    _ = s ^ (reserve t - 1) * s := by rw [← pow_succ,Nat.sub_add_cancel hr]
    _ ≤ C ^ (reserve t - 1) * (z * (C * (u^2)^(t+1))) :=
      mul_le_mul (pow_le_pow_left₀ hs h0 _) h1 hs (by positivity)
    _ = _ := by
      rw [show C ^ reserve t = C^(reserve t - 1)*C by rw [← pow_succ,Nat.sub_add_cancel hr]]
      ring

variable (S : ProjLines L (Fin (t+1)))
abbrev Euclidean (L : ℕ) := Fin L → Vec

def radii (ℓ : Euclidean L) (i : Fin (t+1)) := nu (rowv (S.row i) ℓ) ^ 2

theorem radii_pos (ℓ : Euclidean L) (i : Fin (t+1)) : 0 < radii S ℓ i :=
  pow_pos (nu_pos _) _

def ratio (x : Point t) (ℓ : Euclidean L) (D : ℝ) :=
  product x * (∏ i, radii S ℓ i) / D^(t+1)

theorem ratio_bound {x : Point t} (hx : x ∈ inside t) (ℓ : Euclidean L) {D C : ℝ}
    (hc : 0 ≤ C) (hd : 0 < D)
    (h0 : ∀ i, simplexPoint x i * radii S ℓ i ≤ C * D)
    (h1 : ∀ i, radii S ℓ i ≤ C * (nu ℓ ^ 2) * D) :
    ratio S x ℓ D ≤ C^(t+1) * product x ^ (reserve t : ℝ)⁻¹ * nu ℓ ^ (1/2:ℝ) := by
  have hp := product_pos hx
  have he := radii_pos S ℓ
  refine interpolate_bounds hp.le (nu_pos _).le (by positivity)
    (div_nonneg (mul_nonneg hp.le (Finset.prod_nonneg fun i _ => (he i).le))
      (by positivity)) ?_ ?_
  · rw [ratio,div_le_iff₀ (by positivity),product,← Finset.prod_mul_distrib,← mul_pow]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => mul_nonneg (hx i).le (he i).le)
        (fun i _ => h0 i)
  · rw [ratio,div_le_iff₀ (by positivity),mul_assoc,← mul_pow,← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => (he i).le) (fun i _ => h1 i)

end Shell

end
end QED.OpenCatalogue.Routing
end
