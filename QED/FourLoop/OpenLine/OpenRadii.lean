/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSurplus

/-!
# Extract a positive power of the product of all Feynman parameters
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

variable (S : ProjLines L (Fin (t+1)))

def rowSize := 1 + ∑ i, ∑ j, |(S.row i j : ℝ)|

theorem one_le_rows : 1 ≤ rowSize S :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem radius_upper (ℓ : Euclidean L) (i : Fin (t+1)) :
    radii S ℓ i ≤ rowSize S ^ 2 * nu ℓ ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (nu_pos _).le ?_ _
  have hw : ‖rowv (S.row i) ℓ‖ ≤ (∑ j, |(S.row i j : ℝ)|) * ‖ℓ‖ := by
    unfold rowv
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ℓ j) (abs_nonneg _)
  have h := Finset.single_le_sum (f:=fun i => ∑ j, |(S.row i j : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  unfold nu rowSize
  nlinarith [norm_nonneg ℓ, Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => ∑ j, |(S.row i j : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]

def raw (x : Point t) (ℓ : Euclidean L) := euclQuad (symanzikMatrix S.α (simplexPoint x)) ℓ

theorem weights (x : Point t) (ℓ : Euclidean L) (c : ℝ) :
    raw S x ℓ + c = ∑ i, simplexPoint x i * (c + ∑ μ, rowv (S.row i) ℓ μ ^ 2) := by
  simp only [raw,sd_euclQuad_eq_weighted_lineSquares,rowv,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    QED.Integration.TwoLoop.sum_simplexPoint,one_mul,ProjLines.α]
  ring

theorem raw_nn {x : Point t} (hx : x ∈ inside t) (ℓ : Euclidean L) : 0 ≤ raw S x ℓ := by
  rw [raw,sd_euclQuad_eq_weighted_lineSquares]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hx i).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def loss (c : ℝ) := max (2 * (1+c⁻¹)) (rowSize S ^ 2 / c)

theorem loss_pos {c : ℝ} (hc : 0 < c) : 0 < loss S c :=
  lt_of_lt_of_le (by positivity : 0 < 2 * (1+c⁻¹)) (le_max_left _ _)

theorem extracted {c V : ℝ} (hc : 0 < c) (hv : c ≤ V) {x : Point t}
    (hx : x ∈ inside t) (ℓ : Euclidean L) :
    ratio S x ℓ (raw S x ℓ + V) ≤
      loss S c ^ (t+1) * product x ^ (reserve t : ℝ)⁻¹ * nu ℓ ^ (1/2:ℝ) := by
  have hd := hv.trans (le_add_of_nonneg_left (raw_nn S hx ℓ))
  have hC := loss_pos S hc
  refine ratio_bound S hx ℓ hC.le (hc.trans_le hd) (fun i => ?_) (fun i => ?_)
  · have hw : simplexPoint x i * (c + ∑ μ, rowv (S.row i) ℓ μ ^ 2) ≤ raw S x ℓ + V := by
      refine le_trans ?_ (add_le_add_right hv (raw S x ℓ))
      rw [weights]
      exact Finset.single_le_sum (f:=fun j => simplexPoint x j *
        (c + ∑ μ, rowv (S.row j) ℓ μ ^ 2))
        (fun j _ => mul_nonneg (hx j).le (by positivity)) (Finset.mem_univ i)
    refine (mul_le_mul_of_nonneg_left (sd_radial_square_le_euclidean _ hc) (hx i).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul (le_max_left _ _) hw (by have := hx i; positivity) hC.le
  · refine (radius_upper S ℓ i).trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact ((div_le_iff₀ hc).mp (le_max_right _ _)).trans (mul_le_mul_of_nonneg_left hd hC.le)

end Shell

end
end QED.OpenCatalogue.Routing
end
