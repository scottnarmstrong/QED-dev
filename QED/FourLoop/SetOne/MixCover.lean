/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixWeightsInt

/-!
# Pairing the smallest electron momentum with a nonparallel line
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


variable {X : Type} [NormedAddCommGroup X]


def floor2 (k x : X) := min (height x) (height (x+k))

theorem floor2_one (k x : X) : 1 ≤ floor2 k x := le_min (height_one _) (height_one _)

theorem cover_one (k x : X) : 1 ≤ floor2 k x ^ 5 * either k x := by
  unfold floor2 either
  have hc (a : X) : height a ^ 5 * fall a = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 5 (height_pos a).ne')
  rcases le_total (height x) (height (x+k)) with h | h
  · rw [min_eq_left h,mul_add,hc]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (height_pos _).le _) (fall_pos _))
  · rw [min_eq_right h,mul_add,hc]
    exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg (height_pos _).le _) (fall_pos _))

theorem cover_two (k x : X) :
    1 ≤ floor2 k x ^ 4 * (height (x+k) * height x) * either k x := by
  have hx : floor2 k x ≤ height x := min_le_left _ _
  have hm := height_one (x+k)
  have h0 := height_pos x
  apply (cover_one k x).trans
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hx.trans (le_mul_of_one_le_left h0.le hm)) (by positivity))
    (either_pos ..)

theorem cover_photon (k x z : X) :
    1 ≤ floor2 k x * height z^4 * (either k x + fall z) := by
  have hu := either_pos k x
  have hv := fall_pos z
  have hz := height_pos z
  have hx := zero_lt_one.trans_le (floor2_one k x)
  rcases le_total (floor2 k x) (height z) with h|h
  · refine (cover_one k x).trans ?_
    rw [pow_succ',mul_add]
    exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · have he : 1 = height z * height z^4 * fall z := by
      rw [← pow_succ',fall,mul_inv_cancel₀ (by positivity)]
    rw [he,mul_add]
    exact le_add_of_nonneg_of_le (by positivity) (by gcongr)

theorem cover_product (h i x y z : X) :
    1 ≤ (min (floor2 h x) (floor2 i y))^4 * (floor2 h x * floor2 i y) * height z^4 *
      (either h x * either i y + either h x * fall z + either i y * fall z) := by
  have hx := either_pos h x
  have hy := either_pos i y
  have hz := fall_pos z
  have hx' := zero_lt_one.trans_le (floor2_one h x)
  have hy' := zero_lt_one.trans_le (floor2_one i y)
  rcases le_total (floor2 h x) (floor2 i y) with e|e
  · rw [min_eq_left e]
    refine (one_le_mul_of_one_le_of_one_le (cover_one h x) (cover_photon i y z)).trans ?_
    rw [mul_add (_ * _ * _) (_ + _)]
    exact le_add_of_le_of_nonneg (by ring_nf;exact le_rfl) (by positivity)
  · rw [min_eq_right e, add_assoc,add_comm (either h x * fall z),← add_assoc]
    refine (one_le_mul_of_one_le_of_one_le (cover_one i y) (cover_photon h x z)).trans ?_
    rw [mul_add (_ * _ * _) (_ + _)]
    exact le_add_of_le_of_nonneg (by ring_nf;exact le_rfl) (by positivity)

end

end QED.ChainPilot.Mixed
end
