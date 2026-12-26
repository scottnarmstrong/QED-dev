/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameFoldMap

/-!
# The signed density evaluates the square of the actual Pauli–Villars bubble
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_sq fourth_nn)
open QFT.Corner (J Has inside square prod_mem reparam)
open QFT.Fold
namespace Folded
variable {q r u z s v : ℝ}
def component (q s v : ℝ) := setCKSpecRho v * (q/(q+s*setCKSpecMass v))

theorem match_line (hs : 0 < s) (hq : 0 ≤ q) (hv : v ∈ J) :
    |slope s v| * integrand (profile s) q (pull s v) = component q s v := by
  have hp := pull_pos hs hv
  have hl := hv.1
  have hh : 0 < 1-v^2 := by nlinarith [hv.2]
  have ht : pull s v ^4 = (1-v^2)/s := fourth_power (base_pos hs hv).le
  have hc := setCKSpecMass_pos hv
  have hg : 0 < q*((1-v^2)/s)+4 := by positivity
  rw [slope,abs_neg,abs_of_pos (by positivity : 0 < v/(2*s*pull s v ^3)),
    integrand,profile,inversion hs hv,slow,ht,component,setCKSpecRho,setCKSpecMass]
  field_simp
  ring

theorem bubble_has (hs : 1 ≤ s) (hq : 0 ≤ q) :
    Has μ (integrand (profile s) q) (piHat (q/s)) := by
  have hp := zero_lt_one.trans_le hs
  have hi := exists_integral (profile_suitable hs) hq
  have hs' : InjOn (pull s) J := by
    intro x hx y hy h
    exact (inversion hp hx).symm.trans ((congrArg (speed s) h).trans (inversion hp hy))
  have hh := (reparam (f:=integrand (profile s) q) (g:=component q s)
    (fun _ hv => derivative hp hv) hs' (image hp) (fun _ hv => match_line hp hq hv)
    (integrableOn_specScale hq hp)).gate measurableSet_Ioo (Ioo_subset_Ioo_right (reduced hs))
  have he : (Ioo 0 (cap s)).indicator (integrand (profile s) q) =ᵐ[μ]
      integrand (profile s) q := by
    filter_upwards [inside] with u hu
    by_cases h : u < cap s
    · exact indicator_of_mem (show u ∈ Ioo 0 (cap s) from ⟨hu.1,h⟩) _
    rw [indicator_of_notMem (show u ∉ Ioo 0 (cap s) from fun hz => h hz.2)]
    exact (cutoff hs (le_of_not_gt h)).symm
  exact ⟨hi,(integral_congr_ae he.symm).trans (hh.2.1.trans (piHat_div_eq hq hp).symm)⟩

theorem transform_eq (R : PV) (hx : x ∈ J) :
    transform (mixed R) (setCKQ x) = R.pol x := by
  have hq := qnn hx
  have hh := (bubble_has le_rfl hq).add (((bubble_has R.ha hq).mul R.c).add
    ((bubble_has R.hb hq).mul R.d))
  have ht : Has μ (integrand (mixed R) (setCKQ x)) (R.pol x) := by
    refine hh.eq ?_ ?_
    · intro z
      unfold integrand mixed
      ring
    · rw [R.pol_eq]
      simp [bubble,setCDeltaAlpha,setCKQ]
  exact ht.2

theorem at_point (R : PV) (hx : x ∈ J) :
    fold (mixed R) (QFT.Fold.resolvent (setCKQ x)) = R.pol x ^ 2 :=
  (square_formula (signed_profile R) (qnn hx)).2.trans (congrArg (· ^ 2) (transform_eq R hx))

end Folded

end
end QED.ChainPilot.Same
end
