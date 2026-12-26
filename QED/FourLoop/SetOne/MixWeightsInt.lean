/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixMajor

/-!
# All momentum shifts have the same comparison integral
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


variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

variable (hd : Module.finrank ℝ X < 5)
include hd

theorem sep_integrable (h i j : X) :
    Integrable (sepWeight h i j) ∧
    (∫ q : X × X, sepWeight h i j q) = 8 * (∫ x : X, fall x)^2 := by
  have a := (either_int hd h).mul_prod (either_int hd i)
  have ae : (∫ q : X × X, either h q.1 * either i q.2) =
      (2 * ∫ x : X, fall x) * (2 * ∫ x : X, fall x) := by
    rw [Measure.volume_eq_prod,integral_prod_mul (either h) (either i),either_val hd,either_val hd]
  obtain ⟨b,be⟩ := coupled_int hd h (fun q r => q-r-j) (by unfold Function.uncurry;fun_prop)
    (fun q => by
      simp only [show ∀ r, q-r-j = q-j-r by intro;abel]
      exact (fall_int hd).comp_sub_left _)
    (fun q => by
      simp only [show ∀ r, q-r-j = q-j-r by intro;abel]
      exact integral_sub_left_eq_self ..)
  obtain ⟨c,ce⟩ := coupled_int hd i (fun q r => r-q-j) (by unfold Function.uncurry;fun_prop)
    (fun q => by
      simp only [sub_sub]
      exact (fall_int hd).comp_sub_right _)
    (fun q => by
      simp only [sub_sub]
      exact integral_sub_right_eq_self ..)
  have c' : Integrable (fun q : X × X => either i q.2 * fall (q.1-q.2-j)) := c.swap
  have ce' : (∫ q : X × X, either i q.2 * fall (q.1-q.2-j)) =
      2 * (∫ x : X, fall x) * ∫ x : X, fall x :=
    (integral_prod_swap (fun q : X × X => either i q.1 * fall (q.2-q.1-j))).trans ce
  change Integrable (fun q : X × X => either h q.1 * either i q.2) at a
  refine ⟨(a.add b).add c', ?_⟩
  unfold sepWeight
  refine (integral_add (a.add b) c').trans ?_
  simp only [Pi.add_apply,integral_add a b,ae,be,ce']
  ring

theorem either_profile (k : X → X) :
    Profile (fun x (y : Fin 1 → X) => either (k x) (y 0)) 0 := by
  let V := 2 * ∫ x : X, fall x
  have hm := volume_preserving_funUnique (Fin 1) X
  refine ⟨|V|,abs_nonneg V,fun x => ?_⟩
  refine ⟨(hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (either_int hd _),?_⟩
  simp only [Real.norm_of_nonneg (either_pos ..),Real.rpow_zero,mul_one]
  exact (hm.integral_comp' (either (k x))).trans_le ((either_val hd (k x)).trans_le (le_abs_self V))

theorem sep_profile (h i j : X → X) :
    Profile (fun x (y : Fin 2 → X) => sepWeight (h x) (i x) (j x) (y 0,y 1)) 0 := by
  let V := 8 * (∫ x : X, fall x)^2
  have hm := volume_preserving_piFinTwo (fun _ => X)
  refine ⟨V,by unfold V; positivity,fun x => ?_⟩
  obtain ⟨hu,he⟩ := sep_integrable hd (h x) (i x) (j x)
  refine ⟨(hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hu,?_⟩
  simp only [Real.norm_of_nonneg (sepWeight_pos ..),Real.rpow_zero,mul_one]
  exact ((hm.integral_comp' (sepWeight (h x) (i x) (j x))).trans he).le

end

end QED.ChainPilot.Mixed
end
