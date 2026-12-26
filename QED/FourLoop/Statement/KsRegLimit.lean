/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsCofinal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the regulators in the mixed chain

The two bounds are uniform in the Pauli–Villars mass separation.
After the one-loop factor is bounded by a logarithm, the two-loop estimate
absorbs all remaining endpoint growth.
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Graded QED.Chain QED.Chain.ChainB
open QED.ChainProof.HCValue QED.ChainProof.SetAKS QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli QED.ChainProof.SetARegLim QED.ChainPilot
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPHalf QED.TwoLoop.VPUnit QED.OrderNine
open QED.WickModel (Params)
namespace QED.ChainPilot.KS
noncomputable section


variable {P : Params} {C : ℝ} {X : ℕ → Params}

theorem Test.base_lim (h : ∀ n, Test P C n (X n)) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => base P (X n) y) atTop (𝓝 (integrandX y)) := by
  have hm := (h 0).hm
  have hk := kY_pos hm hy
  have hp := (Complex.continuous_re.tendsto _).comp (Test.pol_lim h hk.le)
  have ha := ((((hp.const_mul (16*π^4)).const_mul (1-y)).const_mul 2).mul
    ((Test.photon_lim h hk).pow 3)).mul (Test.bubble_lim h (photonVar_pos hy).le)
  have he : 2 * ((1-y)*(16*π^4*(goal P (kY P.m y)).re)) * (1:ℝ)^3 *
      piHat (photonVar y) = integrandX y := by
    have hπ := pi_ne_zero
    rw [goal,Complex.ofReal_re,kY_div hm,integrandX]
    unfold photonVar
    field_simp
  rw [he] at ha
  exact ha.congr fun n => ((h n).toValid.base_eq hy).symm

def boundFun (C y : ℝ) := 2 * (16*π^4*(10*|C|)) * (-log (1-y)/3)

theorem Test.base_bound {n : ℕ} {Y : Params} (h : Test P C n Y)
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    ‖base P Y y‖ ≤ boundFun C y := by
  have hk := kY_pos h.hm hy
  have hb := one_sub_mul_abs_le h.hm hy (h.bound _ hk.le)
  obtain ⟨hd,hD⟩ := photonD_bounds h.hg h.hL.le hk.le
  have hd3 : (kY P.m y * photonD Y.mγ Y.Λ (kY P.m y))^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hd hD 3
  have hh := (bubble_sum_bound h.toValid.one.1 h.toValid.one.2
    (photonVar_pos hy).le).trans (bubble_le_log hy)
  rw [h.toValid.base_eq hy,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (sub_nonneg.mpr hy.2.le),
    abs_of_nonneg (pow_nonneg hd 3)]
  refine mul_le_mul ?_ hh (abs_nonneg _) (by positivity)
  refine (mul_le_of_le_one_right ?_ hd3).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hy.2.le) (abs_nonneg _))

theorem Test.reg_lim (h : ∀ n, Test P C n (X n)) :
    Tendsto (fun n => scalar P (X n) 0) atTop (𝓝 mixed) := by
  have he : (fun n => scalar P (X n) 0) =
      (fun n => ∫ y in Ioo (0:ℝ) 1, base P (X n) y) :=
    funext fun n => (h n).toValid.scalar_zero
  rw [he,mixed,interval_eq_Ioo]
  apply tendsto_integral_of_dominated_convergence (boundFun C)
  · intro n
    have hk : Measurable (kY P.m) := measurable_const.mul measurable_photonVar
    exact (measurable_const.mul ((measurable_id.pow_const (2:ℕ)).mul
      ((h n).toValid.meas.comp hk))).aestronglyMeasurable
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((value_log.reflect.1.div_const 3).const_mul _)
  · exact fun n => ae_restrict_of_forall_mem measurableSet_Ioo fun _ hy => (h n).base_bound hy
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hy => Test.base_lim h hy

/-- The insertion kernel at nonzero transfer has a limit in exactly the
nesting used by the model. -/
theorem scalar_limit (he : P.e ≠ 0) (hm : 0 < P.m) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun Y => ∃ Q₀ > 0, ∀ Q, 0 < Q → Q < Q₀ → |scalar P Y Q - mixed| < η := by
  obtain ⟨C,hC⟩ := tests he hm
  refine Cutoffs.diagonal hC fun X h => ?_
  have h2 := half_pos hη
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (Test.reg_lim h) _ h2).exists
  obtain ⟨Q₀,hQ₀,hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (Metric.tendsto_nhds.1 (h n).toValid.transfer _ h2)
  refine ⟨n,Q₀,hQ₀,?_⟩
  intro Q hQ hQ'
  have ha := hlt (show Q ∈ Ioo 0 Q₀ from ⟨hQ,hQ'⟩)
  change dist (scalar P (X n) Q) _ < η/2 at ha
  rw [← Real.dist_eq]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ha hn).trans_eq (add_halves η))

theorem scalar_enclosure (he : P.e ≠ 0) (hm : 0 < P.m) :
    Cutoffs P fun Y => ∃ Q₀ > 0, ∀ Q, 0 < Q → Q < Q₀ →
      0.01532528290201292 < scalar P Y Q ∧ scalar P Y Q < 0.01532528290201344 := by
  have h := scalar_limit he hm (η:=0.00000000000000001) (by norm_num)
  refine h.zip h fun Y _ _ ht _ => ?_
  obtain ⟨Q₀,hQ₀,hq⟩ := ht
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q ha hb
  have hd := abs_lt.mp (hq Q ha hb)
  constructor <;> linarith only [hd.1,hd.2,enclosure.1,enclosure.2]

end
end QED.ChainPilot.KS
end
