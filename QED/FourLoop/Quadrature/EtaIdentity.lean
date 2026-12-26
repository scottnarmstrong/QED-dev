/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.EtaIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The regular integral for the alternating series
-/

@[expose] public section
open Real MeasureTheory Set Filter Topology QFT.IntSeries QED.Polylog
namespace QFT.MomentBounds
noncomputable section

def eta (k : ℕ) (s : ℝ) := s^k * exp (-s) / (1 + exp (-s))

theorem relation (k : ℕ) {s : ℝ} (hs : 0 < s) :
    eta k s = geom k 1 s - 2 * geom k 2 s := by
  have hp : 0 < 1-exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hq : 0 < 1-exp (-s)^2 := by
    rw [sq,← exp_add]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [eta,geom,geom,one_mul,show -(2*s) = -s + -s by ring,exp_add,← sq]
  field_simp
  ring

theorem series.positive {k : ℕ} {z : ℝ} (hz : series k z) : 0 < z := by
  have h := sum_le_hasSum (Finset.range 1) (fun _ _ => by positivity)
    (show HasSum (fun n : ℕ => 1 / ((n:ℝ)+1)^(k+1)) z from hz)
  exact lt_of_lt_of_le (by simp) h

theorem geom_int {k : ℕ} {z a : ℝ} (hz : series k z) (ha : 0 < a) :
    IntegrableOn (geom k a) (Ioi 0) := by
  have := hz.positive
  by_contra h
  have h' := integral_undef h
  rw [integrals hz ha] at h'
  exact (ne_of_gt (by positivity)) h'

theorem integrate {k : ℕ} {z : ℝ} (hz : series k z) :
    (∫ s : ℝ in Ioi 0, eta k s) = (k.factorial:ℝ) * ((1-2/2^(k+1))*z) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  calc
    _ = ∫ s : ℝ in Ioi 0, geom k 1 s - 2 * geom k 2 s :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hs => relation k hs)
    _ = _ := by
      rw [integral_sub (geom_int hz one_pos) ((geom_int hz h2).const_mul _),
        integral_const_mul,integrals hz h2,integrals hz one_pos,one_pow]
      ring_nf

theorem eta_int (k : ℕ) : IntegrableOn (eta k) (Ioi 0) := by
  refine (FiveMass.gamma_finite k one_pos).mono' ?_ ?_
  · unfold eta
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    change 0 < s at hs
    rw [eta,Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul]
    apply div_le_self (by positivity)
    linarith [exp_pos (-s)]

end
end QFT.MomentBounds
end
