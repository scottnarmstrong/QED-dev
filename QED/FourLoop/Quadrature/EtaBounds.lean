/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.EtaPoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform control before integration and exact integer bounds after integration
-/

@[expose] public section
open Real MeasureTheory Set Filter Topology QFT.IntSeries QED.Polylog
namespace QFT.MomentBounds
noncomputable section

theorem kernel_int (alt : Bool) (k : ℕ) :
    IntegrableOn (kernel alt k) (Ioi 0) := by
  refine (FiveMass.gamma_finite k (show (0:ℝ) < 1 by norm_num)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold kernel
    cases alt <;> simp [arg,ev] <;> fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    change 0 < s at hs
    obtain ⟨_,h⟩ := arg_mem alt (exp_pos (-s)) (exp_lt_one_iff.mpr (by linarith))
    have h1 : 1 ≤ 2 - ev (arg alt) (exp (-s)) := by linarith
    have hp : 0 < 2 - ev (arg alt) (exp (-s)) := one_pos.trans_le h1
    rw [kernel,Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul]
    exact div_le_self (by positivity) h1

theorem uniform (alt : Bool) (k m : ℕ) {s : ℝ} (hs : 0 < s) :
    term (poly alt m) k 0 s ≤ 2^m * kernel alt k s ∧
    2^m * kernel alt k s ≤ term (poly alt m) k 0 s + s^k * exp (-(1*s)) := by
  obtain ⟨hl,hu⟩ := arg_mem alt (exp_pos (-s)) (exp_lt_one_iff.mpr (by linarith))
  have hp : 0 < 2 - ev (arg alt) (exp (-s)) := by linarith
  have hh := evaluate alt m (exp (-s))
  have h₀ := pow_nonneg hl m
  have h₁ := pow_le_one₀ hl hu (n := m)
  let B := s^k * exp (-s)
  have hb : 0 ≤ B := by unfold B; positivity
  simp only [term,kernel,Nat.cast_zero,zero_add,one_mul,← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ hp]
    linarith only [congrArg (B * ·) hh, mul_nonneg hb h₀]
  · rw [div_le_iff₀ hp]
    linarith only [congrArg (B * ·) hh,
      mul_le_mul_of_nonneg_left (show ev (arg alt) (exp (-s)) ^ m ≤
        2 - ev (arg alt) (exp (-s)) by linarith) hb]

def D (k m : ℕ) := common (2*m) k

def value (alt : Bool) (k m : ℕ) :=
  Packed.dot (3^m) (D k m) k (2*m) 0 (packEval alt (3^m) m)

theorem exact_term (alt : Bool) (k m : ℕ) :
    (∫ s in Ioi (0:ℝ), term (poly alt m) k 0 s) =
      (k.factorial:ℝ) * value alt k m / D k m := by
  have h := Packed.decode (d := D k m) 0 k (height alt m) (size alt m)
  rw [pack_eval] at h
  rw [term_exact _ (by simpa using size alt m : 0+(poly alt m).length ≤ 2*m)
    (le_refl k), value,h]
  rfl

theorem bounds (alt : Bool) (k m : ℕ) {z : ℝ}
    (hz : (∫ s in Ioi (0:ℝ), kernel alt k s) = k.factorial * z) :
    (value alt k m:ℝ) ≤ (2^m * D k m : ℝ) * z ∧
    (2^m * D k m : ℝ) * z ≤ value alt k m + (D k m:ℝ) := by
  have hd : 0 < (D k m:ℝ) := common_pos _ _
  have hf : 0 < (k.factorial:ℝ) := by positivity
  have ht := term_int (poly alt m) k 0
  have he := FiveMass.gamma_finite k (by norm_num : (0:ℝ) < 1)
  have hi := (kernel_int alt k).const_mul ((2:ℝ)^m)
  have hl := setIntegral_mono_on ht hi measurableSet_Ioi (fun _ hs => (uniform alt k m hs).1)
  have hu := setIntegral_mono_on hi (ht.add he) measurableSet_Ioi
    (fun _ hs => (uniform alt k m hs).2)
  rw [integral_const_mul,hz,exact_term,div_le_iff₀ hd] at hl
  simp only [Pi.add_apply] at hu
  rw [integral_const_mul,hz,integral_add ht he,FiveMass.gamma_power k one_pos,one_pow,div_one,
    exact_term,← sub_le_iff_le_add,le_div_iff₀ hd] at hu
  constructor <;> apply le_of_mul_le_mul_left _ hf <;> linarith only [hl,hu]

end
end QFT.MomentBounds
end
