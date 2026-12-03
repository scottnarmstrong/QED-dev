/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.OrthantFTC
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Raising a Schwinger exponent at dimension four

The normalized positive-integer weights are the ones used for the scalar
lines in `QED/DimReg/ThreeLoopVal8Dirichlet.lean`. The orthant fundamental
theorem of calculus supplies the vanishing boundary term.
-/

public section

open MeasureTheory Set
open QED.DimReg (posOrthant mem_posOrthant)

namespace QED.ChainProof.SetDModel

/-- The Schwinger weight with integer powers and factorial normalization. -/
@[expose] noncomputable def sdModelWeight {N : ℕ} (a : Fin N → ℕ) (x : Fin N → ℝ) : ℂ :=
  ∏ i, (x i : ℂ) ^ (a i - 1) / ((a i - 1).factorial : ℂ)

private theorem weight_raise_factor {N : ℕ} (i : Fin N) (a : Fin N → ℕ)
    (hi : 0 < a i) (x : Fin N → ℝ) :
    sdModelWeight (Function.update a i (a i + 1)) x =
      (x i : ℂ) / (a i : ℂ) * sdModelWeight a x := by
  classical
  unfold sdModelWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (s := Finset.univ) (f := fun j =>
      (x j : ℂ) ^ (a j - 1) / ((a j - 1).factorial : ℂ)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i,
      (x j : ℂ) ^ (Function.update a i (a i + 1) j - 1) /
        ((Function.update a i (a i + 1) j - 1).factorial : ℂ)) =
      ∏ j ∈ Finset.univ.erase i, (x j : ℂ) ^ (a j - 1) / ((a j - 1).factorial : ℂ) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, Function.update_self, Nat.add_sub_cancel]
  have h : a i - 1 + 1 = a i := by omega
  have hf : (a i).factorial = a i * (a i - 1).factorial := by
    conv_lhs => rw [← h, Nat.factorial_succ]
    rw [h]
  have hp : (x i : ℂ) ^ a i = (x i : ℂ) ^ (a i - 1) * (x i : ℂ) := by
    conv_lhs => rw [← h, pow_succ]
  rw [hf, hp, Nat.cast_mul]
  have hn : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  field_simp

private theorem hasDerivAt_weight_raise {N : ℕ} (i : Fin N) (a : Fin N → ℕ)
    (hi : 0 < a i) (x : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => sdModelWeight (Function.update a i (a i + 1))
      (Function.update x i t)) (sdModelWeight a x) (x i) := by
  classical
  let c : ℂ := ∏ j ∈ Finset.univ.erase i, (x j : ℂ) ^ (a j - 1) /
    ((a j - 1).factorial : ℂ)
  have he (t : ℝ) :
      sdModelWeight (Function.update a i (a i + 1)) (Function.update x i t) =
        (t : ℂ) ^ (a i) / ((a i).factorial : ℂ) * c := by
    unfold sdModelWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      Function.update_self, Nat.add_sub_cancel]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [he]
  have hd := (((Complex.ofRealCLM.hasDerivAt (x := x i)).pow (a i)).div_const
    ((a i).factorial : ℂ)).mul_const c
  have hf : (a i).factorial = a i * (a i - 1).factorial := by
    have h : a i - 1 + 1 = a i := by omega
    conv_lhs => rw [← h, Nat.factorial_succ]
    rw [h]
  unfold sdModelWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  change HasDerivAt _ (_ * c) _
  change HasDerivAt (fun t : ℝ => (t : ℂ) ^ (a i) / ((a i).factorial : ℂ) * c)
    ((a i : ℂ) * (x i : ℂ) ^ (a i - 1) * ((1 : ℝ) : ℂ) /
      ((a i).factorial : ℂ) * c) (x i) at hd
  rw [Complex.ofReal_one, mul_one, hf, Nat.cast_mul] at hd
  have hai : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  rw [show (a i : ℂ) * (x i : ℂ) ^ (a i - 1) /
      ((a i : ℂ) * ((a i - 1).factorial : ℂ)) =
      (x i : ℂ) ^ (a i - 1) / ((a i - 1).factorial : ℂ) by field_simp] at hd
  convert hd using 1
  funext t
  rw [hf, Nat.cast_mul]

/-- One step of orthant integration by parts for an integer Schwinger power. -/
theorem sdModel_integral_orthant_raise {N : ℕ} (i : Fin N) (a : Fin N → ℕ)
    (ha : ∀ j, 0 < a j) (G G' : (Fin N → ℝ) → ℂ)
    (hd : ∀ x ∈ posOrthant N, HasDerivAt (fun t => G (Function.update x i t)) (G' x) (x i))
    (hG : IntegrableOn (fun x => sdModelWeight a x * G x) (posOrthant N))
    (hG' : IntegrableOn
      (fun x => sdModelWeight (Function.update a i (a i + 1)) x * (-G' x))
      (posOrthant N)) :
    (∫ x in posOrthant N, sdModelWeight a x * G x) =
      ∫ x in posOrthant N, sdModelWeight (Function.update a i (a i + 1)) x * (-G' x) := by
  let w := sdModelWeight (Function.update a i (a i + 1))
  have hright : IntegrableOn (fun x => w x * G' x) (posOrthant N) := by
    refine hG'.neg.congr (Filter.Eventually.of_forall fun x => ?_)
    change -(w x * (-G' x)) = w x * G' x
    rw [mul_neg, neg_neg]
  have hD (x : Fin N → ℝ) (hx : x ∈ posOrthant N) :
      HasDerivAt (fun t => w (Function.update x i t) * G (Function.update x i t))
        (w x * G' x + sdModelWeight a x * G x) (x i) := by
    rw [add_comm]
    have h := (hasDerivAt_weight_raise i a (ha i) x).mul (hd x hx)
    simp only [Function.update_eq_self] at h
    exact h
  have hbase : IntegrableOn (fun x => (x i)⁻¹ • (w x * G x)) (posOrthant N) := by
    refine (hG.const_mul (a i : ℂ)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem (QED.DimReg.measurableSet_posOrthant N)] with x hx
    rw [show w x = _ from weight_raise_factor i a (ha i) x, Complex.real_smul,
      Complex.ofReal_inv]
    have hn : (x i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((mem_posOrthant.mp hx i).ne')
    field_simp
  have hzero := QED.DimReg.integral_posOrthant_eq_zero_of_hasDerivAt i hD
    (hright.add hG) hbase
  change (∫ x in posOrthant N, w x * G' x + sdModelWeight a x * G x) = 0 at hzero
  rw [integral_add hright hG] at hzero
  change _ = ∫ x in posOrthant N, w x * (-G' x)
  simp_rw [mul_neg]
  rw [integral_neg]
  exact eq_neg_of_add_eq_zero_right hzero

end QED.ChainProof.SetDModel
