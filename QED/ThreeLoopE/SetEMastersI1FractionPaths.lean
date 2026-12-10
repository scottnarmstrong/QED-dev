/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionVector
import Mathlib.Topology.Algebra.Order.Field

/-!
# Adjacent-fraction endpoint paths

The ratio equation is bilinear in the sums of the two adjacent electron
pairs. The resulting paths at zero and infinity are rational in the pair
sum or its reciprocal.
-/

public section

open Filter Set Topology

namespace QED.ThreeLoopE

/-- Adjacent electron pairs with totals `u` and `v` in the unit-electron chart. -/
@[expose] def i1FractionPairs (p q u v : ℝ) : Fin 8 → ℝ :=
  ![p*u,(1-p)*u,1,(1-q)*v,q*v,0,0,0]

/-- Express the electron point using the two adjacent pair sums. -/
theorem i1FourRatioElectron_pairs (v : Fin 2 → ℝ) (z A : ℝ) :
    let s := i1FractionScale v z A
    i1FourRatioElectron (Fin.cons A v) z =
      i1FractionPairs (v 0) (v 1) (s*A) (s*(1-A)) := by
  dsimp only
  rw [i1FourRatioElectron_fraction]
  funext i
  fin_cases i <;> norm_num [i1FractionPairs, i1ScaleAmplitudePoint] <;> ring

/-- At fixed scale ratio, the adjacent pair totals satisfy one bilinear relation. -/
theorem i1FractionPairs_relation {A p q z : ℝ} (hA : A ∈ Ioo (0 : ℝ) 1)
    (hQ : i1RatioDenominator p q z ≠ 0) :
    let Q := i1RatioDenominator p q z
    let s := i1FractionScale (![p,q] : Fin 2 → ℝ) z A
    (p-Q*(s*(1-A)))*(s*A) = z*q*(s*(1-A)) := by
  dsimp only
  unfold i1FractionScale
  have ha := hA.1.ne'
  have hb := (sub_pos.mpr hA.2).ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ha,hb,hQ]
  ring

/-- Pair totals expressed as rational functions of the left endpoint parameter. -/
theorem i1FractionPairs_lower {p q z Q u v : ℝ} (hq : 0 < q) (hz : 0 < z)
    (hv : 0 < v) (h : (p-Q*v)*u = z*q*v) :
    u = z*q*v/(p-Q*v) := by
  have H := mul_pos (mul_pos hz hq) hv
  have hn : p-Q*v ≠ 0 := by
    intro he
    rw [he,zero_mul] at h
    linarith
  exact (eq_div_iff hn).2 (by rw [mul_comm]; exact h)

/-- Pair totals near the endpoint where the second pair diverges. -/
theorem i1FractionPairs_secondLarge {p q z Q u v : ℝ} (hq : 0 < q) (hz : 0 < z)
    (hv : 0 < v) (h : (p-Q*v)*u = z*q*v) :
    u = z*q/(p*(1/v)-Q) := by
  have Hv : (p*(1/v)-Q)*v = p-Q*v := by field_simp [hv.ne']
  have hd : p*(1/v)-Q ≠ 0 := by
    intro he
    rw [he,zero_mul] at Hv
    rw [← Hv,zero_mul] at h
    exact (mul_pos (mul_pos hz hq) hv).ne' h.symm
  apply (eq_div_iff hd).2
  apply mul_right_cancel₀ hv.ne'
  rw [mul_assoc,Hv,mul_comm u]
  exact h

/-- Pair totals near the endpoint where the first pair diverges. -/
theorem i1FractionPairs_firstLarge {p q z Q u v : ℝ} (hp : 0 < p)
    (hu : 0 < u) (h : (p-Q*v)*u = z*q*v) :
    v = p/(Q+z*q*(1/u)) := by
  have H : (v*(Q+z*q*(1/u)))*u = p*u := by
    field_simp [hu.ne']
    linarith only [h]
  have Hd : Q+z*q*(1/u) ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_mul] at H
    exact (mul_pos hp hu).ne' H.symm
  exact (eq_div_iff Hd).2 (mul_right_cancel₀ hu.ne' H)

end QED.ThreeLoopE
