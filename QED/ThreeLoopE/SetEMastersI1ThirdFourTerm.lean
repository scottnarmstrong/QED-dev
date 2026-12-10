/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdData

/-!
# Four terms for the two-photon kernel

Completing a square in the four affine-logarithm coefficients reduces
them to one common coefficient and two corrections. Combining that
coefficient with the determinant term exposes two separate determinant
ratios and two ordinary logarithms.
-/

public section

open Real

namespace QED.ThreeLoopE

private noncomputable def i1FourPhotonWeight (A m k l u : ℝ) : ℝ :=
  (-A*u+k*l/2*u^2)/m^2

private theorem i1FourPhotonWeight_square (A m k l u : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) :
    i1FourPhotonWeight A m k l (A/(k*l)+u) =
      -A^2/(2*m^2*k*l)+k*l*u^2/(2*m^2) := by
  by_cases hm : m = 0
  · simp [i1FourPhotonWeight, hm]
  unfold i1FourPhotonWeight
  field_simp
  ring

private theorem i1FourPhotonWeight_ratios {A B C D m k l j i : ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hj : j ≠ 0) (hi : i ≠ 0)
    (hB : l*B-j*A = k*m) (hC : k*C-i*A = -l*m)
    (hD : D*k*l-B*l*i-C*k*j+A*j*i = 0) :
    B/(k*j) = A/(k*l)+m/(l*j) ∧
    C/(l*i) = A/(k*l)-m/(k*i) ∧
    D/(j*i) = A/(k*l)+(m/(l*j)-m/(k*i)) := by
  have B' : B/(k*j) = A/(k*l)+m/(l*j) := by
    field_simp
    linarith
  have C' : C/(l*i) = A/(k*l)-m/(k*i) := by
    field_simp
    linarith
  refine ⟨B',C',?_⟩
  have H : D/(j*i) = B/(k*j)+C/(l*i)-A/(k*l) := by
    field_simp
    linear_combination hD
  rw [H,B',C']
  ring

private theorem i1FourPhotonWeight_simplify {A B C D m k l j i : ℝ}
    (hm : m ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) (hj : j ≠ 0) (hi : i ≠ 0)
    (hB : l*B-j*A = k*m) (hC : k*C-i*A = -l*m)
    (hD : D*k*l-B*l*i-C*k*j+A*j*i = 0) :
    let E := -A^2/(2*m^2*k*l)
    let R := k/(2*l*j^2)
    let S := l/(2*k*i^2)
    i1FourPhotonWeight A m k l (A/(k*l)) = E ∧
      i1FourPhotonWeight A m k l (B/(k*j)) = E+R ∧
      i1FourPhotonWeight A m k l (C/(l*i)) = E+S ∧
      i1FourPhotonWeight A m k l (D/(j*i)) + 1/(j*i) = E+R+S := by
  obtain ⟨hB',hC',hD'⟩ := i1FourPhotonWeight_ratios hk hl hj hi hB hC hD
  dsimp only
  constructor
  · simpa only [add_zero, pow_two, mul_zero, zero_div] using
      i1FourPhotonWeight_square A m k l 0 hk hl
  constructor
  · rw [hB', i1FourPhotonWeight_square A m k l _ hk hl]
    field_simp
  constructor
  · rw [hC', sub_eq_add_neg, i1FourPhotonWeight_square A m k l _ hk hl]
    field_simp
  · rw [hD', i1FourPhotonWeight_square A m k l _ hk hl]
    field_simp
    ring

private theorem i1FourPhoton_slopes (y : Fin 8 → ℝ) :
    let a := (i1RawA y).2
    let b := (i1RawB y).2
    let c := (i1RawC y).2
    let d := (i1RawD y).2
    let m := (i1RawQ y).2
    let k := i1CenterFactor1 y
    let l := i1CenterFactor2 y
    let j := i1CenterFactor3 y
    let i := i1CenterFactor4 y
    l*b-j*a = k*m ∧ k*c-i*a = -l*m ∧ d*k*l-b*l*i-c*k*j+a*j*i = 0 := by
  norm_num [i1RawA, i1RawB, i1RawC, i1RawD, i1RawQ, i1CenterFactor1,
    i1CenterFactor2, i1CenterFactor3, i1CenterFactor4]
  exact ⟨by ring, by ring, by ring⟩

private theorem i1FourPhoton_edgeCoeff {a A n m p : ℝ} (hn : n ≠ 0)
    (hm : m ≠ 0) (hp : p ≠ 0) (h : p = a*m-A*n) :
    (A*n+a*m)/(2*m^2*n^2) + A^2/(2*m^2*p) = a^2/(2*n^2*p) := by
  field_simp
  rw [h]
  ring

/-- The two-photon kernel as two determinant terms and two simpler logarithm terms. -/
theorem i1TwoPhotonKernel_eq_fourTerms {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (h7 : 0 < y 7)
    (hn : (i1RawQ y).1 ≠ 0) :
    let a := i1RawA y
    let b := i1RawB y
    let c := i1RawC y
    let d := i1RawD y
    let n := (i1RawQ y).1
    let m := (i1RawQ y).2
    let k := i1CenterFactor1 y
    let l := i1CenterFactor2 y
    let j := i1CenterFactor3 y
    let i := i1CenterFactor4 y
    i1TwoPhotonKernel y =
      a.1^2/(2*n^2*k*l)*log (a.1*d.1/(b.1*c.1)) -
        a.2^2/(2*m^2*k*l)*log (a.2*d.2/(b.2*c.2)) +
        k/(2*l*j^2)*log (b.1*d.2/(b.2*d.1)) +
        l/(2*k*i^2)*log (c.1*d.2/(c.2*d.1)) := by
  let a := i1RawA y
  let b := i1RawB y
  let c := i1RawC y
  let d := i1RawD y
  let n := (i1RawQ y).1
  let m := (i1RawQ y).2
  let k := i1CenterFactor1 y
  let l := i1CenterFactor2 y
  let j := i1CenterFactor3 y
  let i := i1CenterFactor4 y
  obtain ⟨ha, ha', hb, hb', hc, hc', hd, hd', hm⟩ := i1Raw_positive h0 h1 h2 h3 h4 h7
  have hk : 0 < k := by dsimp [k, i1CenterFactor1]; positivity
  have hl : 0 < l := by dsimp [l, i1CenterFactor2]; positivity
  have hj : 0 < j := by dsimp [j, i1CenterFactor3]; positivity
  have hi : 0 < i := by dsimp [i, i1CenterFactor4]; positivity
  have hm' : 0 < m := hm
  obtain ⟨hB,hC,hD⟩ := i1FourPhoton_slopes y
  obtain ⟨hA,hB',hC',hD'⟩ := i1FourPhotonWeight_simplify hm'.ne' hk.ne' hl.ne' hj.ne' hi.ne'
    hB hC hD
  have hEA : i1LastIntercept a (i1RawQ y) = k*l := i1RawA_center_factor y
  have hEB : i1LastIntercept b (i1RawQ y) = k*j := i1RawB_center_factor y
  have hEC : i1LastIntercept c (i1RawQ y) = l*i := i1RawC_center_factor y
  have hED : i1LastIntercept d (i1RawQ y) = j*i := i1RawD_center_factor y
  let E := -a.2^2/(2*m^2*k*l)
  let R := k/(2*l*j^2)
  let S := l/(2*k*i^2)
  have hWA : i1LastLogWeight a a (i1RawQ y) 0 = E := by
    unfold i1LastLogWeight
    rw [hEA]
    simp only [zero_div, add_zero]
    exact hA
  have hWB : i1LastLogWeight a b (i1RawQ y) 0 = E+R := by
    unfold i1LastLogWeight
    rw [hEA,hEB]
    simp only [zero_div, add_zero]
    exact hB'
  have hWC : i1LastLogWeight a c (i1RawQ y) 0 = E+S := by
    unfold i1LastLogWeight
    rw [hEA,hEC]
    simp only [zero_div, add_zero]
    exact hC'
  have hWD : i1LastLogWeight a d (i1RawQ y) 1 = E+R+S := by
    unfold i1LastLogWeight
    rw [hEA,hED]
    exact hD'
  rw [i1TwoPhotonKernel_eq_lastLog h0 h1 h2 h3 h4 h7 hn]
  change i1LastEdgeWeight a (i1RawQ y)*log (a.1*d.1/(b.1*c.1)) -
    i1LastLogWeight a a (i1RawQ y) 0*log (a.1*m/a.2) +
    i1LastLogWeight a b (i1RawQ y) 0*log (b.1*m/b.2) +
    i1LastLogWeight a c (i1RawQ y) 0*log (c.1*m/c.2) -
    i1LastLogWeight a d (i1RawQ y) 1*log (d.1*m/d.2) = _
  rw [hWA,hWB,hWC,hWD]
  have hx : k*l = a.1*m-a.2*n := hEA.symm
  have H' := i1FourPhoton_edgeCoeff (a := a.1) (A := a.2) (n := n) (m := m)
    hn hm'.ne' (mul_ne_zero hk.ne' hl.ne') hx
  have he : i1LastEdgeWeight a (i1RawQ y) + a.2^2/(2*m^2*k*l) =
      a.1^2/(2*n^2*k*l) := by
    simpa only [i1LastEdgeWeight, n, m, mul_assoc] using H'
  rw [← he]
  have hlog (z Z : ℝ) (hz : 0 < z) (hZ : 0 < Z) :
      log (z*m/Z) = log z + log m - log Z := by
    rw [Real.log_div (mul_pos hz hm').ne' hZ.ne', Real.log_mul hz.ne' hm'.ne']
  have hlog' (z Z u U : ℝ) (hz : 0 < z) (hZ : 0 < Z) (hu : 0 < u) (hU : 0 < U) :
      log (z*Z/(u*U)) = log z + log Z - (log u + log U) := by
    rw [Real.log_div (mul_pos hz hZ).ne' (mul_pos hu hU).ne',
      Real.log_mul hz.ne' hZ.ne', Real.log_mul hu.ne' hU.ne']
  rw [hlog _ _ ha ha', hlog _ _ hb hb', hlog _ _ hc hc', hlog _ _ hd hd',
    hlog' _ _ _ _ ha hd hb hc, hlog' _ _ _ _ ha' hd' hb' hc',
    hlog' _ _ _ _ hb hd' hb' hd, hlog' _ _ _ _ hc hd' hc' hd]
  dsimp [E,R,S]
  ring

end QED.ThreeLoopE
