/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourShape

/-!
# Positive factorization of the four double-moment coefficients

The determinant rows have squared numerators and two simple factors.
The last two rows have a common collision factor in numerator and
denominator. All the surviving factors are positive on the electron chart.
-/

public section

namespace QED.ThreeLoopE

/-- The determinant double coefficients in scale-amplitude coordinates. -/
theorem i1DeterminantDouble_scaleFactors {s a b c d : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let y := i1ScaleAmplitudePoint s a b c d
    let L := a+c*(a+b)*s
    let M := d+b*(c+d)*s
    s^3*i1FourDeterminantDouble y 0 8 10 11 =
      s*(c+d)*(L+c)/(2*c^2*(1+s*(a+b))*L*M) ∧
    s^3*i1FourDeterminantDouble y 1 9 10 11 =
      s*(1+s*c)*(1+s*(c+d))/(2*(1+s*(b+c))^2*L*M) := by
  let y := i1ScaleAmplitudePoint s a b c d
  let L := a+c*(a+b)*s
  let M := d+b*(c+d)*s
  let P := 1+s*(a+b)
  let Q := 1+s*(b+c)
  let R := 1+s*(c+d)
  let T := 1+s*c
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have hr : 0 < R := by unfold R; positivity
  have ht : 0 < T := by unfold T; positivity
  have hl : 0 < L := by unfold L; positivity
  have hm : 0 < M := by unfold M; positivity
  have hcd : 0 < c+d := add_pos hc hd
  have hlc : 0 < L+c := add_pos hl hc
  change _ = _ / (2*c^2*P*L*M) ∧ _ = s*T*R/(2*Q^2*L*M)
  have e₀ : i1FourPhotonCross y 8 0 = s^2*(c+d)*P*(L+c) := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,L,P]
    ring
  have e₁ : i1FourPhotonCross y 8 10 = s^2*M*(L+c) := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,L,M]
    ring
  have e₂ : i1FourPhotonCross y 8 11 = s^2*(c+d)*P*L := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,L,P]
    ring
  have e₃ : i1FourPhotonCross y 9 1 = T*R := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,T,R]
    ring
  have e₄ : i1FourPhotonCross y 9 10 = s*T*M := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,T,M]
    ring
  have e₅ : i1FourPhotonCross y 9 11 = s*R*L := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,R,L]
    ring
  have h₈ : (i1LastAffine y 8).2 = c*s*P := by
    norm_num [i1LastAffine,i1ScaleAmplitudePoint,y,P]
    ring
  have h₉ : (i1LastAffine y 9).2 = Q := by
    norm_num [i1LastAffine,i1ScaleAmplitudePoint,y,Q]
    ring
  unfold i1FourDeterminantDouble
  rw [e₀,e₁,e₂,e₃,e₄,e₅,h₈,h₉]
  constructor
  · field_simp [hs.ne',hc.ne',hp.ne',hm.ne',hl.ne',hcd.ne',hlc.ne']
    ring
  · field_simp [hs.ne',hq.ne',hr.ne',ht.ne',hm.ne',hl.ne']

/-- The correction double coefficients after cancellation of the common scale collision. -/
theorem i1CorrectionDouble_scaleFactors {s a b c d : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hK : a+c*(a+b)*s ≠ d+b*(c+d)*s) :
    let y := i1ScaleAmplitudePoint s a b c d
    let L := a+c*(a+b)*s
    let M := d+b*(c+d)*s
    s^3*i1FourCorrectionDouble y 10 11 12 =
      b*c*s^2/(2*a^2*(1+s*(b+c))^2*L) ∧
    s^3*i1FourCorrectionDouble y 11 10 13 =
      s^2*(1+s*(c+d))/(2*(1+s*(a+b))*(1+s*(b+c))^2*M) := by
  let y := i1ScaleAmplitudePoint s a b c d
  let L := a+c*(a+b)*s
  let M := d+b*(c+d)*s
  let K := L-M
  let P := 1+s*(a+b)
  let Q := 1+s*(b+c)
  let R := 1+s*(c+d)
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have hl : 0 < L := by unfold L; positivity
  have hm : 0 < M := by unfold M; positivity
  have hk : K ≠ 0 := sub_ne_zero.mpr hK
  change _ = b*c*s^2/(2*a^2*Q^2*L) ∧ _ = s^2*R/(2*P*Q^2*M)
  have e₀ : i1FourPhotonCross y 12 10 = b*c*s^3*K := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,K,L,M]
    ring
  have e₁ : i1FourPhotonCross y 12 11 = s^2*L*K := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,K,L,M]
    ring
  have e₂ : i1FourPhotonCross y 13 11 = s*P*R*K := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,K,L,M,P,R]
    ring
  have e₃ : i1FourPhotonCross y 13 10 = s^2*M*K := by
    norm_num [i1FourPhotonCross,i1LastAffine,i1ScaleAmplitudePoint,y,K,L,M]
    ring
  have h₁₂ : (i1LastAffine y 12).2 = a*s*Q := by
    norm_num [i1LastAffine,i1ScaleAmplitudePoint,y,Q]
    ring
  have h₁₃ : (i1LastAffine y 13).2 = P*Q := by
    norm_num [i1LastAffine,i1ScaleAmplitudePoint,y,P,Q]
    ring
  unfold i1FourCorrectionDouble
  rw [e₀,e₁,e₂,e₃,h₁₂,h₁₃]
  constructor
  · field_simp [hs.ne',ha.ne',hq.ne',hl.ne',hk]
  · field_simp [hs.ne',hp.ne',hq.ne',hm.ne',hk]

end QED.ThreeLoopE
