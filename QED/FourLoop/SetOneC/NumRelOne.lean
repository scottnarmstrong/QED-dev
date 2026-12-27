/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneC.NumRelBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: relations between the integrands, part one

For `0 < K`, `0 < L`, `K ≠ L` the derivative of the integrand with respect to `K` is a combination
of the integrands with coefficients which depend on `K` only, plus the derivative with respect to
`L` of an explicit certificate. The identity is linear in the inner functions and powers of
`loopJ L`; its coefficients are checked one by one. The file is generated.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num

/-! ### Zero -/

theorem coefZero0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + 3*L + 4)/((K - L)*lam K L)) +
    (-1) * (-1/(2*K)) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefZero1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-(K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) +
    (-1) * (-1/(2*K)) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefZero2 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((3*K + L + 4)/(2*K*(K - L)*lam K L)) +
    (-1) * (-1/(2*K)) * ((L + 3*K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefZero3 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + L + 2)*(3*K + L + 4)/(2*K*(K - L)*lam K L)) +
    (-1) * (-1/(2*K)) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem linZero { aE1 aEE aEN aEF s0 bN1 bNE bNN bNF : ℝ} (e n f : ℝ)
    (h0 : aE1 + (-1) * s0 * bN1 = 0)
    (h1 : aEE + (-1) * s0 * bNE = 0)
    (h2 : aEF + (-1) * s0 * bNF = 0)
    (h3 : aEN + (-1) * s0 * bNN = 0) :
    (aE1 + aEE * e + aEN * n + aEF * f) =
      0 +
      (s0 * ((bN1 + bNE * e + bNN * n + bNF * f) * 1 + n * 0)) := by
  linear_combination h0 + e * h1 + f * h2 + n * h3

theorem algZero {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f : ℝ) :
    (derE K L e n f) =
      0 +
      ((-1/(2*K)) * ((derN L K e n f) * 1 + n * 0)) :=
  linZero e n f (coefZero0 hK hL hKL) (coefZero1 hK hL hKL) (coefZero2 hK hL hKL)
    (coefZero3 hK hL hKL)

/-- The certificate for `intZero`. -/
noncomputable def certZero (K L : ℝ) : ℝ :=
  (-1/(2*K)) * (funN K L)

/-- The combination of integrands for `intZero`. -/
noncomputable def combZero (_K _L : ℝ) : ℝ :=
  0

theorem hasDerivAt_certZero {K L : ℝ} (h : InnerDerivs K L) : HasDerivAt (certZero K)
    ((-1/(2*K)) * ((derN L K (funE K L) (funN K L) (funF K L)) * 1 + funN K L * 0)) L := by
  have h1 :=
    ((mono0 h.LN (pow0 L)).const_mul (-1/(2*K)))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certZero, mul_one]

/-- **The relation for `intZero`.** -/
theorem relZero {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certZero K) L ∧
      HasDerivAt (fun x => intZero x L) (combZero K L + deriv (certZero K) L) K := by
  have hc := hasDerivAt_certZero h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intZero x L) ((derE K L (funE K L) (funN K L) (funF K L))) K :=
    h.KE.sub_const (loopJ L / 2)
  exact hk.congr_deriv (algZero hK hL hKL (funE K L) (funN K L) (funF K L))

/-! ### E -/

theorem coefE0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (-1/(2*K)) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefE1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-(K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (-1/(2*K)) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefE2 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((3*K + L + 4)/(2*K*(K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (-1/(2*K)) * ((L + 3*K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefE3 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + L + 2)*(3*K + L + 4)/(2*K*(K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (-1/(2*K)) * (1 / (L + 4) ^ 2) +
    (-1) * (-1/(2*K)) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1/(2*K)) * (1 / (L + 4) ^ 2) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem linE {L aE1 aEE aEN aEF r0 s0 bN1 bNE bNN bNF : ℝ} (e n f : ℝ)
    (h0 : aE1 * (1 / (L + 4)) + (-1) * s0 * bN1 * (1 / (L + 4)) = 0)
    (h1 : aEE * (1 / (L + 4)) + (-1) * s0 * bNE * (1 / (L + 4)) = 0)
    (h2 : aEF * (1 / (L + 4)) + (-1) * s0 * bNF * (1 / (L + 4)) = 0)
    (h3 : aEN * (1 / (L + 4)) + (-1) * r0 * (1 / (L + 4) ^ 2) + (-1) * s0 * bNN * (1 / (L + 4)) +
    s0 * (1 / (L + 4) ^ 2) = 0) :
    (aE1 + aEE * e + aEN * n + aEF * f) / (L + 4) =
      r0 * (n / (L + 4) ^ 2) +
      (s0 * ((bN1 + bNE * e + bNN * n + bNF * f) * (1 / (L + 4)) + n * (-1 / (L + 4) ^ 2))) := by
  linear_combination h0 + e * h1 + f * h2 + n * h3

theorem algE {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f : ℝ) :
    (derE K L e n f) / (L + 4) =
      (-1/(2*K)) * (n / (L + 4) ^ 2) +
      ((-1/(2*K)) * ((derN L K e n f) * (1 / (L + 4)) + n * (-1 / (L + 4) ^ 2))) :=
  linE e n f (coefE0 hK hL hKL) (coefE1 hK hL hKL) (coefE2 hK hL hKL) (coefE3 hK hL hKL)

/-- The certificate for `intE`. -/
noncomputable def certE (K L : ℝ) : ℝ :=
  (-1/(2*K)) * (funN K L * (1 / (L + 4)))

/-- The combination of integrands for `intE`. -/
noncomputable def combE (K L : ℝ) : ℝ :=
  (-1/(2*K)) * intN2 K L

theorem hasDerivAt_certE {K L : ℝ} (hL : 0 < L) (h : InnerDerivs K L) : HasDerivAt (certE K)
    ((-1/(2*K)) * ((derN L K (funE K L) (funN K L) (funF K L)) * (1 / (L + 4)) +
    funN K L * (-1 / (L + 4) ^ 2))) L := by
  have h1 :=
    ((mono0 h.LN (inv1 hL)).const_mul (-1/(2*K)))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certE]

/-- **The relation for `intE`.** -/
theorem relE {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certE K) L ∧
      HasDerivAt (fun x => intE x L) (combE K L + deriv (certE K) L) K := by
  have hc := hasDerivAt_certE hL h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intE x L) ((derE K L (funE K L) (funN K L) (funF K L)) / (L +
    4)) K :=
    h.KE.div_const ((L + 4))
  exact hk.congr_deriv (algE hK hL hKL (funE K L) (funN K L) (funF K L))

/-! ### N2 -/

theorem coefN20 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2*L*(3*K + L + 4)/((K - L)*lam K L)) * (1 / (L + 4) ^ 2) +
    (-1) * (-24/((K + 4)*(K + 16))) * (1 / (L + 4) ^ 2) +
    (-1) * (-(K - 2)/(K*(K + 4)*(K + 16))) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) +
    (-1) * (-(3*K ^ 2 + 10*K + 16)/(K*(K + 4)*(K + 16))) * (2*K*(3*L + K +
    4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (-2/(K*(K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L +
    (-1) * (6*(K - 2)/((K + 4)*(K + 16))) * ((L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (-24*(K - 2)/((K + 4)*(K + 16))) * ((L + 3*K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (4/(K*(K + 4)*(K + 16))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefN21 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (4/(K*(K + 4)*(K + 16))) * (1 / (L + 4)) +
    (-2/(K*(K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-2/(K*(K + 4)*(K + 16))) =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefN22 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-2*L*(K + L + 2)*(3*K + L + 4)/((K - L)*lam K L)) * (1 / (L + 4) ^ 2) +
    (-1) * (2*(K ^ 2 + 6*K - 4)/(K*(K + 4)*(K + 16))) * (1 / (L + 4)) +
    (-1) * (-(K - 8)/(K*(K + 4)*(K + 16))) * (2*K) * (1 / (L + 4)) +
    (-1) * (-(K - 2)/(K*(K + 4)*(K + 16))) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) +
    (-1) * (-(3*K ^ 2 + 10*K + 16)/(K*(K + 4)*(K + 16))) * (-2*K*(L + K + 2)*(3*L + K +
    4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (6*(K - 2)/((K + 4)*(K + 16))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (-24*(K - 2)/((K + 4)*(K + 16))) * (-(L + K + 2)*(L + 3*K +
    4)/((L - K)*lam L K)) * (1 / (L + 4)) + (-24*(K - 2)/((K + 4)*(K + 16))) * (1 / (L + 4) ^ 2) +
    (-1) * (4/(K*(K + 4)*(K + 16))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-1) * (4/(K*(K + 4)*(K + 16))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefN23 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4) ^ 2) +
    (-(K - 8)/(K*(K + 4)*(K + 16))) * (1 / (L + 4) ^ 2) +
    (-1) * (-(K - 2)/(K*(K + 4)*(K + 16))) * ((L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (-(3*K ^ 2 + 10*K + 16)/(K*(K + 4)*(K + 16))) * ((L + 3*K +
    4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (6*(K - 2)/((K + 4)*(K + 16))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) +
    (-1) * (-24*(K - 2)/((K + 4)*(K + 16))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * (1 / (L +
    4)) + (-1) * (4/(K*(K + 4)*(K + 16))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L = (0 : ℝ) :=
    by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefN24 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4) ^ 2) +
    (-1) * (-2*(K + 10)/((K + 4)*(K + 16))) * (1 / (L + 4) ^ 2) +
    (-1) * (-(K - 8)/(K*(K + 4)*(K + 16))) * (-1) * (1 / (L + 4)) +
    (-1) * (-(K - 2)/(K*(K + 4)*(K + 16))) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (-(3*K ^ 2 + 10*K + 16)/(K*(K + 4)*(K + 16))) * ((L + K + 2)*(L + 3*K +
    4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-(3*K ^ 2 + 10*K + 16)/(K*(K + 4)*(K + 16))) * (1 / (L + 4) ^ 2) +
    (-1) * (6*(K - 2)/((K + 4)*(K + 16))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) +
    (-1) * (-24*(K - 2)/((K + 4)*(K + 16))) * ((L + K + 2)*(3*L + K +
    4)/(2*L*(L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (4/(K*(K + 4)*(K + 16))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem linN2 {L aN1 aNE aNN aNF r0 r1 r2 r3 p0 p1 s0 bFE bFN s1 bN1 bNE bNN bNF s2 s3 s4 bE1 bEE
    bEN bEF s5 s6 : ℝ} (e n f j : ℝ)
    (h0 : aN1 * (1 / (L + 4) ^ 2) + (-1) * r0 * (1 / (L + 4) ^ 2) + (-1) * s1 * bN1 +
    (-1) * s2 * bN1 * (1 / (L + 4)) + (-1) * s3 * p0 * L + (-1) * s4 * bE1 +
    (-1) * s5 * bE1 * (1 / (L + 4)) + (-1) * s6 * bE1 * L = 0)
    (h1 : (-1) * r1 * (1 / (L + 4)) + s3 * p1 * L + (-1) * s3 = 0)
    (h2 : aNE * (1 / (L + 4) ^ 2) + (-1) * r3 * (1 / (L + 4)) + (-1) * s0 * bFE * (1 / (L + 4)) +
    (-1) * s1 * bNE + (-1) * s2 * bNE * (1 / (L + 4)) + (-1) * s4 * bEE +
    (-1) * s5 * bEE * (1 / (L + 4)) + s5 * (1 / (L + 4) ^ 2) + (-1) * s6 * bEE * L + (-1) * s6 = 0)
    (h3 : aNF * (1 / (L + 4) ^ 2) + s0 * (1 / (L + 4) ^ 2) + (-1) * s1 * bNF +
    (-1) * s2 * bNF * (1 / (L + 4)) + (-1) * s4 * bEF + (-1) * s5 * bEF * (1 / (L + 4)) +
    (-1) * s6 * bEF * L = 0)
    (h4 : aNN * (1 / (L + 4) ^ 2) + (-1) * r2 * (1 / (L + 4) ^ 2) +
    (-1) * s0 * bFN * (1 / (L + 4)) + (-1) * s1 * bNN + (-1) * s2 * bNN * (1 / (L + 4)) +
    s2 * (1 / (L + 4) ^ 2) + (-1) * s4 * bEN + (-1) * s5 * bEN * (1 / (L + 4)) +
    (-1) * s6 * bEN * L = 0) :
    (aN1 + aNE * e + aNN * n + aNF * f) / (L + 4) ^ 2 =
      r0 * (1 / (L + 4) ^ 2) + r1 * (j / (L + 4)) + r2 * (n / (L + 4) ^ 2) + r3 * (e / (L + 4)) +
      (s0 * ((bFE * e + bFN * n) * (1 / (L + 4)) + f * (-1 / (L + 4) ^ 2)) +
    s1 * ((bN1 + bNE * e + bNN * n + bNF * f) * 1 + n * 0) +
    s2 * ((bN1 + bNE * e + bNN * n + bNF * f) * (1 / (L + 4)) + n * (-1 / (L + 4) ^ 2)) +
    s3 * (0 * j * L + 1 * (p0 - p1 * j) * L + 1 * j * 1) +
    s4 * ((bE1 + bEE * e + bEN * n + bEF * f) * 1 + e * 0) +
    s5 * ((bE1 + bEE * e + bEN * n + bEF * f) * (1 / (L + 4)) + e * (-1 / (L + 4) ^ 2)) +
    s6 * ((bE1 + bEE * e + bEN * n + bEF * f) * L + e * 1)) := by
  linear_combination h0 + j * h1 + e * h2 + f * h3 + n * h4

theorem algN2 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f j : ℝ) :
    (derN K L e n f) / (L + 4) ^ 2 =
      (-24/((K + 4)*(K + 16))) * (1 / (L + 4) ^ 2) + (4/(K*(K + 4)*(K + 16))) * (j / (L + 4)) +
    (-2*(K + 10)/((K + 4)*(K + 16))) * (n / (L + 4) ^ 2) +
    (2*(K ^ 2 + 6*K - 4)/(K*(K + 4)*(K + 16))) * (e / (L + 4)) +
      ((-(K - 8)/(K*(K + 4)*(K + 16))) * ((derF L K e n) * (1 / (L + 4)) +
    f * (-1 / (L + 4) ^ 2)) + (-(K - 2)/(K*(K + 4)*(K + 16))) * ((derN L K e n f) * 1 + n * 0) +
    (-(3*K ^ 2 + 10*K + 16)/(K*(K + 4)*(K + 16))) * ((derN L K e n f) * (1 / (L + 4)) +
    n * (-1 / (L + 4) ^ 2)) +
    (-2/(K*(K + 4)*(K + 16))) * (0 * j * L + 1 * derJ L j * L + 1 * j * 1) +
    (6*(K - 2)/((K + 4)*(K + 16))) * ((derE L K e n f) * 1 + e * 0) +
    (-24*(K - 2)/((K + 4)*(K + 16))) * ((derE L K e n f) * (1 / (L + 4)) +
    e * (-1 / (L + 4) ^ 2)) + (4/(K*(K + 4)*(K + 16))) * ((derE L K e n f) * L + e * 1)) :=
  linN2 e n f j (coefN20 hK hL hKL) (coefN21 hK hL hKL) (coefN22 hK hL hKL) (coefN23 hK hL hKL)
    (coefN24 hK hL hKL)

/-- The certificate for `intN2`. -/
noncomputable def certN2 (K L : ℝ) : ℝ :=
  (-(K - 8)/(K*(K + 4)*(K + 16))) * (funF K L * (1 / (L + 4))) +
    (-(K - 2)/(K*(K + 4)*(K + 16))) * (funN K L) +
    (-(3*K ^ 2 + 10*K + 16)/(K*(K + 4)*(K + 16))) * (funN K L * (1 / (L + 4))) +
    (-2/(K*(K + 4)*(K + 16))) * (loopJ L * L) + (6*(K - 2)/((K + 4)*(K + 16))) * (funE K L) +
    (-24*(K - 2)/((K + 4)*(K + 16))) * (funE K L * (1 / (L + 4))) +
    (4/(K*(K + 4)*(K + 16))) * (funE K L * L)

/-- The combination of integrands for `intN2`. -/
noncomputable def combN2 (K L : ℝ) : ℝ :=
  (-24/((K + 4)*(K + 16))) * intOne K L + (4/(K*(K + 4)*(K + 16))) * intJ K L +
    (-2*(K + 10)/((K + 4)*(K + 16))) * intN2 K L +
    (2*(K ^ 2 + 6*K - 4)/(K*(K + 4)*(K + 16))) * intE K L

theorem hasDerivAt_certN2 {K L : ℝ} (hL : 0 < L) (h : InnerDerivs K L) : HasDerivAt (certN2 K)
    ((-(K - 8)/(K*(K + 4)*(K + 16))) * ((derF L K (funE K L) (funN K L)) * (1 / (L + 4)) +
    funF K L * (-1 / (L + 4) ^ 2)) +
    (-(K - 2)/(K*(K + 4)*(K + 16))) * ((derN L K (funE K L) (funN K L) (funF K L)) * 1 +
    funN K L * 0) +
    (-(3*K ^ 2 + 10*K +
    16)/(K*(K + 4)*(K + 16))) * ((derN L K (funE K L) (funN K L) (funF K L)) * (1 / (L + 4)) +
    funN K L * (-1 / (L + 4) ^ 2)) +
    (-2/(K*(K + 4)*(K + 16))) * (0 * loopJ L * L + 1 * derJ L (loopJ L) * L + 1 * loopJ L * 1) +
    (6*(K - 2)/((K + 4)*(K + 16))) * ((derE L K (funE K L) (funN K L) (funF K L)) * 1 +
    funE K L * 0) +
    (-24*(K -
    2)/((K + 4)*(K + 16))) * ((derE L K (funE K L) (funN K L) (funF K L)) * (1 / (L + 4)) +
    funE K L * (-1 / (L + 4) ^ 2)) +
    (4/(K*(K + 4)*(K + 16))) * ((derE L K (funE K L) (funN K L) (funF K L)) * L +
    funE K L * 1)) L := by
  have h1 :=
    ((((((((mono0 h.LF (inv1 hL)).const_mul (-(K - 8)/(K*(K + 4)*(K + 16))))).fun_add
    ((mono0 h.LN (pow0 L)).const_mul (-(K - 2)/(K*(K + 4)*(K + 16))))).fun_add
    ((mono0 h.LN (inv1 hL)).const_mul (-(3*K ^ 2 + 10*K + 16)/(K*(K + 4)*(K + 16))))).fun_add
    ((mono1 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul (-2/(K*(K + 4)*(K + 16))))).fun_add
    ((mono0 h.LE (pow0 L)).const_mul (6*(K - 2)/((K + 4)*(K + 16))))).fun_add
    ((mono0 h.LE (inv1 hL)).const_mul (-24*(K - 2)/((K + 4)*(K + 16))))).fun_add
    ((mono0 h.LE (pow1 L)).const_mul (4/(K*(K + 4)*(K + 16))))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certN2, one_mul, mul_one]

/-- **The relation for `intN2`.** -/
theorem relN2 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certN2 K) L ∧
      HasDerivAt (fun x => intN2 x L) (combN2 K L + deriv (certN2 K) L) K := by
  have hc := hasDerivAt_certN2 hL h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intN2 x L) ((derN K L (funE K L) (funN K L) (funF K L)) / (L +
    4) ^ 2) K :=
    h.KN.div_const ((L + 4) ^ 2)
  exact hk.congr_deriv (algN2 hK hL hKL (funE K L) (funN K L) (funF K L) (loopJ L))

/-! ### N1 -/

theorem coefN10 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2*L*(3*K + L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (-1/(3*K)) * (2 / (L * (L + 4))) * L +
    (-1) * (-(K - 8)/(3*K)) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (-1/K) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) +
    (-1) * (2/(3*K)) * ((L + 3*K + 4)/((L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefN11 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (2/(3*K)) * (1 / (L + 4)) + (-1/(3*K)) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * (-1/(3*K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefN12 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-2*L*(K + L + 2)*(3*K + L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (2*(K - 2)/(3*K)) * (1 / (L + 4)) +
    (-1) * (-(K - 8)/(3*K)) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (-1/K) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) +
    (-1) * (2/(3*K)) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L + (-1) * (2/(3*K)) =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefN13 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (-(K - 8)/(3*K)) * ((L + 3*K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (-1/K) * ((L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (2/(3*K)) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefN14 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (-(K - 8)/(3*K)) * (1 / (L + 4) ^ 2) +
    (-1) * (-(K - 8)/(3*K)) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-(K - 8)/(3*K)) * (1 / (L + 4) ^ 2) +
    (-1) * (-1/K) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (2/(3*K)) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem linN1 {L aN1 aNE aNN aNF r0 r1 r2 p0 p1 s0 s1 bN1 bNE bNN bNF s2 s3 bE1 bEE bEN bEF : ℝ}
    (e n f j : ℝ)
    (h0 : aN1 * (1 / (L + 4)) + (-1) * s0 * p0 * L + (-1) * s1 * bN1 * (1 / (L + 4)) +
    (-1) * s2 * bN1 + (-1) * s3 * bE1 * L = 0)
    (h1 : (-1) * r0 * (1 / (L + 4)) + s0 * p1 * L + (-1) * s0 = 0)
    (h2 : aNE * (1 / (L + 4)) + (-1) * r2 * (1 / (L + 4)) + (-1) * s1 * bNE * (1 / (L + 4)) +
    (-1) * s2 * bNE + (-1) * s3 * bEE * L + (-1) * s3 = 0)
    (h3 : aNF * (1 / (L + 4)) + (-1) * s1 * bNF * (1 / (L + 4)) + (-1) * s2 * bNF +
    (-1) * s3 * bEF * L = 0)
    (h4 : aNN * (1 / (L + 4)) + (-1) * r1 * (1 / (L + 4) ^ 2) + (-1) * s1 * bNN * (1 / (L + 4)) +
    s1 * (1 / (L + 4) ^ 2) + (-1) * s2 * bNN + (-1) * s3 * bEN * L = 0) :
    (aN1 + aNE * e + aNN * n + aNF * f) / (L + 4) =
      r0 * (j / (L + 4)) + r1 * (n / (L + 4) ^ 2) + r2 * (e / (L + 4)) +
      (s0 * (0 * j * L + 1 * (p0 - p1 * j) * L + 1 * j * 1) +
    s1 * ((bN1 + bNE * e + bNN * n + bNF * f) * (1 / (L + 4)) + n * (-1 / (L + 4) ^ 2)) +
    s2 * ((bN1 + bNE * e + bNN * n + bNF * f) * 1 + n * 0) +
    s3 * ((bE1 + bEE * e + bEN * n + bEF * f) * L + e * 1)) := by
  linear_combination h0 + j * h1 + e * h2 + f * h3 + n * h4

theorem algN1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f j : ℝ) :
    (derN K L e n f) / (L + 4) =
      (2/(3*K)) * (j / (L + 4)) + (-(K - 8)/(3*K)) * (n / (L + 4) ^ 2) +
    (2*(K - 2)/(3*K)) * (e / (L + 4)) +
      ((-1/(3*K)) * (0 * j * L + 1 * derJ L j * L + 1 * j * 1) +
    (-(K - 8)/(3*K)) * ((derN L K e n f) * (1 / (L + 4)) + n * (-1 / (L + 4) ^ 2)) +
    (-1/K) * ((derN L K e n f) * 1 + n * 0) + (2/(3*K)) * ((derE L K e n f) * L + e * 1)) :=
  linN1 e n f j (coefN10 hK hL hKL) (coefN11 hK hL hKL) (coefN12 hK hL hKL) (coefN13 hK hL hKL)
    (coefN14 hK hL hKL)

/-- The certificate for `intN1`. -/
noncomputable def certN1 (K L : ℝ) : ℝ :=
  (-1/(3*K)) * (loopJ L * L) + (-(K - 8)/(3*K)) * (funN K L * (1 / (L + 4))) +
    (-1/K) * (funN K L) + (2/(3*K)) * (funE K L * L)

/-- The combination of integrands for `intN1`. -/
noncomputable def combN1 (K L : ℝ) : ℝ :=
  (2/(3*K)) * intJ K L + (-(K - 8)/(3*K)) * intN2 K L + (2*(K - 2)/(3*K)) * intE K L

theorem hasDerivAt_certN1 {K L : ℝ} (hL : 0 < L) (h : InnerDerivs K L) : HasDerivAt (certN1 K)
    ((-1/(3*K)) * (0 * loopJ L * L + 1 * derJ L (loopJ L) * L + 1 * loopJ L * 1) +
    (-(K - 8)/(3*K)) * ((derN L K (funE K L) (funN K L) (funF K L)) * (1 / (L + 4)) +
    funN K L * (-1 / (L + 4) ^ 2)) +
    (-1/K) * ((derN L K (funE K L) (funN K L) (funF K L)) * 1 + funN K L * 0) +
    (2/(3*K)) * ((derE L K (funE K L) (funN K L) (funF K L)) * L + funE K L * 1)) L := by
  have h1 :=
    (((((mono1 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul (-1/(3*K)))).fun_add
    ((mono0 h.LN (inv1 hL)).const_mul (-(K - 8)/(3*K)))).fun_add
    ((mono0 h.LN (pow0 L)).const_mul (-1/K))).fun_add
    ((mono0 h.LE (pow1 L)).const_mul (2/(3*K)))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certN1, one_mul, mul_one]

/-- **The relation for `intN1`.** -/
theorem relN1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certN1 K) L ∧
      HasDerivAt (fun x => intN1 x L) (combN1 K L + deriv (certN1 K) L) K := by
  have hc := hasDerivAt_certN1 hL h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intN1 x L) ((derN K L (funE K L) (funN K L) (funF K L)) / (L +
    4)) K :=
    h.KN.div_const ((L + 4))
  exact hk.congr_deriv (algN1 hK hL hKL (funE K L) (funN K L) (funF K L) (loopJ L))

/-! ### NL -/

theorem coefNL0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2*L*(3*K + L + 4)/((K - L)*lam K L)) * (1 / L) +
    (-1) * (-2) * ((L + 3*K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefNL1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-2*L*(K + L + 2)*(3*K + L + 4)/((K - L)*lam K L)) * (1 / L) +
    (-1) * (-2) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefNL2 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + 3*L + 4)/((K - L)*lam K L)) * (1 / L) +
    (-1) * (-2) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefNL3 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (4) * (1 / (L + 4) ^ 2) + (4) * (1 / (L + 4) ^ 2) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefNL4 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) * (1 / L) +
    (-1) * (-2) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem linNL {L aN1 aNE aNN aNF r0 s0 s1 bE1 bEE bEN bEF : ℝ} (e n f jk : ℝ)
    (h0 : aN1 * (1 / L) + (-1) * s1 * bE1 = 0)
    (h1 : aNE * (1 / L) + (-1) * s1 * bEE = 0)
    (h2 : aNF * (1 / L) + (-1) * s1 * bEF = 0)
    (h3 : (-1) * r0 * (1 / (L + 4) ^ 2) + s0 * (1 / (L + 4) ^ 2) = 0)
    (h4 : aNN * (1 / L) + (-1) * s1 * bEN = 0) :
    (aN1 + aNE * e + aNN * n + aNF * f) / L =
      r0 * (jk / (L + 4) ^ 2) +
      (s0 * (0 * (1 / (L + 4)) + jk * (-1 / (L + 4) ^ 2)) +
    s1 * ((bE1 + bEE * e + bEN * n + bEF * f) * 1 + e * 0)) := by
  linear_combination h0 + e * h1 + f * h2 + jk * h3 + n * h4

theorem algNL {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f jk : ℝ) :
    (derN K L e n f) / L =
      (4) * (jk / (L + 4) ^ 2) +
      ((4) * (0 * (1 / (L + 4)) + jk * (-1 / (L + 4) ^ 2)) +
    (-2) * ((derE L K e n f) * 1 + e * 0)) :=
  linNL e n f jk (coefNL0 hK hL hKL) (coefNL1 hK hL hKL) (coefNL2 hK hL hKL) (coefNL3 hK hL hKL)
    (coefNL4 hK hL hKL)

/-- The certificate for `intNL`. -/
noncomputable def certNL (K L : ℝ) : ℝ :=
  (4) * (loopJ K * (1 / (L + 4))) + (-2) * (funE K L)

/-- The combination of integrands for `intNL`. -/
noncomputable def combNL (K L : ℝ) : ℝ :=
  (4) * intK K L

theorem hasDerivAt_certNL {K L : ℝ} (hL : 0 < L) (h : InnerDerivs K L) : HasDerivAt (certNL K)
    ((4) * (0 * (1 / (L + 4)) + loopJ K * (-1 / (L + 4) ^ 2)) +
    (-2) * ((derE L K (funE K L) (funN K L) (funF K L)) * 1 + funE K L * 0)) L := by
  have h1 :=
    (((mono0 (hasDerivAt_const L (loopJ K)) (inv1 hL)).const_mul (4))).fun_add
    ((mono0 h.LE (pow0 L)).const_mul (-2))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certNL, mul_one]

/-- **The relation for `intNL`.** -/
theorem relNL {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certNL K) L ∧
      HasDerivAt (fun x => intNL x L) (combNL K L + deriv (certNL K) L) K := by
  have hc := hasDerivAt_certNL hL h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intNL x L) ((derN K L (funE K L) (funN K L) (funF K L)) / L) K :=
    h.KN.div_const L
  exact hk.congr_deriv (algNL hK hL hKL (funE K L) (funN K L) (funF K L) (loopJ K))

end QED.FourLoop.DressedLoop.Num

end
