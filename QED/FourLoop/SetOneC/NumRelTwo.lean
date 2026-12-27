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
# Group I(c), decimals: relations between the integrands, part two

For `0 < K`, `0 < L`, `K ≠ L` the derivative of the integrand with respect to `K` is a combination
of the integrands with coefficients which depend on `K` only, plus the derivative with respect to
`L` of an explicit certificate. The identity is linear in the inner functions and powers of
`loopJ L`; its coefficients are checked one by one. The file is generated.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num

/-! ### U0 -/

theorem coefU00 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + 3*L + 4)/((K - L)*lam K L)) + (1/2) * (2/(K*(K + 4))) +
    (-1) * (-(3*K + 4)/(K*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-2) * (2/(K*(K + 4))) * (2 / (L * (L + 4))) * L +
    (-1) * (-1/(K*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-2) * (1/(2*K*(K + 4))) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * (3/(2*K*(K + 4))) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefU01 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2) * (2/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L + (-1) * (2/(K*(K + 4))) +
    (2) * (1/(2*K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * (1/(2*K*(K + 4))) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefU02 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (6/(K + 4)) * (1 / (L + 4)) + (-1) * (2/(K*(K + 4))) +
    (-1) * (-(3*K + 4)/(K*(K + 4))) * (2 / (L * (L + 4))) * L +
    (-1) * (-1/(K*(K + 4))) * (2 / (L * (L + 4))) * L ^ 2 = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefU03 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-(K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) + (-1) * (-1/(K + 4)) +
    (-1) * (6/(K + 4)) * (1 / (L + 4)) +
    (-1) * (-(3*K + 4)/(K*(K + 4))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-(3*K + 4)/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-(3*K + 4)/(K*(K + 4))) +
    (-1) * (-1/(K*(K + 4))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-1/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * (-1/(K*(K + 4))) * L +
    (-1) * (3/(2*K*(K + 4))) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) * L = (0 : ℝ) :=
    by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefU04 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((3*K + L + 4)/(2*K*(K - L)*lam K L)) +
    (-1) * (-(3*K + 4)/(K*(K + 4))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-1/(K*(K + 4))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (3/(2*K*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefU05 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (-3/(K*(K + 4))) * (1 / (L + 4)) + (-1) * (3/(2*K*(K + 4))) * (2 / (L * (L + 4))) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefU06 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + L + 2)*(3*K + L + 4)/(2*K*(K - L)*lam K L)) + (-1) * (-3/(K*(K + 4))) * (1 / (L + 4)) +
    (-1) * (-(3*K + 4)/(K*(K + 4))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-1/(K*(K + 4))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (3/(2*K*(K + 4))) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (3/(2*K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L + (-1) * (3/(2*K*(K + 4))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem linU0 {L aE1 aEE aEN aEF r0 r1 r2 r3 r4 r5 p0 p1 s0 bE1 bEE bEN bEF s1 s2 s3 s4 bN1 bNE
    bNN bNF : ℝ} (e n f j : ℝ)
    (h0 : aE1 + (1/2) * r5 + (-1) * s0 * bE1 * L + (-2) * s1 * p0 * L + (-1) * s2 * bE1 * L ^ 2 +
    (-2) * s3 * p0 * L ^ 2 + (-1) * s4 * bN1 * L = 0)
    (h1 : (2) * s1 * p1 * L + (-1) * s1 + (2) * s3 * p1 * L ^ 2 + (-2) * s3 * L = 0)
    (h2 : (-1) * r3 * (1 / (L + 4)) + (-1) * r5 + (-1) * s0 * p0 * L + (-1) * s2 * p0 * L ^ 2 = 0)
    (h3 : aEE + (-1) * r2 + (-1) * r4 * (1 / (L + 4)) + (-1) * s0 * bEE * L + s0 * p1 * L +
    (-1) * s0 + (-1) * s2 * bEE * L ^ 2 + s2 * p1 * L ^ 2 + (-2) * s2 * L + (-1) * s4 * bNE * L =
    0)
    (h4 : aEF + (-1) * s0 * bEF * L + (-1) * s2 * bEF * L ^ 2 + (-1) * s4 * bNF * L = 0)
    (h5 : (-1) * r1 * (1 / (L + 4)) + (-1) * s4 * p0 * L = 0)
    (h6 : aEN + (-1) * r0 * (1 / (L + 4)) + (-1) * s0 * bEN * L + (-1) * s2 * bEN * L ^ 2 +
    (-1) * s4 * bNN * L + s4 * p1 * L + (-1) * s4 = 0) :
    (aE1 + aEE * e + aEN * n + aEF * f) * j =
      r0 * (n * j / (L + 4)) + r1 * (n / (L + 4)) + r2 * (e * j) + r3 * (e / (L + 4)) +
    r4 * (e * j / (L + 4)) + r5 * (e - j / 2) +
      (s0 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L + e * (p0 - p1 * j) * L + e * j * 1) +
    s1 * (0 * j ^ 2 * L + 1 * (2 * j * (p0 - p1 * j)) * L + 1 * j ^ 2 * 1) +
    s2 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L ^ 2 + e * (p0 - p1 * j) * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    s3 * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * (p0 - p1 * j)) * L ^ 2 + 1 * j ^ 2 * (2 * L ^ 1)) +
    s4 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * L + n * (p0 - p1 * j) * L + n * j * 1)) := by
  linear_combination j * h0 + j ^ 2 * h1 + e * h2 + e * j * h3 + f * j * h4 + n * h5 + n * j * h6

theorem algU0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f j : ℝ) :
    (derE K L e n f) * j =
      (-3/(K*(K + 4))) * (n * j / (L + 4)) + (-3/(K*(K + 4))) * (n / (L + 4)) +
    (-1/(K + 4)) * (e * j) + (6/(K + 4)) * (e / (L + 4)) + (6/(K + 4)) * (e * j / (L + 4)) +
    (2/(K*(K + 4))) * (e - j / 2) +
      ((-(3*K + 4)/(K*(K + 4))) * ((derE L K e n f) * j * L + e * derJ L j * L + e * j * 1) +
    (2/(K*(K + 4))) * (0 * j ^ 2 * L + 1 * (2 * j * derJ L j) * L + 1 * j ^ 2 * 1) +
    (-1/(K*(K + 4))) * ((derE L K e n f) * j * L ^ 2 + e * derJ L j * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    (1/(2*K*(K + 4))) * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * derJ L j) * L ^ 2 +
    1 * j ^ 2 * (2 * L ^ 1)) +
    (3/(2*K*(K + 4))) * ((derN L K e n f) * j * L + n * derJ L j * L + n * j * 1)) :=
  linU0 e n f j (coefU00 hK hL hKL) (coefU01 hK hL hKL) (coefU02 hK hL hKL) (coefU03 hK hL hKL)
    (coefU04 hK hL hKL) (coefU05 hK hL hKL) (coefU06 hK hL hKL)

/-- The certificate for `intU0`. -/
noncomputable def certU0 (K L : ℝ) : ℝ :=
  (-(3*K + 4)/(K*(K + 4))) * (funE K L * loopJ L * L) + (2/(K*(K + 4))) * (loopJ L ^ 2 * L) +
    (-1/(K*(K + 4))) * (funE K L * loopJ L * L ^ 2) + (1/(2*K*(K + 4))) * (loopJ L ^ 2 * L ^ 2) +
    (3/(2*K*(K + 4))) * (funN K L * loopJ L * L)

/-- The combination of integrands for `intU0`. -/
noncomputable def combU0 (K L : ℝ) : ℝ :=
  (-3/(K*(K + 4))) * intV1 K L + (-3/(K*(K + 4))) * intN1 K L + (-1/(K + 4)) * intU0 K L +
    (6/(K + 4)) * intE K L + (6/(K + 4)) * intU1 K L + (2/(K*(K + 4))) * intZero K L

theorem hasDerivAt_certU0 {K L : ℝ} (h : InnerDerivs K L) : HasDerivAt (certU0 K)
    ((-(3*K + 4)/(K*(K + 4))) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funE K L * derJ L (loopJ L) * L + funE K L * loopJ L * 1) +
    (2/(K*(K + 4))) * (0 * loopJ L ^ 2 * L + 1 * (2 * loopJ L * derJ L (loopJ L)) * L +
    1 * loopJ L ^ 2 * 1) +
    (-1/(K*(K + 4))) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L ^ 2 +
    funE K L * derJ L (loopJ L) * L ^ 2 + funE K L * loopJ L * (2 * L ^ 1)) +
    (1/(2*K*(K + 4))) * (0 * loopJ L ^ 2 * L ^ 2 + 1 * (2 * loopJ L * derJ L (loopJ L)) * L ^ 2 +
    1 * loopJ L ^ 2 * (2 * L ^ 1)) +
    (3/(2*K*(K + 4))) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funN K L * derJ L (loopJ L) * L + funN K L * loopJ L * 1)) L := by
  have h1 :=
    ((((((mono1 h.LE h.LJ (pow1 L)).const_mul (-(3*K + 4)/(K*(K + 4))))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul (2/(K*(K + 4))))).fun_add
    ((mono1 h.LE h.LJ (pow2 L)).const_mul (-1/(K*(K + 4))))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow2 L)).const_mul (1/(2*K*(K + 4))))).fun_add
    ((mono1 h.LN h.LJ (pow1 L)).const_mul (3/(2*K*(K + 4))))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certU0, one_mul]

/-- **The relation for `intU0`.** -/
theorem relU0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certU0 K) L ∧
      HasDerivAt (fun x => intU0 x L) (combU0 K L + deriv (certU0 K) L) K := by
  have hc := hasDerivAt_certU0 h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intU0 x L)
    ((derE K L (funE K L) (funN K L) (funF K L)) * loopJ L) K :=
    (h.KE.mul_const (loopJ L))
  exact hk.congr_deriv (algU0 hK hL hKL (funE K L) (funN K L) (funF K L) (loopJ L))

/-! ### U1 -/

theorem coefU10 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * ((K - 8)/(K*(K + 4)*(K + 16))) * (1 / (L + 4)) + (1/2) * (12/(K*(K + 4)*(K + 16))) +
    (-1) * (-2*(5*K + 8)/(K*(K + 4)*(K + 16))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-2) * (12/(K*(K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L +
    (-1) * (-6/(K*(K + 4)*(K + 16))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-2) * (3/(K*(K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * (15/(2*K*(K + 4)*(K + 16))) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefU11 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2) * (12/(K*(K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * (12/(K*(K + 4)*(K + 16))) +
    (2) * (3/(K*(K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L ^ 2 +
    (-2) * (3/(K*(K + 4)*(K + 16))) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefU12 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (4*(5*K - 4)/(K*(K + 4)*(K + 16))) * (1 / (L + 4)) + (-1) * (12/(K*(K + 4)*(K + 16))) +
    (-1) * (-2*(5*K + 8)/(K*(K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L +
    (-1) * (-6/(K*(K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L ^ 2 = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefU13 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-(K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (-(K ^ 2 - 30*K + 32)/(K*(K + 4)*(K + 16))) * (1 / (L + 4)) +
    (-1) * (-(7*K - 8)/(K*(K + 4)*(K + 16))) +
    (-1) * (-2*(5*K + 8)/(K*(K + 4)*(K + 16))) * (-(L + K + 2)*(L + 3*K +
    4)/((L - K)*lam L K)) * L +
    (-2*(5*K + 8)/(K*(K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * (-2*(5*K + 8)/(K*(K + 4)*(K + 16))) +
    (-1) * (-6/(K*(K + 4)*(K + 16))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-6/(K*(K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L ^ 2 +
    (-2) * (-6/(K*(K + 4)*(K + 16))) * L +
    (-1) * (15/(2*K*(K + 4)*(K + 16))) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefU14 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((3*K + L + 4)/(2*K*(K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (3/(2*K*(K + 4)*(K + 16))) * (1 / (L + 4)) +
    (-1) * (-2*(5*K + 8)/(K*(K + 4)*(K + 16))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-6/(K*(K + 4)*(K + 16))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (15/(2*K*(K + 4)*(K + 16))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefU15 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (-15/(K*(K + 4)*(K + 16))) * (1 / (L + 4)) +
    (-1) * (15/(2*K*(K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefU16 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + L + 2)*(3*K + L + 4)/(2*K*(K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (3/(2*K*(K + 4)*(K + 16))) +
    (-1) * (3*(K - 12)/(2*K*(K + 4)*(K + 16))) * (1 / (L + 4)) +
    (-1) * (-2*(5*K + 8)/(K*(K + 4)*(K + 16))) * ((L + K + 2)*(3*L + K +
    4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-6/(K*(K + 4)*(K + 16))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (15/(2*K*(K + 4)*(K + 16))) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (15/(2*K*(K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * (15/(2*K*(K + 4)*(K + 16))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem linU1 {L aE1 aEE aEN aEF r0 r1 r2 r3 r4 r5 r6 r7 r8 p0 p1 s0 bE1 bEE bEN bEF s1 s2 s3 s4
    bN1 bNE bNN bNF : ℝ} (e n f j : ℝ)
    (h0 : aE1 * (1 / (L + 4)) + (-1) * r1 * (1 / (L + 4)) + (1/2) * r7 + (-1) * s0 * bE1 * L +
    (-2) * s1 * p0 * L + (-1) * s2 * bE1 * L ^ 2 + (-2) * s3 * p0 * L ^ 2 + (-1) * s4 * bN1 * L =
    0)
    (h1 : (2) * s1 * p1 * L + (-1) * s1 + (2) * s3 * p1 * L ^ 2 + (-2) * s3 * L = 0)
    (h2 : (-1) * r5 * (1 / (L + 4)) + (-1) * r7 + (-1) * s0 * p0 * L + (-1) * s2 * p0 * L ^ 2 = 0)
    (h3 : aEE * (1 / (L + 4)) + (-1) * r3 * (1 / (L + 4)) + (-1) * r4 + (-1) * s0 * bEE * L +
    s0 * p1 * L + (-1) * s0 + (-1) * s2 * bEE * L ^ 2 + s2 * p1 * L ^ 2 + (-2) * s2 * L +
    (-1) * s4 * bNE * L = 0)
    (h4 : aEF * (1 / (L + 4)) + (-1) * r0 * (1 / (L + 4)) + (-1) * s0 * bEF * L +
    (-1) * s2 * bEF * L ^ 2 + (-1) * s4 * bNF * L = 0)
    (h5 : (-1) * r2 * (1 / (L + 4)) + (-1) * s4 * p0 * L = 0)
    (h6 : aEN * (1 / (L + 4)) + (-1) * r6 + (-1) * r8 * (1 / (L + 4)) + (-1) * s0 * bEN * L +
    (-1) * s2 * bEN * L ^ 2 + (-1) * s4 * bNN * L + s4 * p1 * L + (-1) * s4 = 0) :
    (aE1 + aEE * e + aEN * n + aEF * f) * j / (L + 4) =
      r0 * (f * j / (L + 4)) + r1 * (j / (L + 4)) + r2 * (n / (L + 4)) + r3 * (e * j / (L + 4)) +
    r4 * (e * j) + r5 * (e / (L + 4)) + r6 * (n * j) + r7 * (e - j / 2) + r8 * (n * j / (L + 4)) +
      (s0 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L + e * (p0 - p1 * j) * L + e * j * 1) +
    s1 * (0 * j ^ 2 * L + 1 * (2 * j * (p0 - p1 * j)) * L + 1 * j ^ 2 * 1) +
    s2 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L ^ 2 + e * (p0 - p1 * j) * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    s3 * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * (p0 - p1 * j)) * L ^ 2 + 1 * j ^ 2 * (2 * L ^ 1)) +
    s4 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * L + n * (p0 - p1 * j) * L + n * j * 1)) := by
  linear_combination j * h0 + j ^ 2 * h1 + e * h2 + e * j * h3 + f * j * h4 + n * h5 + n * j * h6

theorem algU1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f j : ℝ) :
    (derE K L e n f) * j / (L + 4) =
      (3/(2*K*(K + 4)*(K + 16))) * (f * j / (L + 4)) +
    ((K - 8)/(K*(K + 4)*(K + 16))) * (j / (L + 4)) + (-15/(K*(K + 4)*(K + 16))) * (n / (L + 4)) +
    (-(K ^ 2 - 30*K + 32)/(K*(K + 4)*(K + 16))) * (e * j / (L + 4)) +
    (-(7*K - 8)/(K*(K + 4)*(K + 16))) * (e * j) +
    (4*(5*K - 4)/(K*(K + 4)*(K + 16))) * (e / (L + 4)) + (3/(2*K*(K + 4)*(K + 16))) * (n * j) +
    (12/(K*(K + 4)*(K + 16))) * (e - j / 2) +
    (3*(K - 12)/(2*K*(K + 4)*(K + 16))) * (n * j / (L + 4)) +
      ((-2*(5*K + 8)/(K*(K + 4)*(K + 16))) * ((derE L K e n f) * j * L + e * derJ L j * L +
    e * j * 1) +
    (12/(K*(K + 4)*(K + 16))) * (0 * j ^ 2 * L + 1 * (2 * j * derJ L j) * L + 1 * j ^ 2 * 1) +
    (-6/(K*(K + 4)*(K + 16))) * ((derE L K e n f) * j * L ^ 2 + e * derJ L j * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    (3/(K*(K + 4)*(K + 16))) * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * derJ L j) * L ^ 2 +
    1 * j ^ 2 * (2 * L ^ 1)) +
    (15/(2*K*(K + 4)*(K + 16))) * ((derN L K e n f) * j * L + n * derJ L j * L + n * j * 1)) :=
  linU1 e n f j (coefU10 hK hL hKL) (coefU11 hK hL hKL) (coefU12 hK hL hKL) (coefU13 hK hL hKL)
    (coefU14 hK hL hKL) (coefU15 hK hL hKL) (coefU16 hK hL hKL)

/-- The certificate for `intU1`. -/
noncomputable def certU1 (K L : ℝ) : ℝ :=
  (-2*(5*K + 8)/(K*(K + 4)*(K + 16))) * (funE K L * loopJ L * L) +
    (12/(K*(K + 4)*(K + 16))) * (loopJ L ^ 2 * L) +
    (-6/(K*(K + 4)*(K + 16))) * (funE K L * loopJ L * L ^ 2) +
    (3/(K*(K + 4)*(K + 16))) * (loopJ L ^ 2 * L ^ 2) +
    (15/(2*K*(K + 4)*(K + 16))) * (funN K L * loopJ L * L)

/-- The combination of integrands for `intU1`. -/
noncomputable def combU1 (K L : ℝ) : ℝ :=
  (3/(2*K*(K + 4)*(K + 16))) * intF K L + ((K - 8)/(K*(K + 4)*(K + 16))) * intJ K L +
    (-15/(K*(K + 4)*(K + 16))) * intN1 K L +
    (-(K ^ 2 - 30*K + 32)/(K*(K + 4)*(K + 16))) * intU1 K L +
    (-(7*K - 8)/(K*(K + 4)*(K + 16))) * intU0 K L +
    (4*(5*K - 4)/(K*(K + 4)*(K + 16))) * intE K L + (3/(2*K*(K + 4)*(K + 16))) * intV0 K L +
    (12/(K*(K + 4)*(K + 16))) * intZero K L + (3*(K - 12)/(2*K*(K + 4)*(K + 16))) * intV1 K L

theorem hasDerivAt_certU1 {K L : ℝ} (h : InnerDerivs K L) : HasDerivAt (certU1 K)
    ((-2*(5*K +
    8)/(K*(K + 4)*(K + 16))) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funE K L * derJ L (loopJ L) * L + funE K L * loopJ L * 1) +
    (12/(K*(K + 4)*(K + 16))) * (0 * loopJ L ^ 2 * L + 1 * (2 * loopJ L * derJ L (loopJ L)) * L +
    1 * loopJ L ^ 2 * 1) +
    (-6/(K*(K + 4)*(K + 16))) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L ^ 2 +
    funE K L * derJ L (loopJ L) * L ^ 2 + funE K L * loopJ L * (2 * L ^ 1)) +
    (3/(K*(K + 4)*(K + 16))) * (0 * loopJ L ^ 2 * L ^ 2 +
    1 * (2 * loopJ L * derJ L (loopJ L)) * L ^ 2 + 1 * loopJ L ^ 2 * (2 * L ^ 1)) +
    (15/(2*K*(K + 4)*(K + 16))) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funN K L * derJ L (loopJ L) * L + funN K L * loopJ L * 1)) L := by
  have h1 :=
    ((((((mono1 h.LE h.LJ (pow1 L)).const_mul (-2*(5*K + 8)/(K*(K + 4)*(K + 16))))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul (12/(K*(K + 4)*(K + 16))))).fun_add
    ((mono1 h.LE h.LJ (pow2 L)).const_mul (-6/(K*(K + 4)*(K + 16))))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow2 L)).const_mul (3/(K*(K + 4)*(K + 16))))).fun_add
    ((mono1 h.LN h.LJ (pow1 L)).const_mul (15/(2*K*(K + 4)*(K + 16))))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certU1, one_mul]

/-- **The relation for `intU1`.** -/
theorem relU1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certU1 K) L ∧
      HasDerivAt (fun x => intU1 x L) (combU1 K L + deriv (certU1 K) L) K := by
  have hc := hasDerivAt_certU1 h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intU1 x L)
    ((derE K L (funE K L) (funN K L) (funF K L)) * loopJ L / (L + 4)) K :=
    (h.KE.mul_const (loopJ L)).div_const ((L + 4))
  exact hk.congr_deriv (algU1 hK hL hKL (funE K L) (funN K L) (funF K L) (loopJ L))

/-! ### V0 -/

theorem coefV00 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2*L*(3*K + L + 4)/((K - L)*lam K L)) + (-1) * (-2) * ((L + 3*K + 4)/((L - K)*lam L K)) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefV01 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (4) * (1 / (L + 4)) + (-1) * (-2) * (2 / (L * (L + 4))) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefV02 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-2*L*(K + L + 2)*(3*K + L + 4)/((K - L)*lam K L)) + (-1) * (4) * (1 / (L + 4)) +
    (-1) * (-2) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-2) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-2) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefV03 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + 3*L + 4)/((K - L)*lam K L)) + (-1) * (-2) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefV04 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) +
    (-1) * (-2) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem linV0 {L aN1 aNE aNN aNF r0 r1 p0 p1 s0 bE1 bEE bEN bEF : ℝ} (e n f j : ℝ)
    (h0 : aN1 + (-1) * s0 * bE1 * L = 0)
    (h1 : (-1) * r0 * (1 / (L + 4)) + (-1) * s0 * p0 * L = 0)
    (h2 : aNE + (-1) * r1 * (1 / (L + 4)) + (-1) * s0 * bEE * L + s0 * p1 * L + (-1) * s0 = 0)
    (h3 : aNF + (-1) * s0 * bEF * L = 0)
    (h4 : aNN + (-1) * s0 * bEN * L = 0) :
    (aN1 + aNE * e + aNN * n + aNF * f) * j =
      r0 * (e / (L + 4)) + r1 * (e * j / (L + 4)) +
      (s0 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L + e * (p0 - p1 * j) * L + e * j * 1)) :=
    by
  linear_combination j * h0 + e * h1 + e * j * h2 + f * j * h3 + n * j * h4

theorem algV0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f j : ℝ) :
    (derN K L e n f) * j =
      (4) * (e / (L + 4)) + (4) * (e * j / (L + 4)) +
      ((-2) * ((derE L K e n f) * j * L + e * derJ L j * L + e * j * 1)) :=
  linV0 e n f j (coefV00 hK hL hKL) (coefV01 hK hL hKL) (coefV02 hK hL hKL) (coefV03 hK hL hKL)
    (coefV04 hK hL hKL)

/-- The certificate for `intV0`. -/
noncomputable def certV0 (K L : ℝ) : ℝ :=
  (-2) * (funE K L * loopJ L * L)

/-- The combination of integrands for `intV0`. -/
noncomputable def combV0 (K L : ℝ) : ℝ :=
  (4) * intE K L + (4) * intU1 K L

theorem hasDerivAt_certV0 {K L : ℝ} (h : InnerDerivs K L) : HasDerivAt (certV0 K)
    ((-2) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funE K L * derJ L (loopJ L) * L + funE K L * loopJ L * 1)) L := by
  have h1 :=
    ((mono1 h.LE h.LJ (pow1 L)).const_mul (-2))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certV0]

/-- **The relation for `intV0`.** -/
theorem relV0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certV0 K) L ∧
      HasDerivAt (fun x => intV0 x L) (combV0 K L + deriv (certV0 K) L) K := by
  have hc := hasDerivAt_certV0 h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intV0 x L)
    ((derN K L (funE K L) (funN K L) (funF K L)) * loopJ L) K :=
    (h.KN.mul_const (loopJ L))
  exact hk.congr_deriv (algV0 hK hL hKL (funE K L) (funN K L) (funF K L) (loopJ L))

/-! ### V1 -/

theorem coefV10 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2*L*(3*K + L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (-24/((K + 4)*(K + 16))) * (1 / (L + 4)) + (1/2) * (12/((K + 4)*(K + 16))) +
    (-1) * (-12/(K + 16)) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-2) * (12/((K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L +
    (-1) * (-6/((K + 4)*(K + 16))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-2) * (3/((K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * (8*(K + 1)/(K*(K + 4)*(K + 16))) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefV11 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2) * (12/((K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * (12/((K + 4)*(K + 16))) +
    (2) * (3/((K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L ^ 2 +
    (-2) * (3/((K + 4)*(K + 16))) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefV12 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (24*(K + 2)/((K + 4)*(K + 16))) * (1 / (L + 4)) + (-1) * (12/((K + 4)*(K + 16))) +
    (-1) * (-12/(K + 16)) * (2 / (L * (L + 4))) * L +
    (-1) * (-6/((K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L ^ 2 = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefV13 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-2*L*(K + L + 2)*(3*K + L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * (48*K/((K + 4)*(K + 16))) * (1 / (L + 4)) + (-1) * (-6*(K - 4)/((K + 4)*(K + 16))) +
    (-1) * (-12/(K + 16)) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-12/(K + 16)) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-12/(K + 16)) +
    (-1) * (-6/((K + 4)*(K + 16))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-6/((K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L ^ 2 +
    (-2) * (-6/((K + 4)*(K + 16))) * L +
    (-1) * (8*(K + 1)/(K*(K + 4)*(K + 16))) * (-2*K*(L + K + 2)*(3*L + K +
    4)/((L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefV14 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * ((K - 8)/(K*(K + 4)*(K + 16))) * (1 / (L + 4)) +
    (-1) * (-12/(K + 16)) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-6/((K + 4)*(K + 16))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (8*(K + 1)/(K*(K + 4)*(K + 16))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefV15 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (-16*(K + 1)/(K*(K + 4)*(K + 16))) * (1 / (L + 4)) +
    (-1) * (8*(K + 1)/(K*(K + 4)*(K + 16))) * (2 / (L * (L + 4))) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefV16 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) * (1 / (L + 4)) +
    (-1) * ((K - 8)/(K*(K + 4)*(K + 16))) + (-1) * ((K - 26)/((K + 4)*(K + 16))) * (1 / (L + 4)) +
    (-1) * (-12/(K + 16)) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-6/((K + 4)*(K + 16))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (8*(K + 1)/(K*(K + 4)*(K + 16))) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (8*(K + 1)/(K*(K + 4)*(K + 16))) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * (8*(K + 1)/(K*(K + 4)*(K + 16))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem linV1 {L aN1 aNE aNN aNF r0 r1 r2 r3 r4 r5 r6 r7 r8 p0 p1 s0 bE1 bEE bEN bEF s1 s2 s3 s4
    bN1 bNE bNN bNF : ℝ} (e n f j : ℝ)
    (h0 : aN1 * (1 / (L + 4)) + (-1) * r1 * (1 / (L + 4)) + (1/2) * r7 + (-1) * s0 * bE1 * L +
    (-2) * s1 * p0 * L + (-1) * s2 * bE1 * L ^ 2 + (-2) * s3 * p0 * L ^ 2 + (-1) * s4 * bN1 * L =
    0)
    (h1 : (2) * s1 * p1 * L + (-1) * s1 + (2) * s3 * p1 * L ^ 2 + (-2) * s3 * L = 0)
    (h2 : (-1) * r5 * (1 / (L + 4)) + (-1) * r7 + (-1) * s0 * p0 * L + (-1) * s2 * p0 * L ^ 2 = 0)
    (h3 : aNE * (1 / (L + 4)) + (-1) * r3 * (1 / (L + 4)) + (-1) * r4 + (-1) * s0 * bEE * L +
    s0 * p1 * L + (-1) * s0 + (-1) * s2 * bEE * L ^ 2 + s2 * p1 * L ^ 2 + (-2) * s2 * L +
    (-1) * s4 * bNE * L = 0)
    (h4 : aNF * (1 / (L + 4)) + (-1) * r0 * (1 / (L + 4)) + (-1) * s0 * bEF * L +
    (-1) * s2 * bEF * L ^ 2 + (-1) * s4 * bNF * L = 0)
    (h5 : (-1) * r2 * (1 / (L + 4)) + (-1) * s4 * p0 * L = 0)
    (h6 : aNN * (1 / (L + 4)) + (-1) * r6 + (-1) * r8 * (1 / (L + 4)) + (-1) * s0 * bEN * L +
    (-1) * s2 * bEN * L ^ 2 + (-1) * s4 * bNN * L + s4 * p1 * L + (-1) * s4 = 0) :
    (aN1 + aNE * e + aNN * n + aNF * f) * j / (L + 4) =
      r0 * (f * j / (L + 4)) + r1 * (j / (L + 4)) + r2 * (n / (L + 4)) + r3 * (e * j / (L + 4)) +
    r4 * (e * j) + r5 * (e / (L + 4)) + r6 * (n * j) + r7 * (e - j / 2) + r8 * (n * j / (L + 4)) +
      (s0 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L + e * (p0 - p1 * j) * L + e * j * 1) +
    s1 * (0 * j ^ 2 * L + 1 * (2 * j * (p0 - p1 * j)) * L + 1 * j ^ 2 * 1) +
    s2 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L ^ 2 + e * (p0 - p1 * j) * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    s3 * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * (p0 - p1 * j)) * L ^ 2 + 1 * j ^ 2 * (2 * L ^ 1)) +
    s4 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * L + n * (p0 - p1 * j) * L + n * j * 1)) := by
  linear_combination j * h0 + j ^ 2 * h1 + e * h2 + e * j * h3 + f * j * h4 + n * h5 + n * j * h6

theorem algV1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f j : ℝ) :
    (derN K L e n f) * j / (L + 4) =
      ((K - 8)/(K*(K + 4)*(K + 16))) * (f * j / (L + 4)) +
    (-24/((K + 4)*(K + 16))) * (j / (L + 4)) +
    (-16*(K + 1)/(K*(K + 4)*(K + 16))) * (n / (L + 4)) +
    (48*K/((K + 4)*(K + 16))) * (e * j / (L + 4)) + (-6*(K - 4)/((K + 4)*(K + 16))) * (e * j) +
    (24*(K + 2)/((K + 4)*(K + 16))) * (e / (L + 4)) + ((K - 8)/(K*(K + 4)*(K + 16))) * (n * j) +
    (12/((K + 4)*(K + 16))) * (e - j / 2) + ((K - 26)/((K + 4)*(K + 16))) * (n * j / (L + 4)) +
      ((-12/(K + 16)) * ((derE L K e n f) * j * L + e * derJ L j * L + e * j * 1) +
    (12/((K + 4)*(K + 16))) * (0 * j ^ 2 * L + 1 * (2 * j * derJ L j) * L + 1 * j ^ 2 * 1) +
    (-6/((K + 4)*(K + 16))) * ((derE L K e n f) * j * L ^ 2 + e * derJ L j * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    (3/((K + 4)*(K + 16))) * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * derJ L j) * L ^ 2 +
    1 * j ^ 2 * (2 * L ^ 1)) +
    (8*(K + 1)/(K*(K + 4)*(K + 16))) * ((derN L K e n f) * j * L + n * derJ L j * L +
    n * j * 1)) :=
  linV1 e n f j (coefV10 hK hL hKL) (coefV11 hK hL hKL) (coefV12 hK hL hKL) (coefV13 hK hL hKL)
    (coefV14 hK hL hKL) (coefV15 hK hL hKL) (coefV16 hK hL hKL)

/-- The certificate for `intV1`. -/
noncomputable def certV1 (K L : ℝ) : ℝ :=
  (-12/(K + 16)) * (funE K L * loopJ L * L) + (12/((K + 4)*(K + 16))) * (loopJ L ^ 2 * L) +
    (-6/((K + 4)*(K + 16))) * (funE K L * loopJ L * L ^ 2) +
    (3/((K + 4)*(K + 16))) * (loopJ L ^ 2 * L ^ 2) +
    (8*(K + 1)/(K*(K + 4)*(K + 16))) * (funN K L * loopJ L * L)

/-- The combination of integrands for `intV1`. -/
noncomputable def combV1 (K L : ℝ) : ℝ :=
  ((K - 8)/(K*(K + 4)*(K + 16))) * intF K L + (-24/((K + 4)*(K + 16))) * intJ K L +
    (-16*(K + 1)/(K*(K + 4)*(K + 16))) * intN1 K L + (48*K/((K + 4)*(K + 16))) * intU1 K L +
    (-6*(K - 4)/((K + 4)*(K + 16))) * intU0 K L + (24*(K + 2)/((K + 4)*(K + 16))) * intE K L +
    ((K - 8)/(K*(K + 4)*(K + 16))) * intV0 K L + (12/((K + 4)*(K + 16))) * intZero K L +
    ((K - 26)/((K + 4)*(K + 16))) * intV1 K L

theorem hasDerivAt_certV1 {K L : ℝ} (h : InnerDerivs K L) : HasDerivAt (certV1 K)
    ((-12/(K + 16)) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funE K L * derJ L (loopJ L) * L + funE K L * loopJ L * 1) +
    (12/((K + 4)*(K + 16))) * (0 * loopJ L ^ 2 * L + 1 * (2 * loopJ L * derJ L (loopJ L)) * L +
    1 * loopJ L ^ 2 * 1) +
    (-6/((K + 4)*(K + 16))) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L ^ 2 +
    funE K L * derJ L (loopJ L) * L ^ 2 + funE K L * loopJ L * (2 * L ^ 1)) +
    (3/((K + 4)*(K + 16))) * (0 * loopJ L ^ 2 * L ^ 2 +
    1 * (2 * loopJ L * derJ L (loopJ L)) * L ^ 2 + 1 * loopJ L ^ 2 * (2 * L ^ 1)) +
    (8*(K + 1)/(K*(K + 4)*(K +
    16))) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funN K L * derJ L (loopJ L) * L + funN K L * loopJ L * 1)) L := by
  have h1 :=
    ((((((mono1 h.LE h.LJ (pow1 L)).const_mul (-12/(K + 16)))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul (12/((K + 4)*(K + 16))))).fun_add
    ((mono1 h.LE h.LJ (pow2 L)).const_mul (-6/((K + 4)*(K + 16))))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow2 L)).const_mul (3/((K + 4)*(K + 16))))).fun_add
    ((mono1 h.LN h.LJ (pow1 L)).const_mul (8*(K + 1)/(K*(K + 4)*(K + 16))))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certV1, one_mul]

/-- **The relation for `intV1`.** -/
theorem relV1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certV1 K) L ∧
      HasDerivAt (fun x => intV1 x L) (combV1 K L + deriv (certV1 K) L) K := by
  have hc := hasDerivAt_certV1 h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intV1 x L)
    ((derN K L (funE K L) (funN K L) (funF K L)) * loopJ L / (L + 4)) K :=
    (h.KN.mul_const (loopJ L)).div_const ((L + 4))
  exact hk.congr_deriv (algV1 hK hL hKL (funE K L) (funN K L) (funF K L) (loopJ L))

/-! ### F -/

theorem coefF0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2*L) * (1 / (L + 4)) + (-1) * (-8) * (1 / (L + 4)) + (-1) * (2) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefF1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (1 / (L + 4)) + (-1) * (-1) * (1 / (L + 4)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem linF {L aFE aFN r0 r1 r2 : ℝ} (e n j : ℝ)
    (h0 : aFE * (1 / (L + 4)) + (-1) * r0 * (1 / (L + 4)) + (-1) * r1 = 0)
    (h1 : aFN * (1 / (L + 4)) + (-1) * r2 * (1 / (L + 4)) = 0) :
    (aFE * e + aFN * n) * j / (L + 4) =
      r0 * (e * j / (L + 4)) + r1 * (e * j) + r2 * (n * j / (L + 4)) +
      (0) := by
  linear_combination e * j * h0 + n * j * h1

theorem algF {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n j : ℝ) :
    (derF K L e n) * j / (L + 4) =
      (-8) * (e * j / (L + 4)) + (2) * (e * j) + (-1) * (n * j / (L + 4)) +
      (0) :=
  linF e n j (coefF0 hK hL hKL) (coefF1 hK hL hKL)

/-- The certificate for `intF`. -/
noncomputable def certF (_K _L : ℝ) : ℝ :=
  0

/-- The combination of integrands for `intF`. -/
noncomputable def combF (K L : ℝ) : ℝ :=
  (-8) * intU1 K L + (2) * intU0 K L + (-1) * intV1 K L

theorem hasDerivAt_certF {K L : ℝ} (_h : InnerDerivs K L) : HasDerivAt (certF K)
    (0) L := by
  exact hasDerivAt_const L 0

/-- **The relation for `intF`.** -/
theorem relF {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certF K) L ∧
      HasDerivAt (fun x => intF x L) (combF K L + deriv (certF K) L) K := by
  have hc := hasDerivAt_certF h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intF x L) ((derF K L (funE K L) (funN K L)) * loopJ L / (L +
    4)) K :=
    (h.KF.mul_const (loopJ L)).div_const ((L + 4))
  exact hk.congr_deriv (algF hK hL hKL (funE K L) (funN K L) (loopJ L))

end QED.FourLoop.DressedLoop.Num

end
