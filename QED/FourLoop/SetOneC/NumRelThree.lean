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
# Group I(c), decimals: relations between the integrands, part three

For `0 < K`, `0 < L`, `K ≠ L` the derivative of the integrand with respect to `K` is a combination
of the integrands with coefficients which depend on `K` only, plus the derivative with respect to
`L` of an explicit certificate. The identity is linear in the inner functions and powers of
`loopJ L`; its coefficients are checked one by one. The file is generated.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num

/-! ### QL -/

theorem coefQL0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((5*K - L + 4)/(K*(K + 4)*(K - L)*lam K L)) * L + (1/2) * (-8/(K ^ 2*(K + 4) ^ 2)) +
    (-1) * (-2/(K + 4) ^ 2) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-2) * (2/(K*(K + 4) ^ 2)) * (2 / (L * (L + 4))) * L +
    (-1) * (-1/(K*(K + 4) ^ 2)) * ((L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-2) * (1/(2*K*(K + 4) ^ 2)) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * (2/(K ^ 2*(K + 4))) * (-1/2) +
    (-1) * (3/(2*K*(K + 4) ^ 2)) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * L +
    (-1) * (-1/K) * ((5*L - K + 4)/(L*(L + 4)*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (-4/K) * ((5*L - K + 4)/(L*(L + 4)*(L - K)*lam L K)) * L +
    (-1) * (2/(K ^ 2*(K + 4))) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQL1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2) * (2/(K*(K + 4) ^ 2)) * ((L + 2) / (L * (L + 4))) * L + (-1) * (2/(K*(K + 4) ^ 2)) +
    (2) * (1/(2*K*(K + 4) ^ 2)) * ((L + 2) / (L * (L + 4))) * L ^ 2 +
    (-2) * (1/(2*K*(K + 4) ^ 2)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefQL2 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (4*(K - 2)/(K*(K + 4) ^ 2)) * (1 / (L + 4)) + (-1) * (-8/(K ^ 2*(K + 4) ^ 2)) +
    (-1) * (-2/(K + 4) ^ 2) * (2 / (L * (L + 4))) * L +
    (-1) * (-1/(K*(K + 4) ^ 2)) * (2 / (L * (L + 4))) * L ^ 2 + (-1) * (2/(K ^ 2*(K + 4))) * (1) =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefQL3 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-2*(K + 3*L + 4)*(2*K ^ 2 + 5*K + L + 4)/(K*(K + 4)*(K - L)*(K + L + 4)*lam K L)) * L +
    (-1) * (4*(K - 2)/(K*(K + 4) ^ 2)) * (1 / (L + 4)) + (-1) * (4/(K*(K + 4) ^ 2)) +
    (-1) * (-2/(K + 4) ^ 2) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-2/(K + 4) ^ 2) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-2/(K + 4) ^ 2) +
    (-1) * (-1/(K*(K + 4) ^ 2)) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-1/(K*(K + 4) ^ 2)) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * (-1/(K*(K + 4) ^ 2)) * L +
    (-1) * (3/(2*K*(K + 4) ^ 2)) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) * L +
    (-1) * (-1/K) * (-2*(L + 3*K + 4)*(2*L ^ 2 + 5*L + K +
    4)/(L*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 2 +
    (-1) * (-4/K) * (-2*(L + 3*K + 4)*(2*L ^ 2 + 5*L + K +
    4)/(L*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L +
    (-1) * (2/(K ^ 2*(K + 4))) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQL4 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K ^ 2 + 8*K*L + 8*K - L ^ 2 + 16*L + 16)/(2*K*L*(K + 4)*(K - L)*(K + L + 4)*lam K L)) * L +
    (-1) * (-2/(K + 4) ^ 2) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-1/(K*(K + 4) ^ 2)) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (3/(2*K*(K + 4) ^ 2)) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-1) * (-1/K) * ((L ^ 2 + 8*L*K + 8*L - K ^ 2 + 16*K +
    16)/(2*L*K*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 2 +
    (-1) * (-4/K) * ((L ^ 2 + 8*L*K + 8*L - K ^ 2 + 16*K +
    16)/(2*L*K*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L +
    (-1) * (2/(K ^ 2*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQL5 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (-2*(K - 2)/(K ^ 2*(K + 4) ^ 2)) * (1 / (L + 4)) +
    (-1) * (1/(K ^ 2*(K + 4))) * (1 / L) + (-1) * (2/(K ^ 2*(K + 4))) * (-1/L) +
    (-1) * (3/(2*K*(K + 4) ^ 2)) * (2 / (L * (L + 4))) * L +
    (-1) * (2/(K ^ 2*(K + 4))) * (2 / (L * (L + 4))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefQL6 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K ^ 3 + 8*K ^ 2*L + 4*K ^ 2 - K*L ^ 2 + 10*K*L + 2*L ^ 2 +
    8*L)/(2*K ^ 2*L*(K + 4)*(K - L)*lam K L)) * L +
    (-1) * (-2*(K - 2)/(K ^ 2*(K + 4) ^ 2)) * (1 / (L + 4)) +
    (-1) * (-2/(K + 4) ^ 2) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-1/(K*(K + 4) ^ 2)) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (3/(2*K*(K + 4) ^ 2)) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (3/(2*K*(K + 4) ^ 2)) * ((L + 2) / (L * (L + 4))) * L + (-1) * (3/(2*K*(K + 4) ^ 2)) +
    (-1) * (-1/K) * ((L ^ 3 + 8*L ^ 2*K + 4*L ^ 2 - L*K ^ 2 + 10*L*K + 2*K ^ 2 +
    8*K)/(2*L ^ 2*K*(L + 4)*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (-4/K) * ((L ^ 3 + 8*L ^ 2*K + 4*L ^ 2 - L*K ^ 2 + 10*L*K + 2*K ^ 2 +
    8*K)/(2*L ^ 2*K*(L + 4)*(L - K)*lam L K)) * L +
    (-1) * (2/(K ^ 2*(K + 4))) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) +
    (2/(K ^ 2*(K + 4))) * ((L + 2) / (L * (L + 4))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQL7 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (2/(K ^ 2*(K + 4))) * (K*(K + 4)) + (-1) * (-1/K) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * (-4/K) * (2 / (L * (L + 4))) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefQL8 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-(2*K ^ 2 + K*L + 10*K + 2*L + 8)/(K*(K + 4)*(K + L + 4))) * L +
    (-1) * (-2*(K + 3)/(K*(K + 4))) * L +
    (-1) * (-1/K) * (-(2*L ^ 2 + L*K + 10*L + 2*K + 8)/(L*(L + 4)*(L + K + 4))) * L ^ 2 +
    (-1/K) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * (-1/K) * L +
    (-1) * (-4/K) * (-(2*L ^ 2 + L*K + 10*L + 2*K + 8)/(L*(L + 4)*(L + K + 4))) * L +
    (-4/K) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-4/K) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem linQL {L aQ1 aQE aQN aQF aQQ r0 r1 r2 r3 r4 r5 r6 r7 p0 p1 s0 bE1 bEE bEN bEF s1 s2 s3 s4
    bAJK bAE bAN bAQ s5 bN1 bNE bNN bNF s6 bQ1 bQE bQN bQF bQQ s7 s8 : ℝ} (e n f q a j : ℝ)
    (h0 : aQ1 * L + (1/2) * r6 + (-1) * s0 * bE1 * L + (-2) * s1 * p0 * L +
    (-1) * s2 * bE1 * L ^ 2 + (-2) * s3 * p0 * L ^ 2 + (-1) * s4 * bAJK + (-1) * s5 * bN1 * L +
    (-1) * s6 * bQ1 * L ^ 2 + (-1) * s7 * bQ1 * L + (-1) * s8 * bN1 = 0)
    (h1 : (2) * s1 * p1 * L + (-1) * s1 + (2) * s3 * p1 * L ^ 2 + (-2) * s3 * L = 0)
    (h2 : (-1) * r5 * (1 / (L + 4)) + (-1) * r6 + (-1) * s0 * p0 * L + (-1) * s2 * p0 * L ^ 2 +
    (-1) * s4 * bAE = 0)
    (h3 : aQE * L + (-1) * r2 * (1 / (L + 4)) + (-1) * r4 + (-1) * s0 * bEE * L + s0 * p1 * L +
    (-1) * s0 + (-1) * s2 * bEE * L ^ 2 + s2 * p1 * L ^ 2 + (-2) * s2 * L + (-1) * s5 * bNE * L +
    (-1) * s6 * bQE * L ^ 2 + (-1) * s7 * bQE * L + (-1) * s8 * bNE = 0)
    (h4 : aQF * L + (-1) * s0 * bEF * L + (-1) * s2 * bEF * L ^ 2 + (-1) * s5 * bNF * L +
    (-1) * s6 * bQF * L ^ 2 + (-1) * s7 * bQF * L + (-1) * s8 * bNF = 0)
    (h5 : (-1) * r0 * (1 / (L + 4)) + (-1) * r1 * (1 / L) + (-1) * s4 * bAN + (-1) * s5 * p0 * L +
    (-1) * s8 * p0 = 0)
    (h6 : aQN * L + (-1) * r7 * (1 / (L + 4)) + (-1) * s0 * bEN * L + (-1) * s2 * bEN * L ^ 2 +
    (-1) * s5 * bNN * L + s5 * p1 * L + (-1) * s5 + (-1) * s6 * bQN * L ^ 2 +
    (-1) * s7 * bQN * L + (-1) * s8 * bNN + s8 * p1 = 0)
    (h7 : (-1) * s4 * bAQ + (-1) * s6 * p0 * L ^ 2 + (-1) * s7 * p0 * L = 0)
    (h8 : aQQ * L + (-1) * r3 * L + (-1) * s6 * bQQ * L ^ 2 + s6 * p1 * L ^ 2 + (-2) * s6 * L +
    (-1) * s7 * bQQ * L + s7 * p1 * L + (-1) * s7 = 0) :
    (aQ1 + aQE * e + aQN * n + aQF * f + aQQ * q) * j * L =
      r0 * (n / (L + 4)) + r1 * (n / L) + r2 * (e * j / (L + 4)) + r3 * (q * j * L) +
    r4 * (e * j) + r5 * (e / (L + 4)) + r6 * (e - j / 2) + r7 * (n * j / (L + 4)) +
      (s0 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L + e * (p0 - p1 * j) * L + e * j * 1) +
    s1 * (0 * j ^ 2 * L + 1 * (2 * j * (p0 - p1 * j)) * L + 1 * j ^ 2 * 1) +
    s2 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L ^ 2 + e * (p0 - p1 * j) * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    s3 * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * (p0 - p1 * j)) * L ^ 2 + 1 * j ^ 2 * (2 * L ^ 1)) +
    s4 * ((bAJK * j + bAE * e + bAN * n + bAQ * q) * 1 + a * 0) +
    s5 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * L + n * (p0 - p1 * j) * L + n * j * 1) +
    s6 * ((bQ1 + bQE * e + bQN * n + bQF * f + bQQ * q) * j * L ^ 2 + q * (p0 - p1 * j) * L ^ 2 +
    q * j * (2 * L ^ 1)) +
    s7 * ((bQ1 + bQE * e + bQN * n + bQF * f + bQQ * q) * j * L + q * (p0 - p1 * j) * L +
    q * j * 1) +
    s8 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * 1 + n * (p0 - p1 * j) * 1 + n * j * 0)) := by
  linear_combination j * h0 + j ^ 2 * h1 + e * h2 + e * j * h3 + f * j * h4 + n * h5 +
    n * j * h6 + q * h7 + q * j * h8

theorem algQL {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f q a j : ℝ) :
    (derQ K L e n f q) * j * L =
      (-2*(K - 2)/(K ^ 2*(K + 4) ^ 2)) * (n / (L + 4)) + (1/(K ^ 2*(K + 4))) * (n / L) +
    (4*(K - 2)/(K*(K + 4) ^ 2)) * (e * j / (L + 4)) + (-2*(K + 3)/(K*(K + 4))) * (q * j * L) +
    (4/(K*(K + 4) ^ 2)) * (e * j) + (4*(K - 2)/(K*(K + 4) ^ 2)) * (e / (L + 4)) +
    (-8/(K ^ 2*(K + 4) ^ 2)) * (e - j / 2) + (-2*(K - 2)/(K ^ 2*(K + 4) ^ 2)) * (n * j / (L + 4)) +
      ((-2/(K + 4) ^ 2) * ((derE L K e n f) * j * L + e * derJ L j * L + e * j * 1) +
    (2/(K*(K + 4) ^ 2)) * (0 * j ^ 2 * L + 1 * (2 * j * derJ L j) * L + 1 * j ^ 2 * 1) +
    (-1/(K*(K + 4) ^ 2)) * ((derE L K e n f) * j * L ^ 2 + e * derJ L j * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    (1/(2*K*(K + 4) ^ 2)) * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * derJ L j) * L ^ 2 +
    1 * j ^ 2 * (2 * L ^ 1)) + (2/(K ^ 2*(K + 4))) * ((derA L K e n q j) * 1 + a * 0) +
    (3/(2*K*(K + 4) ^ 2)) * ((derN L K e n f) * j * L + n * derJ L j * L + n * j * 1) +
    (-1/K) * ((derQ L K e n f q) * j * L ^ 2 + q * derJ L j * L ^ 2 + q * j * (2 * L ^ 1)) +
    (-4/K) * ((derQ L K e n f q) * j * L + q * derJ L j * L + q * j * 1) +
    (2/(K ^ 2*(K + 4))) * ((derN L K e n f) * j * 1 + n * derJ L j * 1 + n * j * 0)) :=
  linQL e n f q a j (coefQL0 hK hL hKL) (coefQL1 hK hL hKL) (coefQL2 hK hL hKL)
    (coefQL3 hK hL hKL) (coefQL4 hK hL hKL) (coefQL5 hK hL hKL) (coefQL6 hK hL hKL)
    (coefQL7 hK hL hKL) (coefQL8 hK hL hKL)

/-- The certificate for `intQL`. -/
noncomputable def certQL (K L : ℝ) : ℝ :=
  (-2/(K + 4) ^ 2) * (funE K L * loopJ L * L) + (2/(K*(K + 4) ^ 2)) * (loopJ L ^ 2 * L) +
    (-1/(K*(K + 4) ^ 2)) * (funE K L * loopJ L * L ^ 2) +
    (1/(2*K*(K + 4) ^ 2)) * (loopJ L ^ 2 * L ^ 2) + (2/(K ^ 2*(K + 4))) * (funA K L) +
    (3/(2*K*(K + 4) ^ 2)) * (funN K L * loopJ L * L) + (-1/K) * (funQ K L * loopJ L * L ^ 2) +
    (-4/K) * (funQ K L * loopJ L * L) + (2/(K ^ 2*(K + 4))) * (funN K L * loopJ L)

/-- The combination of integrands for `intQL`. -/
noncomputable def combQL (K L : ℝ) : ℝ :=
  (-2*(K - 2)/(K ^ 2*(K + 4) ^ 2)) * intN1 K L + (1/(K ^ 2*(K + 4))) * intNL K L +
    (4*(K - 2)/(K*(K + 4) ^ 2)) * intU1 K L + (-2*(K + 3)/(K*(K + 4))) * intQL K L +
    (4/(K*(K + 4) ^ 2)) * intU0 K L + (4*(K - 2)/(K*(K + 4) ^ 2)) * intE K L +
    (-8/(K ^ 2*(K + 4) ^ 2)) * intZero K L + (-2*(K - 2)/(K ^ 2*(K + 4) ^ 2)) * intV1 K L

theorem hasDerivAt_certQL {K L : ℝ} (h : InnerDerivs K L) : HasDerivAt (certQL K)
    ((-2/(K + 4) ^ 2) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funE K L * derJ L (loopJ L) * L + funE K L * loopJ L * 1) +
    (2/(K*(K + 4) ^ 2)) * (0 * loopJ L ^ 2 * L + 1 * (2 * loopJ L * derJ L (loopJ L)) * L +
    1 * loopJ L ^ 2 * 1) +
    (-1/(K*(K + 4) ^ 2)) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L ^ 2 +
    funE K L * derJ L (loopJ L) * L ^ 2 + funE K L * loopJ L * (2 * L ^ 1)) +
    (1/(2*K*(K + 4) ^ 2)) * (0 * loopJ L ^ 2 * L ^ 2 +
    1 * (2 * loopJ L * derJ L (loopJ L)) * L ^ 2 + 1 * loopJ L ^ 2 * (2 * L ^ 1)) +
    (2/(K ^ 2*(K + 4))) * ((derA L K (funE K L) (funN K L) (funQ K L) (loopJ L)) * 1 +
    funA K L * 0) +
    (3/(2*K*(K + 4) ^ 2)) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funN K L * derJ L (loopJ L) * L + funN K L * loopJ L * 1) +
    (-1/K) * ((derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L ^ 2 +
    funQ K L * derJ L (loopJ L) * L ^ 2 + funQ K L * loopJ L * (2 * L ^ 1)) +
    (-4/K) * ((derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L +
    funQ K L * derJ L (loopJ L) * L + funQ K L * loopJ L * 1) +
    (2/(K ^ 2*(K + 4))) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * 1 +
    funN K L * derJ L (loopJ L) * 1 + funN K L * loopJ L * 0)) L := by
  have h1 :=
    ((((((((((mono1 h.LE h.LJ (pow1 L)).const_mul (-2/(K + 4) ^ 2))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul (2/(K*(K + 4) ^ 2)))).fun_add
    ((mono1 h.LE h.LJ (pow2 L)).const_mul (-1/(K*(K + 4) ^ 2)))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow2 L)).const_mul (1/(2*K*(K + 4) ^ 2)))).fun_add
    ((mono0 h.LA (pow0 L)).const_mul (2/(K ^ 2*(K + 4))))).fun_add
    ((mono1 h.LN h.LJ (pow1 L)).const_mul (3/(2*K*(K + 4) ^ 2)))).fun_add
    ((mono1 h.LQ h.LJ (pow2 L)).const_mul (-1/K))).fun_add
    ((mono1 h.LQ h.LJ (pow1 L)).const_mul (-4/K))).fun_add
    ((mono1 h.LN h.LJ (pow0 L)).const_mul (2/(K ^ 2*(K + 4))))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certQL, one_mul, mul_one]

/-- **The relation for `intQL`.** -/
theorem relQL {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certQL K) L ∧
      HasDerivAt (fun x => intQL x L) (combQL K L + deriv (certQL K) L) K := by
  have hc := hasDerivAt_certQL h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intQL x L)
    ((derQ K L (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L) K :=
    (h.KQ.mul_const (loopJ L)).mul_const L
  exact hk.congr_deriv
    (algQL hK hL hKL (funE K L) (funN K L) (funF K L) (funQ K L) (funA K L) (loopJ L))

/-! ### X -/

theorem coefX0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((5*K - L + 4)/(K*(K + 4)*(K - L)*lam K L)) * L ^ 2 + (-1/2) * (2 / (K * (K + 4))) +
    (1/2) * (-2*(K - 4)/(K ^ 2*(K + 4))) +
    (-1) * ((K - 4)/(K*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-2) * (-4/(K*(K + 4))) * (2 / (L * (L + 4))) * L +
    (-1) * (2/(K*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-2) * (-1/(K*(K + 4))) * (2 / (L * (L + 4))) * L ^ 2 + (-1) * (-2/K ^ 2) * (-1/2) +
    (-1) * (-5/(2*K*(K + 4))) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * L +
    (-1) * ((K + 4)/K) * ((5*L - K + 4)/(L*(L + 4)*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (4*(K + 4)/K) * ((5*L - K + 4)/(L*(L + 4)*(L - K)*lam L K)) * L +
    (-1) * (-2/K ^ 2) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefX1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2) * (-4/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-4/(K*(K + 4))) +
    (2) * (-1/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * (-1/(K*(K + 4))) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefX2 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (-2*(K - 12)/(K*(K + 4))) * (1 / (L + 4)) + (-1) * (-2*(K - 4)/(K ^ 2*(K + 4))) +
    (-1) * ((K - 4)/(K*(K + 4))) * (2 / (L * (L + 4))) * L +
    (-1) * (2/(K*(K + 4))) * (2 / (L * (L + 4))) * L ^ 2 + (-1) * (-2/K ^ 2) * (1) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefX3 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-2*(K + 3*L + 4)*(2*K ^ 2 + 5*K + L + 4)/(K*(K + 4)*(K - L)*(K + L + 4)*lam K L)) * L ^ 2 +
    (-1) * (-2*(K - 12)/(K*(K + 4))) * (1 / (L + 4)) + (-1) * (-6/(K*(K + 4))) +
    (-1) * ((K - 4)/(K*(K + 4))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    ((K - 4)/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L + (-1) * ((K - 4)/(K*(K + 4))) +
    (-1) * (2/(K*(K + 4))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (2/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * (2/(K*(K + 4))) * L +
    (-1) * (-5/(2*K*(K + 4))) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) * L +
    (-1) * ((K + 4)/K) * (-2*(L + 3*K + 4)*(2*L ^ 2 + 5*L + K +
    4)/(L*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 2 +
    (-1) * (4*(K + 4)/K) * (-2*(L + 3*K + 4)*(2*L ^ 2 + 5*L + K +
    4)/(L*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L +
    (-1) * (-2/K ^ 2) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefX4 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K ^ 2 + 8*K*L + 8*K - L ^ 2 + 16*L +
    16)/(2*K*L*(K + 4)*(K - L)*(K + L + 4)*lam K L)) * L ^ 2 +
    (-1) * ((K - 4)/(K*(K + 4))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (2/(K*(K + 4))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (-5/(2*K*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-1) * ((K + 4)/K) * ((L ^ 2 + 8*L*K + 8*L - K ^ 2 + 16*K +
    16)/(2*L*K*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 2 +
    (-1) * (4*(K + 4)/K) * ((L ^ 2 + 8*L*K + 8*L - K ^ 2 + 16*K +
    16)/(2*L*K*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L +
    (-1) * (-2/K ^ 2) * ((L + 3*K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefX5 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (1/2) * ((K + 2) / (K * (K + 4))) + (1/2) * (-(K + 2)/(K*(K + 4))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefX6 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (4*(K - 1)/(K ^ 2*(K + 4))) * (1 / (L + 4)) + (-1) * (-1/K ^ 2) * (1 / L) +
    (-1) * (-2/K ^ 2) * (-1/L) + (-1) * (-5/(2*K*(K + 4))) * (2 / (L * (L + 4))) * L +
    (-1) * (-2/K ^ 2) * (2 / (L * (L + 4))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefX7 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K ^ 3 + 8*K ^ 2*L + 4*K ^ 2 - K*L ^ 2 + 10*K*L + 2*L ^ 2 +
    8*L)/(2*K ^ 2*L*(K + 4)*(K - L)*lam K L)) * L ^ 2 + (-1) * (-1/(K ^ 2*(K + 4))) +
    (-1) * (4*(K - 1)/(K ^ 2*(K + 4))) * (1 / (L + 4)) +
    (-1) * ((K - 4)/(K*(K + 4))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (2/(K*(K + 4))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (-5/(2*K*(K + 4))) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-5/(2*K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-5/(2*K*(K + 4))) +
    (-1) * ((K + 4)/K) * ((L ^ 3 + 8*L ^ 2*K + 4*L ^ 2 - L*K ^ 2 + 10*L*K + 2*K ^ 2 +
    8*K)/(2*L ^ 2*K*(L + 4)*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (4*(K + 4)/K) * ((L ^ 3 + 8*L ^ 2*K + 4*L ^ 2 - L*K ^ 2 + 10*L*K + 2*K ^ 2 +
    8*K)/(2*L ^ 2*K*(L + 4)*(L - K)*lam L K)) * L +
    (-1) * (-2/K ^ 2) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) +
    (-2/K ^ 2) * ((L + 2) / (L * (L + 4))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefX8 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (-2/K ^ 2) * (K*(K + 4)) + (-1) * ((K + 4)/K) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * (4*(K + 4)/K) * (2 / (L * (L + 4))) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefX9 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-(2*K ^ 2 + K*L + 10*K + 2*L + 8)/(K*(K + 4)*(K + L + 4))) * L ^ 2 +
    (-1) * (-(K + 2)/(K*(K + 4))) * L ^ 2 + (-1) * (4/K) * L +
    (-1) * ((K + 4)/K) * (-(2*L ^ 2 + L*K + 10*L + 2*K + 8)/(L*(L + 4)*(L + K + 4))) * L ^ 2 +
    ((K + 4)/K) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * ((K + 4)/K) * L +
    (-1) * (4*(K + 4)/K) * (-(2*L ^ 2 + L*K + 10*L + 2*K + 8)/(L*(L + 4)*(L + K + 4))) * L +
    (4*(K + 4)/K) * ((L + 2) / (L * (L + 4))) * L + (-1) * (4*(K + 4)/K) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem linX {L aQ1 aQE aQN aQF aQQ u0 u1 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 p0 p1 s0 bE1 bEE bEN bEF
    s1 s2 s3 s4 bAJK bAE bAN bAQ s5 bN1 bNE bNN bNF s6 bQ1 bQE bQN bQF bQQ s7 s8 : ℝ}
    (e n f q a j jk : ℝ)
    (h0 : aQ1 * L ^ 2 + (-1/2) * u0 + (1/2) * r8 + (-1) * s0 * bE1 * L + (-2) * s1 * p0 * L +
    (-1) * s2 * bE1 * L ^ 2 + (-2) * s3 * p0 * L ^ 2 + (-1) * s4 * bAJK + (-1) * s5 * bN1 * L +
    (-1) * s6 * bQ1 * L ^ 2 + (-1) * s7 * bQ1 * L + (-1) * s8 * bN1 = 0)
    (h1 : (2) * s1 * p1 * L + (-1) * s1 + (2) * s3 * p1 * L ^ 2 + (-2) * s3 * L = 0)
    (h2 : (-1) * r6 * (1 / (L + 4)) + (-1) * r8 + (-1) * s0 * p0 * L + (-1) * s2 * p0 * L ^ 2 +
    (-1) * s4 * bAE = 0)
    (h3 : aQE * L ^ 2 + (-1) * r3 * (1 / (L + 4)) + (-1) * r5 + (-1) * s0 * bEE * L +
    s0 * p1 * L + (-1) * s0 + (-1) * s2 * bEE * L ^ 2 + s2 * p1 * L ^ 2 + (-2) * s2 * L +
    (-1) * s5 * bNE * L + (-1) * s6 * bQE * L ^ 2 + (-1) * s7 * bQE * L + (-1) * s8 * bNE = 0)
    (h4 : aQF * L ^ 2 + (-1) * s0 * bEF * L + (-1) * s2 * bEF * L ^ 2 + (-1) * s5 * bNF * L +
    (-1) * s6 * bQF * L ^ 2 + (-1) * s7 * bQF * L + (-1) * s8 * bNF = 0)
    (h5 : (1/2) * u1 + (1/2) * r1 = 0)
    (h6 : (-1) * r0 * (1 / (L + 4)) + (-1) * r2 * (1 / L) + (-1) * s4 * bAN + (-1) * s5 * p0 * L +
    (-1) * s8 * p0 = 0)
    (h7 : aQN * L ^ 2 + (-1) * r7 + (-1) * r9 * (1 / (L + 4)) + (-1) * s0 * bEN * L +
    (-1) * s2 * bEN * L ^ 2 + (-1) * s5 * bNN * L + s5 * p1 * L + (-1) * s5 +
    (-1) * s6 * bQN * L ^ 2 + (-1) * s7 * bQN * L + (-1) * s8 * bNN + s8 * p1 = 0)
    (h8 : (-1) * s4 * bAQ + (-1) * s6 * p0 * L ^ 2 + (-1) * s7 * p0 * L = 0)
    (h9 : aQQ * L ^ 2 + (-1) * r1 * L ^ 2 + (-1) * r4 * L + (-1) * s6 * bQQ * L ^ 2 +
    s6 * p1 * L ^ 2 + (-2) * s6 * L + (-1) * s7 * bQQ * L + s7 * p1 * L + (-1) * s7 = 0) :
    ((aQ1 + aQE * e + aQN * n + aQF * f + aQQ * q) * L ^ 2 - (u0 - u1 * jk) / 2) * j =
      r0 * (n / (L + 4)) + r1 * ((q * L ^ 2 - jk / 2) * j) + r2 * (n / L) +
    r3 * (e * j / (L + 4)) + r4 * (q * j * L) + r5 * (e * j) + r6 * (e / (L + 4)) + r7 * (n * j) +
    r8 * (e - j / 2) + r9 * (n * j / (L + 4)) +
      (s0 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L + e * (p0 - p1 * j) * L + e * j * 1) +
    s1 * (0 * j ^ 2 * L + 1 * (2 * j * (p0 - p1 * j)) * L + 1 * j ^ 2 * 1) +
    s2 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L ^ 2 + e * (p0 - p1 * j) * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    s3 * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * (p0 - p1 * j)) * L ^ 2 + 1 * j ^ 2 * (2 * L ^ 1)) +
    s4 * ((bAJK * j + bAE * e + bAN * n + bAQ * q) * 1 + a * 0) +
    s5 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * L + n * (p0 - p1 * j) * L + n * j * 1) +
    s6 * ((bQ1 + bQE * e + bQN * n + bQF * f + bQQ * q) * j * L ^ 2 + q * (p0 - p1 * j) * L ^ 2 +
    q * j * (2 * L ^ 1)) +
    s7 * ((bQ1 + bQE * e + bQN * n + bQF * f + bQQ * q) * j * L + q * (p0 - p1 * j) * L +
    q * j * 1) +
    s8 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * 1 + n * (p0 - p1 * j) * 1 + n * j * 0)) := by
  linear_combination j * h0 + j ^ 2 * h1 + e * h2 + e * j * h3 + f * j * h4 + jk * j * h5 +
    n * h6 + n * j * h7 + q * h8 + q * j * h9

theorem algX {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f q a j jk : ℝ) :
    ((derQ K L e n f q) * L ^ 2 - derJ K jk / 2) * j =
      (4*(K - 1)/(K ^ 2*(K + 4))) * (n / (L + 4)) +
    (-(K + 2)/(K*(K + 4))) * ((q * L ^ 2 - jk / 2) * j) + (-1/K ^ 2) * (n / L) +
    (-2*(K - 12)/(K*(K + 4))) * (e * j / (L + 4)) + (4/K) * (q * j * L) +
    (-6/(K*(K + 4))) * (e * j) + (-2*(K - 12)/(K*(K + 4))) * (e / (L + 4)) +
    (-1/(K ^ 2*(K + 4))) * (n * j) + (-2*(K - 4)/(K ^ 2*(K + 4))) * (e - j / 2) +
    (4*(K - 1)/(K ^ 2*(K + 4))) * (n * j / (L + 4)) +
      (((K - 4)/(K*(K + 4))) * ((derE L K e n f) * j * L + e * derJ L j * L + e * j * 1) +
    (-4/(K*(K + 4))) * (0 * j ^ 2 * L + 1 * (2 * j * derJ L j) * L + 1 * j ^ 2 * 1) +
    (2/(K*(K + 4))) * ((derE L K e n f) * j * L ^ 2 + e * derJ L j * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    (-1/(K*(K + 4))) * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * derJ L j) * L ^ 2 +
    1 * j ^ 2 * (2 * L ^ 1)) + (-2/K ^ 2) * ((derA L K e n q j) * 1 + a * 0) +
    (-5/(2*K*(K + 4))) * ((derN L K e n f) * j * L + n * derJ L j * L + n * j * 1) +
    ((K + 4)/K) * ((derQ L K e n f q) * j * L ^ 2 + q * derJ L j * L ^ 2 + q * j * (2 * L ^ 1)) +
    (4*(K + 4)/K) * ((derQ L K e n f q) * j * L + q * derJ L j * L + q * j * 1) +
    (-2/K ^ 2) * ((derN L K e n f) * j * 1 + n * derJ L j * 1 + n * j * 0)) :=
  linX e n f q a j jk (coefX0 hK hL hKL) (coefX1 hK hL hKL) (coefX2 hK hL hKL) (coefX3 hK hL hKL)
    (coefX4 hK hL hKL) (coefX5 hK hL hKL) (coefX6 hK hL hKL) (coefX7 hK hL hKL) (coefX8 hK hL hKL)
    (coefX9 hK hL hKL)

/-- The certificate for `intX`. -/
noncomputable def certX (K L : ℝ) : ℝ :=
  ((K - 4)/(K*(K + 4))) * (funE K L * loopJ L * L) + (-4/(K*(K + 4))) * (loopJ L ^ 2 * L) +
    (2/(K*(K + 4))) * (funE K L * loopJ L * L ^ 2) + (-1/(K*(K + 4))) * (loopJ L ^ 2 * L ^ 2) +
    (-2/K ^ 2) * (funA K L) + (-5/(2*K*(K + 4))) * (funN K L * loopJ L * L) +
    ((K + 4)/K) * (funQ K L * loopJ L * L ^ 2) + (4*(K + 4)/K) * (funQ K L * loopJ L * L) +
    (-2/K ^ 2) * (funN K L * loopJ L)

/-- The combination of integrands for `intX`. -/
noncomputable def combX (K L : ℝ) : ℝ :=
  (4*(K - 1)/(K ^ 2*(K + 4))) * intN1 K L + (-(K + 2)/(K*(K + 4))) * intX K L +
    (-1/K ^ 2) * intNL K L + (-2*(K - 12)/(K*(K + 4))) * intU1 K L + (4/K) * intQL K L +
    (-6/(K*(K + 4))) * intU0 K L + (-2*(K - 12)/(K*(K + 4))) * intE K L +
    (-1/(K ^ 2*(K + 4))) * intV0 K L + (-2*(K - 4)/(K ^ 2*(K + 4))) * intZero K L +
    (4*(K - 1)/(K ^ 2*(K + 4))) * intV1 K L

theorem hasDerivAt_certX {K L : ℝ} (h : InnerDerivs K L) : HasDerivAt (certX K)
    (((K - 4)/(K*(K + 4))) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funE K L * derJ L (loopJ L) * L + funE K L * loopJ L * 1) +
    (-4/(K*(K + 4))) * (0 * loopJ L ^ 2 * L + 1 * (2 * loopJ L * derJ L (loopJ L)) * L +
    1 * loopJ L ^ 2 * 1) +
    (2/(K*(K + 4))) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L ^ 2 +
    funE K L * derJ L (loopJ L) * L ^ 2 + funE K L * loopJ L * (2 * L ^ 1)) +
    (-1/(K*(K + 4))) * (0 * loopJ L ^ 2 * L ^ 2 + 1 * (2 * loopJ L * derJ L (loopJ L)) * L ^ 2 +
    1 * loopJ L ^ 2 * (2 * L ^ 1)) +
    (-2/K ^ 2) * ((derA L K (funE K L) (funN K L) (funQ K L) (loopJ L)) * 1 + funA K L * 0) +
    (-5/(2*K*(K + 4))) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funN K L * derJ L (loopJ L) * L + funN K L * loopJ L * 1) +
    ((K + 4)/K) * ((derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L ^ 2 +
    funQ K L * derJ L (loopJ L) * L ^ 2 + funQ K L * loopJ L * (2 * L ^ 1)) +
    (4*(K + 4)/K) * ((derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L +
    funQ K L * derJ L (loopJ L) * L + funQ K L * loopJ L * 1) +
    (-2/K ^ 2) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * 1 +
    funN K L * derJ L (loopJ L) * 1 + funN K L * loopJ L * 0)) L := by
  have h1 :=
    ((((((((((mono1 h.LE h.LJ (pow1 L)).const_mul ((K - 4)/(K*(K + 4))))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul (-4/(K*(K + 4))))).fun_add
    ((mono1 h.LE h.LJ (pow2 L)).const_mul (2/(K*(K + 4))))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow2 L)).const_mul (-1/(K*(K + 4))))).fun_add
    ((mono0 h.LA (pow0 L)).const_mul (-2/K ^ 2))).fun_add
    ((mono1 h.LN h.LJ (pow1 L)).const_mul (-5/(2*K*(K + 4))))).fun_add
    ((mono1 h.LQ h.LJ (pow2 L)).const_mul ((K + 4)/K))).fun_add
    ((mono1 h.LQ h.LJ (pow1 L)).const_mul (4*(K + 4)/K))).fun_add
    ((mono1 h.LN h.LJ (pow0 L)).const_mul (-2/K ^ 2))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certX, one_mul, mul_one]

/-- **The relation for `intX`.** -/
theorem relX {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certX K) L ∧
      HasDerivAt (fun x => intX x L) (combX K L + deriv (certX K) L) K := by
  have hc := hasDerivAt_certX h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intX x L)
    (((derQ K L (funE K L) (funN K L) (funF K L) (funQ K L)) * L ^ 2 -
    derJ K (loopJ K) / 2) * loopJ L) K :=
    ((h.KQ.mul_const (L ^ 2)).sub (h.KJ.div_const 2)).mul_const (loopJ L)
  exact hk.congr_deriv
    (algX hK hL hKL (funE K L) (funN K L) (funF K L) (funQ K L) (funA K L) (loopJ L) (loopJ K))

/-! ### B0 -/

theorem coefB00 {K L : ℝ} (_hK : 0 < K) (_hL : 0 < L) (_hKL : K ≠ L) :
    (1) + (-1) * (1) = (0 : ℝ) := by
  ring

theorem coefB01 {K L : ℝ} (_hK : 0 < K) (_hL : 0 < L) (_hKL : K ≠ L) :
    (-1/2) + (1/2) * (1) = (0 : ℝ) := by
  ring

theorem coefB02 {K L : ℝ} (_hK : 0 < K) (_hL : 0 < L) (_hKL : K ≠ L) :
    (-1/K) + (-1) * (-1/K) = (0 : ℝ) := by
  ring

theorem coefB03 {K L : ℝ} (_hK : 0 < K) (_hL : 0 < L) (_hKL : K ≠ L) :
    (L*(L + 4)) + (-1) * (1) * L ^ 2 + (-1) * (4) * L = (0 : ℝ) := by
  ring

theorem linB0 {L aAJK aAE aAN aAQ r0 r1 r2 r3 : ℝ} (e n q j jk : ℝ)
    (h0 : aAE + (-1) * r3 = 0)
    (h1 : aAJK + (1/2) * r1 = 0)
    (h2 : aAN + (-1) * r0 = 0)
    (h3 : aAQ + (-1) * r1 * L ^ 2 + (-1) * r2 * L = 0) :
    (aAJK * jk + aAE * e + aAN * n + aAQ * q) * j =
      r0 * (n * j) + r1 * ((q * L ^ 2 - jk / 2) * j) + r2 * (q * j * L) + r3 * (e * j) +
      (0) := by
  linear_combination e * j * h0 + jk * j * h1 + n * j * h2 + q * j * h3

theorem algB0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n q j jk : ℝ) :
    (derA K L e n q jk) * j =
      (-1/K) * (n * j) + (1) * ((q * L ^ 2 - jk / 2) * j) + (4) * (q * j * L) + (1) * (e * j) +
      (0) :=
  linB0 e n q j jk (coefB00 hK hL hKL) (coefB01 hK hL hKL) (coefB02 hK hL hKL) (coefB03 hK hL hKL)

/-- The certificate for `intB0`. -/
noncomputable def certB0 (_K _L : ℝ) : ℝ :=
  0

/-- The combination of integrands for `intB0`. -/
noncomputable def combB0 (K L : ℝ) : ℝ :=
  (-1/K) * intV0 K L + (1) * intX K L + (4) * intQL K L + (1) * intU0 K L

theorem hasDerivAt_certB0 {K L : ℝ} (_h : InnerDerivs K L) : HasDerivAt (certB0 K)
    (0) L := by
  exact hasDerivAt_const L 0

/-- **The relation for `intB0`.** -/
theorem relB0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certB0 K) L ∧
      HasDerivAt (fun x => intB0 x L) (combB0 K L + deriv (certB0 K) L) K := by
  have hc := hasDerivAt_certB0 h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intB0 x L)
    ((derA K L (funE K L) (funN K L) (funQ K L) (loopJ K)) * loopJ L) K :=
    (h.KA.mul_const (loopJ L))
  exact hk.congr_deriv (algB0 hK hL hKL (funE K L) (funN K L) (funQ K L) (loopJ L) (loopJ K))

/-! ### S -/

theorem coefS0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (1/2) * (4/(K*(K + 4))) +
    (-1) * ((K - 4)/(2*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-2) * (-1/(K + 4)) * (2 / (L * (L + 4))) * L +
    (-1) * (1/(2*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-2) * (-1/(4*(K + 4))) * (2 / (L * (L + 4))) * L ^ 2 + (-1) * (-1/K) * (-1/2) +
    (-1) * (-(K + 1)/(K*(K + 4))) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * L +
    (-1) * ((K + 8)/2) * ((5*L - K + 4)/(L*(L + 4)*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (2*(K + 4)) * ((5*L - K + 4)/(L*(L + 4)*(L - K)*lam L K)) * L +
    (-1) * (-1/K) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) +
    (-1) * (1/2) * ((5*L - K + 4)/(L*(L + 4)*(L - K)*lam L K)) * L ^ 3 = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefS1 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2) * (-1/(K + 4)) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-1/(K + 4)) +
    (2) * (-1/(4*(K + 4))) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * (-1/(4*(K + 4))) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefS2 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (1) * (1 / (L + 4)) + (-1) * (12/(K + 4)) * (1 / (L + 4)) + (-1) * (4/(K*(K + 4))) +
    (-1) * ((K - 4)/(2*(K + 4))) * (2 / (L * (L + 4))) * L +
    (-1) * (1/(2*(K + 4))) * (2 / (L * (L + 4))) * L ^ 2 + (-1) * (-1/K) * (1) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefS3 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (1) * (1 / (L + 4)) + (-1) * (12/(K + 4)) * (1 / (L + 4)) + (-1) * (-2/(K + 4)) +
    (-1) * ((K - 4)/(2*(K + 4))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    ((K - 4)/(2*(K + 4))) * ((L + 2) / (L * (L + 4))) * L + (-1) * ((K - 4)/(2*(K + 4))) +
    (-1) * (1/(2*(K + 4))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (1/(2*(K + 4))) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * (1/(2*(K + 4))) * L +
    (-1) * (-(K + 1)/(K*(K + 4))) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) * L +
    (-1) * ((K + 8)/2) * (-2*(L + 3*K + 4)*(2*L ^ 2 + 5*L + K +
    4)/(L*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 2 +
    (-1) * (2*(K + 4)) * (-2*(L + 3*K + 4)*(2*L ^ 2 + 5*L + K +
    4)/(L*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L +
    (-1) * (-1/K) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) +
    (-1) * (1/2) * (-2*(L + 3*K + 4)*(2*L ^ 2 + 5*L + K +
    4)/(L*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 3 = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefS4 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * ((K - 4)/(2*(K + 4))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (1/(2*(K + 4))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (-(K + 1)/(K*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-1) * ((K + 8)/2) * ((L ^ 2 + 8*L*K + 8*L - K ^ 2 + 16*K +
    16)/(2*L*K*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 2 +
    (-1) * (2*(K + 4)) * ((L ^ 2 + 8*L*K + 8*L - K ^ 2 + 16*K +
    16)/(2*L*K*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L +
    (-1) * (-1/K) * ((L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (1/2) * ((L ^ 2 + 8*L*K + 8*L - K ^ 2 + 16*K +
    16)/(2*L*K*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 3 = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefS5 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1/2) * (1 / (L + 4)) + (-1) * (-1/4) * (2 / (L * (L + 4))) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefS6 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1/2) * (1 / (L + 4)) + (-1/4) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-1/4) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefS7 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1/K) * (1 / (L + 4)) + (-1) * ((K - 8)/(2*K*(K + 4))) * (1 / (L + 4)) +
    (-1) * (-1/(2*K)) * (1 / L) + (-1) * (-1/K) * (-1/L) +
    (-1) * (-(K + 1)/(K*(K + 4))) * (2 / (L * (L + 4))) * L +
    (-1) * (-1/K) * (2 / (L * (L + 4))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefS8 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1/K) * (1 / (L + 4)) + (-1) * ((K - 8)/(2*K*(K + 4))) * (1 / (L + 4)) +
    (-1) * ((K - 4)/(2*(K + 4))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (1/(2*(K + 4))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (-(K + 1)/(K*(K + 4))) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-(K + 1)/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L + (-1) * (-(K + 1)/(K*(K + 4))) +
    (-1) * ((K + 8)/2) * ((L ^ 3 + 8*L ^ 2*K + 4*L ^ 2 - L*K ^ 2 + 10*L*K + 2*K ^ 2 +
    8*K)/(2*L ^ 2*K*(L + 4)*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (2*(K + 4)) * ((L ^ 3 + 8*L ^ 2*K + 4*L ^ 2 - L*K ^ 2 + 10*L*K + 2*K ^ 2 +
    8*K)/(2*L ^ 2*K*(L + 4)*(L - K)*lam L K)) * L +
    (-1) * (-1/K) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) +
    (-1/K) * ((L + 2) / (L * (L + 4))) +
    (-1) * (1/2) * ((L ^ 3 + 8*L ^ 2*K + 4*L ^ 2 - L*K ^ 2 + 10*L*K + 2*K ^ 2 +
    8*K)/(2*L ^ 2*K*(L + 4)*(L - K)*lam L K)) * L ^ 3 = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefS9 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (L*(L + 4)) * (1 / (L + 4)) + (-1) * (-1/K) * (K*(K + 4)) +
    (-1) * ((K + 8)/2) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * (2*(K + 4)) * (2 / (L * (L + 4))) * L + (-1) * (1/2) * (2 / (L * (L + 4))) * L ^ 3 =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefS10 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (L*(L + 4)) * (1 / (L + 4)) + (-1) * (1) * L +
    (-1) * ((K + 8)/2) * (-(2*L ^ 2 + L*K + 10*L + 2*K + 8)/(L*(L + 4)*(L + K + 4))) * L ^ 2 +
    ((K + 8)/2) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * ((K + 8)/2) * L +
    (-1) * (2*(K + 4)) * (-(2*L ^ 2 + L*K + 10*L + 2*K + 8)/(L*(L + 4)*(L + K + 4))) * L +
    (2*(K + 4)) * ((L + 2) / (L * (L + 4))) * L + (-1) * (2*(K + 4)) +
    (-1) * (1/2) * (-(2*L ^ 2 + L*K + 10*L + 2*K + 8)/(L*(L + 4)*(L + K + 4))) * L ^ 3 +
    (1/2) * ((L + 2) / (L * (L + 4))) * L ^ 3 + (-3) * (1/2) * L ^ 2 = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem linS {L aAJK aAE aAN aAQ r0 r1 r2 r3 r4 r5 r6 r7 p0 p1 s0 bE1 bEE bEN bEF s1 s2 s3 s4 s5
    bAJK bAE bAN bAQ s6 bN1 bNE bNN bNF s7 bQ1 bQE bQN bQF bQQ s8 s9 s10 : ℝ} (e n f q a j jk : ℝ)
    (h0 : (1/2) * r5 + (-1) * s0 * bE1 * L + (-2) * s1 * p0 * L + (-1) * s3 * bE1 * L ^ 2 +
    (-2) * s4 * p0 * L ^ 2 + (-1) * s5 * bAJK + (-1) * s6 * bN1 * L + (-1) * s7 * bQ1 * L ^ 2 +
    (-1) * s8 * bQ1 * L + (-1) * s9 * bN1 + (-1) * s10 * bQ1 * L ^ 3 = 0)
    (h1 : (2) * s1 * p1 * L + (-1) * s1 + (2) * s4 * p1 * L ^ 2 + (-2) * s4 * L = 0)
    (h2 : aAE * (1 / (L + 4)) + (-1) * r4 * (1 / (L + 4)) + (-1) * r5 + (-1) * s0 * p0 * L +
    (-1) * s3 * p0 * L ^ 2 + (-1) * s5 * bAE = 0)
    (h3 : aAE * (1 / (L + 4)) + (-1) * r2 * (1 / (L + 4)) + (-1) * r3 + (-1) * s0 * bEE * L +
    s0 * p1 * L + (-1) * s0 + (-1) * s3 * bEE * L ^ 2 + s3 * p1 * L ^ 2 + (-2) * s3 * L +
    (-1) * s6 * bNE * L + (-1) * s7 * bQE * L ^ 2 + (-1) * s8 * bQE * L + (-1) * s9 * bNE +
    (-1) * s10 * bQE * L ^ 3 = 0)
    (h4 : (-1) * s0 * bEF * L + (-1) * s3 * bEF * L ^ 2 + (-1) * s6 * bNF * L +
    (-1) * s7 * bQF * L ^ 2 + (-1) * s8 * bQF * L + (-1) * s9 * bNF + (-1) * s10 * bQF * L ^ 3 = 0)
    (h5 : aAJK * (1 / (L + 4)) + (-1) * s2 * p0 * L = 0)
    (h6 : aAJK * (1 / (L + 4)) + s2 * p1 * L + (-1) * s2 = 0)
    (h7 : aAN * (1 / (L + 4)) + (-1) * r0 * (1 / (L + 4)) + (-1) * r1 * (1 / L) +
    (-1) * s5 * bAN + (-1) * s6 * p0 * L + (-1) * s9 * p0 = 0)
    (h8 : aAN * (1 / (L + 4)) + (-1) * r6 * (1 / (L + 4)) + (-1) * s0 * bEN * L +
    (-1) * s3 * bEN * L ^ 2 + (-1) * s6 * bNN * L + s6 * p1 * L + (-1) * s6 +
    (-1) * s7 * bQN * L ^ 2 + (-1) * s8 * bQN * L + (-1) * s9 * bNN + s9 * p1 +
    (-1) * s10 * bQN * L ^ 3 = 0)
    (h9 : aAQ * (1 / (L + 4)) + (-1) * s5 * bAQ + (-1) * s7 * p0 * L ^ 2 + (-1) * s8 * p0 * L +
    (-1) * s10 * p0 * L ^ 3 = 0)
    (h10 : aAQ * (1 / (L + 4)) + (-1) * r7 * L + (-1) * s7 * bQQ * L ^ 2 + s7 * p1 * L ^ 2 +
    (-2) * s7 * L + (-1) * s8 * bQQ * L + s8 * p1 * L + (-1) * s8 + (-1) * s10 * bQQ * L ^ 3 +
    s10 * p1 * L ^ 3 + (-3) * s10 * L ^ 2 = 0) :
    (aAJK * jk + aAE * e + aAN * n + aAQ * q) * (1 + j) / (L + 4) =
      r0 * (n / (L + 4)) + r1 * (n / L) + r2 * (e * j / (L + 4)) + r3 * (e * j) +
    r4 * (e / (L + 4)) + r5 * (e - j / 2) + r6 * (n * j / (L + 4)) + r7 * (q * j * L) +
      (s0 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L + e * (p0 - p1 * j) * L + e * j * 1) +
    s1 * (0 * j ^ 2 * L + 1 * (2 * j * (p0 - p1 * j)) * L + 1 * j ^ 2 * 1) +
    s2 * (0 * j * L + jk * (p0 - p1 * j) * L + jk * j * 1) +
    s3 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L ^ 2 + e * (p0 - p1 * j) * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    s4 * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * (p0 - p1 * j)) * L ^ 2 + 1 * j ^ 2 * (2 * L ^ 1)) +
    s5 * ((bAJK * j + bAE * e + bAN * n + bAQ * q) * 1 + a * 0) +
    s6 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * L + n * (p0 - p1 * j) * L + n * j * 1) +
    s7 * ((bQ1 + bQE * e + bQN * n + bQF * f + bQQ * q) * j * L ^ 2 + q * (p0 - p1 * j) * L ^ 2 +
    q * j * (2 * L ^ 1)) +
    s8 * ((bQ1 + bQE * e + bQN * n + bQF * f + bQQ * q) * j * L + q * (p0 - p1 * j) * L +
    q * j * 1) +
    s9 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * 1 + n * (p0 - p1 * j) * 1 + n * j * 0) +
    s10 * ((bQ1 + bQE * e + bQN * n + bQF * f + bQQ * q) * j * L ^ 3 + q * (p0 - p1 * j) * L ^ 3 +
    q * j * (3 * L ^ 2))) := by
  linear_combination j * h0 + j ^ 2 * h1 + e * h2 + e * j * h3 + f * j * h4 + jk * h5 +
    jk * j * h6 + n * h7 + n * j * h8 + q * h9 + q * j * h10

theorem algS {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f q a j jk : ℝ) :
    (derA K L e n q jk) * (1 + j) / (L + 4) =
      ((K - 8)/(2*K*(K + 4))) * (n / (L + 4)) + (-1/(2*K)) * (n / L) +
    (12/(K + 4)) * (e * j / (L + 4)) + (-2/(K + 4)) * (e * j) + (12/(K + 4)) * (e / (L + 4)) +
    (4/(K*(K + 4))) * (e - j / 2) + ((K - 8)/(2*K*(K + 4))) * (n * j / (L + 4)) +
    (1) * (q * j * L) +
      (((K - 4)/(2*(K + 4))) * ((derE L K e n f) * j * L + e * derJ L j * L + e * j * 1) +
    (-1/(K + 4)) * (0 * j ^ 2 * L + 1 * (2 * j * derJ L j) * L + 1 * j ^ 2 * 1) +
    (-1/4) * (0 * j * L + jk * derJ L j * L + jk * j * 1) +
    (1/(2*(K + 4))) * ((derE L K e n f) * j * L ^ 2 + e * derJ L j * L ^ 2 +
    e * j * (2 * L ^ 1)) +
    (-1/(4*(K + 4))) * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * derJ L j) * L ^ 2 +
    1 * j ^ 2 * (2 * L ^ 1)) + (-1/K) * ((derA L K e n q j) * 1 + a * 0) +
    (-(K + 1)/(K*(K + 4))) * ((derN L K e n f) * j * L + n * derJ L j * L + n * j * 1) +
    ((K + 8)/2) * ((derQ L K e n f q) * j * L ^ 2 + q * derJ L j * L ^ 2 + q * j * (2 * L ^ 1)) +
    (2*(K + 4)) * ((derQ L K e n f q) * j * L + q * derJ L j * L + q * j * 1) +
    (-1/K) * ((derN L K e n f) * j * 1 + n * derJ L j * 1 + n * j * 0) +
    (1/2) * ((derQ L K e n f q) * j * L ^ 3 + q * derJ L j * L ^ 3 + q * j * (3 * L ^ 2))) :=
  linS e n f q a j jk (coefS0 hK hL hKL) (coefS1 hK hL hKL) (coefS2 hK hL hKL) (coefS3 hK hL hKL)
    (coefS4 hK hL hKL) (coefS5 hK hL hKL) (coefS6 hK hL hKL) (coefS7 hK hL hKL) (coefS8 hK hL hKL)
    (coefS9 hK hL hKL) (coefS10 hK hL hKL)

/-- The certificate for `intS`. -/
noncomputable def certS (K L : ℝ) : ℝ :=
  ((K - 4)/(2*(K + 4))) * (funE K L * loopJ L * L) + (-1/(K + 4)) * (loopJ L ^ 2 * L) +
    (-1/4) * (loopJ K * loopJ L * L) + (1/(2*(K + 4))) * (funE K L * loopJ L * L ^ 2) +
    (-1/(4*(K + 4))) * (loopJ L ^ 2 * L ^ 2) + (-1/K) * (funA K L) +
    (-(K + 1)/(K*(K + 4))) * (funN K L * loopJ L * L) +
    ((K + 8)/2) * (funQ K L * loopJ L * L ^ 2) + (2*(K + 4)) * (funQ K L * loopJ L * L) +
    (-1/K) * (funN K L * loopJ L) + (1/2) * (funQ K L * loopJ L * L ^ 3)

/-- The combination of integrands for `intS`. -/
noncomputable def combS (K L : ℝ) : ℝ :=
  ((K - 8)/(2*K*(K + 4))) * intN1 K L + (-1/(2*K)) * intNL K L + (12/(K + 4)) * intU1 K L +
    (-2/(K + 4)) * intU0 K L + (12/(K + 4)) * intE K L + (4/(K*(K + 4))) * intZero K L +
    ((K - 8)/(2*K*(K + 4))) * intV1 K L + (1) * intQL K L

theorem hasDerivAt_certS {K L : ℝ} (h : InnerDerivs K L) : HasDerivAt (certS K)
    (((K - 4)/(2*(K + 4))) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funE K L * derJ L (loopJ L) * L + funE K L * loopJ L * 1) +
    (-1/(K + 4)) * (0 * loopJ L ^ 2 * L + 1 * (2 * loopJ L * derJ L (loopJ L)) * L +
    1 * loopJ L ^ 2 * 1) +
    (-1/4) * (0 * loopJ L * L + loopJ K * derJ L (loopJ L) * L + loopJ K * loopJ L * 1) +
    (1/(2*(K + 4))) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L ^ 2 +
    funE K L * derJ L (loopJ L) * L ^ 2 + funE K L * loopJ L * (2 * L ^ 1)) +
    (-1/(4*(K + 4))) * (0 * loopJ L ^ 2 * L ^ 2 + 1 * (2 * loopJ L * derJ L (loopJ L)) * L ^ 2 +
    1 * loopJ L ^ 2 * (2 * L ^ 1)) +
    (-1/K) * ((derA L K (funE K L) (funN K L) (funQ K L) (loopJ L)) * 1 + funA K L * 0) +
    (-(K + 1)/(K*(K + 4))) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funN K L * derJ L (loopJ L) * L + funN K L * loopJ L * 1) +
    ((K + 8)/2) * ((derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L ^ 2 +
    funQ K L * derJ L (loopJ L) * L ^ 2 + funQ K L * loopJ L * (2 * L ^ 1)) +
    (2*(K + 4)) * ((derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L +
    funQ K L * derJ L (loopJ L) * L + funQ K L * loopJ L * 1) +
    (-1/K) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * 1 +
    funN K L * derJ L (loopJ L) * 1 + funN K L * loopJ L * 0) +
    (1/2) * ((derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L ^ 3 +
    funQ K L * derJ L (loopJ L) * L ^ 3 + funQ K L * loopJ L * (3 * L ^ 2))) L := by
  have h1 :=
    ((((((((((((mono1 h.LE h.LJ (pow1 L)).const_mul ((K - 4)/(2*(K + 4))))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul (-1/(K + 4)))).fun_add
    ((mono1 (hasDerivAt_const L (loopJ K)) h.LJ (pow1 L)).const_mul (-1/4))).fun_add
    ((mono1 h.LE h.LJ (pow2 L)).const_mul (1/(2*(K + 4))))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow2 L)).const_mul (-1/(4*(K + 4))))).fun_add
    ((mono0 h.LA (pow0 L)).const_mul (-1/K))).fun_add
    ((mono1 h.LN h.LJ (pow1 L)).const_mul (-(K + 1)/(K*(K + 4))))).fun_add
    ((mono1 h.LQ h.LJ (pow2 L)).const_mul ((K + 8)/2))).fun_add
    ((mono1 h.LQ h.LJ (pow1 L)).const_mul (2*(K + 4)))).fun_add
    ((mono1 h.LN h.LJ (pow0 L)).const_mul (-1/K))).fun_add
    ((mono1 h.LQ h.LJ (pow3 L)).const_mul (1/2))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certS, one_mul, mul_one]

/-- **The relation for `intS`.** -/
theorem relS {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certS K) L ∧
      HasDerivAt (fun x => intS x L) (combS K L + deriv (certS K) L) K := by
  have hc := hasDerivAt_certS h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intS x L)
    ((derA K L (funE K L) (funN K L) (funQ K L) (loopJ K)) * (1 + loopJ L) / (L + 4)) K :=
    (h.KA.mul_const (1 + loopJ L)).div_const (L + 4)
  exact hk.congr_deriv
    (algS hK hL hKL (funE K L) (funN K L) (funF K L) (funQ K L) (funA K L) (loopJ L) (loopJ K))

end QED.FourLoop.DressedLoop.Num

end
