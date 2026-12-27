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
# Group I(c), decimals: relations between the integrands, part four

For `0 < K`, `0 < L`, `K ≠ L` the derivative of the integrand with respect to `K` is a combination
of the integrands with coefficients which depend on `K` only, plus the derivative with respect to
`L` of an explicit certificate. The identity is linear in the inner functions and powers of
`loopJ L`; its coefficients are checked one by one. The file is generated.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num

/-! ### Q0 -/

theorem coefQ00 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * ((K - 4)/(2*K ^ 2*(K + 4) ^ 2)) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) +
    (-1) * ((K + 16)/(6*K ^ 2*(K + 4))) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * ((K - 8)/(6*K ^ 2*(K + 4) ^ 2)) * (2 / (L * (L + 4))) * L +
    (-1) * (-1/(K*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * ((L + 3*K + 4)/((L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQ01 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((5*K - L + 4)/(K*(K + 4)*(K - L)*lam K L)) +
    (-1) * (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * (1 / (L + 4)) +
    (1/2) * (2*(3*K + 8)/(K ^ 2*(K + 4) ^ 3)) +
    (-1) * (-(3*K ^ 2 + 8*K + 16)/(K ^ 2*(K + 4) ^ 3)) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-2) * (4*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * (2 / (L * (L + 4))) * L +
    (-1) * (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * ((L + 3*K + 4)/((L - K)*lam L K)) * L ^ 2 +
    (-2) * ((K + 2)/(K ^ 2*(K + 4) ^ 3)) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * (-2/(K ^ 2*(K + 4) ^ 2)) * (-1/2) +
    (-1) * ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) * L +
    ((K - 8)/(6*K ^ 2*(K + 4) ^ 2)) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * ((K - 8)/(6*K ^ 2*(K + 4) ^ 2)) +
    (-1) * (1/(K*(K + 4))) * ((5*L - K + 4)/(L*(L + 4)*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (4/(K*(K + 4))) * ((5*L - K + 4)/(L*(L + 4)*(L - K)*lam L K)) * L +
    (-1) * (-(K + 2)/(K ^ 2*(K + 4) ^ 2)) * (2*K*(3*L + K + 4)/((L - K)*lam L K)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQ02 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (2) * (4*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * (4*(K + 2)/(K ^ 2*(K + 4) ^ 3)) +
    (2) * ((K + 2)/(K ^ 2*(K + 4) ^ 3)) * ((L + 2) / (L * (L + 4))) * L ^ 2 +
    (-2) * ((K + 2)/(K ^ 2*(K + 4) ^ 3)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefQ03 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (-(K ^ 3 - 24*K ^ 2 - 24*K + 64)/(3*K ^ 2*(K + 4) ^ 3)) * (1 / (L + 4)) +
    (-1) * (2*(3*K + 8)/(K ^ 2*(K + 4) ^ 3)) +
    (-1) * (-(3*K ^ 2 + 8*K + 16)/(K ^ 2*(K + 4) ^ 3)) * (2 / (L * (L + 4))) * L +
    (-1) * (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * ((K - 4)/(2*K ^ 2*(K + 4) ^ 2)) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) +
    (-1) * (-2/(K ^ 2*(K + 4) ^ 2)) * (1) +
    (-1) * ((K + 16)/(6*K ^ 2*(K + 4))) * (-2*K*(L + K + 2)*(3*L + K +
    4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (-1/(K*(K + 4))) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * (-(L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-1) * (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQ04 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-2*(K + 3*L + 4)*(2*K ^ 2 + 5*K + L + 4)/(K*(K + 4)*(K - L)*(K + L + 4)*lam K L)) +
    (-1) * (6/(K + 4) ^ 3) * (1 / (L + 4)) + (-1) * (4/(K*(K + 4) ^ 3)) +
    (-1) * (-(3*K ^ 2 + 8*K + 16)/(K ^ 2*(K + 4) ^ 3)) * (-(L + K + 2)*(L + 3*K +
    4)/((L - K)*lam L K)) * L +
    (-(3*K ^ 2 + 8*K + 16)/(K ^ 2*(K + 4) ^ 3)) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * (-(3*K ^ 2 + 8*K + 16)/(K ^ 2*(K + 4) ^ 3)) +
    (-1) * (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * (-(L + K + 2)*(L + 3*K +
    4)/((L - K)*lam L K)) * L ^ 2 +
    (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * ((L + 2) / (L * (L + 4))) * L ^ 2 +
    (-2) * (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * L +
    (-1) * ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)) * (-2*K*(L + K + 2)*(3*L + K +
    4)/((L - K)*lam L K)) * L +
    (-1) * (1/(K*(K + 4))) * (-2*(L + 3*K + 4)*(2*L ^ 2 + 5*L + K +
    4)/(L*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 2 +
    (-1) * (4/(K*(K + 4))) * (-2*(L + 3*K + 4)*(2*L ^ 2 + 5*L + K +
    4)/(L*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L +
    (-1) * (-(K + 2)/(K ^ 2*(K + 4) ^ 2)) * (-2*K*(L + K + 2)*(3*L + K + 4)/((L - K)*lam L K)) +
    (-1) * (-1/(K ^ 2*(K + 4) ^ 2)) * (2*K) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQ05 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * ((K - 4)/(2*K ^ 2*(K + 4) ^ 2)) * ((L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * ((K + 16)/(6*K ^ 2*(K + 4))) * ((L + 3*K + 4)/((L - K)*lam L K)) * (1 / (L + 4)) +
    (-1) * (-1/(K*(K + 4))) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) +
    (-1) * (-1/(K ^ 2*(K + 4) ^ 2)) * (2 / (L * (L + 4))) +
    (-1) * (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L =
    (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQ06 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K ^ 2 + 8*K*L + 8*K - L ^ 2 + 16*L + 16)/(2*K*L*(K + 4)*(K - L)*(K + L + 4)*lam K L)) +
    (-1) * (-1/(2*K ^ 2*(K + 4) ^ 2)) * (1 / (L + 4)) +
    (-1) * (-(3*K ^ 2 + 8*K + 16)/(K ^ 2*(K + 4) ^ 3)) * ((3*L + K +
    4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * ((3*L + K + 4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)) * ((L + 3*K + 4)/((L - K)*lam L K)) * L +
    (-1) * (1/(K*(K + 4))) * ((L ^ 2 + 8*L*K + 8*L - K ^ 2 + 16*K +
    16)/(2*L*K*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L ^ 2 +
    (-1) * (4/(K*(K + 4))) * ((L ^ 2 + 8*L*K + 8*L - K ^ 2 + 16*K +
    16)/(2*L*K*(L + 4)*(L - K)*(L + K + 4)*lam L K)) * L +
    (-1) * (-(K + 2)/(K ^ 2*(K + 4) ^ 2)) * ((L + 3*K + 4)/((L - K)*lam L K)) +
    (-1/(K ^ 2*(K + 4) ^ 2)) * ((L + 2) / (L * (L + 4))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQ07 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (2/(K*(K + 4))) * (1 / (L + 4) ^ 2) + (2/(K*(K + 4))) * (1 / (L + 4) ^ 2) = (0 : ℝ) :=
    by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefQ08 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * ((K + 16)/(6*K ^ 2*(K + 4))) * (1 / (L + 4) ^ 2) +
    (-1) * (-(7*K + 16)/(K ^ 2*(K + 4) ^ 3)) * (1 / (L + 4)) +
    (-1) * (-2/(K ^ 2*(K + 4) ^ 2)) * (1 / L) +
    (-1) * ((K - 4)/(2*K ^ 2*(K + 4) ^ 2)) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) +
    (-1) * (-2/(K ^ 2*(K + 4) ^ 2)) * (-1/L) +
    (-1) * ((K + 16)/(6*K ^ 2*(K + 4))) * ((L + K + 2)*(L + 3*K +
    4)/((L - K)*lam L K)) * (1 / (L + 4)) + ((K + 16)/(6*K ^ 2*(K + 4))) * (1 / (L + 4) ^ 2) +
    (-1) * ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)) * (2 / (L * (L + 4))) * L +
    (-1) * (-1/(K*(K + 4))) * ((L + K + 2)*(3*L + K + 4)/(2*L*(L - K)*lam L K)) +
    (-1) * (-(K + 2)/(K ^ 2*(K + 4) ^ 2)) * (2 / (L * (L + 4))) +
    (-1) * (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * ((L + K + 2)*(3*L + K +
    4)/(2*L*(L - K)*lam L K)) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQ09 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    ((K ^ 3 + 8*K ^ 2*L + 4*K ^ 2 - K*L ^ 2 + 10*K*L + 2*L ^ 2 +
    8*L)/(2*K ^ 2*L*(K + 4)*(K - L)*lam K L)) + (-1) * (-1/(2*K ^ 2*(K + 4) ^ 2)) +
    (-1) * (-(K ^ 2 + 16*K + 24)/(2*K ^ 2*(K + 4) ^ 3)) * (1 / (L + 4)) +
    (-1) * (-(3*K ^ 2 + 8*K + 16)/(K ^ 2*(K + 4) ^ 3)) * ((L + K + 2)*(3*L + K +
    4)/(2*L*(L - K)*lam L K)) * L +
    (-1) * (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * ((L + K + 2)*(3*L + K +
    4)/(2*L*(L - K)*lam L K)) * L ^ 2 +
    (-1) * ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) * L +
    ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)) * ((L + 2) / (L * (L + 4))) * L +
    (-1) * ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)) +
    (-1) * (1/(K*(K + 4))) * ((L ^ 3 + 8*L ^ 2*K + 4*L ^ 2 - L*K ^ 2 + 10*L*K + 2*K ^ 2 +
    8*K)/(2*L ^ 2*K*(L + 4)*(L - K)*lam L K)) * L ^ 2 +
    (-1) * (4/(K*(K + 4))) * ((L ^ 3 + 8*L ^ 2*K + 4*L ^ 2 - L*K ^ 2 + 10*L*K + 2*K ^ 2 +
    8*K)/(2*L ^ 2*K*(L + 4)*(L - K)*lam L K)) * L +
    (-1) * (-(K + 2)/(K ^ 2*(K + 4) ^ 2)) * ((L + K + 2)*(L + 3*K + 4)/((L - K)*lam L K)) +
    (-(K + 2)/(K ^ 2*(K + 4) ^ 2)) * ((L + 2) / (L * (L + 4))) +
    (-1) * (-1/(K ^ 2*(K + 4) ^ 2)) * (-1) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  simp only [lam_comm K L]
  field_simp
  simp only [lam]
  ring

theorem coefQ010 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-1) * (-2/(K ^ 2*(K + 4) ^ 2)) * (K*(K + 4)) +
    (-1) * (1/(K*(K + 4))) * (2 / (L * (L + 4))) * L ^ 2 +
    (-1) * (4/(K*(K + 4))) * (2 / (L * (L + 4))) * L = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem coefQ011 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    (-(2*K ^ 2 + K*L + 10*K + 2*L + 8)/(K*(K + 4)*(K + L + 4))) +
    (-1) * (-2*(K + 1)/(K*(K + 4))) + (-1) * (1/(K*(K + 4))) * L +
    (-1) * (1/(K*(K + 4))) * (-(2*L ^ 2 + L*K + 10*L + 2*K + 8)/(L*(L + 4)*(L + K + 4))) * L ^ 2 +
    (1/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L ^ 2 + (-2) * (1/(K*(K + 4))) * L +
    (-1) * (4/(K*(K + 4))) * (-(2*L ^ 2 + L*K + 10*L + 2*K + 8)/(L*(L + 4)*(L + K + 4))) * L +
    (4/(K*(K + 4))) * ((L + 2) / (L * (L + 4))) * L + (-1) * (4/(K*(K + 4))) = (0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nonzero hK hL hKL
  field_simp
  ring

theorem linQ0 {L aQ1 aQE aQN aQF aQQ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 p0 p1 s0 bE1
    bEE bEN bEF s1 s2 s3 bN1 bNE bNN bNF s4 s5 bAJK bAE bAN bAQ s6 s7 s8 s9 bQ1 bQE bQN bQF bQQ
    s10 s11 s12 s13 s14 bFE bFN s15 : ℝ} (e n f q a j jk : ℝ)
    (h0 : (-1) * s3 * bN1 + (-1) * s6 * bN1 * (1 / (L + 4)) + (-1) * s8 * p0 * L +
    (-1) * s10 * bE1 + (-1) * s15 * bE1 * L = 0)
    (h1 : aQ1 + (-1) * r2 * (1 / (L + 4)) + (1/2) * r12 + (-1) * s0 * bE1 * L +
    (-2) * s1 * p0 * L + (-1) * s2 * bE1 * L ^ 2 + (-2) * s4 * p0 * L ^ 2 + (-1) * s5 * bAJK +
    (-1) * s7 * bN1 * L + s8 * p1 * L + (-1) * s8 + (-1) * s9 * bQ1 * L ^ 2 +
    (-1) * s12 * bQ1 * L + (-1) * s13 * bN1 = 0)
    (h2 : (2) * s1 * p1 * L + (-1) * s1 + (2) * s4 * p1 * L ^ 2 + (-2) * s4 * L = 0)
    (h3 : (-1) * r10 * (1 / (L + 4)) + (-1) * r12 + (-1) * s0 * p0 * L + (-1) * s2 * p0 * L ^ 2 +
    (-1) * s3 * bNE + (-1) * s5 * bAE + (-1) * s6 * bNE * (1 / (L + 4)) + (-1) * s10 * bEE +
    (-1) * s15 * bEE * L + (-1) * s15 = 0)
    (h4 : aQE + (-1) * r6 * (1 / (L + 4)) + (-1) * r9 + (-1) * s0 * bEE * L + s0 * p1 * L +
    (-1) * s0 + (-1) * s2 * bEE * L ^ 2 + s2 * p1 * L ^ 2 + (-2) * s2 * L + (-1) * s7 * bNE * L +
    (-1) * s9 * bQE * L ^ 2 + (-1) * s12 * bQE * L + (-1) * s13 * bNE + (-1) * s14 * bFE = 0)
    (h5 : (-1) * s3 * bNF + (-1) * s6 * bNF * (1 / (L + 4)) + (-1) * s10 * bEF + (-1) * s14 * p0 +
    (-1) * s15 * bEF * L = 0)
    (h6 : aQF + (-1) * r0 * (1 / (L + 4)) + (-1) * s0 * bEF * L + (-1) * s2 * bEF * L ^ 2 +
    (-1) * s7 * bNF * L + (-1) * s9 * bQF * L ^ 2 + (-1) * s12 * bQF * L + (-1) * s13 * bNF +
    s14 * p1 = 0)
    (h7 : (-1) * r7 * (1 / (L + 4) ^ 2) + s11 * (1 / (L + 4) ^ 2) = 0)
    (h8 : (-1) * r3 * (1 / (L + 4) ^ 2) + (-1) * r4 * (1 / (L + 4)) + (-1) * r5 * (1 / L) +
    (-1) * s3 * bNN + (-1) * s5 * bAN + (-1) * s6 * bNN * (1 / (L + 4)) + s6 * (1 / (L + 4) ^ 2) +
    (-1) * s7 * p0 * L + (-1) * s10 * bEN + (-1) * s13 * p0 + (-1) * s15 * bEN * L = 0)
    (h9 : aQN + (-1) * r11 + (-1) * r13 * (1 / (L + 4)) + (-1) * s0 * bEN * L +
    (-1) * s2 * bEN * L ^ 2 + (-1) * s7 * bNN * L + s7 * p1 * L + (-1) * s7 +
    (-1) * s9 * bQN * L ^ 2 + (-1) * s12 * bQN * L + (-1) * s13 * bNN + s13 * p1 +
    (-1) * s14 * bFN = 0)
    (h10 : (-1) * s5 * bAQ + (-1) * s9 * p0 * L ^ 2 + (-1) * s12 * p0 * L = 0)
    (h11 : aQQ + (-1) * r1 + (-1) * r8 * L + (-1) * s9 * bQQ * L ^ 2 + s9 * p1 * L ^ 2 +
    (-2) * s9 * L + (-1) * s12 * bQQ * L + s12 * p1 * L + (-1) * s12 = 0) :
    (aQ1 + aQE * e + aQN * n + aQF * f + aQQ * q) * j =
      r0 * (f * j / (L + 4)) + r1 * (q * j) + r2 * (j / (L + 4)) + r3 * (n / (L + 4) ^ 2) +
    r4 * (n / (L + 4)) + r5 * (n / L) + r6 * (e * j / (L + 4)) + r7 * (jk / (L + 4) ^ 2) +
    r8 * (q * j * L) + r9 * (e * j) + r10 * (e / (L + 4)) + r11 * (n * j) + r12 * (e - j / 2) +
    r13 * (n * j / (L + 4)) +
      (s0 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L + e * (p0 - p1 * j) * L + e * j * 1) +
    s1 * (0 * j ^ 2 * L + 1 * (2 * j * (p0 - p1 * j)) * L + 1 * j ^ 2 * 1) +
    s2 * ((bE1 + bEE * e + bEN * n + bEF * f) * j * L ^ 2 + e * (p0 - p1 * j) * L ^ 2 +
    e * j * (2 * L ^ 1)) + s3 * ((bN1 + bNE * e + bNN * n + bNF * f) * 1 + n * 0) +
    s4 * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * (p0 - p1 * j)) * L ^ 2 + 1 * j ^ 2 * (2 * L ^ 1)) +
    s5 * ((bAJK * j + bAE * e + bAN * n + bAQ * q) * 1 + a * 0) +
    s6 * ((bN1 + bNE * e + bNN * n + bNF * f) * (1 / (L + 4)) + n * (-1 / (L + 4) ^ 2)) +
    s7 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * L + n * (p0 - p1 * j) * L + n * j * 1) +
    s8 * (0 * j * L + 1 * (p0 - p1 * j) * L + 1 * j * 1) +
    s9 * ((bQ1 + bQE * e + bQN * n + bQF * f + bQQ * q) * j * L ^ 2 + q * (p0 - p1 * j) * L ^ 2 +
    q * j * (2 * L ^ 1)) + s10 * ((bE1 + bEE * e + bEN * n + bEF * f) * 1 + e * 0) +
    s11 * (0 * (1 / (L + 4)) + jk * (-1 / (L + 4) ^ 2)) +
    s12 * ((bQ1 + bQE * e + bQN * n + bQF * f + bQQ * q) * j * L + q * (p0 - p1 * j) * L +
    q * j * 1) +
    s13 * ((bN1 + bNE * e + bNN * n + bNF * f) * j * 1 + n * (p0 - p1 * j) * 1 + n * j * 0) +
    s14 * ((bFE * e + bFN * n) * j * 1 + f * (p0 - p1 * j) * 1 + f * j * 0) +
    s15 * ((bE1 + bEE * e + bEN * n + bEF * f) * L + e * 1)) := by
  linear_combination h0 + j * h1 + j ^ 2 * h2 + e * h3 + e * j * h4 + f * h5 + f * j * h6 +
    jk * h7 + n * h8 + n * j * h9 + q * h10 + q * j * h11

theorem algQ0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f q a j jk : ℝ) :
    (derQ K L e n f q) * j =
      (-1/(2*K ^ 2*(K + 4) ^ 2)) * (f * j / (L + 4)) + (-2*(K + 1)/(K*(K + 4))) * (q * j) +
    (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * (j / (L + 4)) +
    ((K + 16)/(6*K ^ 2*(K + 4))) * (n / (L + 4) ^ 2) +
    (-(7*K + 16)/(K ^ 2*(K + 4) ^ 3)) * (n / (L + 4)) + (-2/(K ^ 2*(K + 4) ^ 2)) * (n / L) +
    (6/(K + 4) ^ 3) * (e * j / (L + 4)) + (2/(K*(K + 4))) * (jk / (L + 4) ^ 2) +
    (1/(K*(K + 4))) * (q * j * L) + (4/(K*(K + 4) ^ 3)) * (e * j) +
    (-(K ^ 3 - 24*K ^ 2 - 24*K + 64)/(3*K ^ 2*(K + 4) ^ 3)) * (e / (L + 4)) +
    (-1/(2*K ^ 2*(K + 4) ^ 2)) * (n * j) + (2*(3*K + 8)/(K ^ 2*(K + 4) ^ 3)) * (e - j / 2) +
    (-(K ^ 2 + 16*K + 24)/(2*K ^ 2*(K + 4) ^ 3)) * (n * j / (L + 4)) +
      ((-(3*K ^ 2 + 8*K + 16)/(K ^ 2*(K + 4) ^ 3)) * ((derE L K e n f) * j * L +
    e * derJ L j * L + e * j * 1) +
    (4*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * (0 * j ^ 2 * L + 1 * (2 * j * derJ L j) * L +
    1 * j ^ 2 * 1) +
    (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * ((derE L K e n f) * j * L ^ 2 + e * derJ L j * L ^ 2 +
    e * j * (2 * L ^ 1)) + ((K - 4)/(2*K ^ 2*(K + 4) ^ 2)) * ((derN L K e n f) * 1 + n * 0) +
    ((K + 2)/(K ^ 2*(K + 4) ^ 3)) * (0 * j ^ 2 * L ^ 2 + 1 * (2 * j * derJ L j) * L ^ 2 +
    1 * j ^ 2 * (2 * L ^ 1)) + (-2/(K ^ 2*(K + 4) ^ 2)) * ((derA L K e n q j) * 1 + a * 0) +
    ((K + 16)/(6*K ^ 2*(K + 4))) * ((derN L K e n f) * (1 / (L + 4)) + n * (-1 / (L + 4) ^ 2)) +
    ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)) * ((derN L K e n f) * j * L + n * derJ L j * L +
    n * j * 1) + ((K - 8)/(6*K ^ 2*(K + 4) ^ 2)) * (0 * j * L + 1 * derJ L j * L + 1 * j * 1) +
    (1/(K*(K + 4))) * ((derQ L K e n f q) * j * L ^ 2 + q * derJ L j * L ^ 2 +
    q * j * (2 * L ^ 1)) + (-1/(K*(K + 4))) * ((derE L K e n f) * 1 + e * 0) +
    (2/(K*(K + 4))) * (0 * (1 / (L + 4)) + jk * (-1 / (L + 4) ^ 2)) +
    (4/(K*(K + 4))) * ((derQ L K e n f q) * j * L + q * derJ L j * L + q * j * 1) +
    (-(K + 2)/(K ^ 2*(K + 4) ^ 2)) * ((derN L K e n f) * j * 1 + n * derJ L j * 1 + n * j * 0) +
    (-1/(K ^ 2*(K + 4) ^ 2)) * ((derF L K e n) * j * 1 + f * derJ L j * 1 + f * j * 0) +
    (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * ((derE L K e n f) * L + e * 1)) :=
  linQ0 e n f q a j jk (coefQ00 hK hL hKL) (coefQ01 hK hL hKL) (coefQ02 hK hL hKL)
    (coefQ03 hK hL hKL) (coefQ04 hK hL hKL) (coefQ05 hK hL hKL) (coefQ06 hK hL hKL)
    (coefQ07 hK hL hKL) (coefQ08 hK hL hKL) (coefQ09 hK hL hKL) (coefQ010 hK hL hKL)
    (coefQ011 hK hL hKL)

/-- The certificate for `intQ0`. -/
noncomputable def certQ0 (K L : ℝ) : ℝ :=
  (-(3*K ^ 2 + 8*K + 16)/(K ^ 2*(K + 4) ^ 3)) * (funE K L * loopJ L * L) +
    (4*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * (loopJ L ^ 2 * L) +
    (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * (funE K L * loopJ L * L ^ 2) +
    ((K - 4)/(2*K ^ 2*(K + 4) ^ 2)) * (funN K L) +
    ((K + 2)/(K ^ 2*(K + 4) ^ 3)) * (loopJ L ^ 2 * L ^ 2) +
    (-2/(K ^ 2*(K + 4) ^ 2)) * (funA K L) +
    ((K + 16)/(6*K ^ 2*(K + 4))) * (funN K L * (1 / (L + 4))) +
    ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)) * (funN K L * loopJ L * L) +
    ((K - 8)/(6*K ^ 2*(K + 4) ^ 2)) * (loopJ L * L) +
    (1/(K*(K + 4))) * (funQ K L * loopJ L * L ^ 2) + (-1/(K*(K + 4))) * (funE K L) +
    (2/(K*(K + 4))) * (loopJ K * (1 / (L + 4))) + (4/(K*(K + 4))) * (funQ K L * loopJ L * L) +
    (-(K + 2)/(K ^ 2*(K + 4) ^ 2)) * (funN K L * loopJ L) +
    (-1/(K ^ 2*(K + 4) ^ 2)) * (funF K L * loopJ L) +
    (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * (funE K L * L)

/-- The combination of integrands for `intQ0`. -/
noncomputable def combQ0 (K L : ℝ) : ℝ :=
  (-1/(2*K ^ 2*(K + 4) ^ 2)) * intF K L + (-2*(K + 1)/(K*(K + 4))) * intQ0 K L +
    (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * intJ K L + ((K + 16)/(6*K ^ 2*(K + 4))) * intN2 K L +
    (-(7*K + 16)/(K ^ 2*(K + 4) ^ 3)) * intN1 K L + (-2/(K ^ 2*(K + 4) ^ 2)) * intNL K L +
    (6/(K + 4) ^ 3) * intU1 K L + (2/(K*(K + 4))) * intK K L + (1/(K*(K + 4))) * intQL K L +
    (4/(K*(K + 4) ^ 3)) * intU0 K L +
    (-(K ^ 3 - 24*K ^ 2 - 24*K + 64)/(3*K ^ 2*(K + 4) ^ 3)) * intE K L +
    (-1/(2*K ^ 2*(K + 4) ^ 2)) * intV0 K L + (2*(3*K + 8)/(K ^ 2*(K + 4) ^ 3)) * intZero K L +
    (-(K ^ 2 + 16*K + 24)/(2*K ^ 2*(K + 4) ^ 3)) * intV1 K L

theorem hasDerivAt_certQ0 {K L : ℝ} (hL : 0 < L) (h : InnerDerivs K L) : HasDerivAt (certQ0 K)
    ((-(3*K ^ 2 + 8*K +
    16)/(K ^ 2*(K + 4) ^ 3)) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funE K L * derJ L (loopJ L) * L + funE K L * loopJ L * 1) +
    (4*(K + 2)/(K ^ 2*(K + 4) ^ 3)) * (0 * loopJ L ^ 2 * L +
    1 * (2 * loopJ L * derJ L (loopJ L)) * L + 1 * loopJ L ^ 2 * 1) +
    (-2*(K + 2)/(K ^ 2*(K +
    4) ^ 3)) * ((derE L K (funE K L) (funN K L) (funF K L)) * loopJ L * L ^ 2 +
    funE K L * derJ L (loopJ L) * L ^ 2 + funE K L * loopJ L * (2 * L ^ 1)) +
    ((K - 4)/(2*K ^ 2*(K + 4) ^ 2)) * ((derN L K (funE K L) (funN K L) (funF K L)) * 1 +
    funN K L * 0) +
    ((K + 2)/(K ^ 2*(K + 4) ^ 3)) * (0 * loopJ L ^ 2 * L ^ 2 +
    1 * (2 * loopJ L * derJ L (loopJ L)) * L ^ 2 + 1 * loopJ L ^ 2 * (2 * L ^ 1)) +
    (-2/(K ^ 2*(K + 4) ^ 2)) * ((derA L K (funE K L) (funN K L) (funQ K L) (loopJ L)) * 1 +
    funA K L * 0) +
    ((K + 16)/(6*K ^ 2*(K + 4))) * ((derN L K (funE K L) (funN K L) (funF K L)) * (1 / (L + 4)) +
    funN K L * (-1 / (L + 4) ^ 2)) +
    ((5*K + 8)/(2*K ^ 2*(K +
    4) ^ 3)) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * L +
    funN K L * derJ L (loopJ L) * L + funN K L * loopJ L * 1) +
    ((K - 8)/(6*K ^ 2*(K + 4) ^ 2)) * (0 * loopJ L * L + 1 * derJ L (loopJ L) * L +
    1 * loopJ L * 1) +
    (1/(K*(K + 4))) * ((derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L ^ 2 +
    funQ K L * derJ L (loopJ L) * L ^ 2 + funQ K L * loopJ L * (2 * L ^ 1)) +
    (-1/(K*(K + 4))) * ((derE L K (funE K L) (funN K L) (funF K L)) * 1 + funE K L * 0) +
    (2/(K*(K + 4))) * (0 * (1 / (L + 4)) + loopJ K * (-1 / (L + 4) ^ 2)) +
    (4/(K*(K + 4))) * ((derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L * L +
    funQ K L * derJ L (loopJ L) * L + funQ K L * loopJ L * 1) +
    (-(K + 2)/(K ^ 2*(K + 4) ^ 2)) * ((derN L K (funE K L) (funN K L) (funF K L)) * loopJ L * 1 +
    funN K L * derJ L (loopJ L) * 1 + funN K L * loopJ L * 0) +
    (-1/(K ^ 2*(K + 4) ^ 2)) * ((derF L K (funE K L) (funN K L)) * loopJ L * 1 +
    funF K L * derJ L (loopJ L) * 1 + funF K L * loopJ L * 0) +
    (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)) * ((derE L K (funE K L) (funN K L) (funF K L)) * L +
    funE K L * 1)) L := by
  have h1 :=
    (((((((((((((((((mono1 h.LE h.LJ (pow1 L)).const_mul (-(3*K ^ 2 + 8*K +
    16)/(K ^ 2*(K + 4) ^ 3)))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul (4*(K +
    2)/(K ^ 2*(K + 4) ^ 3)))).fun_add
    ((mono1 h.LE h.LJ (pow2 L)).const_mul (-2*(K + 2)/(K ^ 2*(K + 4) ^ 3)))).fun_add
    ((mono0 h.LN (pow0 L)).const_mul ((K - 4)/(2*K ^ 2*(K + 4) ^ 2)))).fun_add
    ((mono2 (hasDerivAt_const L 1) h.LJ (pow2 L)).const_mul ((K + 2)/(K ^ 2*(K + 4) ^ 3)))).fun_add
    ((mono0 h.LA (pow0 L)).const_mul (-2/(K ^ 2*(K + 4) ^ 2)))).fun_add
    ((mono0 h.LN (inv1 hL)).const_mul ((K + 16)/(6*K ^ 2*(K + 4))))).fun_add
    ((mono1 h.LN h.LJ (pow1 L)).const_mul ((5*K + 8)/(2*K ^ 2*(K + 4) ^ 3)))).fun_add
    ((mono1 (hasDerivAt_const L 1) h.LJ (pow1 L)).const_mul ((K -
    8)/(6*K ^ 2*(K + 4) ^ 2)))).fun_add
    ((mono1 h.LQ h.LJ (pow2 L)).const_mul (1/(K*(K + 4))))).fun_add
    ((mono0 h.LE (pow0 L)).const_mul (-1/(K*(K + 4))))).fun_add
    ((mono0 (hasDerivAt_const L (loopJ K)) (inv1 hL)).const_mul (2/(K*(K + 4))))).fun_add
    ((mono1 h.LQ h.LJ (pow1 L)).const_mul (4/(K*(K + 4))))).fun_add
    ((mono1 h.LN h.LJ (pow0 L)).const_mul (-(K + 2)/(K ^ 2*(K + 4) ^ 2)))).fun_add
    ((mono1 h.LF h.LJ (pow0 L)).const_mul (-1/(K ^ 2*(K + 4) ^ 2)))).fun_add
    ((mono0 h.LE (pow1 L)).const_mul (-(K - 8)/(3*K ^ 2*(K + 4) ^ 2)))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [certQ0, one_mul, mul_one]

/-- **The relation for `intQ0`.** -/
theorem relQ0 {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (h : InnerDerivs K L) :
    DifferentiableAt ℝ (certQ0 K) L ∧
      HasDerivAt (fun x => intQ0 x L) (combQ0 K L + deriv (certQ0 K) L) K := by
  have hc := hasDerivAt_certQ0 hL h
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv]
  have hk : HasDerivAt (fun x => intQ0 x L)
    ((derQ K L (funE K L) (funN K L) (funF K L) (funQ K L)) * loopJ L) K :=
    (h.KQ.mul_const (loopJ L))
  exact hk.congr_deriv
    (algQ0 hK hL hKL (funE K L) (funN K L) (funF K L) (funQ K L) (funA K L) (loopJ L) (loopJ K))

end QED.FourLoop.DressedLoop.Num

end
