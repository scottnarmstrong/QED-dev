/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneC.NumDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: derivatives of the inner functions and the integrands

The derivatives of `funE`, `funN`, `funF`, `funQ`, `funA` with respect to the first variable are
combinations of the same functions, `loopJ` and `1`, with rational coefficients. The functions are
symmetric, so the derivatives with respect to the second variable are given by the same formulas
with exchanged variables. The integrands are those of the outer functions, integrals over `L`.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num

open Real

/-- The discriminant `(K - L)² + 8 (K + L) + 16`. -/
noncomputable def lam (K L : ℝ) : ℝ := (K - L) ^ 2 + 8 * K + 8 * L + 16

/-- The derivative of `loopJ` at `X`, in terms of the value `j`. -/
noncomputable def derJ (X j : ℝ) : ℝ := 2 / (X * (X + 4)) - (X + 2) / (X * (X + 4)) * j

/-- The derivative of `funE` with respect to `K`, in terms of the values of the functions. -/
noncomputable def derE (K L e n f : ℝ) : ℝ :=
  ((K + 3*L + 4)/((K - L)*lam K L)) + (-(K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) * e +
    ((K + L + 2)*(3*K + L + 4)/(2*K*(K - L)*lam K L)) * n +
    ((3*K + L + 4)/(2*K*(K - L)*lam K L)) * f

/-- The derivative of `funN` with respect to `K`, in terms of the values of the functions. -/
noncomputable def derN (K L e n f : ℝ) : ℝ :=
  (2*L*(3*K + L + 4)/((K - L)*lam K L)) + (-2*L*(K + L + 2)*(3*K + L + 4)/((K - L)*lam K L)) * e +
    ((K + L + 2)*(K + 3*L + 4)/((K - L)*lam K L)) * n + ((K + 3*L + 4)/((K - L)*lam K L)) * f

/-- The derivative of `funF` with respect to `K`, in terms of the values of the functions. -/
noncomputable def derF (_K L e n : ℝ) : ℝ :=
  (2*L) * e + (-1) * n

/-- The derivative of `funQ` with respect to `K`, in terms of the values of the functions. -/
noncomputable def derQ (K L e n f q : ℝ) : ℝ :=
  ((5*K - L + 4)/(K*(K + 4)*(K - L)*lam K L)) +
    (-2*(K + 3*L + 4)*(2*K ^ 2 + 5*K + L + 4)/(K*(K + 4)*(K - L)*(K + L + 4)*lam K L)) * e +
    ((K ^ 3 + 8*K ^ 2*L + 4*K ^ 2 - K*L ^ 2 + 10*K*L + 2*L ^ 2 +
    8*L)/(2*K ^ 2*L*(K + 4)*(K - L)*lam K L)) * n +
    ((K ^ 2 + 8*K*L + 8*K - L ^ 2 + 16*L + 16)/(2*K*L*(K + 4)*(K - L)*(K + L + 4)*lam K L)) * f +
    (-(2*K ^ 2 + K*L + 10*K + 2*L + 8)/(K*(K + 4)*(K + L + 4))) * q

/-- The derivative of `funA` with respect to `K`, in terms of the values of the functions. -/
noncomputable def derA (K L e n q jk : ℝ) : ℝ :=
  (-1/2) * jk + (1) * e + (-1/K) * n + (L*(L + 4)) * q

/-- The derivatives of the inner functions and of `loopJ` at one point `(K, L)`. -/
structure InnerDerivs (K L : ℝ) : Prop where
  KE : HasDerivAt (fun x => funE x L) (derE K L (funE K L) (funN K L) (funF K L)) K
  KN : HasDerivAt (fun x => funN x L) (derN K L (funE K L) (funN K L) (funF K L)) K
  KF : HasDerivAt (fun x => funF x L) (derF K L (funE K L) (funN K L)) K
  KQ : HasDerivAt (fun x => funQ x L) (derQ K L (funE K L) (funN K L) (funF K L) (funQ K L)) K
  KA : HasDerivAt (fun x => funA x L) (derA K L (funE K L) (funN K L) (funQ K L) (loopJ K)) K
  LE : HasDerivAt (fun x => funE K x) (derE L K (funE K L) (funN K L) (funF K L)) L
  LN : HasDerivAt (fun x => funN K x) (derN L K (funE K L) (funN K L) (funF K L)) L
  LF : HasDerivAt (fun x => funF K x) (derF L K (funE K L) (funN K L)) L
  LQ : HasDerivAt (fun x => funQ K x) (derQ L K (funE K L) (funN K L) (funF K L) (funQ K L)) L
  LA : HasDerivAt (fun x => funA K x) (derA L K (funE K L) (funN K L) (funQ K L) (loopJ L)) L
  KJ : HasDerivAt loopJ (derJ K (loopJ K)) K
  LJ : HasDerivAt loopJ (derJ L (loopJ L)) L

/-! ### The integrands -/

/-- The integrand `1 / (L + 4) ^ 2`. -/
noncomputable def intOne (_K L : ℝ) : ℝ := 1 / (L + 4) ^ 2

/-- The integrand `loopJ L / (L + 4)`. -/
noncomputable def intJ (_K L : ℝ) : ℝ := loopJ L / (L + 4)

/-- The integrand `loopJ L ^ 2`. -/
noncomputable def intJJ (_K L : ℝ) : ℝ := loopJ L ^ 2

/-- The integrand `loopJ K / (L + 4) ^ 2`. -/
noncomputable def intK (K L : ℝ) : ℝ := loopJ K / (L + 4) ^ 2

/-- The integrand `loopJ K * loopJ L / (L + 4)`. -/
noncomputable def intKJ (K L : ℝ) : ℝ := loopJ K * loopJ L / (L + 4)

/-- The integrand `funE K L - loopJ L / 2`. -/
noncomputable def intZero (K L : ℝ) : ℝ := funE K L - loopJ L / 2

/-- The integrand `funE K L / (L + 4)`. -/
noncomputable def intE (K L : ℝ) : ℝ := funE K L / (L + 4)

/-- The integrand `funN K L / (L + 4) ^ 2`. -/
noncomputable def intN2 (K L : ℝ) : ℝ := funN K L / (L + 4) ^ 2

/-- The integrand `funN K L / (L + 4)`. -/
noncomputable def intN1 (K L : ℝ) : ℝ := funN K L / (L + 4)

/-- The integrand `funN K L / L`. -/
noncomputable def intNL (K L : ℝ) : ℝ := funN K L / L

/-- The integrand `funE K L * loopJ L`. -/
noncomputable def intU0 (K L : ℝ) : ℝ := funE K L * loopJ L

/-- The integrand `funE K L * loopJ L / (L + 4)`. -/
noncomputable def intU1 (K L : ℝ) : ℝ := funE K L * loopJ L / (L + 4)

/-- The integrand `funN K L * loopJ L`. -/
noncomputable def intV0 (K L : ℝ) : ℝ := funN K L * loopJ L

/-- The integrand `funN K L * loopJ L / (L + 4)`. -/
noncomputable def intV1 (K L : ℝ) : ℝ := funN K L * loopJ L / (L + 4)

/-- The integrand `funF K L * loopJ L / (L + 4)`. -/
noncomputable def intF (K L : ℝ) : ℝ := funF K L * loopJ L / (L + 4)

/-- The integrand `funQ K L * loopJ L * L`. -/
noncomputable def intQL (K L : ℝ) : ℝ := funQ K L * loopJ L * L

/-- The integrand `(funQ K L * L ^ 2 - loopJ K / 2) * loopJ L`. -/
noncomputable def intX (K L : ℝ) : ℝ := (funQ K L * L ^ 2 - loopJ K / 2) * loopJ L

/-- The integrand `funQ K L * loopJ L`. -/
noncomputable def intQ0 (K L : ℝ) : ℝ := funQ K L * loopJ L

/-- The integrand `funA K L * loopJ L`. -/
noncomputable def intB0 (K L : ℝ) : ℝ := funA K L * loopJ L

/-- The integrand `funA K L * (1 + loopJ L) / (L + 4)`. -/
noncomputable def intS (K L : ℝ) : ℝ := funA K L * (1 + loopJ L) / (L + 4)

/-! ### Derivatives of products -/

theorem mono0 {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => f x * g x) (f' * g x + f x * g') x := hf.mul hg

theorem mono1 {f J g : ℝ → ℝ} {f' J' g' x : ℝ} (hf : HasDerivAt f f' x) (hJ : HasDerivAt J J' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => f x * J x * g x) (f' * J x * g x + f x * J' * g x + f x * J x * g') x :=
  ((hf.mul hJ).mul hg).congr_deriv (by simp only [Pi.mul_apply]; ring)

theorem mono2 {f J g : ℝ → ℝ} {f' J' g' x : ℝ} (hf : HasDerivAt f f' x) (hJ : HasDerivAt J J' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun x => f x * J x ^ 2 * g x)
      (f' * J x ^ 2 * g x + f x * (2 * J x * J') * g x + f x * J x ^ 2 * g') x :=
  ((hf.mul (hJ.pow 2)).mul hg).congr_deriv (by 
    simp only [Pi.mul_apply, Pi.pow_apply]; push_cast; ring)

theorem pow0 (x : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
theorem pow1 (x : ℝ) : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
theorem pow2 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x ^ 1) x := by
  simpa using hasDerivAt_pow 2 x
theorem pow3 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
  simpa using hasDerivAt_pow 3 x
theorem pow4 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := by
  simpa using hasDerivAt_pow 4 x
theorem pow5 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 5) (5 * x ^ 4) x := by
  simpa using hasDerivAt_pow 5 x
theorem inv0 {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => 1 / x) (-1 / x ^ 2) x := by
  simpa only [one_div, neg_div] using hasDerivAt_inv hx.ne'
theorem inv1 {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => 1 / (x + 4)) (-1 / (x + 4) ^ 2) x := by
  have h4 : x + 4 ≠ 0 := by positivity
  refine (HasDerivAt.fun_div (hasDerivAt_const x (1 : ℝ))
    ((hasDerivAt_id' x).add_const 4) h4).congr_deriv ?_
  field_simp; ring
theorem inv2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => 1 / (x + 4) ^ 2) (-2 / (x + 4) ^ 3) x := by
  have h4 : x + 4 ≠ 0 := by positivity
  refine (HasDerivAt.fun_div (hasDerivAt_const x (1 : ℝ))
    (((hasDerivAt_id' x).add_const 4).fun_pow 2) (pow_ne_zero 2 h4)).congr_deriv ?_
  field_simp; ring

theorem lam_comm (K L : ℝ) : lam L K = lam K L := by unfold lam; ring
theorem lam_pos {K L : ℝ} (hK : 0 < K) (hL : 0 < L) : 0 < lam K L := by unfold lam; positivity

theorem nonzero {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) : K ≠ 0 ∧ L ≠ 0 ∧ K + 4 ≠ 0 ∧
    L + 4 ≠ 0 ∧ K + 16 ≠ 0 ∧ K + L + 4 ≠ 0 ∧ L + K + 4 ≠ 0 ∧ K - L ≠ 0 ∧ L - K ≠ 0 ∧ lam K L ≠ 0 :=
  ⟨hK.ne', hL.ne', by positivity, by positivity, by positivity, by positivity, by positivity,
    sub_ne_zero.mpr hKL, sub_ne_zero.mpr hKL.symm, (lam_pos hK hL).ne'⟩

end QED.FourLoop.DressedLoop.Num

end
