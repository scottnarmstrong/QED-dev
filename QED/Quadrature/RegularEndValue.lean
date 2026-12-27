/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The value of the integral up to a regular singular end point

The solution is known approximately at the point `1`. The finite sum of elementary integrals is a
rational number, which the kernel computes exactly with natural numbers. `Data.value` bounds the
difference of the integral and the given rational numbers.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Polynomial Finset Residual Matrix

/-- The start values and the result. -/
structure StartData where
  /-- the values of the solution at `1`, multiplied by `2 ^ P` -/
  P : ℕ
  z : List Num
  /-- the bounds of their errors, multiplied by `2 ^ P` -/
  del : List ℕ
  /-- the errors of the coordinates are at most `2 ^ (-tS)`, the coordinates at most `2 ^ (-tB)` -/
  tS : ℕ
  tB : ℕ
  /-- a common multiple of the denominators of the columns of `U` -/
  Tt : ℕ
  /-- a common multiple of the denominators of the exponents -/
  Lc : ℕ
  /-- the results, multiplied by `2 ^ Q` -/
  Q : ℕ
  A : List Num
  /-- the bounds of the numerators of the exponents -/
  lo : ℕ
  top : ℕ

noncomputable section

/-- The integer of a number. -/
def Num.z (x : Num) : ℤ := (x.p : ℤ) - x.n

/-- The absolute value of the integer of a number. -/
def mag (x : Num) : ℕ := Nat.add (Nat.sub x.p x.n) (Nat.sub x.n x.p)

/-- The same number with a valid bound for a constant. -/
def wrap (x : Num) : Num := ⟨x.p, x.n, Nat.add x.p x.n⟩

/-- The value at `1` of a packed polynomial. -/
def atOne (a : ℕ) (c : Code) : Num := wrap ⟨up a 0 c, Nat.mul c.len (half a), 0⟩

/-- The coefficient of index `t` of a packed polynomial. -/
def coefN (a : ℕ) (c : Code) (t : ℕ) : Num :=
  cond (Nat.ble (Nat.succ t) c.len) ⟨digit a c.code t, half a, 0⟩ zero

/-- The sum of `f i` for `i < n`. -/
def numSum (f : ℕ → Num) (n : ℕ) : Num := Nat.rec zero (fun i s => add s (f i)) n

/-- The number with the sign `(-1) ^ k`. -/
def sign (k : ℕ) (x : Num) : Num := cond (Nat.beq (Nat.mod k 2) 0) x (neg x)

theorem mag_eq (x : Num) : (mag x : ℤ) = |x.z| := by
  have h : mag x = (x.p - x.n) + (x.n - x.p) := rfl
  rw [h, Num.z]
  rcases le_total x.p x.n with h' | h'
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

theorem z_zero : zero.z = 0 := by simp [Num.z, zero]
theorem z_add (x y : Num) : (add x y).z = x.z + y.z := by simp [Num.z, add]; ring
theorem z_neg (x : Num) : (neg x).z = -x.z := by simp [Num.z, neg]
theorem z_mul (x y : Num) : (mul x y).z = x.z * y.z := by simp [Num.z, mul]; ring
theorem z_scale (c : ℕ) (x : Num) : (scale c x).z = c * x.z := by simp [Num.z, scale]; ring

theorem z_sum (f : ℕ → Num) (n : ℕ) : (numSum f n).z = ∑ i ∈ range n, (f i).z := by
  induction n with
  | zero => exact z_zero
  | succ n ih => rw [sum_range_succ, ← ih, ← z_add]; rfl

theorem z_sign (k : ℕ) (x : Num) : (sign k x).z = (-1) ^ k * x.z := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h' : sign k x = x := by unfold sign; rw [show Nat.mod k 2 = 0 from h]; rfl
    rw [h', Even.neg_one_pow (Nat.even_iff.mpr h), one_mul]
  · have h' : sign k x = neg x := by unfold sign; rw [show Nat.mod k 2 = 1 from h]; rfl
    rw [h', Odd.neg_one_pow (Nat.odd_iff.mpr h), z_neg]; ring

theorem z_coefN (a : ℕ) (c : Code) (t : ℕ) : (coefN a c t).z = (poly a c).coeff t := by
  rw [coeff_poly, coefN]
  by_cases h : t < c.len
  · have : Nat.ble (Nat.succ t) c.len = true := Nat.ble_eq.mpr h
    rw [this, ite_eq_left h]; rfl
  · have : Nat.ble (Nat.succ t) c.len = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    rw [this, ite_eq_right h]; exact z_zero

theorem is_wrap (x : Num) : Is 1 (wrap x) (C x.z) := by
  refine ⟨by simp [wrap, Num.z], ?_⟩
  have := (Bd.monomial x.z 0).mono (n := x.p + x.n) (by unfold Num.z; omega)
  rwa [pow_zero, mul_one] at this

theorem z_dot {α β : Type} {f : α → Num} {g : β → Num} {z : α} {z' : β} (hz : (f z).m = 0)
    (hz' : (g z').m = 0) {n : ℕ} {l : List α} {l' : List β} (h : l.length ≤ n)
    (hf : ∀ c, Is 1 (f c) (C (f c).z)) (hg : ∀ c, Is 1 (g c) (C (g c).z)) :
    (dot f g l l').z = ∑ k ∈ range n, (f (nth z l k)).z * (g (nth z' l' k)).z := by
  have := (is_dot hz hz' n l l' (fun k => C (f (nth z l k)).z) (fun k => C (g (nth z' l' k)).z)
    h (fun k _ => hf _) (fun k _ => hg _)).1
  rw [Num.z, this, eval_finsetSum]
  exact sum_congr rfl fun k _ => by rw [eval_mul, eval_C, eval_C]

theorem z_atOne (a : ℕ) (c : Code) : (atOne a c).z = (poly a c).eval 1 := by
  have h : up a 0 c = ∑ k ∈ range c.len, digit a c.code k := by
    rw [up, spread_eq]; simp
  rw [atOne, wrap, Num.z, poly, eval_finsetSum, h]
  simp only [Nat.mul_eq, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, coef,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

namespace Data

variable (d : Data) (ρ : RowData) (σ : StartData)

/-- The coordinates of the start value, and their products with the powers of the nilpotent
matrix. -/
def vec (s : ℕ) : List Num :=
  Nat.rec (tab (fun i => dot (atOne d.a) wrap (nth [] d.S i) σ.z) d.n 0)
    (fun _ v => tab (fun i => dot wrap wrap (nth [] d.nilp i) v) d.n 0) s

/-- The double of the exponent plus two. -/
def dexp (i t : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul 2 t) (nth 0 d.f i)) 2) (Nat.add d.h (Nat.mul 2 ρ.rho))

/-- The sum over the powers of `x`, for the power `l` of the logarithm. -/
def inner (k i l : ℕ) : Num :=
  numSum (fun t => cond (Nat.beq (d.dexp ρ i t) 0) zero
    (scale (Nat.pow (Nat.div σ.Lc (d.dexp ρ i t)) (Nat.succ l))
      (coefN ρ.b (lead ρ k i) t))) ρ.T

/-- The factor of a term. -/
def fac (k i s : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.div σ.Tt (nth 0 d.tau i)) (Nat.pow d.M (Nat.sub (2 ^ d.sq) s)))
    (Nat.mul (Nat.mul (Nat.div (k + s).factorial s.factorial) (Nat.pow 2 (Nat.succ (k + s))))
      (Nat.pow σ.Lc (Nat.sub (ρ.K + 2 ^ d.sq) (Nat.succ (k + s)))))

/-- The numerator of the contribution of one row. -/
def rowValue (r k : ℕ) : Num :=
  numSum (fun i => numSum (fun s => scale (d.fac ρ σ k i s)
    (sign (k + s) (mul (d.inner ρ σ r i (k + s)) (nth zero (d.vec σ s) i)))) (2 ^ d.sq)) d.n

/-- The denominator of the result. -/
def dnm : ℕ := Nat.mul (Nat.mul ρ.sig σ.Tt) (Nat.mul (Nat.mul (Nat.pow d.M (2 ^ d.sq))
  (Nat.pow 2 σ.P)) (Nat.pow σ.Lc (ρ.K + 2 ^ d.sq)))

/-- The numerator of the result with the number `a`. -/
def numer (a : ℕ) : Num := numSum (fun k => d.rowValue ρ σ (Nat.add (Nat.mul a ρ.K) k) k) ρ.K

/-- The test of the results. -/
def testValue : Bool :=
  all (fun a => and
    (Nat.ble (Nat.add (Nat.mul (d.numer ρ σ a).p (Nat.pow 2 σ.Q))
        (Nat.mul (nth zero σ.A a).n (d.dnm ρ σ)))
      (Nat.add (Nat.add (Nat.mul (d.numer ρ σ a).n (Nat.pow 2 σ.Q))
        (Nat.mul (nth zero σ.A a).p (d.dnm ρ σ))) (d.dnm ρ σ)))
    (Nat.ble (Nat.add (Nat.mul (d.numer ρ σ a).n (Nat.pow 2 σ.Q))
        (Nat.mul (nth zero σ.A a).p (d.dnm ρ σ)))
      (Nat.add (Nat.add (Nat.mul (d.numer ρ σ a).p (Nat.pow 2 σ.Q))
        (Nat.mul (nth zero σ.A a).n (d.dnm ρ σ))) (d.dnm ρ σ)))) 0 ρ.C

/-- The test of the common multiples, of the exponents and of the start values. -/
def testStart : Bool :=
  and (and (Nat.ble 1 σ.Tt) (Nat.ble 1 σ.Lc))
    (all (fun i => and
      (and (Nat.beq (Nat.mul (Nat.div σ.Tt (nth 0 d.tau i)) (nth 0 d.tau i)) σ.Tt)
        (and (Nat.ble σ.lo (nth 0 d.f i)) (Nat.ble (nth 0 d.f i) σ.top)))
      (and (all (fun t => or (Nat.beq (d.dexp ρ i t) 0)
          (Nat.beq (Nat.mul (Nat.div σ.Lc (d.dexp ρ i t)) (d.dexp ρ i t)) σ.Lc)) 0 ρ.T)
        (and (Nat.ble (Nat.mul (Nat.pow 2 σ.tS) (natSum (fun j =>
            Nat.mul (mag (atOne d.a (d.s i j))) (nth 0 σ.del j)) d.n))
              (Nat.mul (Nat.pow 2 σ.P) (d.wn i)))
          (Nat.ble (Nat.mul (Nat.pow 2 σ.tB) (mag (nth zero (d.vec σ 0) i)))
            (Nat.mul (Nat.pow 2 σ.P) (d.wn i)))))) 0 d.n)

/-- The absolute value of a number. -/
def absN (x : Num) : Num := wrap ⟨mag x, 0, 0⟩

/-- The bounds of the errors of the coordinates of the start value, and their products with the
powers of the matrix of the absolute values of the nilpotent matrix. -/
def errVec (s : ℕ) : List Num :=
  Nat.rec (tab (fun i => dot (fun c => absN (atOne d.a c)) (fun t => wrap ⟨t, 0, 0⟩)
      (nth [] d.S i) σ.del) d.n 0)
    (fun _ v => tab (fun i => dot absN wrap (nth [] d.nilp i) v) d.n 0) s

/-- The sum of the absolute values over the powers of `x`. -/
def errInner (k i l : ℕ) : Num :=
  numSum (fun t => cond (Nat.beq (d.dexp ρ i t) 0) zero
    (scale (Nat.pow (Nat.div σ.Lc (d.dexp ρ i t)) (Nat.succ l))
      (absN (coefN ρ.b (lead ρ k i) t)))) ρ.T

/-- The influence of the errors of the start values in one row. -/
def errRow (r k : ℕ) : Num :=
  numSum (fun i => numSum (fun s => scale (d.fac ρ σ k i s)
    (mul (d.errInner ρ σ r i (k + s)) (nth zero (d.errVec σ s) i))) (2 ^ d.sq)) d.n

/-- The numerator of the influence of the errors of the start values. -/
def errSum : Num := numSum (fun a => numSum (fun k =>
  d.errRow ρ σ (Nat.add (Nat.mul a ρ.K) k) k) ρ.K) ρ.C

/-- **The test of the influence of the errors of the start values**: it is at most
`2 ^ (-t)`. -/
def testError (t : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow 2 t) (d.errSum ρ σ).p) (Nat.add (d.dnm ρ σ)
    (Nat.mul (Nat.pow 2 t) (d.errSum ρ σ).n))

variable {d ρ σ}

/-- The approximate start values. -/
def zr (d : Data) (σ : StartData) : Fin d.n → ℝ := fun j => ((nth zero σ.z j).z : ℝ) / 2 ^ σ.P
/-- The approximate coordinates of the start value. -/
def gam (d : Data) (σ : StartData) : Fin d.n → ℝ := d.mS 1 *ᵥ zr d σ

theorem mS_one (i j : Fin d.n) : d.mS 1 i j = ((atOne d.a (d.s i j)).z : ℝ) := by
  rw [mS, of_apply, z_atOne, aeval_def, eval₂_at_one]; simp

theorem vec_spec (h : Passed d) : ∀ (s : ℕ) (i : Fin d.n),
    ((nth zero (d.vec σ s) i).z : ℝ) = (d.M : ℝ) ^ s * 2 ^ σ.P * (d.mL ^ s *ᵥ gam d σ) i
  | 0, i => by
    have hl := (good (h.row i i.2)).length
    have e : d.vec σ 0 = tab (fun i => dot (atOne d.a) wrap (nth [] d.S i) σ.z) d.n 0 := rfl
    rw [e, nth_tab _ _ _ _ _ i.2, zero_add, z_dot (f := atOne d.a) (g := wrap) (z := nil)
      (z' := zero) (by simp [atOne, wrap, up, spread, nil]) rfl hl (fun c => is_wrap _)
      (fun c => is_wrap _), pow_zero, pow_zero, one_mulVec, one_mul, gam, mulVec, dotProduct,
      mul_sum, Finset.sum_range]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [mS_one, zr]
    have : ((wrap (nth zero σ.z j)).z : ℝ) = ((nth zero σ.z j).z : ℝ) := rfl
    rw [this]
    field_simp
    exact mul_comm _ _
  | s + 1, i => by
    have ih := vec_spec h s
    obtain ⟨hM, hL⟩ := mL_eq h.nil fun i hi => (good (h.row i hi)).kap
    have hM' : (d.M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hl := (isM_nilp d).1 i
    have e : d.vec σ (s + 1) =
      tab (fun i => dot wrap wrap (nth [] d.nilp i) (d.vec σ s)) d.n 0 := rfl
    rw [e, nth_tab _ _ _ _ _ i.2, zero_add, z_dot (f := wrap) (g := wrap)
      (z := zero) (z' := zero) rfl rfl hl
      (fun c => is_wrap _) (fun c => is_wrap _), Finset.sum_range, pow_succ' d.mL,
      ← mulVec_mulVec, mulVec, dotProduct, mul_sum]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    have h₁ : ((wrap (nth zero (nth [] d.nilp i) j)).z : ℝ) = d.M * d.mL i j := by
      have h₂ := ((isM_nilp d).2 i j).1
      rw [eval_C] at h₂
      have h₃ : (wrap (nth zero (nth [] d.nilp i) j)).z = d.mT i j := h₂
      rw [h₃, hL, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hM', one_mul]
      simp
    have h₄ : ((wrap (nth zero (d.vec σ s) j)).z : ℝ) = ((nth zero (d.vec σ s) j).z : ℝ) := rfl
    rw [h₁, h₄, ih j, pow_succ']
    ring

/-- The facts of `testStart`. -/
structure GoodStart (d : Data) (ρ : RowData) (σ : StartData) (i : ℕ) : Prop where
  tau : σ.Tt / nth 0 d.tau i * nth 0 d.tau i = σ.Tt
  lo : σ.lo ≤ nth 0 d.f i
  top : nth 0 d.f i ≤ σ.top
  exponent : ∀ t < ρ.T, d.dexp ρ i t ≠ 0 → σ.Lc / d.dexp ρ i t * d.dexp ρ i t = σ.Lc
  error : 2 ^ σ.tS * ∑ j ∈ range d.n, mag (atOne d.a (d.s i j)) * nth 0 σ.del j ≤
    2 ^ σ.P * d.wn i
  size : 2 ^ σ.tB * mag (nth zero (d.vec σ 0) i) ≤ 2 ^ σ.P * d.wn i

theorem good_start (h : d.testStart ρ σ = true) :
    0 < σ.Tt ∧ 0 < σ.Lc ∧ ∀ i < d.n, GoodStart d ρ σ i := by
  simp only [testStart, Bool.and_eq_true] at h
  refine ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2, fun i hi => ?_⟩
  have h₁ := all_sound h.2 (Nat.zero_le i) (by simpa using hi)
  simp only [Bool.and_eq_true, natSum_eq] at h₁
  obtain ⟨⟨h₂, h₃, h₄⟩, h₅, h₆, h₇⟩ := h₁
  refine ⟨Nat.eq_of_beq_eq_true h₂, Nat.le_of_ble_eq_true h₃, Nat.le_of_ble_eq_true h₄,
    fun t ht hu => ?_, Nat.le_of_ble_eq_true h₆, Nat.le_of_ble_eq_true h₇⟩
  have := all_sound h₅ (Nat.zero_le t) (by simpa using ht)
  rw [Bool.or_eq_true] at this
  exact Nat.eq_of_beq_eq_true (this.resolve_left fun h' => hu (Nat.eq_of_beq_eq_true h'))

theorem expo_spec (i : Fin d.n) (t : ℕ) :
    (-1 < (t : ℝ) - ρ.rho + d.ex i ↔ d.dexp ρ i t ≠ 0) ∧
      (d.dexp ρ i t ≠ 0 → (t : ℝ) - ρ.rho + d.ex i + 1 = (d.dexp ρ i t : ℕ) / 2) := by
  have h : d.dexp ρ i t = 2 * t + nth 0 d.f i + 2 - (d.h + 2 * ρ.rho) := rfl
  have key : d.dexp ρ i t ≠ 0 →
      (t : ℝ) - ρ.rho + d.ex i + 1 = (d.dexp ρ i t : ℕ) / 2 := by
    intro h'
    have h₁ : d.dexp ρ i t + (d.h + 2 * ρ.rho) = 2 * t + nth 0 d.f i + 2 := by omega
    have h₂ : ((d.dexp ρ i t : ℕ) : ℝ) + (d.h + 2 * ρ.rho) = 2 * t + (nth 0 d.f i : ℕ) + 2 := by
      exact_mod_cast h₁
    unfold ex
    linarith
  refine ⟨⟨fun h' h₀ => ?_, fun h' => ?_⟩, key⟩
  · have h₁ : 2 * t + nth 0 d.f i + 2 ≤ d.h + 2 * ρ.rho := by omega
    have h₂ : 2 * (t : ℝ) + (nth 0 d.f i : ℕ) + 2 ≤ d.h + 2 * ρ.rho := by exact_mod_cast h₁
    unfold ex at h'
    linarith
  · have h₁ : (0 : ℝ) < (d.dexp ρ i t : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h'
    linarith [key h']

/-- The contribution of one term. -/
def part (d : Data) (ρ : RowData) (σ : StartData) (r k t : ℕ) (i : Fin d.n) (s : ℕ) : ℝ :=
  if d.dexp ρ i t = 0 then 0 else d.mQ ρ r t i * ((d.mL ^ s *ᵥ gam d σ) i / s.factorial) *
    moment (t - ρ.rho + d.ex i) 1 (k + s)

theorem term_alg {c v Tq τ Mr Ms Lq u Lr P2 S f fs sg : ℝ} (l : ℕ) (h₁ : Tq ≠ 0) (h₂ : τ ≠ 0)
    (h₃ : Mr ≠ 0) (h₄ : Ms ≠ 0) (h₅ : Lq ≠ 0) (h₆ : u ≠ 0) (h₇ : Lr ≠ 0) (h₈ : P2 ≠ 0)
    (h₉ : S ≠ 0) (h₀ : fs ≠ 0) :
    Tq * Mr * (f * 2 ^ (l + 1) * Lr) * (sg * (Lq ^ (l + 1) * c * (Ms * P2 * v))) /
      (S * (Tq * τ) * (Mr * Ms * P2 * (Lr * (Lq * u) ^ (l + 1)))) =
        c / (S * τ) * (v / fs) * (sg * (f * fs) / (u / 2) ^ (l + 1)) := by
  rw [mul_pow, div_pow]
  field_simp

theorem quotient (h : Passed d) (hσ : d.testStart ρ σ = true) (hs : 0 < ρ.sig) {k t s : ℕ}
    (i : Fin d.n) (hk : k < ρ.K) (ht : t < ρ.T) (hs' : s < 2 ^ d.sq) (h₀ : d.dexp ρ i t ≠ 0)
    (sg c v : ℝ) :
    ((d.fac ρ σ k i s : ℕ) : ℝ) * (sg * (((Nat.pow (Nat.div σ.Lc (d.dexp ρ i t))
      (Nat.succ (k + s)) : ℕ) : ℝ) * c * ((d.M : ℝ) ^ s * 2 ^ σ.P * v))) / (d.dnm ρ σ : ℕ) =
      c / (ρ.sig * (nth 0 d.tau i : ℕ)) * (v / s.factorial) *
        (sg * (k + s).factorial / ((d.dexp ρ i t : ℕ) / 2) ^ (k + s + 1)) := by
  obtain ⟨hT, hL, hg⟩ := good_start hσ
  have hi := hg i i.2
  have hu : ((d.dexp ρ i t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h₀
  rw [dnm, fac]
  have hM : (d.M : ℝ) ≠ 0 := by
    exact_mod_cast (mL_eq h.nil fun i hi => (good (h.row i hi)).kap).1.ne'
  have hτ : ((nth 0 d.tau i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (good (h.row i i.2)).tau.ne'
  have hs₀ : (ρ.sig : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have e₁ : (σ.Tt : ℝ) = ((σ.Tt / nth 0 d.tau i : ℕ) : ℝ) * (nth 0 d.tau i : ℕ) := by
    exact_mod_cast hi.tau.symm
  have e₂ : (σ.Lc : ℝ) = ((σ.Lc / d.dexp ρ i t : ℕ) : ℝ) * (d.dexp ρ i t : ℕ) := by
    exact_mod_cast (hi.exponent t ht h₀).symm
  have e₃ : (d.M : ℝ) ^ 2 ^ d.sq = (d.M : ℝ) ^ (2 ^ d.sq - s) * d.M ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs'.le]
  have e₄ : (σ.Lc : ℝ) ^ (ρ.K + 2 ^ d.sq) =
      (σ.Lc : ℝ) ^ (ρ.K + 2 ^ d.sq - (k + s + 1)) * σ.Lc ^ (k + s + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have e₅ : ((k + s).factorial : ℝ) = (((k + s).factorial / s.factorial : ℕ) : ℝ) *
      s.factorial := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))).symm
  have hLc : (σ.Lc : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hTt : (σ.Tt : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hLq : ((σ.Lc / d.dexp ρ i t : ℕ) : ℝ) ≠ 0 := fun h' => hLc (by rw [e₂, h', zero_mul])
  have hTq : ((σ.Tt / nth 0 d.tau i : ℕ) : ℝ) ≠ 0 := fun h' => hTt (by rw [e₁, h', zero_mul])
  have hs₁ : (s.factorial : ℝ) ≠ 0 := by positivity
  have ed (a b : ℕ) : Nat.div a b = a / b := rfl
  simp only [Nat.mul_eq, Nat.pow_eq, ed, Nat.sub_eq, Nat.succ_eq_add_one]
  push_cast
  rw [e₃, e₄, e₅, e₁, e₂]
  exact term_alg (k + s) hTq hτ (pow_ne_zero _ hM) (pow_ne_zero _ hM) hLq hu
    (pow_ne_zero _ (mul_ne_zero hLq hu)) (by positivity) hs₀ hs₁

theorem part_eq (h : Passed d) (hσ : d.testStart ρ σ = true) (hs : 0 < ρ.sig) {r k t s : ℕ}
    (i : Fin d.n) (hk : k < ρ.K) (ht : t < ρ.T) (hs' : s < 2 ^ d.sq) :
    (((d.fac ρ σ k i s : ℕ) : ℝ) * ((-1) ^ (k + s) *
      ((cond (Nat.beq (d.dexp ρ i t) 0) zero (scale (Nat.pow (Nat.div σ.Lc (d.dexp ρ i t))
        (Nat.succ (k + s))) (coefN ρ.b (lead ρ r i) t))).z *
          ((nth zero (d.vec σ s) i).z : ℝ)))) / (d.dnm ρ σ : ℕ) = part d ρ σ r k t i s := by
  rw [part]
  rcases Nat.eq_zero_or_pos (d.dexp ρ i t) with h₀ | h₀
  · rw [h₀, ite_eq_left rfl]
    have : (cond (Nat.beq 0 0) zero (scale (Nat.pow (Nat.div σ.Lc 0) (Nat.succ (k + s)))
      (coefN ρ.b (lead ρ r i) t))).z = 0 := z_zero
    rw [this]; simp
  · have h₁ : Nat.beq (d.dexp ρ i t) 0 = false := beq_false h₀.ne'
    rw [h₁, Bool.cond_false, z_scale, z_coefN, vec_spec h, ite_eq_right h₀.ne',
      moment_one ((expo_spec i t).1.mpr h₀.ne'), (expo_spec i t).2 h₀.ne', mQ,
      ← quotient h hσ hs i hk ht hs' h₀.ne']
    push_cast
    rfl

/-- The contribution of one row. -/
theorem rowValue_eq (h : Passed d) (hσ : d.testStart ρ σ = true) (hs : 0 < ρ.sig) (r : ℕ) {k : ℕ}
    (hk : k < ρ.K) : ((d.rowValue ρ σ r k).z : ℝ) / (d.dnm ρ σ : ℕ) =
      ∑ i : Fin d.n, ∑ s ∈ range (2 ^ d.sq), ∑ t ∈ range ρ.T, part d ρ σ r k t i s := by
  rw [rowValue, z_sum, Finset.sum_range]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [z_sum]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun s hs' => ?_
  rw [z_scale, z_sign, z_mul, inner, z_sum]
  push_cast
  rw [sum_mul, mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun t ht => ?_
  exact part_eq h hσ hs i hk (mem_range.mp ht) (mem_range.mp hs')

/-- The finite sum of the elementary integrals. -/
theorem finite_sum (h : Passed d) (hσ : d.testStart ρ σ = true) (hs : 0 < ρ.sig) (l : ℕ → ℝ) :
    ∑ i ∈ indices d.n ρ.K ρ.T (2 ^ d.sq) with -1 < (expo d.ex ρ.rho i).1,
      (∑ j, coeff d.mL (d.fullQ ρ l) i j * gam d σ j) *
        moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2 =
      ∑ a ∈ range ρ.C, l a * (((d.numer ρ σ a).z : ℝ) / (d.dnm ρ σ : ℕ)) := by
  classical
  have h₁ (i : Index d.n) : (if -1 < (expo d.ex ρ.rho i).1 then
      (∑ j, coeff d.mL (d.fullQ ρ l) i j * gam d σ j) *
        moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2 else 0) =
      ∑ a ∈ range ρ.C, l a * part d ρ σ (a * ρ.K + i.1.1) i.1.1 i.1.2 i.2.1 i.2.2 := by
    have h₂ : ∑ j, coeff d.mL (d.fullQ ρ l) i j * gam d σ j =
        ∑ a ∈ range ρ.C, l a * (d.mQ ρ (a * ρ.K + i.1.1) i.1.2 i.2.1 *
          ((d.mL ^ i.2.2 *ᵥ gam d σ) i.2.1 / i.2.2.factorial)) := by
      have h₃ : ∑ j, coeff d.mL (d.fullQ ρ l) i j * gam d σ j = d.fullQ ρ l i.1.1 i.1.2 i.2.1 *
          ((d.mL ^ i.2.2 *ᵥ gam d σ) i.2.1 / i.2.2.factorial) := by
        rw [mulVec, dotProduct, sum_div, mul_sum]
        exact sum_congr rfl fun j _ => by rw [coeff]; ring
      rw [h₃, fullQ, Finset.sum_apply, sum_mul]
      exact sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rcases eq_or_ne (d.dexp ρ i.2.1 i.1.2) 0 with h₀ | h₀
    · have h₅ : ¬ -1 < (expo d.ex ρ.rho i).1 := fun h' => (expo_spec i.2.1 i.1.2).1.mp h' h₀
      rw [ite_eq_right h₅]
      exact (sum_eq_zero fun a _ => by rw [part, ite_eq_left h₀, mul_zero]).symm
    · have h₅ : -1 < (expo d.ex ρ.rho i).1 := (expo_spec i.2.1 i.1.2).1.mpr h₀
      rw [ite_eq_left h₅, h₂, sum_mul]
      exact sum_congr rfl fun a _ => by rw [part, ite_eq_right h₀, expo]; ring
  rw [sum_filter, sum_congr rfl fun i _ => h₁ i, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, numer, z_sum]
  push_cast
  rw [sum_div]
  congr 1
  rw [indices, sum_product, sum_product]
  refine sum_congr rfl fun k hk => ?_
  rw [show Nat.add (Nat.mul a ρ.K) k = a * ρ.K + k from rfl,
    rowValue_eq h hσ hs _ (mem_range.mp hk), sum_comm]
  simp only [sum_product]

/-! ### The influence of the errors of the start values -/

theorem z_absN (x : Num) : (absN x).z = |x.z| := by
  rw [← mag_eq]; simp [absN, wrap, Num.z]

/-- The bounds of the errors of the coordinates. -/
def dlt (d : Data) (σ : StartData) : Fin d.n → ℝ :=
  fun i => ∑ j, |d.mS 1 i j| * ((nth 0 σ.del j : ℕ) / 2 ^ σ.P)

/-- The matrix of the absolute values. -/
def mabs (d : Data) : Matrix (Fin d.n) (Fin d.n) ℝ := of fun i j => |d.mL i j|

theorem errVec_spec (h : Passed d) : ∀ (s : ℕ) (i : Fin d.n),
    ((nth zero (d.errVec σ s) i).z : ℝ) = (d.M : ℝ) ^ s * 2 ^ σ.P * (mabs d ^ s *ᵥ dlt d σ) i
  | 0, i => by
    have hl := (good (h.row i i.2)).length
    have e : d.errVec σ 0 = tab (fun i => dot (fun c => absN (atOne d.a c))
      (fun t => wrap ⟨t, 0, 0⟩) (nth [] d.S i) σ.del) d.n 0 := rfl
    rw [e, nth_tab _ _ _ _ _ i.2, zero_add, z_dot (f := fun c => absN (atOne d.a c))
      (g := fun t => wrap ⟨t, 0, 0⟩) (z := nil) (z' := 0)
      (by simp [absN, mag, atOne, wrap, up, spread, nil]) rfl hl (fun c => is_wrap _)
      (fun c => is_wrap _), pow_zero, pow_zero, one_mulVec, one_mul, dlt, mul_sum,
      Finset.sum_range]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    have h₁ : ((wrap ⟨nth 0 σ.del j, 0, 0⟩).z : ℝ) = (nth 0 σ.del j : ℕ) := by
      simp [wrap, Num.z]
    rw [h₁, z_absN, mS_one, Int.cast_abs]
    have : (2 : ℝ) ^ σ.P ≠ 0 := by positivity
    field_simp
    exact mul_comm _ _
  | s + 1, i => by
    have ih := errVec_spec h s
    obtain ⟨hM, hL⟩ := mL_eq h.nil fun i hi => (good (h.row i hi)).kap
    have hM' : (0 : ℝ) < d.M := by exact_mod_cast hM
    have hl := (isM_nilp d).1 i
    have e : d.errVec σ (s + 1) =
      tab (fun i => dot absN wrap (nth [] d.nilp i) (d.errVec σ s)) d.n 0 := rfl
    rw [e, nth_tab _ _ _ _ _ i.2, zero_add, z_dot (f := absN) (g := wrap)
      (z := zero) (z' := zero) rfl rfl hl
      (fun c => is_wrap _) (fun c => is_wrap _), Finset.sum_range, pow_succ' (mabs d),
      ← mulVec_mulVec, mulVec, dotProduct, mul_sum]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    have h₁ : ((absN (nth zero (nth [] d.nilp i) j)).z : ℝ) = d.M * mabs d i j := by
      have h₂ := ((isM_nilp d).2 i j).1
      rw [eval_C] at h₂
      have h₃ : (nth zero (nth [] d.nilp i) j).z = d.mT i j := h₂
      rw [z_absN, h₃, mabs, of_apply, hL, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        abs_mul, abs_of_pos (inv_pos.mpr hM'), ← mul_assoc, mul_inv_cancel₀ hM'.ne', one_mul]
      simp
    have h₄ : ((wrap (nth zero (d.errVec σ s) j)).z : ℝ) =
      ((nth zero (d.errVec σ s) j).z : ℝ) := rfl
    rw [h₁, h₄, ih j, pow_succ']
    ring

/-- The powers of the matrix of the absolute values bound the powers of the matrix. -/
theorem abs_pow_le (d : Data) : ∀ (s : ℕ) (i j : Fin d.n), |(d.mL ^ s) i j| ≤ (mabs d ^ s) i j
  | 0, i, j => by
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | s + 1, i, j => by
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_pow_le d s k j) (abs_nonneg _)

/-- The influence of the errors in one term. -/
def errPart (d : Data) (ρ : RowData) (σ : StartData) (r k t : ℕ) (i : Fin d.n) (s : ℕ) : ℝ :=
  if d.dexp ρ i t = 0 then 0 else
    |d.mQ ρ r t i| * ((mabs d ^ s *ᵥ dlt d σ) i / s.factorial) *
      |moment (t - ρ.rho + d.ex i) 1 (k + s)|

theorem errPart_eq (h : Passed d) (hσ : d.testStart ρ σ = true) (hs : 0 < ρ.sig) {r k t s : ℕ}
    (i : Fin d.n) (hk : k < ρ.K) (ht : t < ρ.T) (hs' : s < 2 ^ d.sq) :
    (((d.fac ρ σ k i s : ℕ) : ℝ) *
      ((cond (Nat.beq (d.dexp ρ i t) 0) zero (scale (Nat.pow (Nat.div σ.Lc (d.dexp ρ i t))
        (Nat.succ (k + s))) (absN (coefN ρ.b (lead ρ r i) t)))).z *
          ((nth zero (d.errVec σ s) i).z : ℝ))) / (d.dnm ρ σ : ℕ) =
      errPart d ρ σ r k t i s := by
  rw [errPart]
  rcases Nat.eq_zero_or_pos (d.dexp ρ i t) with h₀ | h₀
  · rw [h₀, ite_eq_left rfl]
    have : (cond (Nat.beq 0 0) zero (scale (Nat.pow (Nat.div σ.Lc 0) (Nat.succ (k + s)))
      (absN (coefN ρ.b (lead ρ r i) t)))).z = 0 := z_zero
    rw [this]; simp
  · have h₁ : Nat.beq (d.dexp ρ i t) 0 = false := beq_false h₀.ne'
    have hm : |moment (t - ρ.rho + d.ex i) 1 (k + s)| =
        1 * (k + s).factorial / ((d.dexp ρ i t : ℕ) / 2) ^ (k + s + 1) := by
      rw [moment_one ((expo_spec i t).1.mpr h₀.ne'), (expo_spec i t).2 h₀.ne', abs_div, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, abs_of_nonneg (by positivity)]
    have hq : |d.mQ ρ r t i| = |((poly ρ.b (lead ρ r i)).coeff t : ℝ)| /
        (ρ.sig * (nth 0 d.tau i : ℕ)) := by
      rw [mQ, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ.sig * (nth 0 d.tau i : ℕ))]
    rw [h₁, Bool.cond_false, z_scale, z_absN, z_coefN, errVec_spec h, ite_eq_right h₀.ne', hm, hq,
      ← quotient h hσ hs i hk ht hs' h₀.ne', one_mul]
    push_cast
    rfl

/-- The influence of the errors in one row. -/
theorem errRow_eq (h : Passed d) (hσ : d.testStart ρ σ = true) (hs : 0 < ρ.sig) (r : ℕ) {k : ℕ}
    (hk : k < ρ.K) : ((d.errRow ρ σ r k).z : ℝ) / (d.dnm ρ σ : ℕ) =
      ∑ i : Fin d.n, ∑ s ∈ range (2 ^ d.sq), ∑ t ∈ range ρ.T, errPart d ρ σ r k t i s := by
  rw [errRow, z_sum, Finset.sum_range]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [z_sum]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun s hs' => ?_
  rw [z_scale, z_mul, errInner, z_sum]
  push_cast
  rw [sum_mul, mul_sum, sum_div]
  refine sum_congr rfl fun t ht => ?_
  exact errPart_eq h hσ hs i hk (mem_range.mp ht) (mem_range.mp hs')

theorem dnm_pos (h : Passed d) (hσ : d.testStart ρ σ = true) (hs : 0 < ρ.sig) :
    0 < d.dnm ρ σ := by
  obtain ⟨hT, hL, -⟩ := good_start hσ
  have hM := (mL_eq h.nil fun i hi => (good (h.row i hi)).kap).1
  simp only [dnm, Nat.mul_eq, Nat.pow_eq]
  positivity

/-- The influence of the errors of the start values in the finite sum. -/
theorem start_error (h : Passed d) (hσ : d.testStart ρ σ = true) (hs : 0 < ρ.sig) {l : ℕ → ℝ}
    (hl : ∀ a, |l a| ≤ 1) {t : ℕ} (ht : d.testError ρ σ t = true) {γ : Fin d.n → ℝ}
    (hγ : ∀ i, |γ i - gam d σ i| ≤ dlt d σ i) :
    |∑ i ∈ indices d.n ρ.K ρ.T (2 ^ d.sq) with -1 < (expo d.ex ρ.rho i).1,
      (∑ j, coeff d.mL (d.fullQ ρ l) i j * γ j) *
        moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2 -
      ∑ i ∈ indices d.n ρ.K ρ.T (2 ^ d.sq) with -1 < (expo d.ex ρ.rho i).1,
      (∑ j, coeff d.mL (d.fullQ ρ l) i j * gam d σ j) *
        moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2| ≤ 1 / 2 ^ t := by
  classical
  have hdl (i : Fin d.n) : 0 ≤ dlt d σ i := by unfold dlt; positivity
  have h₁ (i : Index d.n) : |(if -1 < (expo d.ex ρ.rho i).1 then
      (∑ j, coeff d.mL (d.fullQ ρ l) i j * γ j) *
        moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2 -
      (∑ j, coeff d.mL (d.fullQ ρ l) i j * gam d σ j) *
        moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2 else 0)| ≤
      ∑ a ∈ range ρ.C, errPart d ρ σ (a * ρ.K + i.1.1) i.1.1 i.1.2 i.2.1 i.2.2 := by
    rcases eq_or_ne (d.dexp ρ i.2.1 i.1.2) 0 with h₀ | h₀
    · have h₅ : ¬ -1 < (expo d.ex ρ.rho i).1 := fun h' => (expo_spec i.2.1 i.1.2).1.mp h' h₀
      rw [ite_eq_right h₅, abs_zero]
      exact (sum_eq_zero fun a _ => by rw [errPart, ite_eq_left h₀]).ge
    · have h₅ : -1 < (expo d.ex ρ.rho i).1 := (expo_spec i.2.1 i.1.2).1.mpr h₀
      have h₂ : |∑ j, coeff d.mL (d.fullQ ρ l) i j * (γ j - gam d σ j)| ≤
          |d.fullQ ρ l i.1.1 i.1.2 i.2.1| *
            ((mabs d ^ i.2.2 *ᵥ dlt d σ) i.2.1 / i.2.2.factorial) := by
        rw [mulVec, dotProduct, sum_div, mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul, coeff, abs_mul, abs_div, Nat.abs_cast, mul_assoc, div_mul_eq_mul_div]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
          (abs_nonneg _)
        exact mul_le_mul (abs_pow_le d _ _ _) (hγ j) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_pow_le d _ _ _))
      have h₃ : |d.fullQ ρ l i.1.1 i.1.2 i.2.1| ≤
          ∑ a ∈ range ρ.C, |d.mQ ρ (a * ρ.K + i.1.1) i.1.2 i.2.1| := by
        rw [fullQ, Finset.sum_apply]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hl a)
      have h₄ : 0 ≤ (mabs d ^ i.2.2 *ᵥ dlt d σ) i.2.1 / i.2.2.factorial := by
        refine div_nonneg ?_ (by positivity)
        rw [mulVec, dotProduct]
        exact sum_nonneg fun j _ =>
          mul_nonneg ((abs_nonneg _).trans (abs_pow_le d _ _ _)) (hdl j)
      rw [ite_eq_left h₅, ← sub_mul, ← sum_sub_distrib, abs_mul]
      simp only [← mul_sub]
      refine (mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right h₃ h₄))
        (abs_nonneg _)).trans_eq ?_
      rw [sum_mul, sum_mul]
      exact sum_congr rfl fun a _ => by rw [errPart, ite_eq_right h₀]; rfl
  have hD' : (0 : ℝ) < (d.dnm ρ σ : ℕ) := by exact_mod_cast dnm_pos h hσ hs
  have h₂ : ((d.errSum ρ σ).z : ℝ) / (d.dnm ρ σ : ℕ) ≤ 1 / 2 ^ t := by
    have h₃ : 2 ^ t * (d.errSum ρ σ).p ≤ d.dnm ρ σ + 2 ^ t * (d.errSum ρ σ).n :=
      Nat.le_of_ble_eq_true ht
    have h₄ : (2 : ℝ) ^ t * (d.errSum ρ σ).p ≤ (d.dnm ρ σ : ℕ) + 2 ^ t * (d.errSum ρ σ).n := by
      exact_mod_cast h₃
    rw [div_le_div_iff₀ hD' (by positivity), Num.z]
    push_cast
    linarith
  refine le_trans ?_ h₂
  rw [← sum_sub_distrib, sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h₁ i).trans (le_of_eq ?_))
  rw [sum_comm, errSum, z_sum]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [z_sum]
  push_cast
  rw [sum_div, indices, sum_product, sum_product]
  refine sum_congr rfl fun k hk => ?_
  rw [show Nat.add (Nat.mul a ρ.K) k = a * ρ.K + k from rfl,
    errRow_eq h hσ hs _ (mem_range.mp hk), sum_comm]
  simp only [sum_product]

/-- The influence of an error of the coefficients. -/
theorem weight_sum (h : Passed d) (h' : PassedRow d ρ) {l : ℕ → ℝ} (hl : ∀ a, |l a| ≤ 1) :
    ∑ i ∈ indices d.n ρ.K ρ.T (2 ^ d.sq) with -1 < (expo d.ex ρ.rho i).1,
      (∑ j, |coeff d.mL (d.fullQ ρ l) i j| * d.rw' j) *
        |moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2| ≤
      ρ.C * 2 ^ ρ.tQ * ∑ k ∈ range ρ.K, ∑ s ∈ range (2 ^ d.sq),
        (1 / 2 ^ d.tL : ℝ) ^ s / s.factorial * ((k + s).factorial * 2 ^ (k + s + 1)) := by
  classical
  have hw := h.normal.weight
  have hθ : d.theta / 2 = 1 / 2 ^ d.tL := by unfold theta; ring
  set B : ℕ → ℕ → ℝ := fun k s =>
    (1 / 2 ^ d.tL : ℝ) ^ s / s.factorial * ((k + s).factorial * 2 ^ (k + s + 1)) with hB
  have hB₀ (k s : ℕ) : 0 ≤ B k s := by simp only [hB]; positivity
  have h₁ : ∀ i ∈ (indices d.n ρ.K ρ.T (2 ^ d.sq)).filter (fun i => -1 < (expo d.ex ρ.rho i).1),
      (∑ j, |coeff d.mL (d.fullQ ρ l) i j| * d.rw' j) *
        |moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2| ≤
      |d.fullQ ρ l i.1.1 i.1.2 i.2.1| * d.rw' i.2.1 * B i.1.1 i.2.2 := by
    intro i hi
    have h₂ := (mem_filter.mp hi).2
    have h₃ : ∑ j, |coeff d.mL (d.fullQ ρ l) i j| * d.rw' j ≤
        |d.fullQ ρ l i.1.1 i.1.2 i.2.1| * ((1 / 2 ^ d.tL) ^ i.2.2 * d.rw' i.2.1 /
          i.2.2.factorial) := by
      have h₄ := norm_pow h.row i.2.2 i.2.1
      rw [hθ] at h₄
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₄
        (by positivity : (0 : ℝ) ≤ i.2.2.factorial)) (abs_nonneg _))
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [coeff, abs_mul, abs_div, Nat.abs_cast]; ring
    have h₅ : |moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2| ≤
        (i.1.1 + i.2.2).factorial * 2 ^ (i.1.1 + i.2.2 + 1) := by
      have h₆ := (expo_spec (ρ := ρ) i.2.1 i.1.2).1.mp h₂
      have h₇ : (expo d.ex ρ.rho i).1 + 1 = (d.dexp ρ i.2.1 i.1.2 : ℕ) / 2 :=
        (expo_spec i.2.1 i.1.2).2 h₆
      have h₈ : (1 : ℝ) ≤ (d.dexp ρ i.2.1 i.1.2 : ℕ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₆
      rw [moment_one h₂, h₇, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Nat.abs_cast, abs_of_pos (by positivity), div_pow, div_div_eq_mul_div]
      exact div_le_self (by positivity) (one_le_pow₀ h₈)
    refine (mul_le_mul h₃ h₅ (abs_nonneg _) ?_).trans (le_of_eq ?_)
    · have := (hw i.2.1).le
      positivity
    · simp only [hB]; ring
  refine (sum_le_sum h₁).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun i _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hw _).le) (hB₀ _ _)).trans ?_)
  rw [indices, sum_product, sum_product, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have h₂ : ∑ t ∈ range ρ.T, ∑ x ∈ (univ : Finset (Fin d.n)) ×ˢ range (2 ^ d.sq),
      |d.fullQ ρ l k t x.1| * d.rw' x.1 * B k x.2 =
        (∑ i, (∑ t ∈ range ρ.T, |d.fullQ ρ l k t i|) * d.rw' i) *
          ∑ s ∈ range (2 ^ d.sq), B k s := by
    simp only [sum_product, ← mul_sum, ← sum_mul]
    rw [sum_comm]
    simp only [← sum_mul]
  exact (le_of_eq h₂).trans (mul_le_mul_of_nonneg_right
    (fullQ_norm h h' hl (mem_range.mp hk)) (sum_nonneg fun s _ => hB₀ k s))

/-- The results are rounded. -/
theorem rounding (h : Passed d) (hσ : d.testStart ρ σ = true) (hs : 0 < ρ.sig)
    (hv : d.testValue ρ σ = true) {l : ℕ → ℝ} (hl : ∀ a, |l a| ≤ 1) :
    |∑ a ∈ range ρ.C, l a * (((d.numer ρ σ a).z : ℝ) / (d.dnm ρ σ : ℕ)) -
      ∑ a ∈ range ρ.C, l a * (((nth zero σ.A a).z : ℝ) / 2 ^ σ.Q)| ≤ ρ.C * (1 / 2 ^ σ.Q) := by
  have hD' : (0 : ℝ) < (d.dnm ρ σ : ℕ) := by exact_mod_cast dnm_pos h hσ hs
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun a ha => ?_)
    (factor_sum hl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ σ.Q)))
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h₂ := all_sound hv (Nat.zero_le a) (by simpa using mem_range.mp ha)
  rw [Bool.and_eq_true] at h₂
  have h₃ : (d.numer ρ σ a).p * 2 ^ σ.Q + (nth zero σ.A a).n * d.dnm ρ σ ≤
      (d.numer ρ σ a).n * 2 ^ σ.Q + (nth zero σ.A a).p * d.dnm ρ σ + d.dnm ρ σ :=
    Nat.le_of_ble_eq_true h₂.1
  have h₄ : (d.numer ρ σ a).n * 2 ^ σ.Q + (nth zero σ.A a).p * d.dnm ρ σ ≤
      (d.numer ρ σ a).p * 2 ^ σ.Q + (nth zero σ.A a).n * d.dnm ρ σ + d.dnm ρ σ :=
    Nat.le_of_ble_eq_true h₂.2
  have h₅ : ((d.numer ρ σ a).p : ℝ) * 2 ^ σ.Q + (nth zero σ.A a).n * (d.dnm ρ σ : ℕ) ≤
      (d.numer ρ σ a).n * 2 ^ σ.Q + (nth zero σ.A a).p * (d.dnm ρ σ : ℕ) +
        (d.dnm ρ σ : ℕ) := by exact_mod_cast h₃
  have h₆ : ((d.numer ρ σ a).n : ℝ) * 2 ^ σ.Q + (nth zero σ.A a).p * (d.dnm ρ σ : ℕ) ≤
      (d.numer ρ σ a).p * 2 ^ σ.Q + (nth zero σ.A a).n * (d.dnm ρ σ : ℕ) +
        (d.dnm ρ σ : ℕ) := by exact_mod_cast h₄
  rw [div_sub_div _ _ hD'.ne' (by positivity), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (d.dnm ρ σ : ℕ) * 2 ^ σ.Q),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold Num.z
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem mag_cast (x : Num) : ((mag x : ℕ) : ℝ) = |(x.z : ℝ)| := by
  exact_mod_cast congrArg (Int.cast (R := ℝ)) (mag_eq x)

/-- The errors of the coordinates. -/
theorem coordinate_error {z : Fin d.n → ℝ}
    (hz : ∀ j, |z j - zr d σ j| ≤ (nth 0 σ.del j : ℕ) / 2 ^ σ.P) (i : Fin d.n) :
    |(d.mS 1 *ᵥ z) i - gam d σ i| ≤ dlt d σ i := by
  have h₂ : (d.mS 1 *ᵥ z) i - gam d σ i = ∑ j, d.mS 1 i j * (z j - zr d σ j) := by
    rw [gam, mulVec, mulVec, dotProduct, dotProduct, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h₂, dlt]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)

/-- The size of the coordinates. -/
theorem coordinate_size (h : Passed d) (hσ : d.testStart ρ σ = true) {z : Fin d.n → ℝ}
    (hz : ∀ j, |z j - zr d σ j| ≤ (nth 0 σ.del j : ℕ) / 2 ^ σ.P) (i : Fin d.n) :
    |(d.mS 1 *ᵥ z) i| ≤ d.rw' i * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) := by
  have hP₀ : (0 : ℝ) < 2 ^ σ.P := by positivity
  have hi := (good_start hσ).2.2 i i.2
  have h₁ : dlt d σ i ≤ d.rw' i * (1 / 2 ^ σ.tS) := by
    have h₃ : dlt d σ i =
        (∑ j ∈ range d.n, mag (atOne d.a (d.s i j)) * nth 0 σ.del j : ℕ) / 2 ^ σ.P := by
      rw [dlt, Finset.sum_range, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [mS_one, ← mag_cast]
      push_cast
      rw [mul_div_assoc]
    rw [h₃, mul_one_div, div_le_div_iff₀ hP₀ (by positivity), rw']
    have : (2 : ℝ) ^ σ.tS * (∑ j ∈ range d.n, mag (atOne d.a (d.s i j)) * nth 0 σ.del j : ℕ) ≤
      2 ^ σ.P * (d.wn i : ℕ) := by exact_mod_cast hi.error
    linarith
  have h₂ : |gam d σ i| ≤ d.rw' i * (1 / 2 ^ σ.tB) := by
    have h₂ := vec_spec (σ := σ) h 0 i
    rw [pow_zero, pow_zero, one_mulVec, one_mul] at h₂
    have h₃ : |gam d σ i| = (mag (nth zero (d.vec σ 0) i) : ℕ) / 2 ^ σ.P := by
      rw [mag_cast, h₂, abs_mul, abs_of_pos hP₀, mul_div_cancel_left₀ _ hP₀.ne']
    rw [h₃, mul_one_div, div_le_div_iff₀ hP₀ (by positivity), rw']
    have : (2 : ℝ) ^ σ.tB * (mag (nth zero (d.vec σ 0) i) : ℕ) ≤ 2 ^ σ.P * (d.wn i : ℕ) := by
      exact_mod_cast hi.size
    linarith
  have h₃ := coordinate_error hz i
  calc |(d.mS 1 *ᵥ z) i| = |((d.mS 1 *ᵥ z) i - gam d σ i) + gam d σ i| := by ring_nf
    _ ≤ dlt d σ i + |gam d σ i| := (abs_add_le _ _).trans (add_le_add_left h₃ _)
    _ ≤ _ := by linarith

/-- **From the exact to the given start values.** `I` is an integral whose distance from the finite
sum with the exact coordinates is known. -/
theorem close_value (h : Passed d) (h' : PassedRow d ρ) (hσ : d.testStart ρ σ = true)
    (hv : d.testValue ρ σ = true) {t : ℕ} (ht : d.testError ρ σ t = true) {l : ℕ → ℝ}
    (hl : ∀ a, |l a| ≤ 1) {z : Fin d.n → ℝ}
    (hz : ∀ j, |z j - zr d σ j| ≤ (nth 0 σ.del j : ℕ) / 2 ^ σ.P) {I X κ ro T₃ : ℝ} (hκ : 0 ≤ κ)
    (hro : ro = ρ.C * 2 ^ ρ.tQ)
    (hT : ro * ∑ k ∈ range ρ.K, ∑ s ∈ range (2 ^ d.sq),
      (1 / 2 ^ d.tL : ℝ) ^ s / s.factorial * ((k + s).factorial * 2 ^ (k + s + 1)) ≤ T₃)
    (hI : |I - ∑ i ∈ indices d.n ρ.K ρ.T (2 ^ d.sq) with -1 < (expo d.ex ρ.rho i).1,
        (∑ j, coeff d.mL (d.fullQ ρ l) i j * (d.mS 1 *ᵥ z) j) *
          moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2| ≤
      X + κ * ∑ i ∈ indices d.n ρ.K ρ.T (2 ^ d.sq) with -1 < (expo d.ex ρ.rho i).1,
        (∑ j, |coeff d.mL (d.fullQ ρ l) i j| * d.rw' j) *
          |moment (expo d.ex ρ.rho i).1 1 (expo d.ex ρ.rho i).2|) :
    |I - ∑ a ∈ range ρ.C, l a * (((nth zero σ.A a).z : ℝ) / 2 ^ σ.Q)| ≤
      X + κ * T₃ + 1 / 2 ^ t + ρ.C * (1 / 2 ^ σ.Q) := by
  obtain ⟨-, -, hs, -⟩ := norm_facts h' h.width
  have h₁ := start_error h hσ hs hl ht (coordinate_error hz)
  rw [finite_sum h hσ hs l] at h₁
  have h₂ := rounding h hσ hs hv hl
  have h₃ := mul_le_mul_of_nonneg_left ((weight_sum h h' hl).trans (hro ▸ hT)) hκ
  refine (abs_sub_le _ _ _).trans ((add_le_add hI ((abs_sub_le _ _ _).trans
    (add_le_add h₁ h₂))).trans ?_)
  linarith

/-- The bound of the change of the coordinates is not negative. -/
theorem change_nonneg (h : Passed d) {κ μ H b : ℝ} (hb : 0 ≤ b) (hμ₀ : 0 < μ)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hκ : 3 * H * b / μ ≤ κ) : 0 ≤ κ := by
  refine le_trans ?_ hκ
  have h₁ := h.normal.de_pos
  have h₂ : 0 < (1 - 1 / 2 ^ d.tG : ℝ)⁻¹ := inv_pos.mpr (sub_pos.mpr h.normal.ka_lt)
  have h₃ : 0 ≤ H := le_trans (by positivity) hH
  positivity

/-- **The value of the integral up to a regular singular end point.** All constants are explicit;
`T₃` bounds the influence of the remainder on the coefficients, and `2 ^ (-t)` the influence of the
errors of the start values. -/
theorem value (h : Passed d) (h' : PassedRow d ρ) (hσ : d.testStart ρ σ = true)
    (hv : d.testValue ρ σ = true) {t : ℕ} (ht : d.testError ρ σ t = true)
    {Z : ℝ → Fin d.n → ℝ} {F : ℝ → ℝ}
    {l : ℕ → ℝ} {P : ℕ → ℝ → Fin d.n → ℝ} {κ μ M N H px ro ep T₃ : ℝ}
    (hZ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt Z (x⁻¹ • (d.mA x *ᵥ Z x)) (Set.Ioc 0 1) x)
    (hF : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x = ∑ j, total ρ.rho ρ.K (d.fullR ρ l P) x j * Z x j)
    (hi : MeasureTheory.IntegrableOn F (Set.Ioc 0 1)) (hl : ∀ a, |l a| ≤ 1)
    (hP : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ k < ρ.K, ∑ i, |P k x i| * d.rv i ≤ px) (hpx : 0 ≤ px)
    (hg : ρ.g ≤ d.g) (hz : ∀ j, |Z 1 j - zr d σ j| ≤ (nth 0 σ.del j : ℕ) / 2 ^ σ.P)
    (hro : ro = ρ.C * 2 ^ ρ.tQ) (hep : ep = ρ.C * (1 / 2 ^ ρ.tE) + px)
    (hM : 2 * ∑ k ∈ range ρ.K, k.factorial / d.theta ^ k * ro ≤ M)
    (hN : 2 * ∑ k ∈ range ρ.K, k.factorial / d.theta ^ k *
      (ep + (ro + ep) * (1 / 2 ^ d.tG) * (1 - 1 / 2 ^ d.tG)⁻¹) ≤ N)
    (hμ : μ = d.k - d.r - d.p - ((σ.top : ℝ) - σ.lo) / 2 - 2 * d.theta) (hμ₀ : 0 < μ)
    (hH : 2 ^ 2 * (d.d / 2 ^ d.tW * 1 * (1 - 1 / 2 ^ d.tG)⁻¹) / (d.d - bound d.nD d.eD : ℝ) ≤ H)
    (hH' : H ≤ μ) (hκ : 3 * H * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) / μ ≤ κ)
    (hg₁ : 2 * ρ.rho + d.h ≤ 2 * ρ.g + σ.lo + ρ.pole)
    (hq : ρ.pole / 2 + 2 * d.theta < μ + 1)
    (hν : -1 < (ρ.g : ℝ) - (ρ.rho - ((σ.lo : ℝ) - d.h) / 2 + 2 * d.theta))
    (hT : ro * ∑ k ∈ range ρ.K, ∑ s ∈ range (2 ^ d.sq),
      (1 / 2 ^ d.tL : ℝ) ^ s / s.factorial * ((k + s).factorial * 2 ^ (k + s + 1)) ≤ T₃) :
    |(∫ x in Set.Ioc (0 : ℝ) 1, F x) -
        ∑ a ∈ range ρ.C, l a * (((nth zero σ.A a).z : ℝ) / 2 ^ σ.Q)| ≤
      (M + N) * κ / (μ - (ρ.pole / 2 + 2 * d.theta) + 1) +
        N * (1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS + κ) /
          (ρ.g - (ρ.rho - ((σ.lo : ℝ) - d.h) / 2 + 2 * d.theta) + 1) +
        κ * T₃ + 1 / 2 ^ t + ρ.C * (1 / 2 ^ σ.Q) := by
  have key := integral h h' hZ hF hi hl hP hpx (γ := d.mS 1 *ᵥ Z 1)
    (b := 1 / 2 ^ σ.tB + 1 / 2 ^ σ.tS) (ε := 0) (κ := κ) (lo := σ.lo)
    (top := σ.top)
    (fun i hi => ⟨((good_start hσ).2.2 i hi).lo, ((good_start hσ).2.2 i hi).top⟩)
    hg (fun i => by simp) (coordinate_size h hσ hz) (by positivity) le_rfl hro hep hM hN hμ hμ₀
    hH hH' (by rw [add_zero]; exact hκ) hg₁ hq hν
  rw [add_zero, zero_add] at key
  exact close_value h h' hσ hv ht hl hz (change_nonneg h (by positivity) hμ₀ hH hκ) hro hT key

end Data
end
end QED.Quadrature.RegularEnd.Check
end
