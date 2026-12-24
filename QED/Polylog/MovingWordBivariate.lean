/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordRatio
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact

/-!
# Families of rational letters with a parameter, checked by the kernel

A letter is a quotient of two polynomials in the variable `y` with coefficients that are integer
polynomials in a parameter `x`; the kernels are the logarithmic derivatives of such polynomials.
`BiData` contains the letters, the kernels and the limit letters, and `BiData.ok` compares them with
a table: for every pair of the table the difference of the two letters is a constant times a product
of powers of the kernel polynomials. `BiData.family` is the family of moving letters.
-/

@[expose] public section

open Filter Topology Set

namespace QED.Polylog

/-! ### Polynomials with integer coefficients -/

/-- Integer polynomial, constant term first. -/
abbrev IPoly := List ℤ

/-- Polynomial in `y` with coefficients in `x`. -/
abbrev BPoly := List IPoly

namespace IPoly

/-- Value. -/
noncomputable def ev : IPoly → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * ev p x

/-- Sum. -/
def add : IPoly → IPoly → IPoly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

/-- Product with a number. -/
def smul (c : ℤ) (p : IPoly) : IPoly := p.map (c * ·)

/-- Product. -/
def mul : IPoly → IPoly → IPoly
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- All coefficients vanish. -/
def isZero (p : IPoly) : Bool := p.all (· == 0)

/-- No negative coefficient, and not all vanish. -/
def isPos (p : IPoly) : Bool := p.all (0 ≤ ·) && p.any (0 < ·)

variable {p q : IPoly} {x : ℝ}

theorem ev_add : ∀ p q : IPoly, ev (add p q) x = ev p x + ev q x
  | [], q => by simp [add, ev]
  | a :: p, [] => by simp [add, ev]
  | a :: p, b :: q => by simp only [add, ev, ev_add p q]; push_cast; ring

theorem ev_smul (c : ℤ) (p : IPoly) : ev (smul c p) x = c * ev p x := by
  induction p with
  | nil => simp [smul, ev]
  | cons a p ih =>
    rw [smul] at ih
    simp only [smul, List.map_cons, ev, ih]; push_cast; ring

theorem ev_mul (p q : IPoly) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul, ev]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev, ih]; push_cast; ring

theorem ev_isZero (h : p.isZero = true) : ev p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [isZero, List.all_cons, Bool.and_eq_true] at h
    have h0 : a = 0 := by simpa using h.1
    simp [ev, ih h.2, h0]

theorem ev_nonneg (hx : 0 < x) (h : p.all (0 ≤ ·) = true) : 0 ≤ ev p x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have h0 : (0 : ℝ) ≤ a := by exact_mod_cast (by simpa using h.1 : 0 ≤ a)
    exact add_nonneg h0 (mul_nonneg hx.le (ih h.2))

theorem ev_pos (hx : 0 < x) (h : p.isPos = true) : 0 < ev p x := by
  rw [isPos, Bool.and_eq_true] at h
  obtain ⟨h, h'⟩ := h
  induction p with
  | nil => simp at h'
  | cons a p ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.any_cons, Bool.or_eq_true] at h'
    have h0 : (0 : ℝ) ≤ a := by exact_mod_cast (by simpa using h.1 : 0 ≤ a)
    rcases h' with h' | h'
    · have h1 : (0 : ℝ) < a := by exact_mod_cast (by simpa using h' : 0 < a)
      exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hx.le (ev_nonneg hx h.2))
    · exact add_pos_of_nonneg_of_pos h0 (mul_pos hx (ih h.2 h'))

end IPoly

namespace BPoly

/-- Value at `y`, with the parameter `x`. -/
noncomputable def ev : BPoly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: p, y, x => IPoly.ev a x + y * ev p y x

/-- Derivative in `y`. -/
noncomputable def ev' : BPoly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | _ :: p, y, x => ev p y x + y * ev' p y x

/-- Sum. -/
def add : BPoly → BPoly → BPoly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => IPoly.add a b :: add p q

/-- Product with a coefficient. -/
def smul (c : IPoly) (p : BPoly) : BPoly := p.map (IPoly.mul c)

/-- Product. -/
def mul : BPoly → BPoly → BPoly
  | [], _ => []
  | a :: p, q => add (smul a q) ([] :: mul p q)

/-- All coefficients vanish. -/
def isZero (p : BPoly) : Bool := p.all IPoly.isZero

/-- No negative coefficient, and not all vanish. -/
def isPos (p : BPoly) : Bool := p.all (fun a => a.all (0 ≤ ·)) && p.any IPoly.isPos

/-- Equality of the values. -/
def eqv (p q : BPoly) : Bool := isZero (add p (smul [-1] q))

/-- Power. -/
def pow (p : BPoly) : ℕ → BPoly
  | 0 => [[1]]
  | n + 1 => mul p (pow p n)

variable {p q : BPoly} {x y : ℝ}

theorem ev_add : ∀ p q : BPoly, ev (add p q) y x = ev p y x + ev q y x
  | [], q => by simp [add, ev]
  | a :: p, [] => by simp [add, ev]
  | a :: p, b :: q => by simp only [add, ev, ev_add p q, IPoly.ev_add]; ring

theorem ev_smul (c : IPoly) (p : BPoly) : ev (smul c p) y x = IPoly.ev c x * ev p y x := by
  induction p with
  | nil => simp [smul, ev]
  | cons a p ih =>
    rw [smul] at ih
    simp only [smul, List.map_cons, ev, ih, IPoly.ev_mul]; ring

theorem ev_mul (p q : BPoly) : ev (mul p q) y x = ev p y x * ev q y x := by
  induction p with
  | nil => simp [mul, ev]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev, ih, IPoly.ev]; ring

theorem ev_pow (p : BPoly) (n : ℕ) : ev (pow p n) y x = ev p y x ^ n := by
  induction n with
  | zero => simp [pow, ev, IPoly.ev]
  | succ n ih => rw [pow, ev_mul, ih, pow_succ']

theorem ev_isZero (h : p.isZero = true) : ev p y x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [isZero, List.all_cons, Bool.and_eq_true] at h
    rw [ev, IPoly.ev_isZero h.1, ih h.2]; ring

theorem ev_eqv (h : eqv p q = true) : ev p y x = ev q y x := by
  have := ev_isZero (y := y) (x := x) h
  rw [ev_add, ev_smul] at this
  simp only [IPoly.ev] at this
  push_cast at this
  linarith

theorem ev_nonneg (hx : 0 < x) (hy : 0 ≤ y) (h : p.all (fun a => a.all (0 ≤ ·)) = true) :
    0 ≤ ev p y x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact add_nonneg (IPoly.ev_nonneg hx h.1) (mul_nonneg hy (ih h.2))

theorem ev_pos (hx : 0 < x) (hy : 0 < y) (h : p.isPos = true) : 0 < ev p y x := by
  rw [isPos, Bool.and_eq_true] at h
  obtain ⟨h, h'⟩ := h
  induction p with
  | nil => simp at h'
  | cons a p ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.any_cons, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact add_pos_of_pos_of_nonneg (IPoly.ev_pos hx h')
        (mul_nonneg hy.le (ev_nonneg hx hy.le h.2))
    · exact add_pos_of_nonneg_of_pos (IPoly.ev_nonneg hx h.1) (mul_pos hy (ih h.2 h'))

/-- Positive on `[0, ∞)`: the constant term is positive. -/
theorem ev_pos_zero (hx : 0 < x) (hy : 0 ≤ y) (h : p.all (fun a => a.all (0 ≤ ·)) = true)
    (h0 : (p.headD []).isPos = true) : 0 < ev p y x := by
  cases p with
  | nil => simp [IPoly.isPos] at h0
  | cons a p =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact add_pos_of_pos_of_nonneg (IPoly.ev_pos hx h0) (mul_nonneg hy (ev_nonneg hx hy h.2))

theorem hasDerivAt (p : BPoly) (y x : ℝ) : HasDerivAt (fun y => ev p y x) (ev' p y x) y := by
  induction p with
  | nil => exact hasDerivAt_const y 0
  | cons a p ih =>
    exact (((hasDerivAt_id' y).fun_mul ih).const_add _).congr_deriv (by simp [ev'])

theorem continuous (p : BPoly) (x : ℝ) : Continuous fun y => ev p y x :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt p y x).continuousAt

theorem continuous' (p : BPoly) (x : ℝ) : Continuous fun y => ev' p y x := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact (continuous p x).add (continuous_id.mul ih)

/-- Number of leading coefficients that vanish. -/
def ord : BPoly → ℕ
  | [] => 0
  | a :: p => bif IPoly.isZero a then ord p + 1 else 0

theorem ev_ord (p : BPoly) (y x : ℝ) : ev p y x = y ^ ord p * ev (p.drop (ord p)) y x := by
  induction p with
  | nil => simp [ord, ev]
  | cons a p ih =>
    cases h : IPoly.isZero a with
    | false => simp [ord, h]
    | true =>
      simp only [ord, h, Bool.cond_true, List.drop_succ_cons]
      rw [ev, IPoly.ev_isZero h, ih]; ring

/-- First coefficient that does not vanish. -/
def low (p : BPoly) : IPoly := (p.drop (ord p)).headD []

theorem ev_zero (p : BPoly) (x : ℝ) : ev p 0 x = IPoly.ev (p.headD []) x := by
  cases p <;> simp [ev, IPoly.ev]

end BPoly

/-- A polynomial in the variable, with constant coefficients. -/
def ofI (p : IPoly) : BPoly := p.map ([·])

theorem ev_ofI (p : IPoly) (y x : ℝ) : BPoly.ev (ofI p) y x = IPoly.ev p y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [ofI] at ih
    simp only [ofI, List.map_cons, BPoly.ev, IPoly.ev, ih]; ring

/-- No zero on `[0, ∞)` by the signs of the coefficients. -/
def BPoly.pos0 (p : BPoly) : Bool := p.all (fun a => a.all (0 ≤ ·)) && (p.headD []).isPos

theorem BPoly.ne_of_pos0 {p : BPoly} {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : p.pos0 = true) :
    BPoly.ev p y x ≠ 0 := by
  rw [pos0, Bool.and_eq_true] at h
  exact (ev_pos_zero hx hy h.1 h.2).ne'

/-! ### Letters, kernels and the check -/

/-- Letters (numerator and denominator), kernel polynomials and limit letters. -/
structure BiData where
  /-- The letters. -/
  lets : List (BPoly × BPoly)
  /-- The kernel polynomials. -/
  kers : List BPoly
  /-- The limit letters. -/
  lims : List (IPoly × IPoly)

namespace BiData

variable (D : BiData)

/-- Letter. -/
noncomputable def c (x : ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  (D.lets.getD i ([], [])).1.ev y x / (D.lets.getD i ([], [])).2.ev y x

/-- Derivative of a letter. -/
noncomputable def c' (x : ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  let N := (D.lets.getD i ([], [])).1
  let E := (D.lets.getD i ([], [])).2
  (N.ev' y x * E.ev y x - N.ev y x * E.ev' y x) / E.ev y x ^ 2

/-- Kernel polynomial. -/
def ker (k : ℕ) : BPoly := D.kers.getD k [[1]]

/-- Kernel. -/
noncomputable def K (x : ℝ) (k : ℕ) (y : ℝ) : ℝ := (D.ker k).ev' y x / (D.ker k).ev y x

/-- Limit letter. -/
noncomputable def Λ (x : ℝ) (l : ℕ) : ℝ :=
  (D.lims.getD l ([], [])).1.ev x / (D.lims.getD l ([], [])).2.ev x

/-- Product of the kernel polynomials with positive exponents `m` or `-m`. -/
def prod (sgn : ℤ) : List (ℕ × ℤ) → BPoly
  | [] => [[1]]
  | p :: L => BPoly.mul (BPoly.pow (D.ker p.1) (sgn * p.2).toNat) (prod sgn L)

/-- Check of one difference, with the constant `C.1 / C.2`. -/
def gapOk (p : ℕ × ℕ × List (ℕ × ℤ)) (C : IPoly × IPoly) : Bool :=
  let a := D.lets.getD p.1 ([], [])
  let b := D.lets.getD p.2.1 ([], [])
  (C.2.isPos && (a.2.isPos && b.2.isPos)) && BPoly.eqv
    (BPoly.mul (BPoly.smul C.2 (D.prod (-1) p.2.2))
      (BPoly.add (BPoly.mul a.1 b.2) (BPoly.smul [-1] (BPoly.mul b.1 a.2))))
    (BPoly.mul (BPoly.smul C.1 (D.prod 1 p.2.2)) (BPoly.mul a.2 b.2))

/-- Check of all differences. -/
def gapsOk : List (ℕ × ℕ × List (ℕ × ℤ)) → List (IPoly × IPoly) → Bool
  | [], _ => true
  | p :: L, C => D.gapOk p (C.headD ([], [])) && gapsOk L C.tail

/-- Check of one letter with its exponent and limit letter. -/
def letOk (a : BPoly × BPoly) (e : ℤ × ℕ) : Bool :=
  let l := D.lims.getD e.2 ([], [])
  a.1.isPos && (a.2.isPos && (l.1.isPos && (l.2.isPos && (a.2.low.isPos &&
    ((e.1 == (a.1.ord : ℤ) - a.2.ord) &&
      IPoly.isZero (IPoly.add (IPoly.mul a.1.low l.2)
        (IPoly.smul (-1) (IPoly.mul a.2.low l.1))))))))

/-- Check of all letters. -/
def letsOk : List (BPoly × BPoly) → List (ℤ × ℕ) → Bool
  | a :: L, e :: M => D.letOk a e && letsOk L M
  | [], [] => true
  | _, _ => false

variable {D} {x y B s : ℝ}

theorem letsOk_get {L : List (BPoly × BPoly)} {M : List (ℤ × ℕ)} (h : D.letsOk L M = true)
    (i : ℕ) (hi : i < M.length) : D.letOk (L.getD i ([], [])) (M.getD i (0, 0)) = true := by
  induction M generalizing L i with
  | nil => simp at hi
  | cons e M ih =>
    cases L with
    | nil => simp [letsOk] at h
    | cons a L =>
      rw [letsOk, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem prod_eq (hP : ∀ k, (D.ker k).ev y x ≠ 0) (L : List (ℕ × ℤ)) :
    (L.map fun k => (D.ker k.1).ev y x ^ k.2).prod * (D.prod (-1) L).ev y x =
      (D.prod 1 L).ev y x := by
  induction L with
  | nil => simp [prod]
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, prod, BPoly.ev_mul, BPoly.ev_pow, ← ih]
    have h : (D.ker p.1).ev y x ^ p.2 * (D.ker p.1).ev y x ^ (-1 * p.2).toNat =
        (D.ker p.1).ev y x ^ (1 * p.2).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hP _)]
      congr 1; omega
    rw [← h]; ring

theorem prod_ne (hP : ∀ k, (D.ker k).ev y x ≠ 0) (z : ℤ) (L : List (ℕ × ℤ)) :
    (D.prod z L).ev y x ≠ 0 := by
  induction L with
  | nil => simp [prod, BPoly.ev, IPoly.ev]
  | cons p L ih =>
    rw [prod, BPoly.ev_mul, BPoly.ev_pow]
    exact mul_ne_zero (pow_ne_zero _ (hP _)) ih

theorem prod_hasDerivAt (hP : ∀ k, (D.ker k).ev y x ≠ 0) (L : List (ℕ × ℤ)) :
    HasDerivAt (fun y => (L.map fun k => (D.ker k.1).ev y x ^ k.2).prod)
      ((L.map fun k => (k.2 : ℝ) * D.K x k.1 y).sum *
        (L.map fun k => (D.ker k.1).ev y x ^ k.2).prod) y := by
  induction L with
  | nil => simpa using hasDerivAt_const y (1 : ℝ)
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h1 := (hasDerivAt_zpow p.2 _ (.inl (hP p.1))).comp y (BPoly.hasDerivAt (D.ker p.1) y x)
    refine (HasDerivAt.fun_mul (c := fun y => (D.ker p.1).ev y x ^ p.2) h1 ih).congr_deriv ?_
    rw [zpow_sub_one₀ (hP _), K]
    have := hP p.1
    field_simp

theorem c_hasDerivAt (i : ℕ) (h : (D.lets.getD i ([], [])).2.ev y x ≠ 0) :
    HasDerivAt (D.c x i) (D.c' x i y) y :=
  (BPoly.hasDerivAt _ y x).fun_div (BPoly.hasDerivAt _ y x) h

/-- **The logarithmic derivative of a difference.** -/
theorem gap_of_ok (hx : 0 < x) (hP : ∀ k, ∀ y ∈ Ioo 0 B, (D.ker k).ev y x ≠ 0)
    {p : ℕ × ℕ × List (ℕ × ℤ)} {C : IPoly × IPoly} (h : D.gapOk p C = true) (hy : y ∈ Ioo 0 B) :
    (p.2.2.map fun k => (k.2 : ℝ) * D.K x k.1 y).sum * (D.c x p.1 y - D.c x p.2.1 y) =
      D.c' x p.1 y - D.c' x p.2.1 y := by
  rw [gapOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hC := (IPoly.ev_pos hx h.1.1).ne'
  have h1 (y : ℝ) (hy : 0 < y) := (BPoly.ev_pos hx hy h.1.2.1).ne'
  have h2 (y : ℝ) (hy : 0 < y) := (BPoly.ev_pos hx hy h.1.2.2).ne'
  have key (z : ℝ) (hz : z ∈ Ioo 0 B) : D.c x p.1 z - D.c x p.2.1 z =
      C.1.ev x / C.2.ev x * (p.2.2.map fun k => (D.ker k.1).ev z x ^ k.2).prod := by
    have h3 := BPoly.ev_eqv (y := z) (x := x) h.2
    simp only [BPoly.ev_mul, BPoly.ev_smul, BPoly.ev_add, IPoly.ev] at h3
    rw [← prod_eq (fun k => hP k z hz)] at h3
    have h4 := prod_ne (fun k => hP k z hz) (-1) p.2.2
    have h5 := h1 z hz.1
    have h6 := h2 z hz.1
    rw [c, c, div_sub_div _ _ h5 h6, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h5 h6) hC]
    refine mul_left_cancel₀ h4 ?_
    push_cast at h3
    linear_combination h3
  have h3 := (c_hasDerivAt p.1 (h1 y hy.1)).sub (c_hasDerivAt p.2.1 (h2 y hy.1))
  have h4 := (prod_hasDerivAt (fun k => hP k y hy) p.2.2).const_mul (C.1.ev x / C.2.ev x)
  have h5 := h3.unique (h4.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) key))
  rw [h5, key y hy]; ring

theorem gapsOk_mem {L : List (ℕ × ℕ × List (ℕ × ℤ))} {C : List (IPoly × IPoly)}
    (h : D.gapsOk L C = true) : ∀ p ∈ L, ∃ C, D.gapOk p C = true := by
  induction L generalizing C with
  | nil => simp
  | cons q L ih =>
    rw [gapsOk, Bool.and_eq_true] at h
    exact List.forall_mem_cons.2 ⟨⟨_, h.1⟩, ih h.2⟩

/-- The parts of the data that belong to the letter `0` and the kernel `y⁻¹`. -/
def zeroOk (D : BiData) : Bool :=
  (D.lets.headD ([], [])).1.isEmpty && ((D.lims.headD ([], [])).1.isEmpty && D.ker 0 == [[], [1]])

theorem good_of_ne (h0 : D.zeroOk = true)
    (hP : ∀ k, k ≠ 0 → ∀ y ∈ Ico 0 B, (D.ker k).ev y x ≠ 0) (k : ℕ) :
    MwordGood (D.K x) 0 B k where
  zero h t := by
    simp only [zeroOk, Bool.and_eq_true, beq_iff_eq] at h0
    rw [h, K, h0.2.2]
    simp [BPoly.ev, BPoly.ev', IPoly.ev]
  cont := by
    refine ((BPoly.continuous' _ x).continuousOn).div (BPoly.continuous _ x).continuousOn
      fun y hy => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [zeroOk, Bool.and_eq_true, beq_iff_eq] at h0
      rw [h0.2.2]
      simpa [BPoly.ev, IPoly.ev] using hy.1.ne'
    · exact hP k hk y ⟨hy.1.le, hy.2⟩
  bdd hk b hb := by
    have hc : ContinuousOn (D.K x k) (Icc 0 b) :=
      ((BPoly.continuous' _ x).continuousOn).div (BPoly.continuous _ x).continuousOn
        fun y hy => hP k hk y ⟨hy.1, hy.2.trans_lt hb⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨M, fun t ht => hM t ⟨ht.1.le, ht.2⟩⟩

theorem letOk_lead (hx : 0 < x) {i : ℕ} {e : ℤ × ℕ}
    (h : D.letOk (D.lets.getD i ([], [])) e = true) :
    0 < D.Λ x e.2 ∧ ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0,
      |D.c x i y - y ^ e.1 * D.Λ x e.2| ≤ C * y ^ (e.1 + 1) := by
  simp only [letOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := h
  have hl1 := IPoly.ev_pos hx h1
  have hl2 := IPoly.ev_pos hx h2
  have hl3 := IPoly.ev_pos hx h3
  refine ⟨div_pos hl1 hl2, ?_⟩
  have h6 := IPoly.ev_isZero (x := x) h5
  rw [IPoly.ev_add, IPoly.ev_smul, IPoly.ev_mul, IPoly.ev_mul] at h6
  set a := D.lets.getD i ([], [])
  refine mwordFamily_lead (d := fun y =>
      BPoly.ev (a.1.drop a.1.ord) y x / BPoly.ev (a.2.drop a.2.ord) y x)
    ((BPoly.hasDerivAt _ 0 x).fun_div (BPoly.hasDerivAt _ 0 x) ?_) ?_ ?_
  · rw [BPoly.ev_zero]; exact hl3.ne'
  · rw [BPoly.ev_zero, BPoly.ev_zero, Λ]
    refine (div_eq_div_iff hl3.ne' hl2.ne').2 ?_
    push_cast at h6
    simp only [BPoly.low] at h6 ⊢
    linear_combination h6
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : 0 < y := hy
    rw [c, BPoly.ev_ord a.1, BPoly.ev_ord a.2, h4, zpow_sub₀ hy.ne', zpow_natCast, zpow_natCast,
      mul_div_mul_comm]

/-- Kernels that do not occur have the polynomial `1`. -/
theorem ker_ev_default {k : ℕ} (h : D.kers.length ≤ k) (y : ℝ) : (D.ker k).ev y x ≠ 0 := by
  simp [ker, List.getD_eq_getElem?_getD, List.getElem?_eq_none h, BPoly.ev, IPoly.ev]

/-- The kernel of a linear polynomial. -/
theorem K_linear {k : ℕ} {p q : IPoly} (h : D.ker k = [p, q]) (hq : q.ev x ≠ 0) (t : ℝ) :
    D.K x k t = (t + p.ev x / q.ev x)⁻¹ := by
  have e : t + p.ev x / q.ev x = (p.ev x + t * q.ev x) / q.ev x := by field_simp; ring
  rw [e, inv_div, K, h]
  simp [BPoly.ev, BPoly.ev']

/-- **The family of moving letters**, from the checks and the zeros of the kernels. -/
theorem family {T : MwordTable} (hx : 0 < x) (h0 : D.zeroOk = true)
    (hL : D.letsOk D.lets.tail T.lead.tail = true) (hg : ∀ p ∈ T.gaps, ∃ C, D.gapOk p C = true)
    (hat : T.atoms = []) (hP : ∀ k, k ≠ 0 → ∀ y ∈ Ico 0 B, (D.ker k).ev y x ≠ 0) :
    MwordFamily T B s (D.c x) (D.c' x) (D.K x) (D.Λ x) := by
  have h1 := h0
  simp only [zeroOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
  have hz : (D.lets.getD 0 ([], [])).1 = [] := by
    rw [← h1.1]; cases D.lets <;> rfl
  have hget (i : ℕ) (hi : 0 < i) (hl : i < T.lead.length) :
      D.letOk (D.lets.getD i ([], [])) (T.leadOf i) = true := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have := letsOk_get hL i (by simp; omega)
    simpa [MwordTable.leadOf, List.getD_eq_getElem?_getD] using this
  have hpos (i : ℕ) (hi : 0 < i) (hl : i < T.lead.length) (y : ℝ) (hy : 0 < y) :
      0 < (D.lets.getD i ([], [])).1.ev y x ∧ 0 < (D.lets.getD i ([], [])).2.ev y x := by
    have h := hget i hi hl
    simp only [letOk, Bool.and_eq_true] at h
    exact ⟨BPoly.ev_pos hx hy h.1, BPoly.ev_pos hx hy h.2.1⟩
  have hP' (k : ℕ) (y : ℝ) (hy : y ∈ Ioo 0 B) : (D.ker k).ev y x ≠ 0 := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [h1.2.2]
      simpa [BPoly.ev, IPoly.ev] using hy.1.ne'
    · exact hP k hk y ⟨hy.1.le, hy.2⟩
  exact
    { zero := fun y => by rw [c, hz]; simp [BPoly.ev]
      zero' := fun y => by simp only [c', hz]; simp [BPoly.ev, BPoly.ev']
      pos := fun i hi hl y hy => div_pos (hpos i hi hl y hy.1).1 (hpos i hi hl y hy.1).2
      deriv := fun i hi hl y hy => c_hasDerivAt i (hpos i hi hl y hy.1).2.ne'
      cont := fun i hi hl => by
        refine ContinuousOn.div (Continuous.continuousOn ?_)
          ((BPoly.continuous _ x).pow 2).continuousOn
          fun y hy => pow_ne_zero 2 (hpos i hi hl y hy.1).2.ne'
        exact ((BPoly.continuous' _ x).mul (BPoly.continuous _ x)).sub
          ((BPoly.continuous _ x).mul (BPoly.continuous' _ x))
      good := good_of_ne h0 hP
      gap := fun p hp y hy => by
        obtain ⟨C, hC⟩ := hg p hp
        exact gap_of_ok hx hP' hC hy
      lim_zero := by
        have : (D.lims.getD 0 ([], [])).1 = [] := by rw [← h1.2.1]; cases D.lims <;> rfl
        rw [Λ, this]; simp [IPoly.ev]
      lim_pos := fun i hi hl => (letOk_lead hx (hget i hi hl)).1
      lead := fun i hi hl => (letOk_lead hx (hget i hi hl)).2
      atom := by simp [hat] }

end BiData

end QED.Polylog

end
