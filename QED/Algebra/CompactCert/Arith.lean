/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Kron
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact certificates: soundness of the arithmetic

`Box.val P g x y z` is the polynomial read off from a number `g`: its coefficients are the lowest
`H` bits of the slots of the box, minus `2^(H-1)`. The main result is
`QED.Algebra.CompactCert.colOk_sound`: if `colOk` accepts a column, then the sum of the affine
coefficients times these polynomials vanishes, at every point of every commutative ring. Taking the
ring of integer polynomials and its variables, this is the zero polynomial. The numbers in the bank
are arbitrary; nothing is assumed about the way in which they were found.

The proof: `Cfg.norm` gives the value of the polynomial at the large point, up to a multiple of the
modulus. The sum over a column of at most 255 entries is a polynomial with coefficients below
`255 · 128 · 2^(H-1) < 2^(W-1)`, in a box which is larger by one in each variable, and its value at
the large point is divisible by the modulus. So it is zero.
-/

@[expose] public section

namespace QED.Algebra.CompactCert

open Finset

/-! ### Control -/

@[simp] theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

theorem rec_eq {α : Type*} (b : Bool) (t e : α) :
    (Bool.rec (motive := fun _ => α) e t b : α) = if b = true then t else e := by
  cases b <;> rfl

theorem Tree.get_leaf {α : Type} (f : ℕ → α) (w i : ℕ) : (Tree.leaf w).get f i = f w := rfl

theorem Tree.get_node {α : Type} (f : ℕ → α) (m : ℕ) (a b : Tree) (i : ℕ) :
    (Tree.node m a b).get f i = if i < m then a.get f i else b.get f (i - m) := by
  have : (Tree.node m a b).get f i =
    (Bool.rec (motive := fun _ => α) (force (i - m) (b.get f)) (a.get f i)
      (Nat.ble (i + 1) m) : α) := rfl
  rw [this, rec_eq, force_eq]
  simp only [Nat.ble_eq, Nat.succ_le_iff]

/-- A look-up always gives one of the entries. -/
theorem Tree.get_of_all {p : ℕ → Bool} : ∀ (t : Tree), t.all p = true →
    ∀ i, ∃ w, p w = true ∧ ∀ {α : Type} (f : ℕ → α), t.get f i = f w
  | .leaf w, h, i => ⟨w, h, fun _ => rfl⟩
  | .node m a b, h, i => by
    have h' : (a.all p && b.all p) = true := h
    rw [Bool.and_eq_true] at h'
    by_cases hi : i < m
    · obtain ⟨w, hw, e⟩ := a.get_of_all h'.1 i
      exact ⟨w, hw, fun f => by rw [Tree.get_node, ite_eq_left hi, e]⟩
    · obtain ⟨w, hw, e⟩ := b.get_of_all h'.2 (i - m)
      exact ⟨w, hw, fun f => by rw [Tree.get_node, ite_eq_right hi, e]⟩

/-! ### Reading polynomials from numbers -/

/-- The coefficient of `x^i y^j z^k` read off from `g`. -/
def Box.coeff (P : Box) (g i j k : ℕ) : ℤ :=
  ((g / 2 ^ (P.W * i + str1 P.W P.D * j + str2 P.W P.D P.E * k) % 2 ^ P.H : ℕ) : ℤ) -
    2 ^ (P.H - 1)

/-- The polynomial read off from `g`, at the point `(x, y, z)`. -/
def Box.val {K : Type*} [CommRing K] (P : Box) (g : ℕ) (x y z : K) : K :=
  boxSum P.D P.E P.F (P.coeff g) x y z

/-- A coefficient of the affine form with the word `a`. -/
def affC (a i : ℕ) : ℤ := (dig a i : ℤ) - 32768

/-- The affine form with the word `a`. -/
def aff {K : Type*} [CommRing K] (a : ℕ) (x y z : K) : K :=
  affC a 0 + affC a 16 * x + affC a 32 * y + affC a 48 * z

/-- The first `n` entries in the word `e`: pairs of the number of an affine form and the number of
a row. -/
def ents : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, e => (eCode e, eId e) :: ents n (eNext e)

/-- The entries of a column. -/
def cEnts (a : ℕ) : List (ℕ × ℕ) := ents (cLen a) (cEnt a)

theorem length_ents : ∀ n e, (ents n e).length = n
  | 0, _ => rfl
  | n + 1, e => by simp [ents, length_ents n]

/-! ### The large point -/

theorem rep_eq {p : ℕ} (hp : 0 < p) (n : ℕ) : rep p n = ∑ i ∈ range n, 2 ^ (p * i) := by
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ p := Nat.pow_le_pow_right two_pos hp
  have : rep p n = (2 ^ (p * n) - 1) / (2 ^ p - 1) := by
    change (1 <<< (p * n)).pred / (1 <<< p).pred = _
    simp only [Nat.one_shiftLeft, Nat.pred_eq_sub_one]
  rw [this, pow_mul, ← Nat.geomSum_eq h2]
  exact sum_congr rfl fun i _ => (pow_mul 2 p i).symm

theorem rep_succ {p : ℕ} (hp : 0 < p) (n : ℕ) : rep p (n + 1) = 1 + 2 ^ p * rep p n := by
  rw [rep_eq hp, rep_eq hp, sum_range_succ', mul_sum, add_comm]
  simp only [mul_zero, pow_zero]
  exact congrArg _ (sum_congr rfl fun i _ => by rw [← pow_add]; ring_nf)

theorem rep_mul_lt {p I : ℕ} (hp : 0 < p) (hI : I < 2 ^ p) :
    ∀ n, rep p n * I < 2 ^ (p * n)
  | 0 => by simp [rep_eq hp]
  | n + 1 => by
    have h := rep_mul_lt hp hI n
    have e : 2 ^ (p * (n + 1)) = 2 ^ p * 2 ^ (p * n) := by rw [← pow_add]; ring_nf
    rw [rep_succ hp, e, add_mul, one_mul, mul_assoc]
    calc I + 2 ^ p * (rep p n * I) < 2 ^ p * 1 + 2 ^ p * (rep p n * I) := by omega
      _ = 2 ^ p * (1 + rep p n * I) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem land_split {p a : ℕ} (ha : a < 2 ^ p) (b g : ℕ) :
    (a + 2 ^ p * b) &&& g = (a &&& g) + 2 ^ p * (b &&& (g / 2 ^ p)) := by
  have h : a &&& g < 2 ^ p := lt_of_le_of_lt Nat.and_le_left ha
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [add_comm a, add_comm (a &&& g), Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ h]
  split_ifs with hi
  · rw [Nat.testBit_and]
  · rw [Nat.testBit_and, Nat.testBit_div_two_pow, Nat.sub_add_cancel (not_lt.1 hi)]

/-- A repeated mask cuts out blocks. -/
theorem land_rep {p I : ℕ} (hp : 0 < p) (hI : I < 2 ^ p) :
    ∀ n g, (rep p n * I) &&& g = ∑ i ∈ range n, (I &&& (g / 2 ^ (p * i))) * 2 ^ (p * i)
  | 0, g => by simp [rep_eq hp]
  | n + 1, g => by
    rw [rep_succ hp, add_mul, one_mul, mul_assoc, land_split hI, land_rep hp hI n, sum_range_succ',
      mul_sum, add_comm]
    simp only [mul_zero, pow_zero, Nat.div_one, mul_one]
    refine congrArg (· + (I &&& g)) (sum_congr rfl fun i _ => ?_)
    rw [Nat.div_div_eq_div_mul, ← pow_add, show p + p * i = p * (i + 1) by ring,
      show p * (i + 1) = p + p * i by ring, pow_add]
    ring

section

variable (P : Box)

/-- The modulus of a box, as a power of two. -/
def Box.mod : ℕ := 2 ^ str3 P.W P.D P.E P.F

theorem Box.M_eq : P.cfg.M = P.mod := Nat.one_shiftLeft _

theorem Box.M2_eq : P.cfg.M2 = 2 * P.mod := by
  rw [← Box.M_eq]; rfl

variable {P}

theorem Box.pos (h : P.ok = true) : 1 ≤ P.H ∧ P.H + 15 ≤ P.W := by
  simpa [Box.ok] using h

/-- A number `J < 2^W` in every slot of the box is smaller than the modulus. -/
theorem Box.ones_mul_lt (hW : 0 < P.W) {J : ℕ} (hJ : J < 2 ^ P.W) :
    rep P.W P.D * J < 2 ^ str1 P.W P.D ∧
    rep (str1 P.W P.D) P.E * (rep P.W P.D * J) < 2 ^ str2 P.W P.D P.E ∧
    J * ones P.W P.D P.E P.F < P.mod := by
  have hs1 : 0 < str1 P.W P.D := Nat.mul_pos hW (Nat.succ_pos _)
  have hs2 : 0 < str2 P.W P.D P.E := Nat.mul_pos hs1 (Nat.succ_pos _)
  have m1 : ∀ p n : ℕ, 2 ^ (p * n) ≤ 2 ^ (p * (n + 1)) := fun p n =>
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ n.le_succ)
  have h1 := (rep_mul_lt hW hJ P.D).trans_le (m1 _ _)
  have h2 := (rep_mul_lt hs1 h1 P.E).trans_le (m1 _ _)
  refine ⟨h1, h2, ?_⟩
  have h3 := (rep_mul_lt hs2 h2 P.F).trans_le (m1 _ _)
  refine lt_of_eq_of_lt ?_ h3
  change J * (rep P.W P.D * (rep (str1 P.W P.D) P.E * rep (str2 P.W P.D P.E) P.F)) = _
  ring

/-- The value at the large point, in `ℕ`, of the polynomial with constant coefficients `J`. -/
theorem Box.ones_eq (hW : 0 < P.W) (J : ℕ) : J * ones P.W P.D P.E P.F =
    ∑ k ∈ range P.F, ∑ j ∈ range P.E, ∑ i ∈ range P.D,
      J * 2 ^ (P.W * i + str1 P.W P.D * j + str2 P.W P.D P.E * k) := by
  have hs1 : 0 < str1 P.W P.D := Nat.mul_pos hW (Nat.succ_pos _)
  have hs2 : 0 < str2 P.W P.D P.E := Nat.mul_pos hs1 (Nat.succ_pos _)
  change J * (rep P.W P.D * (rep (str1 P.W P.D) P.E * rep (str2 P.W P.D P.E) P.F)) = _
  have r : ∀ k j, ∑ i ∈ range P.D, J * 2 ^ (P.W * i + str1 P.W P.D * j + str2 P.W P.D P.E * k) =
      J * rep P.W P.D * 2 ^ (str1 P.W P.D * j) * 2 ^ (str2 P.W P.D P.E * k) := fun k j => by
    rw [rep_eq hW, mul_sum, sum_mul, sum_mul]
    exact sum_congr rfl fun i _ => by rw [pow_add, pow_add]; ring
  simp only [r]
  simp only [← sum_mul, ← mul_sum, ← rep_eq hs1, ← rep_eq hs2]
  ring

/-- The mask cuts out the digits. -/
theorem Box.land_mask (h : P.ok = true) (g : ℕ) : P.cfg.mask &&& g =
    ∑ k ∈ range P.F, ∑ j ∈ range P.E, ∑ i ∈ range P.D,
      (g / 2 ^ (P.W * i + str1 P.W P.D * j + str2 P.W P.D P.E * k) % 2 ^ P.H) *
        2 ^ (P.W * i + str1 P.W P.D * j + str2 P.W P.D P.E * k) := by
  obtain ⟨hH, hHW⟩ := Box.pos h
  have hW : 0 < P.W := by omega
  have hs1 : 0 < str1 P.W P.D := Nat.mul_pos hW (Nat.succ_pos _)
  have hs2 : 0 < str2 P.W P.D P.E := Nat.mul_pos hs1 (Nat.succ_pos _)
  have hJ : 2 ^ P.H - 1 < 2 ^ P.W :=
    lt_of_lt_of_le (Nat.sub_lt (pow_pos two_pos _) one_pos)
      (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨h1, h2, -⟩ := Box.ones_mul_lt hW hJ
  have e : P.cfg.mask = rep (str2 P.W P.D P.E) P.F *
      (rep (str1 P.W P.D) P.E * (rep P.W P.D * (2 ^ P.H - 1))) := by
    change (1 <<< P.H).pred * (rep P.W P.D * (rep (str1 P.W P.D) P.E * rep (str2 P.W P.D P.E) P.F))
      = _
    rw [Nat.one_shiftLeft, Nat.pred_eq_sub_one]; ring
  rw [e, land_rep hs2 h2]
  refine sum_congr rfl fun k _ => ?_
  rw [land_rep hs1 h1, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [land_rep hW hJ, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, pow_add, pow_add,
    show 2 ^ (str2 P.W P.D P.E * k) * (2 ^ (str1 P.W P.D * j) * 2 ^ (P.W * i)) =
      2 ^ (P.W * i) * 2 ^ (str1 P.W P.D * j) * 2 ^ (str2 P.W P.D P.E * k) by ring]
  ring

/-- `norm g` is the value at the large point of the polynomial read off from `g`, plus the
modulus. -/
theorem Box.norm_eq (h : P.ok = true) (g : ℕ) : ((P.cfg.norm g : ℕ) : ℤ) =
    P.val g ((2 : ℤ) ^ P.W) (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E) + P.mod := by
  obtain ⟨hH, hHW⟩ := Box.pos h
  have hW : 0 < P.W := by omega
  have hJ : 2 ^ (P.H - 1) < 2 ^ P.W := Nat.pow_lt_pow_right one_lt_two (by omega)
  have hb := (Box.ones_mul_lt (P := P) hW hJ).2.2
  have e : P.cfg.norm g = (P.cfg.mask &&& g) + (P.mod - 2 ^ (P.H - 1) * ones P.W P.D P.E P.F) := by
    change _ + (1 <<< _ - (1 <<< (P.H.pred)) * _) = _
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft]; rfl
  rw [e, Nat.cast_add, Nat.cast_sub hb.le, Box.land_mask h, Box.ones_eq hW, Box.val, boxSum]
  have : ∀ i j k, ((P.coeff g i j k : ℤ) : ℤ) =
    ((g / 2 ^ (P.W * i + str1 P.W P.D * j + str2 P.W P.D P.E * k) % 2 ^ P.H : ℕ) : ℤ) -
      ((2 ^ (P.H - 1) : ℕ) : ℤ) := fun i j k => by unfold Box.coeff; push_cast; ring
  simp only [Int.cast_id, this, sub_mul, sum_sub_distrib, sum_mul, ← pow_mul]
  push_cast
  have r : ∀ (c : ℤ) (i j k : ℕ), c * 2 ^ (P.W * i) * 2 ^ (str1 P.W P.D * j) *
      2 ^ (str2 P.W P.D P.E * k) =
      c * 2 ^ (P.W * i + str1 P.W P.D * j + str2 P.W P.D P.E * k) := fun c i j k => by
    rw [pow_add, pow_add]; ring
  simp only [r]
  ring

theorem Box.norm_le (h : P.ok = true) (g : ℕ) : P.cfg.norm g ≤ P.cfg.M2 := by
  obtain ⟨hH, hHW⟩ := Box.pos h
  have hW : 0 < P.W := by omega
  have hJ : 2 ^ P.H - 1 < 2 ^ P.W :=
    lt_of_lt_of_le (Nat.sub_lt (pow_pos two_pos _) one_pos)
      (Nat.pow_le_pow_right two_pos (by omega))
  have hb := (Box.ones_mul_lt (P := P) hW hJ).2.2
  have e : P.cfg.mask = (2 ^ P.H - 1) * ones P.W P.D P.E P.F := by
    change (1 <<< P.H).pred * _ = _
    rw [Nat.one_shiftLeft]; rfl
  have h1 : P.cfg.mask &&& g ≤ P.mod := Nat.and_le_left.trans (e ▸ hb.le)
  have h2 : P.cfg.comp ≤ P.mod := by
    have : P.cfg.comp = P.cfg.M - P.cfg.bias := rfl
    rw [this, Box.M_eq]; exact Nat.sub_le _ _
  rw [Box.M2_eq, two_mul]
  exact Nat.add_le_add h1 h2

/-! ### Products with affine forms -/

/-- The value of an affine form at the large point. -/
def Box.affV (P : Box) (a : ℕ) : ℤ :=
  aff a ((2 : ℤ) ^ P.W) (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E)

theorem Box.pos_sub_neg (a : ℕ) : (P.cfg.pos a : ℤ) - (P.cfg.neg a : ℤ) = P.affV a := by
  have e0 : P.cfg.x0 = 2 ^ P.W := Nat.one_shiftLeft _
  have e1 : P.cfg.x1 = 2 ^ str1 P.W P.D := Nat.one_shiftLeft _
  have e2 : P.cfg.x2 = 2 ^ str2 P.W P.D P.E := Nat.one_shiftLeft _
  have hp : P.cfg.pos a = (dig a 0 - 32768) + (dig a 16 - 32768) * P.cfg.x0 +
    ((dig a 32 - 32768) * P.cfg.x1 + (dig a 48 - 32768) * P.cfg.x2) := rfl
  have hn : P.cfg.neg a = (32768 - dig a 0) + (32768 - dig a 16) * P.cfg.x0 +
    ((32768 - dig a 32) * P.cfg.x1 + (32768 - dig a 48) * P.cfg.x2) := rfl
  have d : ∀ i, affC a i = ((dig a i - 32768 : ℕ) : ℤ) - ((32768 - dig a i : ℕ) : ℤ) :=
    fun i => by unfold affC; omega
  rw [hp, hn, e0, e1, e2, Box.affV, aff]
  simp only [d, Int.cast_id]
  push_cast
  ring

/-- The function of a boxed function. -/
def Fn.fn : Fn → ℕ → ℕ
  | .mk f => f

theorem fn_aux (n p m v : ℕ) :
    Fn.fn (cif Nat.beq n (nat_lit 0) then
      (cif Nat.beq p (nat_lit 1) then .mk fun v => v else .mk fun v => Nat.mul p v)
    else cif Nat.beq p (nat_lit 0) then
      (cif Nat.beq n (nat_lit 1) then .mk fun v => Nat.sub m v
        else .mk fun v => Nat.mul n (Nat.sub m v))
    else .mk fun v => Nat.add (Nat.mul p v) (Nat.mul n (Nat.sub m v))) v =
      p * v + n * (m - v) := by
  rcases n with _ | _ | n <;> rcases p with _ | _ | p
  · exact (by simp : 0 * v = 0 * v + 0 * (m - v))
  · exact (by simp : v = (0 + 1) * v + 0 * (m - v))
  · exact (by simp : (p + 1 + 1) * v = (p + 1 + 1) * v + 0 * (m - v))
  · exact (by simp : m - v = 0 * v + (0 + 1) * (m - v))
  · rfl
  · rfl
  · exact (by simp : (n + 1 + 1) * (m - v) = 0 * v + (n + 1 + 1) * (m - v))
  · rfl
  · rfl

theorem Cfg.fn_eq (c : Cfg) (a v : ℕ) :
    (c.fn a).fn v = c.pos a * v + c.neg a * (c.M2 - v) :=
  fn_aux (c.neg a) (c.pos a) c.M2 v

theorem Box.fn_modEq (a v : ℕ) (hv : v ≤ P.cfg.M2) :
    (((P.cfg.fn a).fn v : ℕ) : ℤ) ≡ P.affV a * v [ZMOD P.mod] := by
  have hM : ((P.cfg.M2 : ℕ) : ℤ) = 2 * P.mod := by rw [Box.M2_eq]; push_cast; ring
  have hs : ((P.cfg.M2 - v : ℕ) : ℤ) = 2 * P.mod - v := by rw [Nat.cast_sub hv, hM]
  have key : ((P.cfg.pos a * v + P.cfg.neg a * (P.cfg.M2 - v) : ℕ) : ℤ) ≡ P.affV a * v
      [ZMOD P.mod] := by
    rw [← Box.pos_sub_neg, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hs]
    refine (Int.modEq_iff_dvd.2 ⟨-(2 * (P.cfg.neg a : ℤ)), ?_⟩)
    ring
  rw [Cfg.fn_eq]; exact key

theorem term_eq (T : ℕ → Fn) (v : ℕ → ℕ) (e : ℕ) : term T v e = (T (eCode e)).fn (v (eId e)) := by
  unfold term
  simp only [force_eq]
  cases T (eCode e); rfl

/-- The sum over the entries, modulo the modulus. -/
theorem Box.dot_modEq (h : P.ok = true) (cw v : ℕ → ℕ) :
    ∀ n e, ((dot (fun a => P.cfg.fn (cw a)) (fun i => P.cfg.norm (v i)) n e : ℕ) : ℤ) ≡
      ((ents n e).map fun u => P.affV (cw u.1) * P.val (v u.2) ((2 : ℤ) ^ P.W)
        (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E)).sum [ZMOD P.mod]
  | 0, e => by simp [dot, ents]
  | n + 1, e => by
    have ih := Box.dot_modEq h cw v n (eNext e)
    have e1 : dot (fun a => P.cfg.fn (cw a)) (fun i => P.cfg.norm (v i)) (n + 1) e =
      term (fun a => P.cfg.fn (cw a)) (fun i => P.cfg.norm (v i)) e +
        dot (fun a => P.cfg.fn (cw a)) (fun i => P.cfg.norm (v i)) n (eNext e) := rfl
    rw [e1, term_eq, Nat.cast_add, ents, List.map_cons, List.sum_cons]
    refine Int.ModEq.add ((Box.fn_modEq _ _ (Box.norm_le h _)).trans ?_) ih
    rw [Box.norm_eq h]
    refine Int.modEq_iff_dvd.2 ⟨-P.affV (cw (eCode e)), ?_⟩
    ring

/-! ### Soundness -/

theorem Box.abs_coeff_le (h : P.ok = true) (g i j k : ℕ) : |P.coeff g i j k| ≤ 2 ^ (P.H - 1) := by
  obtain ⟨hH, -⟩ := Box.pos h
  have h1 : g / 2 ^ (P.W * i + str1 P.W P.D * j + str2 P.W P.D P.E * k) % 2 ^ P.H < 2 ^ P.H :=
    Nat.mod_lt _ (pow_pos two_pos _)
  have h2 : (2 : ℕ) ^ P.H = 2 * 2 ^ (P.H - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : (2 : ℤ) ^ (P.H - 1) = ((2 ^ (P.H - 1) : ℕ) : ℤ) := by push_cast; rfl
  unfold Box.coeff
  rw [h3, abs_le]
  constructor <;> omega

/-- The coefficients of the sum of products over a list of entries. -/
def Box.tot (P : Box) (cw v : ℕ → ℕ) (l : List (ℕ × ℕ)) (i j k : ℕ) : ℤ :=
  (l.map fun u => affMul P.D P.E P.F (P.coeff (v u.2)) (affC (cw u.1) 0) (affC (cw u.1) 16)
    (affC (cw u.1) 32) (affC (cw u.1) 48) i j k).sum

theorem Box.boxSum_tot {K : Type*} [CommRing K] (cw v : ℕ → ℕ) (x y z : K) :
    ∀ l : List (ℕ × ℕ), boxSum (P.D + 1) (P.E + 1) (P.F + 1) (P.tot cw v l) x y z =
      (l.map fun u => aff (cw u.1) x y z * P.val (v u.2) x y z).sum
  | [] => boxSum_zero _ _ _ _ _ _
  | u :: l => by
    have : P.tot cw v (u :: l) = fun i j k => affMul P.D P.E P.F (P.coeff (v u.2))
      (affC (cw u.1) 0) (affC (cw u.1) 16) (affC (cw u.1) 32) (affC (cw u.1) 48) i j k +
      P.tot cw v l i j k := by
        funext i j k; simp [Box.tot]
    rw [this, boxSum_add, Box.boxSum_tot cw v x y z l, boxSum_affMul]
    simp [aff, Box.val]

theorem codeOk_abs {a : ℕ} (h : codeOk a = true) :
    |affC a 0| + |affC a 16| + |affC a 32| + |affC a 48| ≤ 128 := by
  have h' : (((Nat.ble (dig a 0) 32800 && Nat.ble 32736 (dig a 0)) &&
      ((Nat.ble (dig a 16) 32800 && Nat.ble 32736 (dig a 16)) &&
      ((Nat.ble (dig a 32) 32800 && Nat.ble 32736 (dig a 32)) &&
        (Nat.ble (dig a 48) 32800 && Nat.ble 32736 (dig a 48))))) && _) = true := h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h'
  have b : ∀ i, dig a i ≤ 32800 → 32736 ≤ dig a i → |affC a i| ≤ 32 := fun i h1 h2 => by
    unfold affC; rw [abs_le]; constructor <;> omega
  have h0 := b 0 (by omega) (by omega)
  have h1 := b 16 (by omega) (by omega)
  have h2 := b 32 (by omega) (by omega)
  have h3 := b 48 (by omega) (by omega)
  omega

theorem Box.abs_tot_le (h : P.ok = true) {cw : ℕ → ℕ} (hc : ∀ i, codeOk (cw i) = true)
    (v : ℕ → ℕ) (i j k : ℕ) :
    ∀ l : List (ℕ × ℕ), |P.tot cw v l i j k| ≤ l.length * (128 * 2 ^ (P.H - 1))
  | [] => by simp [Box.tot]
  | u :: l => by
    have h1 := abs_affMul_le P.D P.E P.F (fun i j k => Box.abs_coeff_le h (v u.2) i j k)
      (pow_nonneg zero_le_two _) (affC (cw u.1) 0) (affC (cw u.1) 16) (affC (cw u.1) 32)
      (affC (cw u.1) 48) i j k
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (codeOk_abs (hc u.1))
      (pow_nonneg zero_le_two (P.H - 1)))
    have h3 := Box.abs_tot_le h hc v i j k l
    have e : P.tot cw v (u :: l) i j k = affMul P.D P.E P.F (P.coeff (v u.2))
      (affC (cw u.1) 0) (affC (cw u.1) 16) (affC (cw u.1) 32) (affC (cw u.1) 48) i j k +
      P.tot cw v l i j k := by simp [Box.tot]
    rw [e, List.length_cons]
    push_cast
    have := abs_add_le (affMul P.D P.E P.F (P.coeff (v u.2)) (affC (cw u.1) 0)
      (affC (cw u.1) 16) (affC (cw u.1) 32) (affC (cw u.1) 48) i j k) (P.tot cw v l i j k)
    linarith

/-- **Soundness of the arithmetic check.** Let the widths satisfy `1 ≤ H` and `H + 15 ≤ W`, let the
words `cw a` be admissible, and let `v` be any bank of numbers. If `colOk` accepts a column, then
the sum over its entries of the affine form times the polynomial read off from the bank vanishes at
every point of every commutative ring. -/
theorem colOk_sound (h : P.ok = true) {cw : ℕ → ℕ} (hc : ∀ a, codeOk (cw a) = true) (v : ℕ → ℕ)
    {a : ℕ} (hcol : colOk P.cfg (fun a => P.cfg.fn (cw a)) v a = true) {K : Type*} [CommRing K]
    (x y z : K) : ((cEnts a).map fun u => aff (cw u.1) x y z * P.val (v u.2) x y z).sum = 0 := by
  obtain ⟨hH, hHW⟩ := Box.pos h
  have hd : ((dot (fun a => P.cfg.fn (cw a)) (fun i => P.cfg.norm (v i)) (cLen a) (cEnt a) : ℕ) : ℤ)
      ≡ 0 [ZMOD P.mod] := by
    have h1 := Nat.eq_of_beq_eq_true hcol
    have h2 : dot (fun a => P.cfg.fn (cw a)) (fun i => P.cfg.norm (v i)) (cLen a) (cEnt a) %
      P.cfg.M = 0 := h1
    rw [Box.M_eq] at h2
    exact Int.modEq_zero_iff_dvd.2 (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero h2))
  have h3 := (Box.dot_modEq h cw v (cLen a) (cEnt a)).symm.trans hd
  have h4 : (2 : ℤ) ^ (P.W * (P.D + 1) * (P.E + 1) * (P.F + 1)) ∣
      boxSum (P.D + 1) (P.E + 1) (P.F + 1) (P.tot cw v (cEnts a)) ((2 : ℤ) ^ P.W)
        (2 ^ (P.W * (P.D + 1))) (2 ^ (P.W * (P.D + 1) * (P.E + 1))) := by
    have h5 := Int.modEq_zero_iff_dvd.1 h3
    have e : ((P.mod : ℕ) : ℤ) = 2 ^ (P.W * (P.D + 1) * (P.E + 1) * (P.F + 1)) := by
      unfold Box.mod; push_cast; rfl
    rw [e] at h5
    rw [Box.boxSum_tot]
    exact h5
  have hlen : (cEnts a).length ≤ 255 := by
    rw [cEnts, length_ents]
    exact Nat.le_of_lt_succ (Nat.mod_lt a (by norm_num : 0 < 256))
  have hsmall : ∀ i j k, 2 * |P.tot cw v (cEnts a) i j k| < 2 ^ P.W := fun i j k => by
    have b := Box.abs_tot_le h hc v i j k (cEnts a)
    have hp : (0 : ℤ) < 2 ^ (P.H - 1) := pow_pos two_pos _
    have b1 : ((cEnts a).length : ℤ) * (128 * 2 ^ (P.H - 1)) ≤ 255 * (128 * 2 ^ (P.H - 1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
    have b2 : (2 : ℤ) ^ (P.H - 1 + 16) ≤ 2 ^ P.W := pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_add] at b2
    norm_num at b2
    linarith
  have h6 := eq_zero_of_dvd (fun i _ j _ k _ => hsmall i j k) h4
  rw [← Box.boxSum_tot, boxSum_congr x y z h6, boxSum_zero]

end

end QED.Algebra.CompactCert
