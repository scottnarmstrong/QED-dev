/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PackedPoly
public import QED.FourLoop.SetOneD.Num.RedCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq

/-!
# Reading a packed polynomial without its lists

`polyOfNat x` is a polynomial in `t` and `s`, given by the digits of the number `x`. The function
`loadK` finds the value of a polynomial at a large point from the lists of its coefficients; for a
packed polynomial the kernel would unpack these lists several times. `loadN` computes the value from
the digits of `x`. The digits are not negative, so the operations are those of natural numbers; the
part that comes from the shift of the digits is subtracted once for each power of `t`.

The kernel finds terms in its cache by a hash which uses only the last 64 bits of a number, and many
of the coefficients are multiples of large powers of `2`. So `headK` puts a remainder of `x` below
its digits, the digits are read at their positions in this number, and the bound for the
coefficients is increased by some of these bits. Then different terms have different hashes.

* `loadN_ok`: the result represents `polyOfNat x`.
* `loadD_ok`: the same for the derivative with respect to `s`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.FourLoop.QuenchedLoop.Num.Red

namespace QED.FourLoop.SetThree.Num

/-! ### Computation -/

/-- The value at `X` of the `n` digits of `x` in the base `P = 2 ^ w` from the position `k` on. -/
noncomputable def rowV (P w X x n k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => nat_lit 0)
    (fun _ ih k => Nat.add (Nat.mod (Nat.shiftRight x k) P)
      (Nat.mul X (force (Nat.add k w) ih))) n k

/-- The same for `n` digits equal to `1`. -/
noncomputable def oneV (X n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (nat_lit 0) (fun _ ih => Nat.succ (Nat.mul X ih)) n

/-- The value at `X` of the digits times `i`, `i + 1`, ... -/
noncomputable def rowD (P w X x n i k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => nat_lit 0)
    (fun _ ih i k => Nat.add (Nat.mul i (Nat.mod (Nat.shiftRight x k) P))
      (Nat.mul X (force (Nat.succ i) fun i => force (Nat.add k w) (ih i)))) n i k

/-- The same for `n` digits equal to `1`. -/
noncomputable def oneD (X n i : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => nat_lit 0)
    (fun _ ih i => Nat.add i (Nat.mul X (force (Nat.succ i) ih))) n i

/-- The sum of `(f l + o) Y ^ i`, where the position `l` increases by `S` in each step. -/
noncomputable def rowsV (f : ℕ → ℕ) (o Y S k l : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => nat_lit 0)
    (fun _ ih l => Nat.add (Nat.add (f l) o) (Nat.mul Y (force (Nat.add l S) ih))) k l

/-- Puts a remainder of `x` below its digits, and reads the numbers in the first 24 bits: the bits
of a digit, the length and the number of the lists. The digits begin at the position 88. -/
noncomputable def headK (x : ℕ) (c : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  force (Nat.add (Nat.shiftLeft x (nat_lit 64)) (Nat.mod x (nat_lit 2305843009213693951))) fun x =>
    force (Nat.mod (Nat.shiftRight x (nat_lit 64)) (nat_lit 256)) fun w =>
    force (Nat.mod (Nat.shiftRight x (nat_lit 72)) (nat_lit 256)) fun n =>
    force (Nat.mod (Nat.shiftRight x (nat_lit 80)) (nat_lit 256)) fun k => c w n k x

/-- Reads a packed polynomial. -/
noncomputable def loadN (X Y M N x : ℕ) (c : Po → Bool) : Bool :=
  headK x fun w n k x => force (Nat.shiftLeft (nat_lit 1) w) fun P =>
    force (Nat.shiftLeft (nat_lit 1) (Nat.pred w)) fun h =>
    force (Nat.mod (Nat.mul N (Nat.mul h (oneV X n))) M) fun o =>
    force (Nat.mod (rowsV (rowV P w X x n) o Y (Nat.mul w n) k (nat_lit 88)) M) fun v =>
    force (Nat.add (Nat.mul k (Nat.mul h (Nat.shiftLeft (nat_lit 1) n)))
      (Nat.mod x (nat_lit 2147483648))) fun b => c ⟨v, b, n⟩

/-- Reads the derivative of a packed polynomial with respect to `s`. -/
noncomputable def loadD (X Y M N x : ℕ) (c : Po → Bool) : Bool :=
  headK x fun w n k x => force (Nat.shiftLeft (nat_lit 1) w) fun P =>
    force (Nat.shiftLeft (nat_lit 1) (Nat.pred w)) fun h =>
    force (Nat.mod (Nat.mul N (Nat.mul h (oneD X (Nat.pred n) (nat_lit 1)))) M) fun o =>
    force (Nat.mod (rowsV (fun l => force (Nat.add l w) (rowD P w X x (Nat.pred n) (nat_lit 1)))
      o Y (Nat.mul w n) k (nat_lit 88)) M) fun v =>
    force (Nat.add (Nat.mul k (Nat.mul (Nat.mul h (Nat.succ n)) (Nat.shiftLeft (nat_lit 1) n)))
      (Nat.mod x (nat_lit 2147483648))) fun b => c ⟨v, b, n⟩

/-! ### Values -/

theorem mod_def' (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem headK_ok {x : ℕ} {c : ℕ → ℕ → ℕ → ℕ → Bool} (h : headK x c = true) :
    ∃ w n k y, c w n k y = true ∧ polyOfNat x = rowsOf w n k (y >>> 88) := by
  simp only [headK, force_eq] at h
  refine ⟨_, _, _, _, h, ?_⟩
  have h1 : Nat.shiftRight (Nat.add (Nat.shiftLeft x 64)
      (Nat.mod x 2305843009213693951)) 64 = x := by
    change (x <<< 64 + x % 2305843009213693951) >>> 64 = x
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  have h2 (k : ℕ) : Nat.shiftRight (Nat.add (Nat.shiftLeft x 64)
      (Nat.mod x 2305843009213693951)) (64 + k) = Nat.shiftRight x k := by
    conv_rhs => rw [← h1]
    exact Nat.shiftRight_add _ _ _
  rw [h1, h2 8, h2 16]
  refine Eq.trans ?_ (congrArg _ (h2 24).symm)
  simp only [polyOfNat, force_eq]

theorem digitsOf_succ (w n x : ℕ) : digitsOf w (n + 1) x =
    ((x % 2 ^ w : ℕ) - (2 ^ (w - 1) : ℕ) : ℤ) :: digitsOf w n (x >>> w) := by
  change force (Nat.mod x (Nat.shiftLeft 1 w)) (fun a => Int.subNatNat a
    (Nat.shiftLeft 1 (Nat.pred w))) :: force (Nat.shiftRight x w) (digitsOf w n) = _
  rw [force_eq, force_eq, Int.subNatNat_eq_coe]
  simp [Nat.shiftLeft_eq', Nat.one_shiftLeft, mod_def']

theorem rowsOf_succ (w n k x : ℕ) :
    rowsOf w n (k + 1) x = digitsOf w n x :: rowsOf w n k (x >>> (w * n)) := by
  change digitsOf w n x :: force (Nat.shiftRight x (Nat.mul w n)) (rowsOf w n k) = _
  rw [force_eq]; rfl

theorem valS_cons (X : ℕ) (a : ℤ) (r : List ℤ) : valS X (a :: r) = a + X * valS X r := rfl

theorem rowV_eq (w X x : ℕ) : ∀ n k : ℕ, (rowV (2 ^ w) w X x n k : ℤ) =
    valS X (digitsOf w n (x >>> k)) + (2 ^ (w - 1) : ℕ) * oneV X n
  | 0, _ => rfl
  | n + 1, k => by
    have h1 : rowV (2 ^ w) w X x (n + 1) k =
        (x >>> k) % 2 ^ w + X * rowV (2 ^ w) w X x n (k + w) := by
      change (x >>> k) % 2 ^ w + X * force (k + w) (rowV (2 ^ w) w X x n) = _
      rw [force_eq]
    have h2 : oneV X (n + 1) = X * oneV X n + 1 := rfl
    rw [h1, h2, digitsOf_succ, valS_cons, Nat.cast_add, Nat.cast_mul, rowV_eq w X x n,
      Nat.shiftRight_add]
    push_cast; ring

theorem rowD_eq (w X x : ℕ) : ∀ n i k : ℕ, (rowD (2 ^ w) w X x n i k : ℤ) =
    valS X (dFrom i (digitsOf w n (x >>> k))) + (2 ^ (w - 1) : ℕ) * oneD X n i
  | 0, _, _ => rfl
  | n + 1, i, k => by
    have h1 : rowD (2 ^ w) w X x (n + 1) i k =
        i * ((x >>> k) % 2 ^ w) + X * rowD (2 ^ w) w X x n (i + 1) (k + w) := by
      change i * ((x >>> k) % 2 ^ w) + X * force (i + 1) (fun i => force (k + w)
        (rowD (2 ^ w) w X x n i)) = _
      rw [force_eq, force_eq]
    have h2 : oneD X (n + 1) i = i + X * oneD X n (i + 1) := by
      change i + X * force (i + 1) (oneD X n) = _
      rw [force_eq]
    rw [h1, h2, digitsOf_succ, dFrom, valS_cons, Nat.cast_add, Nat.cast_mul X, rowD_eq w X x n,
      Nat.shiftRight_add]
    push_cast; ring

/-- The value of a polynomial at the point `(Y, X)`. -/
noncomputable def valP (X Y : ℕ) : List (List ℤ) → ℤ
  | [] => 0
  | r :: p => valS X r + Y * valP X Y p

theorem valT_eq (X Y : ℕ) : ∀ (p : List (List ℤ)) (c : ℤ → Bool), valT X Y p c = c (valP X Y p)
  | [], _ => rfl
  | r :: p, c => by
    change valT X Y p (fun v => forceZ (valS X r) fun w =>
      forceZ (Int.add w (Int.mul (Int.ofNat Y) v)) c) = _
    rw [valT_eq X Y p, forceZ_eq, forceZ_eq]
    rfl

theorem rowsV_ok {f : ℕ → ℕ} {o X Y w n M x : ℕ} {g : List ℤ → List ℤ}
    (h : ∀ l, ((f l + o : ℕ) : ℤ) ≡ valS X (g (digitsOf w n (x >>> l))) [ZMOD M]) :
      ∀ k l : ℕ, (rowsV f o Y (w * n) k l : ℤ) ≡
        valP X Y ((rowsOf w n k (x >>> l)).map g) [ZMOD M]
  | 0, _ => rfl
  | k + 1, l => by
    have h1 : rowsV f o Y (w * n) (k + 1) l =
        f l + o + Y * rowsV f o Y (w * n) k (l + w * n) := by
      change f l + o + Y * force (l + w * n) (rowsV f o Y (w * n) k) = _
      rw [force_eq]
    rw [h1, rowsOf_succ, List.map_cons, valP, Nat.cast_add, Nat.cast_mul, ← Nat.shiftRight_add]
    exact (h l).add ((rowsV_ok h k _).mul_left _)

/-! ### Bounds -/

theorem digit_le (w x : ℕ) :
    ((x % 2 ^ w : ℕ) - (2 ^ (w - 1) : ℕ) : ℤ).natAbs ≤ 2 ^ (w - 1) := by
  have h1 := Nat.mod_lt x (Nat.two_pow_pos w)
  have h2 : 2 ^ w ≤ 2 ^ (w - 1) + 2 ^ (w - 1) := by
    rcases w with _ | w
    · simp
    · simp [pow_succ]; omega
  omega

theorem nrmS_cons (a : ℤ) (r : List ℤ) : nrmS (a :: r) = a.natAbs + 2 * nrmS r := rfl

theorem nrmS_digits (w : ℕ) : ∀ n x : ℕ,
    nrmS (digitsOf w n x) + 2 ^ (w - 1) ≤ 2 ^ (w - 1) * 2 ^ n
  | 0, _ => by simp [digitsOf, nrmS]
  | n + 1, x => by
    have h1 := nrmS_digits w n (x >>> w)
    have h2 := digit_le w x
    rw [digitsOf_succ, nrmS_cons, pow_succ, ← mul_assoc]
    omega

theorem nrmS_dFrom (w : ℕ) : ∀ n i x : ℕ,
    nrmS (dFrom i (digitsOf w n x)) ≤ 2 ^ (w - 1) * (i + n) * (2 ^ n - 1)
  | 0, _, _ => by simp [digitsOf, dFrom, nrmS]
  | n + 1, i, x => by
    have h1 := nrmS_dFrom w n (i + 1) (x >>> w)
    have h2 := Nat.mul_le_mul_left i (digit_le w x)
    rw [digitsOf_succ, dFrom, nrmS_cons, Int.natAbs_mul, Int.natAbs_natCast]
    have h3 : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have := Nat.two_pow_pos n
      rw [pow_succ]; omega
    rw [h3, show i + (n + 1) = i + 1 + n by ring]
    nlinarith [Nat.zero_le (2 ^ (w - 1) * (1 + n))]

theorem lenS_eq (r : List ℤ) : lenS r = r.length := by
  induction r with
  | nil => rfl
  | cons a r ih => exact congrArg Nat.succ ih

theorem length_digits (w : ℕ) : ∀ n x : ℕ, (digitsOf w n x).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [digitsOf_succ, List.length_cons, length_digits w n]

theorem length_dFrom : ∀ (i : ℕ) (r : List ℤ), (dFrom i r).length = r.length
  | _, [] => rfl
  | i, _ :: r => by rw [dFrom, List.length_cons, List.length_cons, length_dFrom]

theorem nrmT_rows {w n B : ℕ} {g : List ℤ → List ℤ} (h : ∀ x, nrmS (g (digitsOf w n x)) ≤ B) :
    ∀ k x : ℕ, nrmT ((rowsOf w n k x).map g) ≤ k * B
  | 0, _ => by simp [rowsOf, nrmT]
  | k + 1, x => by
    rw [rowsOf_succ, List.map_cons]
    have h1 := nrmT_rows h k (x >>> (w * n))
    have h2 : nrmT (g (digitsOf w n x) :: (rowsOf w n k (x >>> (w * n))).map g) =
      nrmS (g (digitsOf w n x)) + nrmT ((rowsOf w n k (x >>> (w * n))).map g) := rfl
    rw [h2, Nat.succ_mul]
    linarith [h x]

theorem mem_rows {w n : ℕ} : ∀ {k x : ℕ} {r : List ℤ}, r ∈ rowsOf w n k x →
    ∃ y, r = digitsOf w n y
  | 0, _, _, h => absurd h (by simp [rowsOf])
  | k + 1, x, r, h => by
    rw [rowsOf_succ, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨x, h⟩
    · exact mem_rows h

section

variable {W D J : ℕ}

/-- The common part of the two loaders. -/
theorem rows_rp {w n k x l o B B' : ℕ} {f : ℕ → ℕ} {g : List ℤ → List ℤ}
    (h1 : ∀ l, ((f l + o : ℕ) : ℤ) ≡ valS (2 ^ W + 1) (g (digitsOf w n (x >>> l)))
      [ZMOD 2 ^ (W * D * J)])
    (h2 : ∀ x, nrmS (g (digitsOf w n x)) ≤ B) (h3 : ∀ x, (g (digitsOf w n x)).length ≤ n) :
    Rp W D J ⟨rowsV f o (2 ^ (W * D)) (w * n) k l % 2 ^ (W * D * J), k * B + B', n⟩
      (pv ((rowsOf w n k (x >>> l)).map g)) := by
  set p := (rowsOf w n k (x >>> l)).map g with hp
  obtain ⟨v, e, l', a1, a2, a3, a4⟩ := valT_ok (W := W) (D := D) p (e := n) (fun r hr => by
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 (hp ▸ hr)
    obtain ⟨y, rfl⟩ := mem_rows hr'
    rw [lenS_eq]; exact h3 y) (fun v => decide (v = valP (2 ^ W + 1) (2 ^ (W * D)) p))
    (by rw [valT_eq]; simp)
  obtain rfl := of_decide_eq_true e
  refine ⟨_, ⟨l', a1, (a2.trans (nrmT_rows h2 k _)).trans (Nat.le_add_right _ _), a3, a4⟩, ?_⟩
  have h4 := rowsV_ok (Y := 2 ^ (W * D)) (M := 2 ^ (W * D * J)) (by exact_mod_cast h1) k l
  refine h4.symm.trans ?_
  push_cast
  exact (Int.mod_modEq _ _).symm

private theorem offset {V o h M : ℕ} (hM : 0 < M) (a : ℤ) (e : (V : ℤ) = a + (h * o : ℕ)) :
    ((V + (M - 1) * (h * o) % M : ℕ) : ℤ) ≡ a [ZMOD M] := by
  have h1 : (((M - 1) * (h * o) % M : ℕ) : ℤ) ≡ -(h * o : ℕ) [ZMOD M] := by
    rw [Int.natCast_mod]
    refine (Int.mod_modEq _ _).trans ?_
    rw [Nat.cast_mul, Nat.cast_sub hM]
    exact Int.modEq_iff_dvd.2 ⟨-(h * o : ℕ), by push_cast; ring⟩
  rw [Nat.cast_add, e]
  simpa using (Int.ModEq.refl (a + (h * o : ℕ))).add h1

/-- **The loader for packed polynomials.** -/
theorem loadN_ok (x : ℕ) : Gives W D J (loadN (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J))
    (2 ^ (W * D * J) - 1) x) (pv (polyOfNat x)) := by
  intro c h
  obtain ⟨w, n, k, y, h, e⟩ := headK_ok h
  simp only [force_eq] at h
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, mod_def',
    Nat.pred_eq_sub_one, Nat.add_eq] at h
  refine ⟨_, h, ?_⟩
  rw [e, ← List.map_id (rowsOf w n k _)]
  refine rows_rp (g := id) (fun l => ?_) (fun x => ?_) (fun x => (length_digits w n x).le)
  · exact_mod_cast offset (Nat.two_pow_pos _) _ (by exact_mod_cast rowV_eq w (2 ^ W + 1) y n l)
  · exact (Nat.le_add_right _ _).trans (nrmS_digits w n x)

/-- An entry of a matrix with a packed numerator. -/
structure PEnt where
  /-- The packed numerator. -/
  num : ℕ
  /-- The integer in the denominator. -/
  con : ℕ
  /-- The powers of the factors in the denominator. -/
  exp : List ℕ

/-- The entry zero. -/
def PEnt.o : PEnt := ⟨nat_lit 0, nat_lit 1, []⟩

/-- The entry with the unpacked numerator. -/
def PEnt.ent (E : PEnt) : Ent := ⟨polyOfNat E.num, E.con, E.exp⟩

/-- The entry times the common denominator. -/
noncomputable def entN (X Y M N : ℕ) (F : List Po) (k : ℕ) (e : List ℕ) (E : PEnt)
    (c : Po → Bool) : Bool :=
  cif Nat.beq E.num (nat_lit 0) then Bool.and (E.ent.ok k e) (c .o) else
    Bool.and (E.ent.ok k e) (loadN X Y M N E.num fun p => force (Nat.div k E.con) fun k =>
      mulK M p (.nat k) fun p => monK M F (subE e E.exp) (.nat (nat_lit 1)) fun q => mulK M p q c)

theorem entN_ok {Fq : List Po} {F : List (List (List ℤ))}
    (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) (k : ℕ) (e : List ℕ) (E : PEnt)
    (c : Po → Bool) (h : entN (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq
      k e E c = true) : ∃ q, c q = true ∧ (Rp W D J q (E.ent.cof F k e) ∧ E.ent.ok k e = true) := by
  rcases QED.DimReg.GaussCert.cond_true h with ⟨h3, h⟩ | ⟨-, h⟩
  · rw [Bool.and_eq_true] at h
    refine ⟨_, h.2, Rp.zero.of_eq fun t s => ?_, h.1⟩
    have h5 : E.ent.num = [] := by
      rw [PEnt.ent, Nat.eq_of_beq_eq_true h3]; rfl
    simp [Ent.cof, h5]
  · rw [Bool.and_eq_true] at h
    obtain ⟨p, h1, h2⟩ := loadN_ok E.num _ h.2
    rw [force_eq] at h1
    obtain ⟨p', h3, h4⟩ := mulK_ok h2 (nat_ok _) _ h1
    obtain ⟨q, h5, h6⟩ := monK_ok hF _ (nat_ok _) _ h3
    obtain ⟨q', h7, h8⟩ := mulK_ok h4 h6 _ h5
    refine ⟨q', h7, h8.of_eq fun t s => ?_, h.1⟩
    simp only [Pi.mul_apply, Ent.cof, PEnt.ent]
    push_cast
    change _ * ((k / E.con : ℕ) : ℝ) * _ = _
    ring

theorem dS_rows (w n : ℕ) : ∀ k x : ℕ,
    dS (rowsOf w n k x) = (rowsOf w n k x).map fun r => dFrom 1 r.tail := fun _ _ => rfl

theorem tail_digits (w n x : ℕ) : (digitsOf w n x).tail = digitsOf w (n - 1) (x >>> w) := by
  rcases n with _ | n
  · rfl
  · rw [digitsOf_succ]; rfl

/-- **The loader for the derivative of a packed polynomial.** -/
theorem loadD_ok (x : ℕ) : Gives W D J (loadD (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J))
    (2 ^ (W * D * J) - 1) x) (pv (dS (polyOfNat x))) := by
  intro c h
  obtain ⟨w, n, k, y, h, e⟩ := headK_ok h
  simp only [force_eq] at h
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, mod_def',
    Nat.pred_eq_sub_one, Nat.add_eq, Nat.succ_eq_add_one] at h
  refine ⟨_, h, ?_⟩
  rw [e, dS_rows]
  refine rows_rp (g := fun r => dFrom 1 r.tail) (fun l => ?_) (fun x => ?_) (fun x => ?_)
  · rw [tail_digits, ← Nat.shiftRight_add]
    exact_mod_cast offset (Nat.two_pow_pos _) _
      (by exact_mod_cast rowD_eq w (2 ^ W + 1) y (n - 1) 1 (l + w))
  · rw [tail_digits]
    refine (nrmS_dFrom w (n - 1) 1 (x >>> w)).trans (Nat.mul_le_mul ?_ ?_)
    · exact Nat.mul_le_mul_left _ (by omega)
    · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  · rw [tail_digits, length_dFrom, length_digits]; exact Nat.sub_le _ _

end

end QED.FourLoop.SetThree.Num

end
