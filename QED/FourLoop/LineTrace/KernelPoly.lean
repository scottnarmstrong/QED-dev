/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Kernel
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The polynomials of the program

A list of keys and numbers is an element of `ZMod M[ℤ]`, the ring with one variable for the keys
and its inverse. Each function of the program on such lists is an operation of this ring.

* `Lau`, `polV`, `dotV`: the ring, the value of a polynomial, the value of a scalar product;
* `OkP`: the keys are at least `l`, and the numbers have a given property;
* `polV_merge`, `polV_smulF`, `polV_dotF`, `polV_sdim`, `polV_neg`: the operations;
* `smulK_eq`, `dotK_eq`, `normP_eq`: the functions that hand their result to another function.
-/

@[expose] public section

open QED.FourLoop.TraceKernel (Pol El Dot)

namespace QED.FourLoop.LineTrace.Kernel

noncomputable section

/-- The coefficients: numbers modulo `M` and integer powers of one variable. -/
abbrev Lau (M : ℕ) := AddMonoidAlgebra (ZMod M) ℤ

variable {M : ℕ}

/-- The value of a list of keys and numbers. -/
def polV (M : ℕ) : Pol → Lau M
  | .nil => 0
  | .cons k c t => .single (k : ℤ) (c : ZMod M) + polV M t

/-- The term `(-1) ^ n * c * 2 ^ h` with the key `k`. -/
def termV (M n k c h : ℕ) : Lau M := .single (k : ℤ) ((-1) ^ n * c * 2 ^ h)

/-- The value of a scalar product. -/
def dotV (M : ℕ) : Dot → Lau M
  | .nil => 0
  | .cons n k c h t => termV M n k c h + dotV M t

/-- The signs are `0` or `1`. -/
def OkD : Dot → Prop
  | .nil => True
  | .cons n _ _ _ t => n < 2 ∧ OkD t

/-- All keys are at least `l`, all numbers have the property `q`. -/
def OkP (q : ℕ → Prop) (l : ℕ) : Pol → Prop
  | .nil => True
  | .cons k c t => l ≤ k ∧ q c ∧ OkP q l t

/-- The condition `OkP` stays true if the property of the numbers is weakened and the lower bound of
the keys is lowered. -/
theorem OkP.mono {q q' : ℕ → Prop} (hq : ∀ c, q c → q' c) {l l' : ℕ} (hl : l' ≤ l) {p : Pol}
    (h : OkP q l p) : OkP q' l' p := by
  induction p with
  | nil => trivial
  | cons k c t ih => exact ⟨hl.trans h.1, hq _ h.2.1, ih h.2.2⟩

/-- A case distinction by `Nat.beq` is the case distinction by equality. -/
theorem cif_beq {α : Type} (a b : ℕ) (x y : α) :
    (Bool.rec (motive := fun _ => α) y x (Nat.beq a b)) = if a = b then x else y := by
  split_ifs with h
  · subst h
    rw [Nat.beq_refl]
  · rw [show Nat.beq a b = false from Bool.eq_false_of_not_eq_true fun e =>
      h (Nat.eq_of_beq_eq_true e)]

/-- A case distinction by `Nat.ble` is the case distinction by the order. -/
theorem cif_ble {α : Type} (a b : ℕ) (x y : α) :
    (Bool.rec (motive := fun _ => α) y x (Nat.ble a b)) = if a ≤ b then x else y := by
  split_ifs with h
  · rw [Nat.ble_eq_true_of_le h]
  · rw [show Nat.ble a b = false from Bool.eq_false_of_not_eq_true fun e =>
      h (Nat.le_of_ble_eq_true e)]

/-! ### The sum -/

/-- The sum of the empty list and `q` is `q`. -/
theorem merge_nil (q : Pol) : merge .nil q = q := rfl

/-- The sum of a list and the empty list is this list. -/
theorem merge_cons_nil (k c : ℕ) (t : Pol) : merge (.cons k c t) .nil = .cons k c t := rfl

/-- The sum of two lists with first entries takes the smaller key first, and adds the numbers of
equal keys. -/
theorem merge_cons (k c : ℕ) (t : Pol) (k' c' : ℕ) (t' : Pol) :
    merge (.cons k c t) (.cons k' c' t') = if k' ≤ k then
      if k = k' then .cons k (c + c') (merge t t') else .cons k' c' (merge (.cons k c t) t')
    else .cons k c (merge t (.cons k' c' t')) := by
  rw [← cif_beq, ← cif_ble]
  rfl

/-- The value of the sum of two lists is the sum of the values. -/
theorem polV_merge (p q : Pol) : polV M (merge p q) = polV M p + polV M q := by
  induction p generalizing q with
  | nil => rw [merge_nil, polV, zero_add]
  | cons k c t ih =>
    induction q with
    | nil => rw [merge_cons_nil, polV, polV, add_zero]
    | cons k' c' t' ih' =>
      rw [merge_cons]
      split_ifs with h1 h2
      · subst h2
        rw [polV, polV, polV, ih, Nat.cast_add, AddMonoidAlgebra.single_add]
        abel
      · rw [polV, ih', polV, polV]
        abel
      · rw [polV, ih, polV, polV]
        abel

/-- The sum of two lists keeps the lower bound of the keys, for a property that every number has. -/
theorem okP_merge {q : ℕ → Prop} (hq : ∀ c, q c) {l : ℕ} {p p' : Pol} (h : OkP q l p)
    (h' : OkP q l p') : OkP q l (merge p p') := by
  induction p generalizing p' with
  | nil => exact h'
  | cons k c t ih =>
    induction p' with
    | nil => exact h
    | cons k' c' t' ih' =>
      rw [merge_cons]
      split_ifs with h1 h2
      · exact ⟨h.1, hq _, ih h.2.2 h'.2.2⟩
      · exact ⟨h'.1, h'.2.1, ih' h'.2.2⟩
      · exact ⟨h.1, h.2.1, ih h.2.2 h'⟩

/-! ### Products -/

/-- The function `x ↦ (-1) ^ n * c * 2 ^ h * x` on numbers modulo `M`. -/
def scF (M n c h x : ℕ) : ℕ := (if n = 0 then x else M - x) * c * 2 ^ h

/-- The function `scK` hands the function `scF` to its argument. -/
theorem scK_eq {α : Type} (n c h : ℕ) (f : (ℕ → ℕ) → α) : scK M n c h f = f (scF M n c h) := by
  have e : scK M n c h f = if n = 0 then (if c = 1 then (if h = 0 then f (fun x => x) else
      f fun x => Nat.shiftLeft x h) else f fun x => Nat.shiftLeft (Nat.mul x c) h)
    else (if c = 1 then (if h = 0 then f (fun x => Nat.sub M x) else
      f fun x => Nat.shiftLeft (Nat.sub M x) h) else
        f fun x => Nat.shiftLeft (Nat.mul (Nat.sub M x) c) h) := by
    simp only [← cif_beq]
    rfl
  have s (x h : ℕ) : Nat.shiftLeft x h = x * 2 ^ h := Nat.shiftLeft_eq x h
  rw [e]
  split_ifs <;> congr 1 <;> funext x <;> simp_all [scF]

/-- Modulo `M` the function `scF` is the multiplication with `(-1) ^ n * c * 2 ^ h`, for a sign `n`
below `2` and `x` at most `M`. -/
theorem scF_val {n c h x : ℕ} (hn : n < 2) (hx : x ≤ M) :
    ((scF M n c h x : ℕ) : ZMod M) = (-1) ^ n * c * 2 ^ h * x := by
  rw [scF, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
  · obtain rfl : n = 0 := by omega
    rw [ite_eq_left rfl]
    ring
  · rw [ite_eq_right one_ne_zero, Nat.cast_sub hx, ZMod.natCast_self]
    ring

/-- The product with a term. -/
def smulF (M n s c h : ℕ) : Pol → Pol
  | .nil => .nil
  | .cons k x t => .cons (k + s) (scF M n c h x) (smulF M n s c h t)

/-- The function `smulK` hands the product `smulF` to its argument. -/
theorem smulK_eq {α : Type} (n s c h : ℕ) (f : (Pol → Pol) → α) :
    smulK M n s c h f = f (smulF M n s c h) := by
  have e : smulK M n s c h f = scK M n c h fun g => if s = 0 then
      f fun p => Pol.rec (motive := fun _ => Pol) .nil (fun k x _ ih => .cons k (g x) ih) p
    else f fun p =>
      Pol.rec (motive := fun _ => Pol) .nil (fun k x _ ih => .cons (Nat.add k s) (g x) ih) p := by
    simp only [← cif_beq]
    rfl
  rw [e, scK_eq]
  split_ifs with h1
  · congr 1
    funext p
    induction p with
    | nil => rfl
    | cons k x t ih =>
      rw [smulF, ← ih, h1, add_zero]
  · congr 1
    funext p
    induction p with
    | nil => rfl
    | cons k x t ih =>
      rw [smulF, ← ih]
      rfl

/-- The value of the product with a term is the product of the values. -/
theorem polV_smulF {n s c h : ℕ} (hn : n < 2) {l : ℕ} {p : Pol} (hp : OkP (· ≤ M) l p) :
    polV M (smulF M n s c h p) = termV M n s c h * polV M p := by
  induction p with
  | nil => rw [smulF, polV, mul_zero]
  | cons k x t ih =>
    rw [smulF, polV, polV, ih hp.2.2, mul_add, termV, AddMonoidAlgebra.single_mul_single,
      scF_val hn hp.2.1, Nat.cast_add, add_comm (k : ℤ)]

/-- The product with a term keeps the lower bound of the keys. -/
theorem okP_smulF {q q' : ℕ → Prop} (hq : ∀ c, q' c) (n s c h : ℕ) {l : ℕ} {p : Pol}
    (hp : OkP q l p) : OkP q' l (smulF M n s c h p) := by
  induction p with
  | nil => trivial
  | cons k x t ih => exact ⟨hp.1.trans (Nat.le_add_right _ _), hq _, ih hp.2.2⟩

/-- The product with a scalar product, with the opposite sign if `b` is not `0`. -/
def dotF (M b : ℕ) : Dot → Pol → Pol
  | .nil, _ => .nil
  | .cons n k c h .nil, p => smulF M (if b = 0 then n else 1 - n) k c h p
  | .cons n k c h (.cons n' k' c' h' t), p =>
    merge (smulF M (if b = 0 then n else 1 - n) k c h p) (dotF M b (.cons n' k' c' h' t) p)

/-- The function `dotK` hands the products with a scalar product and with its negative to its
argument. -/
theorem dotK_eq {α : Type} (d : Dot) (f : (Pol → Pol) → (Pol → Pol) → α) :
    dotK M d f = f (dotF M 0 d) (dotF M 1 d) := by
  induction d generalizing f with
  | nil => rfl
  | cons n k c h t ih =>
    have e : dotK M (.cons n k c h t) f = smulK M n k c h fun a0 => smulK M (1 - n) k c h fun a1 =>
      Dot.rec (motive := fun _ => α) (f a0 a1) (fun _ _ _ _ _ _ => dotK M t fun b0 b1 =>
        f (fun p => merge (a0 p) (b0 p)) (fun p => merge (a1 p) (b1 p))) t := rfl
    rw [e, smulK_eq, smulK_eq]
    cases t with
    | nil => rfl
    | cons n' k' c' h' t =>
      change dotK M _ _ = _
      rw [ih]
      rfl

/-- The value of the product with a scalar product is the product of the values, with the sign `(-1)
^ b`. -/
theorem polV_dotF {b : ℕ} (hb : b < 2) {d : Dot} (hd : OkD d) {l : ℕ} {p : Pol}
    (hp : OkP (· ≤ M) l p) : polV M (dotF M b d p) = (-1) ^ b * dotV M d * polV M p := by
  have key {n k c h : ℕ} (hn : n < 2) : polV M (smulF M (if b = 0 then n else 1 - n) k c h p) =
      (-1) ^ b * termV M n k c h * polV M p := by
    have h1 : (if b = 0 then n else 1 - n) < 2 := by split_ifs <;> omega
    rw [polV_smulF h1 hp]
    congr 1
    have h2 : ((-1 : ZMod M)) ^ (if b = 0 then n else 1 - n) = (-1) ^ b * (-1) ^ n := by
      have : b = 0 ∨ b = 1 := by omega
      have : n = 0 ∨ n = 1 := by omega
      rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> rcases ‹n = 0 ∨ n = 1› with rfl | rfl <;> simp
    have h3 : ((-1 : Lau M)) ^ b = .single 0 ((-1) ^ b) := by
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl
      · rw [pow_zero, pow_zero]
        rfl
      · rw [pow_one, pow_one, AddMonoidAlgebra.single_neg]
        rfl
    rw [termV, termV, h2, h3, AddMonoidAlgebra.single_mul_single, zero_add]
    congr 1
    ring
  induction d with
  | nil => rw [dotF, polV, dotV, mul_zero, zero_mul]
  | cons n k c h t ih =>
    cases t with
    | nil => rw [dotF, key hd.1, dotV, dotV, add_zero]
    | cons n' k' c' h' t =>
      rw [dotF, polV_merge, key hd.1, ih hd.2, show dotV M (.cons n k c h (.cons n' k' c' h' t)) =
        termV M n k c h + dotV M (.cons n' k' c' h' t) from rfl]
      ring

/-- The product with a scalar product keeps the lower bound of the keys. -/
theorem okP_dotF {q q' : ℕ → Prop} (hq : ∀ c, q' c) (b : ℕ) (d : Dot) {l : ℕ} {p : Pol}
    (hp : OkP q l p) : OkP q' l (dotF M b d p) := by
  induction d with
  | nil => trivial
  | cons n k c h t ih =>
    cases t with
    | nil => exact okP_smulF hq _ _ _ _ hp
    | cons n' k' c' h' t => exact okP_merge hq (okP_smulF hq _ _ _ _ hp) ih

/-- The value of the negative of a list is the negative of its value. -/
theorem polV_neg {l : ℕ} {p : Pol} (hp : OkP (· ≤ M) l p) : polV M (neg M p) = -polV M p := by
  induction p with
  | nil => exact neg_zero.symm
  | cons k x t ih =>
    have e : neg M (.cons k x t) = .cons k (M - x) (neg M t) := rfl
    rw [e, polV, polV, ih hp.2.2, Nat.cast_sub hp.2.1, ZMod.natCast_self, zero_sub,
      AddMonoidAlgebra.single_neg, neg_add]

/-- The negative of a list keeps the lower bound of the keys. -/
theorem okP_neg {q q' : ℕ → Prop} (hq : ∀ c, q' c) {l : ℕ} {p : Pol} (hp : OkP q l p) :
    OkP q' l (neg M p) := by
  induction p with
  | nil => trivial
  | cons k x t ih => exact ⟨hp.1, hq _, ih hp.2.2⟩

/-- The dimension as a coefficient. -/
def dimV (M W : ℕ) : Lau M := .single 0 (2 ^ W)

/-- The value of `sdim` is `(-1) ^ n` times the dimension minus `m` times the value of the list. -/
theorem polV_sdim {W n m : ℕ} (hn : n < 2) {l : ℕ} {p : Pol} (hp : OkP (· ≤ M) l p) :
    polV M (sdim M W n m p) = (-1) ^ n * (dimV M W - (m : Lau M)) * polV M p := by
  have h3 : ((-1 : Lau M)) ^ n * (dimV M W - (m : Lau M)) =
      .single 0 ((-1) ^ n * (2 ^ W - (m : ZMod M))) := by
    have h4 : (m : Lau M) = .single 0 (m : ZMod M) := rfl
    have h5 : ((-1 : Lau M)) ^ n = .single 0 ((-1) ^ n) := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · rw [pow_zero, pow_zero]
        rfl
      · rw [pow_one, pow_one, AddMonoidAlgebra.single_neg]
        rfl
    rw [h4, h5, dimV, ← AddMonoidAlgebra.single_sub, AddMonoidAlgebra.single_mul_single, zero_add]
  rw [h3]
  have s (x h : ℕ) : Nat.shiftLeft x h = x * 2 ^ h := Nat.shiftLeft_eq x h
  have e : sdim M W n m p = if n = 0 then Pol.rec (motive := fun _ => Pol) .nil (fun k x _ ih =>
      .cons k (Nat.add (Nat.shiftLeft x W) (Nat.mul m (Nat.sub M x))) ih) p
    else Pol.rec (motive := fun _ => Pol) .nil (fun k x _ ih =>
      .cons k (Nat.add (Nat.shiftLeft (Nat.sub M x) W) (Nat.mul m x)) ih) p := by
    rw [← cif_beq]
    rfl
  rw [e]
  clear e
  split_ifs with h1
  · subst h1
    induction p with
    | nil => exact (mul_zero _).symm
    | cons k x t ih =>
      change polV M (.cons k (Nat.shiftLeft x W + m * (M - x)) _) = _
      rw [polV, polV, ih hp.2.2, mul_add,
        AddMonoidAlgebra.single_mul_single, zero_add, s]
      congr 2
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.2.1, ZMod.natCast_self]
      push_cast
      ring
  · obtain rfl : n = 1 := by omega
    induction p with
    | nil => exact (mul_zero _).symm
    | cons k x t ih =>
      change polV M (.cons k (Nat.shiftLeft (M - x) W + m * x) _) = _
      rw [polV, polV, ih hp.2.2, mul_add,
        AddMonoidAlgebra.single_mul_single, zero_add, s]
      congr 2
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.2.1, ZMod.natCast_self]
      push_cast
      ring

/-- The product `sdim` keeps the lower bound of the keys. -/
theorem okP_sdim {q q' : ℕ → Prop} (hq : ∀ c, q' c) (W n m : ℕ) {l : ℕ} {p : Pol}
    (hp : OkP q l p) : OkP q' l (sdim M W n m p) := by
  have e : sdim M W n m p = if n = 0 then Pol.rec (motive := fun _ => Pol) .nil (fun k x _ ih =>
      .cons k (Nat.add (Nat.shiftLeft x W) (Nat.mul m (Nat.sub M x))) ih) p
    else Pol.rec (motive := fun _ => Pol) .nil (fun k x _ ih =>
      .cons k (Nat.add (Nat.shiftLeft (Nat.sub M x) W) (Nat.mul m x)) ih) p := by
    rw [← cif_beq]
    rfl
  rw [e]
  split_ifs
  · clear e
    induction p with
    | nil => trivial
    | cons k x t ih => exact ⟨hp.1, hq _, ih hp.2.2⟩
  · clear e
    induction p with
    | nil => trivial
    | cons k x t ih => exact ⟨hp.1, hq _, ih hp.2.2⟩

/-! ### Reduced numbers -/

/-- The numbers reduced, without zeros. -/
def normF (N M : ℕ) : Pol → Pol
  | .nil => .nil
  | .cons k c t => if ((c &&& M) + c >>> N) % M = 0 then normF N M t
    else .cons k (((c &&& M) + c >>> N) % M) (normF N M t)

/-- The function `normP` hands the reduced list `normF` to its argument. -/
theorem normP_eq {α : Type} (N : ℕ) (p : Pol) (f : Pol → α) : normP N M p f = f (normF N M p) := by
  induction p generalizing f with
  | nil => rfl
  | cons k c t ih =>
    have e : normP N M (.cons k c t) f = Bool.rec (motive := fun _ => α)
        (normP N M t fun t => f (.cons k (((c &&& M) + c >>> N) % M) t)) (normP N M t f)
        (Nat.beq (((c &&& M) + c >>> N) % M) 0) := rfl
    rw [e, cif_beq, ih, ih, normF]
    split_ifs <;> rfl

/-- The sum of the lowest `N` bits of `c` and of the rest, reduced modulo `M = 2 ^ N - 1`, is `c`
modulo `M`. -/
theorem fold_eq {N : ℕ} (hM : M = 2 ^ N - 1) (c : ℕ) :
    ((((c &&& M) + c >>> N) % M : ℕ) : ZMod M) = c := by
  have h1 : c &&& M = c % 2 ^ N := by rw [hM]; exact Nat.and_two_pow_sub_one_eq_mod c N
  have h2 : ((2 ^ N : ℕ) : ZMod M) = 1 := by
    have h3 : 2 ^ N = M + 1 := by
      have := Nat.one_le_two_pow (n := N)
      omega
    rw [h3, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [ZMod.natCast_mod, h1, Nat.shiftRight_eq_div_pow]
  conv_rhs => rw [← Nat.div_add_mod c (2 ^ N), Nat.cast_add, Nat.cast_mul, h2, one_mul]
  rw [Nat.cast_add, add_comm]

/-- Reducing the numbers does not change the value of a list. -/
theorem polV_normF {N : ℕ} (hM : M = 2 ^ N - 1) (p : Pol) :
    polV M (normF N M p) = polV M p := by
  induction p with
  | nil => rfl
  | cons k c t ih =>
    rw [normF]
    split_ifs with h
    · have h1 := fold_eq hM c
      rw [h, Nat.cast_zero] at h1
      rw [ih, polV, ← h1, AddMonoidAlgebra.single_zero, zero_add]
    · rw [polV, polV, ih, fold_eq hM]

/-- Reducing the numbers keeps the lower bound of the keys, and the new numbers are at most `M`. -/
theorem okP_normF {q : ℕ → Prop} (hM : 0 < M) (N : ℕ) {l : ℕ} {p : Pol} (hp : OkP q l p) :
    OkP (· ≤ M) l (normF N M p) := by
  induction p with
  | nil => trivial
  | cons k c t ih =>
    rw [normF]
    split_ifs
    · exact ih hp.2.2
    · exact ⟨hp.1, (Nat.mod_lt _ hM).le, ih hp.2.2⟩

/-- The comparison of two lists. -/
theorem eq_of_same {p q : Pol} (h : same p q = true) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons => exact absurd h Bool.false_ne_true
  | cons k c t ih =>
    cases q with
    | nil => exact absurd h Bool.false_ne_true
    | cons k' c' t' =>
      have e : same (.cons k c t) (.cons k' c' t') = if k = k' then if c = c' then same t t' else
          false else false := by
        rw [← cif_beq, ← cif_beq]
        rfl
      rw [e] at h
      split_ifs at h with h1 h2
      rw [h1, h2, ih h]

end

end QED.FourLoop.LineTrace.Kernel

end
