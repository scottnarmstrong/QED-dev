/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ComplexDisc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fast form of the test of the growth

`growTest` expands every entry of the matrix around every piece of a segment. Here all entries are
packed into one integer, with one digit in base `2 ^ w` for each entry, multiplied by its weight.
One evaluation of a polynomial with these integers as coefficients gives all expansions at once.
A conjunction of bits selects the positive coefficients, and a remainder modulo `2 ^ (w N) - 1`
adds the coefficients that belong to the same entry.

`growTest_of_packed`: if `packedGrow` is true, so is `growTest`.
-/

@[expose] public section

namespace QED.Quadrature.ComplexPanel

open Finset
open Residual (ones ones_eq)

noncomputable section

/-! ### Values that are computed before they are used -/

/-- The value of `f` at `n`; the kernel evaluates `n` first. -/
def bindN {β : Type} (n : ℕ) (f : ℕ → β) : β := Nat.rec (f 0) (fun p _ => f (Nat.succ p)) n

/-- The value of `f` at the integer `n`; the kernel evaluates `n` first. -/
def bindZ {β : Type} (n : ℤ) (f : ℤ → β) : β :=
  Int.rec (fun a => bindN a fun a => f (Int.ofNat a))
    (fun a => bindN a fun a => f (Int.negSucc a)) n

/-- The value of `f` at a pair of integers; the kernel evaluates the pair first. -/
def bindP {β : Type} (x : P2 ℤ) (f : P2 ℤ → β) : β :=
  bindZ x.re fun a => bindZ x.im fun b => f ⟨a, b⟩

/-! ### The entries in one integer -/

/-- The positive part of an integer. -/
def posZ (c : ℤ) : ℕ := Int.rec (fun a => a) (fun _ => 0) c
/-- The negative part of an integer. -/
def negZ (c : ℤ) : ℕ := Int.rec (fun _ => 0) (fun a => Nat.succ a) c
/-- The first coefficient. -/
def hdZ (p : List ℤ) : ℤ := List.rec (Int.ofNat 0) (fun c _ _ => c) p
/-- The other coefficients. -/
def tlZ (p : List ℤ) : List ℤ := List.rec [] (fun _ q _ => q) p

/-- All entries of the rows with the weights of their columns. -/
def slots (wt : List ℕ) (S : List RowD) : List (ℕ × List ℤ) :=
  List.rec [] (fun r _ ih => List.rec ih (fun e _ jh => (wt.getD e.1 0, e.2) :: jh) r.ent) S

/-- The positive parts of the first coefficients, times the weights, in base `2 ^ w`. -/
def packPos (w : ℕ) (L : List (ℕ × List ℤ)) : ℕ :=
  List.rec 0 (fun s _ ih => Nat.add (Nat.mul s.1 (posZ (hdZ s.2))) (Nat.shiftLeft ih w)) L
/-- The negative parts of the first coefficients, times the weights, in base `2 ^ w`. -/
def packNeg (w : ℕ) (L : List (ℕ × List ℤ)) : ℕ :=
  List.rec 0 (fun s _ ih => Nat.add (Nat.mul s.1 (negZ (hdZ s.2))) (Nat.shiftLeft ih w)) L
/-- The entries without their first coefficients. -/
def tails (L : List (ℕ × List ℤ)) : List (ℕ × List ℤ) :=
  List.rec [] (fun s _ ih => (s.1, tlZ s.2) :: ih) L

/-- The packed coefficients of the degrees below `n`. -/
def packs (w n : ℕ) : List (ℕ × List ℤ) → List ℤ :=
  Nat.rec (fun _ => []) (fun _ ih L => Int.subNatNat (packPos w L) (packNeg w L) :: ih (tails L)) n

/-- The value of `f` at the packed coefficients, which are evaluated first. -/
def withPacks {β : Type} (w n : ℕ) (L : List (ℕ × List ℤ)) (f : List ℤ → β) : β :=
  Nat.rec (motive := fun _ => List (ℕ × List ℤ) → (List ℤ → β) → β) (fun _ f => f [])
    (fun _ ih L f => bindZ (Int.subNatNat (packPos w L) (packNeg w L)) fun c =>
      ih (tails L) fun l => f (c :: l)) n L f

/-- The sum of `s.1 * ∑ |c|` over all entries. -/
def total (L : List (ℕ × List ℤ)) : ℕ := List.rec 0 (fun s _ ih =>
  Nat.add (Nat.mul s.1 (List.rec 0 (fun c _ jh => Nat.add c.natAbs jh) s.2)) ih) L

/-! ### One piece -/

/-- The product with `2 ^ n`. -/
def shl (x : ℤ) (n : ℕ) : ℤ := Int.rec (fun a => Int.ofNat (Nat.shiftLeft a n))
  (fun a => Int.neg (Int.ofNat (Nat.shiftLeft (Nat.succ a) n))) x

/-- The product with `α + η * 2 ^ n`. -/
def stepAt {β : Type} (α η : P2 ℤ) (n : ℕ) (x : P2 ℤ) (f : P2 ℤ → β) : β :=
  bindP (kmul η x) fun y => f (kadd (kmul α x) ⟨shl y.re n, shl y.im n⟩)

/-- The value of `f` at `khom (α + η * 2 ^ n) m l d`, computed step by step. -/
def withHom {β : Type} (α η : P2 ℤ) (n m : ℕ) (l : List ℤ) (d : ℕ) (f : P2 ℤ → β) : β :=
  List.rec (motive := fun _ => ℕ → (P2 ℤ → β) → β) (fun _ f => f ⟨Int.ofNat 0, Int.ofNat 0⟩)
    (fun c _ ih d f => ih (Nat.sub d 1) fun x => stepAt α η n x fun y =>
      bindP (kadd ⟨Int.mul c (Int.ofNat (Nat.pow m d)), Int.ofNat 0⟩ y) f) l d f

/-- The number with the nonnegative digits of `Y - H`, where all digits of `H` are `2 ^ v`. -/
def posDigits (v H Y : ℕ) : ℕ :=
  bindN (Nat.land Y H) fun Z => Nat.land Y (Nat.sub Z (Nat.shiftRight Z v))

/-- The absolute values of the digits of `x`, added over the blocks of the modulus `M + 1`; the
number `y` is the sum of the blocks of `x` itself. -/
def absDigits (v H M : ℕ) (x y : ℤ) : ℕ :=
  bindN (Int.toNat (Int.add x (Int.ofNat H))) fun Y =>
    Int.toNat (Int.sub (Int.ofNat (Nat.mul 2 (Nat.mod (posDigits v H Y) M))) y)

/-- The test of one row, with the number `A` for the sum of its entries. -/
def packedRow (D Y g : ℕ) (α η : P2 ℤ) (m : ℕ) (r : RowD) (u A : ℕ) : Bool :=
  bindN (lowProd α η m r.den) fun δ => and (and (Nat.ble 1 δ) (Nat.ble 1 u))
    (Nat.ble (Nat.mul (Nat.mul (Nat.mul (upper η) (Nat.mul 2 A)) (Nat.pow 10 r.den.length)) Y)
      (Nat.mul (Nat.mul 4 g)
        (Nat.mul u (Nat.mul (Nat.mul m δ) (Nat.pow m (Nat.sub D (deg r.den)))))))

/-- The digits of `A` are cut into the rows; `T` tests each row with the sum of its digits. -/
def cutRows (w : ℕ) (T : RowD → ℕ → ℕ → Bool) (S : List RowD) : List ℕ → ℕ → Bool :=
  List.rec (fun _ _ => true) (fun r _ ih wt A => bindN (Nat.mul w r.ent.length) fun k =>
    and (T r (wt.headD 0) (Nat.mod (Nat.mod A (Nat.pow 2 k)) (Nat.sub (Nat.pow 2 w) 1)))
      (bindN (Nat.shiftRight A k) (ih wt.tail))) S

/-- The test of the entries of the rows and of their degrees. -/
def shapeTest (N D : ℕ) (S : List RowD) : Bool := List.rec true (fun r _ ih =>
  and (and (entTest N (deg r.den) r.ent) (Nat.ble (deg r.den) D)) ih) S

/-- **The fast test of the growth**, with digits of `w` places and entries of degree at most `D`. -/
def packedGrow (P : Panel) (S : List RowD) (N Y w D : ℕ) (l : Leg) : Bool :=
  and (and (Nat.beq S.length N) (and (Nat.ble 1 w) (shapeTest N D S)))
    (bindN (slots P.wt S).length fun K => bindN (total (slots P.wt S)) fun C =>
    bindN (Nat.sub w 1) fun v => bindN (Nat.pow 2 v) fun h =>
    bindN (Nat.mul h (ones w (Nat.mul K (Nat.succ D)))) fun H =>
    bindN (Nat.sub (Nat.pow 2 (Nat.mul w K)) 1) fun M =>
    bindP (P.along l).η fun η => bindN (Nat.mul l.s (P.along l).m) fun m =>
    withPacks w (Nat.succ D) (slots P.wt S) fun c =>
    Nat.rec true (fun t ih => and (bindP (piece (P.along l) l.s t) fun α =>
      and (and (Nat.ble 1 m)
          (Nat.blt (Nat.mul C (Nat.pow (Nat.add m (Nat.add (size2 α) (size2 η))) D)) h))
        (withHom α η (Nat.mul w K) m c D fun x => withHom α η 0 m c D fun y =>
          bindN (Nat.add (absDigits v H M x.re y.re) (absDigits v H M x.im y.im))
            (cutRows w (packedRow D Y (l.G.getD t 0) α η m) S P.wt))) ih) l.s)

/-! ### The computed forms are the plain ones -/

theorem bindN_eq {β : Type} (n : ℕ) (f : ℕ → β) : bindN n f = f n := by cases n <;> rfl

theorem bindZ_eq {β : Type} (n : ℤ) (f : ℤ → β) : bindZ n f = f n := by
  cases n with
  | ofNat a => exact bindN_eq a fun a => f (Int.ofNat a)
  | negSucc a => exact bindN_eq a fun a => f (Int.negSucc a)

theorem bindP_eq {β : Type} (x : P2 ℤ) (f : P2 ℤ → β) : bindP x f = f x := by
  rw [bindP, bindZ_eq, bindZ_eq]

theorem withPacks_eq {β : Type} (w : ℕ) : ∀ (n : ℕ) (L : List (ℕ × List ℤ)) (f : List ℤ → β),
    withPacks w n L f = f (packs w n L)
  | 0, _, _ => rfl
  | n + 1, L, f => by
    change bindZ _ (fun c => withPacks w n (tails L) fun l => f (c :: l)) = _
    rw [bindZ_eq, withPacks_eq w n]; rfl

theorem shl_eq (x : ℤ) (n : ℕ) : shl x n = x * 2 ^ n := by
  cases x with
  | ofNat a =>
    change ((a <<< n : ℕ) : ℤ) = (a : ℤ) * 2 ^ n
    rw [Nat.shiftLeft_eq]; push_cast; rfl
  | negSucc a =>
    change -(((a + 1) <<< n : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, Int.negSucc_eq]; push_cast; ring

/-- The point `α + η * 2 ^ n`. -/
def far (α η : P2 ℤ) (n : ℕ) : P2 ℤ := ⟨α.re + η.re * 2 ^ n, α.im + η.im * 2 ^ n⟩

theorem stepAt_eq {β : Type} (α η : P2 ℤ) (n : ℕ) (x : P2 ℤ) (f : P2 ℤ → β) :
    stepAt α η n x f = f (kmul (far α η n) x) := by
  rw [stepAt, bindP_eq, shl_eq, shl_eq]
  refine congrArg f ?_
  rw [kadd_eq, kmul_eq, kmul_eq, kmul_eq]
  simp only [P2.add, P2.mul, far, P2.mk.injEq]
  constructor <;> ring

theorem withHom_eq {β : Type} (α η : P2 ℤ) (n m : ℕ) : ∀ (l : List ℤ) (d : ℕ) (f : P2 ℤ → β),
    withHom α η n m l d f = f (khom (far α η n) m l d)
  | [], _, _ => rfl
  | c :: l, d, f => by
    refine (withHom_eq α η n m l (d - 1) _).trans ?_
    rw [stepAt_eq, bindP_eq]; rfl

/-! ### The packed coefficients -/

theorem posZ_sub (c : ℤ) : (posZ c : ℤ) - negZ c = c := by
  cases c with
  | ofNat a => simp [posZ, negZ]
  | negSucc a => simp only [posZ, negZ, Int.negSucc_eq]; push_cast; ring

/-- A list of integers as digits in base `b`. -/
def dig (b : ℤ) (l : List ℤ) : ℤ := l.foldr (fun c v => c + b * v) 0

theorem packs_head (w : ℕ) : ∀ L : List (ℕ × List ℤ),
    Int.subNatNat (packPos w L) (packNeg w L) = dig (2 ^ w) (L.map fun s => s.1 * hdZ s.2)
  | [] => rfl
  | s :: L => by
    have h1 : packPos w (s :: L) = s.1 * posZ (hdZ s.2) + packPos w L <<< w := rfl
    have h2 : packNeg w (s :: L) = s.1 * negZ (hdZ s.2) + packNeg w L <<< w := rfl
    have h3 := packs_head w L
    have h4 := posZ_sub (hdZ s.2)
    rw [Int.subNatNat_eq_coe] at h3 ⊢
    rw [List.map_cons, dig, List.foldr_cons, ← dig, ← h3, h1, h2, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq]
    push_cast
    linear_combination (s.1 : ℤ) * h4

theorem khom_split (τ : P2 ℤ) (m : ℕ) (p : List ℤ) (d : ℕ) : khom τ m p d =
    kadd ⟨hdZ p * ((m ^ d : ℕ) : ℤ), 0⟩ (kmul τ (khom τ m (tlZ p) (d - 1))) := by
  cases p with
  | nil => simp [khom, hdZ, tlZ, kadd_eq, kmul_eq, P2.add, P2.mul]
  | cons c l => rfl

theorem khom_packs (τ : P2 ℤ) (m w : ℕ) : ∀ (n : ℕ) (L : List (ℕ × List ℤ)) (d : ℕ),
    (∀ s ∈ L, s.2.length ≤ n) → khom τ m (packs w n L) d =
      ⟨dig (2 ^ w) (L.map fun s => s.1 * (khom τ m s.2 d).re),
        dig (2 ^ w) (L.map fun s => s.1 * (khom τ m s.2 d).im)⟩
  | 0, L, d, h => by
    have h0 : ∀ L : List (ℕ × List ℤ), (∀ s ∈ L, s.2.length ≤ 0) →
        dig (2 ^ w) (L.map fun s => s.1 * (khom τ m s.2 d).re) = 0 ∧
        dig (2 ^ w) (L.map fun s => s.1 * (khom τ m s.2 d).im) = 0 := by
      intro L
      induction L with
      | nil => intro _; simp [dig]
      | cons s L ih =>
        intro h
        obtain ⟨h1, h2⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
        have h3 : s.2 = [] := by simpa using h s List.mem_cons_self
        rw [List.map_cons, List.map_cons, dig, List.foldr_cons, ← dig, h1, dig, List.foldr_cons,
          ← dig, h2, h3]
        simp [khom]
    rw [(h0 L h).1, (h0 L h).2]; rfl
  | n + 1, L, d, h => by
    have h1 : packs w (n + 1) L =
      Int.subNatNat (packPos w L) (packNeg w L) :: packs w n (tails L) := rfl
    have ht : ∀ L : List (ℕ × List ℤ), tails L = L.map fun s => (s.1, tlZ s.2) := by
      intro L; induction L with
      | nil => rfl
      | cons s L ih => rw [List.map_cons, ← ih]; rfl
    have h2 := khom_packs τ m w n (tails L) (d - 1) (by
      rw [ht]; intro s hs
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
      have := h u hu
      cases hp : u.2 with
      | nil => simp [tlZ]
      | cons c l => rw [hp] at this; simpa [tlZ] using this)
    rw [h1, khom_split]
    change kadd ⟨Int.subNatNat (packPos w L) (packNeg w L) * _, 0⟩
      (kmul τ (khom τ m (packs w n (tails L)) (d - 1))) = _
    rw [h2, packs_head, ht]
    clear h h1 h2
    induction L with
    | nil => simp [dig, kadd_eq, kmul_eq, P2.add, P2.mul]
    | cons s L ih =>
      rw [kadd_eq, kmul_eq] at ih ⊢
      simp only [P2.add, P2.mul, P2.mk.injEq, List.map_cons, dig, List.foldr_cons] at ih ⊢
      obtain ⟨ih1, ih2⟩ := ih
      rw [khom_split τ m s.2 d, kadd_eq, kmul_eq, ← ih1, ← ih2]
      simp only [P2.add, P2.mul]
      constructor <;> ring

/-! ### The expansion of one entry -/

/-- The value of a list of pairs at an integer. -/
def lev (B : ℤ) (l : List (P2 ℤ)) : P2 ℤ :=
  ⟨dig B (l.map P2.re), dig B (l.map P2.im)⟩

theorem lev_shift (B : ℤ) (α η : P2 ℤ) : ∀ (L : List (P2 ℤ)) (u : P2 ℤ),
    lev B (List.rec (fun u : P2 ℤ => [u])
      (fun b _ ih u => kadd u (kmul α b) :: ih (kmul η b)) L u) =
      kadd u (kmul ⟨α.re + η.re * B, α.im + η.im * B⟩ (lev B L))
  | [], u => by simp [lev, dig, kadd_eq, kmul_eq, P2.add, P2.mul]
  | b :: L, u => by
    have h := lev_shift B α η L (kmul η b)
    simp only [lev, dig, kadd_eq, kmul_eq, P2.add, P2.mul, P2.mk.injEq, List.map_cons,
      List.foldr_cons] at h ⊢
    rw [h.1, h.2]
    constructor <;> ring

theorem lev_coefs (B : ℤ) (α η : P2 ℤ) (m : ℕ) : ∀ (l : List ℤ) (d : ℕ),
    lev B (coefs α η m l d) = khom ⟨α.re + η.re * B, α.im + η.im * B⟩ m l d
  | [], _ => rfl
  | c :: l, d => by
    refine (lev_shift B α η (coefs α η m l (d - 1)) _).trans ?_
    rw [lev_coefs B α η m l (d - 1)]; rfl

theorem length_coefs (α η : P2 ℤ) (m : ℕ) : ∀ (l : List ℤ) (d : ℕ),
    (coefs α η m l d).length = l.length
  | [], _ => rfl
  | c :: l, d => by
    have h : ∀ (L : List (P2 ℤ)) (u : P2 ℤ), (List.rec (motive := fun _ => P2 ℤ → List (P2 ℤ))
        (fun u : P2 ℤ => [u])
        (fun b _ ih u => kadd u (kmul α b) :: ih (kmul η b)) L u).length = L.length + 1 := by
      intro L; induction L with
      | nil => intro u; rfl
      | cons b L ih => intro u; exact congrArg (· + 1) (ih _)
    refine (h (coefs α η m l (d - 1)) _).trans ?_
    rw [length_coefs α η m l (d - 1)]; rfl

/-- The sum of the absolute values of all parts. -/
def nrm (L : List (P2 ℤ)) : ℕ := (L.map size2).sum

theorem size2_add (x y : P2 ℤ) : size2 (kadd x y) ≤ size2 x + size2 y := by
  have h1 := Int.natAbs_add_le x.re y.re
  have h2 := Int.natAbs_add_le x.im y.im
  change (x.re + y.re).natAbs + (x.im + y.im).natAbs ≤ x.re.natAbs + x.im.natAbs + (_ + _)
  omega

theorem size2_mul (x y : P2 ℤ) : size2 (kmul x y) ≤ size2 x * size2 y := by
  have h1 := Int.natAbs_sub_le (x.re * y.re) (x.im * y.im)
  have h2 := Int.natAbs_add_le (x.re * y.im) (x.im * y.re)
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1 h2
  change (x.re * y.re - x.im * y.im).natAbs + (x.re * y.im + x.im * y.re).natAbs ≤
    (x.re.natAbs + x.im.natAbs) * (y.re.natAbs + y.im.natAbs)
  nlinarith

theorem nrm_shift (α η : P2 ℤ) : ∀ (L : List (P2 ℤ)) (u : P2 ℤ),
    nrm (List.rec (fun u : P2 ℤ => [u])
      (fun b _ ih u => kadd u (kmul α b) :: ih (kmul η b)) L u) ≤
      size2 u + (size2 α + size2 η) * nrm L
  | [], u => by simp [nrm]
  | b :: L, u => by
    have h := nrm_shift α η L (kmul η b)
    have h1 := size2_add u (kmul α b)
    have h2 := size2_mul α b
    have h3 := size2_mul η b
    simp only [nrm, List.map_cons, List.sum_cons] at h ⊢
    nlinarith

theorem nrm_coefs {α η : P2 ℤ} {m G : ℕ} (hG : m + (size2 α + size2 η) = G) :
    ∀ (l : List ℤ) (d : ℕ), l.length ≤ d + 1 →
      nrm (coefs α η m l d) ≤ (l.map Int.natAbs).sum * G ^ d
  | [], _, _ => by simp [coefs, nrm]
  | c :: l, d, h => by
    refine (nrm_shift α η (coefs α η m l (d - 1)) _).trans ?_
    have h1 : size2 ⟨Int.mul c (Int.ofNat (Nat.pow m d)), 0⟩ = c.natAbs * m ^ d := by
      change (c * ((m ^ d : ℕ) : ℤ)).natAbs + 0 = _
      rw [Int.natAbs_mul, Int.natAbs_natCast, add_zero]
    have h2 : m ^ d ≤ G ^ d := Nat.pow_le_pow_left (by omega) d
    have h4 : ((c :: l).map Int.natAbs).sum * G ^ d =
        c.natAbs * G ^ d + (l.map Int.natAbs).sum * G ^ d := by
      rw [List.map_cons, List.sum_cons, add_mul]
    rw [h1, h4]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ h2) ?_
    rcases d with _ | d
    · obtain rfl : l = [] := by simpa using h
      simp [coefs, nrm]
    · have h3 := nrm_coefs hG l d (by simpa using h)
      rw [Nat.add_sub_cancel]
      calc (size2 α + size2 η) * nrm (coefs α η m l d)
          ≤ G * ((l.map Int.natAbs).sum * G ^ d) := Nat.mul_le_mul (by omega) h3
        _ = (l.map Int.natAbs).sum * G ^ (d + 1) := by ring

theorem upSum_le (L : List (P2 ℤ)) : upSum L ≤ 2 * nrm L := by
  induction L with
  | nil => simp [upSum, nrm]
  | cons c L ih =>
    have h : upSum (c :: L) = upper c + upSum L := rfl
    have h1 : upper c ≤ 2 * size2 c := by
      change c.re.natAbs + c.im.natAbs + cond _ _ _ ≤ 2 * (c.re.natAbs + c.im.natAbs)
      cases Nat.ble c.re.natAbs c.im.natAbs <;>
        simp only [Bool.cond_true, Bool.cond_false] <;> omega
    rw [h]; simp only [nrm, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem upSum_coefs (α η : P2 ℤ) (m j : ℕ) : ∀ (l : List ℤ) (d : ℕ), l.length ≤ d + 1 →
    upSum (coefs α η m l (d + j)) = m ^ j * upSum (coefs α η m l d) := by
  have hs : ∀ (k : ℕ) (L : List (P2 ℤ)) (u : P2 ℤ),
      (List.rec (motive := fun _ => P2 ℤ → List (P2 ℤ)) (fun u : P2 ℤ => [u])
        (fun b _ ih u => kadd u (kmul α b) :: ih (kmul η b))
        (L.map fun c => (⟨k * c.re, k * c.im⟩ : P2 ℤ)) ⟨k * u.re, k * u.im⟩) =
      (List.rec (motive := fun _ => P2 ℤ → List (P2 ℤ)) (fun u : P2 ℤ => [u])
        (fun b _ ih u => kadd u (kmul α b) :: ih (kmul η b)) L u).map
          fun c => (⟨k * c.re, k * c.im⟩ : P2 ℤ) := by
    intro k L
    induction L with
    | nil => intro u; rfl
    | cons b L ih =>
      intro u
      have h1 : kmul η ⟨k * b.re, k * b.im⟩ = ⟨k * (kmul η b).re, k * (kmul η b).im⟩ := by
        rw [kmul_eq, kmul_eq]; simp only [P2.mul, P2.mk.injEq]; constructor <;> ring
      have h2 : kadd ⟨k * u.re, k * u.im⟩ (kmul α ⟨k * b.re, k * b.im⟩) =
          ⟨k * (kadd u (kmul α b)).re, k * (kadd u (kmul α b)).im⟩ := by
        rw [kmul_eq, kmul_eq, kadd_eq, kadd_eq]
        simp only [P2.mul, P2.add, P2.mk.injEq]; constructor <;> ring
      change kadd _ _ :: _ = _ :: _
      rw [h2]
      refine congrArg _ ?_
      rw [← ih (kmul η b), ← h1]
  have hc : ∀ (l : List ℤ) (d : ℕ), l.length ≤ d + 1 → coefs α η m l (d + j) =
      (coefs α η m l d).map fun c => (⟨(m ^ j : ℕ) * c.re, (m ^ j : ℕ) * c.im⟩ : P2 ℤ) := by
    intro l
    induction l with
    | nil => intro d _; rfl
    | cons c l ih =>
      intro d h
      refine Eq.trans ?_ (hs (m ^ j) (coefs α η m l (d - 1)) ⟨c * ((m ^ d : ℕ) : ℤ), 0⟩)
      have h1 : coefs α η m l (d + j - 1) = (coefs α η m l (d - 1)).map
          fun c => (⟨(m ^ j : ℕ) * c.re, (m ^ j : ℕ) * c.im⟩ : P2 ℤ) := by
        rcases d with _ | d
        · obtain rfl : l = [] := by simpa using h
          rfl
        · rw [Nat.add_sub_cancel, ← ih d (by simpa using h)]
          congr 1; omega
      have h2 : (⟨((m ^ j : ℕ) : ℤ) * (c * ((m ^ d : ℕ) : ℤ)), ((m ^ j : ℕ) : ℤ) * 0⟩ : P2 ℤ) =
          ⟨c * ((m ^ (d + j) : ℕ) : ℤ), 0⟩ := by
        simp only [P2.mk.injEq, mul_zero, and_true]; push_cast; ring
      rw [h2, ← h1]; rfl
  intro l d h
  rw [hc l d h]
  induction coefs α η m l d with
  | nil => simp [upSum]
  | cons c L ih =>
    have h1 : ∀ (c : P2 ℤ) L, upSum (c :: L) = upper c + upSum L := fun _ _ => rfl
    have h2 : upper ⟨((m ^ j : ℕ) : ℤ) * c.re, ((m ^ j : ℕ) : ℤ) * c.im⟩ = m ^ j * upper c := by
      have e : ∀ x : P2 ℤ, upper x = x.re.natAbs + x.im.natAbs + max x.re.natAbs x.im.natAbs := by
        intro x
        change x.re.natAbs + x.im.natAbs +
          cond (Nat.ble x.re.natAbs x.im.natAbs) x.im.natAbs x.re.natAbs = _
        rcases Nat.le_total x.re.natAbs x.im.natAbs with h | h
        · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, max_eq_right h]
        · by_cases h' : x.re.natAbs ≤ x.im.natAbs
          · rw [Nat.ble_eq_true_of_le h', Bool.cond_true, max_eq_right h']
          · rw [Bool.eq_false_iff.2 (fun t => h' (Nat.le_of_ble_eq_true t)), Bool.cond_false,
              max_eq_left h]
      rw [e, e, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
      ring
    rw [List.map_cons, h1, h1, ih, h2, mul_add]

/-! ### Digits -/

theorem land_block {w x X y Y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (x + 2 ^ w * X) &&& (y + 2 ^ w * Y) = (x &&& y) + 2 ^ w * (X &&& Y) := by
  have hxy : x &&& y < 2 ^ w := lt_of_le_of_lt Nat.and_le_left hx
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, add_comm x, add_comm y, add_comm (x &&& y),
    Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ hxy]
  split_ifs <;> rw [Nat.testBit_and]

theorem land_sum {w : ℕ} : ∀ (n : ℕ) (x y : ℕ → ℕ), (∀ i, x i < 2 ^ w) → (∀ i, y i < 2 ^ w) →
    (∑ i ∈ range n, (2 ^ w) ^ i * x i) &&& (∑ i ∈ range n, (2 ^ w) ^ i * y i) =
      ∑ i ∈ range n, (2 ^ w) ^ i * (x i &&& y i)
  | 0, _, _, _, _ => by simp
  | n + 1, x, y, hx, hy => by
    have h : ∀ x : ℕ → ℕ, ∑ i ∈ range (n + 1), (2 ^ w) ^ i * x i =
        x 0 + 2 ^ w * ∑ i ∈ range n, (2 ^ w) ^ i * x (i + 1) := by
      intro x
      rw [sum_range_succ', pow_zero, one_mul, add_comm, mul_sum]
      exact congrArg _ (sum_congr rfl fun i _ => by ring)
    rw [h x, h y, h fun i => x i &&& y i, land_block (hx 0) (hy 0),
      land_sum n _ _ (fun i => hx (i + 1)) fun i => hy (i + 1)]

theorem posDigits_sum {v n : ℕ} {f : ℕ → ℤ} (hf : ∀ i, |f i| < 2 ^ v) :
    posDigits v (2 ^ v * ∑ i ∈ range n, (2 ^ (v + 1)) ^ i)
      (∑ i ∈ range n, (2 ^ (v + 1)) ^ i * (f i + 2 ^ v).toNat) =
      ∑ i ∈ range n, (2 ^ (v + 1)) ^ i * (f i).toNat := by
  have hp : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
  have h0 : 0 < 2 ^ v := by positivity
  have hy : ∀ i, (f i + 2 ^ v).toNat < 2 ^ (v + 1) := by
    intro i
    have := abs_lt.1 (hf i)
    zify
    rw [Int.toNat_of_nonneg (by linarith)]; linarith [show (2 : ℤ) ^ (v + 1) = 2 * 2 ^ v by ring]
  set y := fun i => (f i + 2 ^ v).toNat with hydef
  have hH : 2 ^ v * ∑ i ∈ range n, (2 ^ (v + 1)) ^ i =
      ∑ i ∈ range n, (2 ^ (v + 1)) ^ i * 2 ^ v := by rw [mul_comm, sum_mul]
  have h1 : ∀ i, y i &&& 2 ^ v = 2 ^ v * (if 0 ≤ f i then 1 else 0) := by
    intro i
    have h2 := abs_lt.1 (hf i)
    split_ifs with h
    · have : y i = (f i).toNat + 2 ^ v * 1 := by
        rw [hydef]; zify
        rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg h]; ring
      have h3 : (f i).toNat < 2 ^ v := by
        zify; rw [Int.toNat_of_nonneg h]; linarith
      have h4 := land_block (X := 1) (y := 0) (Y := 1) h3 h0
      rw [this]; simpa using h4
    · have : y i < 2 ^ v := by
        rw [hydef]; zify
        rw [Int.toNat_of_nonneg (by linarith)]; linarith
      have h4 := land_block (X := 0) (y := 0) (Y := 1) this h0
      simpa using h4
  have h2 : ∀ i, y i &&& (if 0 ≤ f i then 1 else 0) * (2 ^ v - 1) = (f i).toNat := by
    intro i
    have h2 := abs_lt.1 (hf i)
    split_ifs with h
    · rw [one_mul, Nat.and_two_pow_sub_one_eq_mod]
      have : y i = (f i).toNat + 2 ^ v := by
        rw [hydef]; zify
        rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg h]
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt]
      zify; rw [Int.toNat_of_nonneg h]; linarith
    · rw [zero_mul, Nat.and_zero, Int.toNat_of_nonpos (by linarith)]
  have hZ : (∑ i ∈ range n, (2 ^ (v + 1)) ^ i * y i) &&&
      (2 ^ v * ∑ i ∈ range n, (2 ^ (v + 1)) ^ i) =
      2 ^ v * ∑ i ∈ range n, (2 ^ (v + 1)) ^ i * (if 0 ≤ f i then 1 else 0) := by
    rw [hH, land_sum n y (fun _ => 2 ^ v) hy fun _ => by rw [hp]; omega, mul_sum]
    exact sum_congr rfl fun i _ => by rw [h1 i]; ring
  rw [posDigits, bindN_eq]
  change (∑ i ∈ range n, (2 ^ (v + 1)) ^ i * y i) &&&
    (((∑ i ∈ range n, (2 ^ (v + 1)) ^ i * y i) &&& _) -
      (((∑ i ∈ range n, (2 ^ (v + 1)) ^ i * y i) &&& _) >>> v)) = _
  rw [hZ, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ h0]
  have h3 : 2 ^ v * ∑ i ∈ range n, (2 ^ (v + 1)) ^ i * (if 0 ≤ f i then 1 else 0) -
      ∑ i ∈ range n, (2 ^ (v + 1)) ^ i * (if 0 ≤ f i then 1 else 0) =
      ∑ i ∈ range n, (2 ^ (v + 1)) ^ i * ((if 0 ≤ f i then 1 else 0) * (2 ^ v - 1)) := by
    rw [← Nat.sub_one_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h3, land_sum n y _ hy fun i => by split_ifs <;> omega]
  exact sum_congr rfl fun i _ => by rw [h2 i]

theorem sum_blocks {R : Type} [AddCommMonoid R] (g : ℕ → R) (N : ℕ) : ∀ K : ℕ,
    ∑ i ∈ range (N * K), g i = ∑ k ∈ range K, ∑ e ∈ range N, g (e + N * k)
  | 0 => by simp
  | K + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_blocks g N K, sum_range_succ]
    exact congrArg _ (sum_congr rfl fun e _ => by rw [add_comm])

theorem sum_lt {b N : ℕ} (hN : 0 < N) {q : ℕ → ℕ} (hq : ∀ e, q e + 1 < b) :
    ∑ e ∈ range N, b ^ e * q e < b ^ N - 1 := by
  induction N, hN using Nat.le_induction with
  | base => have := hq 0; simp; omega
  | succ N _ ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : b ^ N * (q N + 1) ≤ b ^ N * b := Nat.mul_le_mul_left _ (hq N).le
    rw [mul_add, mul_one] at h1
    have h2 : 0 < b ^ N := Nat.pow_pos (by have := hq 0; omega)
    omega

theorem modEq_sum {M : ℕ} {f g : ℕ → ℕ} : ∀ n : ℕ, (∀ i, f i ≡ g i [MOD M]) →
    ∑ i ∈ range n, f i ≡ ∑ i ∈ range n, g i [MOD M]
  | 0, _ => by simp [Nat.ModEq]
  | n + 1, h => by rw [sum_range_succ, sum_range_succ]; exact (modEq_sum n h).add (h n)

theorem mod_blocks {b N K : ℕ} (hN : 0 < N) {c : ℕ → ℕ}
    (hq : ∀ e, ∑ k ∈ range K, c (e + N * k) + 1 < b) :
    (∑ i ∈ range (N * K), b ^ i * c i) % (b ^ N - 1) =
      ∑ e ∈ range N, b ^ e * ∑ k ∈ range K, c (e + N * k) := by
  have hb : 0 < b := by have := hq 0; omega
  have h0 : 0 < b ^ N := Nat.pow_pos hb
  have h1 : b ^ N ≡ 1 [MOD b ^ N - 1] := ((Nat.modEq_iff_dvd' h0).2 dvd_rfl).symm
  rw [← Nat.mod_eq_of_lt (sum_lt hN hq), sum_blocks]
  change _ ≡ _ [MOD b ^ N - 1]
  simp_rw [mul_sum]
  rw [sum_comm (s := range N)]
  refine modEq_sum _ fun k => modEq_sum _ fun e => ?_
  have h2 : b ^ (e + N * k) * c (e + N * k) = (b ^ N) ^ k * (b ^ e * c (e + N * k)) := by
    rw [pow_add, pow_mul]; ring
  rw [h2]
  simpa using (h1.pow k).mul_right (b ^ e * c (e + N * k))

/-- **The sums of the absolute values of the digits, block by block.** -/
theorem absDigits_eq {v N K : ℕ} {c : ℕ → ℕ → ℤ} (hc : ∀ e, ∑ k ∈ range K, (c e k).natAbs < 2 ^ v) :
    absDigits v (2 ^ v * ∑ i ∈ range (N * K), (2 ^ (v + 1)) ^ i) ((2 ^ (v + 1)) ^ N - 1)
      (∑ e ∈ range N, (2 ^ (v + 1)) ^ e * ∑ k ∈ range K, ((2 ^ (v + 1)) ^ N) ^ k * c e k)
      (∑ e ∈ range N, (2 ^ (v + 1)) ^ e * ∑ k ∈ range K, c e k) =
      ∑ e ∈ range N, (2 ^ (v + 1)) ^ e * ∑ k ∈ range K, (c e k).natAbs := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [absDigits, bindN_eq, posDigits, zero_mul, range_zero, sum_empty]; simp; decide
  set b := 2 ^ (v + 1) with hb
  set f : ℕ → ℤ := fun i => if i / N < K then c (i % N) (i / N) else 0 with hf
  have hfe : ∀ e < N, ∀ k < K, f (e + N * k) = c e k := by
    intro e he k hk
    have h1 : (e + N * k) / N = k := by
      rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt he, zero_add]
    have h2 : (e + N * k) % N = e := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
    rw [hf]; simp only [h1, h2, ite_eq_left hk]
  have hfa : ∀ i, |f i| < 2 ^ v := by
    intro i
    rw [hf]; dsimp only
    split_ifs with h
    · have h1 := single_le_sum (f := fun k => (c (i % N) k).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_range.2 h)
      have h2 := lt_of_le_of_lt h1 (hc (i % N))
      rw [Int.abs_eq_natAbs]; exact_mod_cast h2
    · simp
  have hx : ∑ e ∈ range N, (b : ℤ) ^ e * ∑ k ∈ range K, ((b : ℤ) ^ N) ^ k * c e k =
      ∑ i ∈ range (N * K), (b : ℤ) ^ i * f i := by
    rw [sum_blocks, sum_comm]
    refine sum_congr rfl fun e he => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [hfe e (mem_range.1 he) k (mem_range.1 hk), pow_add, pow_mul]; ring
  have hY : Int.toNat (Int.add (∑ i ∈ range (N * K), (b : ℤ) ^ i * f i)
      (Int.ofNat (2 ^ v * ∑ i ∈ range (N * K), b ^ i))) =
      ∑ i ∈ range (N * K), b ^ i * (f i + 2 ^ v).toNat := by
    have : Int.add (∑ i ∈ range (N * K), (b : ℤ) ^ i * f i)
        (Int.ofNat (2 ^ v * ∑ i ∈ range (N * K), b ^ i)) =
        ((∑ i ∈ range (N * K), b ^ i * (f i + 2 ^ v).toNat : ℕ) : ℤ) := by
      change _ + ((2 ^ v * ∑ i ∈ range (N * K), b ^ i : ℕ) : ℤ) = _
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Int.toNat_of_nonneg (by have := abs_lt.1 (hfa i); linarith)]; ring
    rw [this, Int.toNat_natCast]
  have hq : ∀ e, ∑ k ∈ range K, (f (e + N * k)).toNat + 1 < b := by
    intro e
    have h1 : ∑ k ∈ range K, (f (e + N * k)).toNat ≤ ∑ k ∈ range K, (f (e + N * k)).natAbs :=
      sum_le_sum fun k _ => by omega
    have h2 : (e + N * 0) % N = e % N := by simp
    have h3 : ∑ k ∈ range K, (f (e + N * k)).natAbs < 2 ^ v := by
      have h4 : ∀ k, (f (e + N * k)).natAbs ≤
          if e / N + k < K then (c (e % N) (e / N + k)).natAbs else 0 := by
        intro k
        rw [hf]; dsimp only
        rw [Nat.add_mul_div_left _ _ hN, Nat.add_mul_mod_self_left]
        split_ifs <;> simp
      refine lt_of_le_of_lt (sum_le_sum fun k _ => h4 k) (lt_of_le_of_lt ?_ (hc (e % N)))
      rw [← sum_filter]
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (s := (range K).filter fun j => e / N ≤ j)
        (filter_subset _ _))
      refine sum_bij (fun k _ => e / N + k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_filter, mem_range] at hk ⊢; omega
      · intro k _ k' _ h; omega
      · intro j hj
        obtain ⟨h5, h6⟩ := mem_filter.1 hj
        replace h5 := mem_range.1 h5
        replace h6 : e / N ≤ j := h6
        have h7 : e / N + (j - e / N) = j := Nat.add_sub_cancel' h6
        exact ⟨j - e / N, mem_filter.2 ⟨mem_range.2 (lt_of_le_of_lt (Nat.sub_le _ _) h5), by
          rw [h7]; exact h5⟩, h7⟩
      · intro k _; rfl
    have : 2 ^ v + 1 ≤ b := by
      rw [hb, pow_succ]; have : 0 < 2 ^ v := by positivity
      omega
    omega
  have hcast : ((2 : ℤ) ^ (v + 1)) = (b : ℤ) := by rw [hb]; push_cast; rfl
  rw [hcast, hx, absDigits, bindN_eq, hY, posDigits_sum hfa]
  change Int.toNat ((2 * ((∑ i ∈ range (N * K), b ^ i * (f i).toNat) % (b ^ N - 1)) : ℕ) - _) = _
  rw [mod_blocks hN hq]
  have h5 : ((2 * ∑ e ∈ range N, b ^ e * ∑ k ∈ range K, (f (e + N * k)).toNat : ℕ) : ℤ) -
      ∑ e ∈ range N, (b : ℤ) ^ e * ∑ k ∈ range K, c e k =
      ((∑ e ∈ range N, b ^ e * ∑ k ∈ range K, (c e k).natAbs : ℕ) : ℤ) := by
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e he => ?_
    rw [← mul_assoc, mul_comm 2, mul_assoc, ← mul_sub, mul_sum, ← sum_sub_distrib]
    refine congrArg _ (sum_congr rfl fun k hk => ?_)
    rw [hfe e (mem_range.1 he) k (mem_range.1 hk)]
    rcases le_total 0 (c e k) with h | h
    · rw [Int.toNat_of_nonneg h, abs_of_nonneg h]; ring
    · rw [Int.toNat_of_nonpos h, abs_of_nonpos h]; simp
  rw [h5, Int.toNat_natCast]

/-! ### The rows -/

/-- A list of natural numbers as digits in base `b`. -/
def digN (b : ℕ) (l : List ℕ) : ℕ := l.foldr (fun c v => c + b * v) 0

theorem dig_sum (b : ℤ) : ∀ l : List ℤ, dig b l = ∑ i ∈ range l.length, b ^ i * l.getD i 0
  | [] => by simp [dig]
  | c :: l => by
    have h : dig b (c :: l) = c + b * dig b l := rfl
    rw [h, dig_sum b l, List.length_cons, sum_range_succ', mul_sum, add_comm]
    refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (by simp)
    rw [List.getD_cons_succ]; ring

theorem digN_sum (b : ℕ) : ∀ l : List ℕ, digN b l = ∑ i ∈ range l.length, b ^ i * l.getD i 0
  | [] => by simp [digN]
  | c :: l => by
    have h : digN b (c :: l) = c + b * digN b l := rfl
    rw [h, digN_sum b l, List.length_cons, sum_range_succ', mul_sum, add_comm]
    refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (by simp)
    rw [List.getD_cons_succ]; ring

theorem getD_lt {α : Type} (l : List α) (d : α) {i : ℕ} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_ge {α : Type} (l : List α) (d : α) {i : ℕ} (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem sum_getD_of_le {l : List ℤ} {K : ℕ} (h : l.length ≤ K) (g : ℕ → ℤ → ℤ)
    (h0 : ∀ i, g i 0 = 0) :
    ∑ i ∈ range l.length, g i (l.getD i 0) = ∑ i ∈ range K, g i (l.getD i 0) := by
  refine sum_subset (range_subset_range.2 h) fun i _ hi => ?_
  rw [getD_ge _ _ (by simpa using hi), h0]

theorem sum_natAbs {l : List ℤ} {K : ℕ} (h : l.length ≤ K) :
    ∑ i ∈ range K, (l.getD i 0).natAbs = (l.map Int.natAbs).sum := by
  induction l generalizing K with
  | nil => simp
  | cons c l ih =>
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at h; omega⟩
    rw [sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih (by simpa using h)]

theorem digN_append (b : ℕ) (l' : List ℕ) : ∀ l : List ℕ,
    digN b (l ++ l') = digN b l + b ^ l.length * digN b l'
  | [] => by simp [digN]
  | c :: l => by
    have h : digN b (c :: l ++ l') = c + b * digN b (l ++ l') := rfl
    have h' : digN b (c :: l) = c + b * digN b l := rfl
    rw [h, h', digN_append b l' l, List.length_cons, pow_succ]; ring

theorem digN_lt {b : ℕ} (hb : 0 < b) : ∀ l : List ℕ, (∀ c ∈ l, c < b) → digN b l < b ^ l.length
  | [], _ => by simp [digN]
  | c :: l, h => by
    have h' : digN b (c :: l) = c + b * digN b l := rfl
    have h1 := digN_lt hb l fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h c List.mem_cons_self
    rw [h', List.length_cons, pow_succ]
    calc c + b * digN b l < b * (digN b l + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ b * b ^ l.length := Nat.mul_le_mul_left _ h1
      _ = b ^ l.length * b := mul_comm _ _

theorem digN_mod {b : ℕ} (hb : 0 < b) : ∀ l : List ℕ, digN b l ≡ l.sum [MOD b - 1]
  | [] => by simp [digN, Nat.ModEq]
  | c :: l => by
    have h' : digN b (c :: l) = c + b * digN b l := rfl
    have h1 : b ≡ 1 [MOD b - 1] := ((Nat.modEq_iff_dvd' hb).2 dvd_rfl).symm
    rw [h', List.sum_cons]
    simpa using (Nat.ModEq.refl c).add (h1.mul (digN_mod hb l))

theorem slots_cons (wt : List ℕ) (r : RowD) (S : List RowD) :
    slots wt (r :: S) = (r.ent.map fun e => (wt.getD e.1 0, e.2)) ++ slots wt S := by
  have h : ∀ (l : List (ℕ × List ℤ)) (T : List (ℕ × List ℤ)),
      (List.rec T (fun e _ jh => (wt.getD e.1 0, e.2) :: jh) l : List (ℕ × List ℤ)) =
        (l.map fun e => (wt.getD e.1 0, e.2)) ++ T := by
    intro l T; induction l with
    | nil => rfl
    | cons e l ih => rw [List.map_cons, List.cons_append, ← ih]
  exact h r.ent (slots wt S)

theorem mem_slots {wt : List ℕ} : ∀ {S : List RowD} {s : ℕ × List ℤ}, s ∈ slots wt S →
    ∃ r ∈ S, ∃ e ∈ r.ent, s = (wt.getD e.1 0, e.2)
  | [], s, h => by simp [slots] at h
  | r :: S, s, h => by
    rw [slots_cons, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact ⟨r, List.mem_cons_self, e, he, rfl⟩
    · obtain ⟨r', h1, h2⟩ := mem_slots h
      exact ⟨r', List.mem_cons_of_mem _ h1, h2⟩

/-- **The rows are cut correctly.** -/
theorem cutRows_get {w : ℕ} {T : RowD → ℕ → ℕ → Bool} {wt : List ℕ} {z : ℕ × List ℤ → ℕ} :
    ∀ {S : List RowD} {ws : List ℕ}, ((slots wt S).map z).sum < 2 ^ w - 1 →
      cutRows w T S ws (digN (2 ^ w) ((slots wt S).map z)) = true → ∀ i < S.length,
        T (S.getD i ⟨[], []⟩) (ws.getD i 0)
          (((S.getD i ⟨[], []⟩).ent.map fun e => z (wt.getD e.1 0, e.2)).sum) = true
  | [], _, _, _, i, hi => by simp at hi
  | r :: S, ws, hs, h, i, hi => by
    have hb : 0 < 2 ^ w := by positivity
    set l := r.ent.map fun e => z (wt.getD e.1 0, e.2) with hl
    have h0 : (slots wt (r :: S)).map z = l ++ (slots wt S).map z := by
      rw [slots_cons, List.map_append, List.map_map]; rfl
    have hll : l.length = r.ent.length := by rw [hl, List.length_map]
    rw [h0, List.sum_append] at hs
    have h1 : cutRows w T (r :: S) ws (digN (2 ^ w) ((slots wt (r :: S)).map z)) =
        bindN (Nat.mul w r.ent.length) fun k => and (T r (ws.headD 0) (Nat.mod (Nat.mod
          (digN (2 ^ w) ((slots wt (r :: S)).map z)) (Nat.pow 2 k)) (Nat.sub (Nat.pow 2 w) 1)))
          (bindN (Nat.shiftRight (digN (2 ^ w) ((slots wt (r :: S)).map z)) k)
            (cutRows w T S ws.tail)) := rfl
    have hp : 2 ^ (w * r.ent.length) = (2 ^ w) ^ l.length := by rw [pow_mul, hll]
    have hlt : digN (2 ^ w) l < (2 ^ w) ^ l.length := digN_lt hb l fun c hc => by
      have := List.single_le_sum (l := l) (fun _ _ => Nat.zero_le _) c hc; omega
    have h2 : Nat.mod (digN (2 ^ w) ((slots wt (r :: S)).map z)) (Nat.pow 2 (w * r.ent.length)) =
        digN (2 ^ w) l := by
      change _ % 2 ^ (w * r.ent.length) = _
      rw [h0, digN_append, hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have h3 : Nat.shiftRight (digN (2 ^ w) ((slots wt (r :: S)).map z)) (w * r.ent.length) =
        digN (2 ^ w) ((slots wt S).map z) := by
      change _ >>> (w * r.ent.length) = _
      rw [Nat.shiftRight_eq_div_pow, h0, digN_append, hp, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hlt, zero_add]
    have h4 : Nat.mod (digN (2 ^ w) l) (Nat.sub (Nat.pow 2 w) 1) = l.sum := by
      have h5 : digN (2 ^ w) l % (2 ^ w - 1) = l.sum % (2 ^ w - 1) := digN_mod hb l
      exact h5.trans (Nat.mod_eq_of_lt (by omega))
    rw [h1, bindN_eq, bindN_eq] at h
    change (T r (ws.headD 0) (Nat.mod (Nat.mod _ (Nat.pow 2 (w * r.ent.length))) _) &&
      cutRows w T S ws.tail (Nat.shiftRight _ (w * r.ent.length))) = true at h
    rw [h2, h3, h4, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have : ws.getD 0 0 = ws.headD 0 := by cases ws <;> rfl
      rw [this]; exact h.1
    | succ i =>
      have : ws.getD (i + 1) 0 = ws.tail.getD i 0 := by cases ws <;> simp
      rw [this]
      exact cutRows_get (by omega) h.2 i (by simpa using hi)

theorem shapeTest_get {N D : ℕ} : ∀ {S : List RowD}, shapeTest N D S = true → ∀ r ∈ S,
    entTest N (deg r.den) r.ent = true ∧ deg r.den ≤ D
  | [], _, r, hr => by simp at hr
  | r' :: S, h, r, hr => by
    have h' : ((entTest N (deg r'.den) r'.ent && Nat.ble (deg r'.den) D) && shapeTest N D S) =
      true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨h'.1.1, Nat.le_of_ble_eq_true h'.1.2⟩
    · exact shapeTest_get h'.2 r hr

theorem total_eq (L : List (ℕ × List ℤ)) :
    total L = (L.map fun s => s.1 * (s.2.map Int.natAbs).sum).sum := by
  have h : ∀ p : List ℤ, (List.rec 0 (fun c _ jh => Nat.add c.natAbs jh) p : ℕ) =
      (p.map Int.natAbs).sum := by
    intro p; induction p with
    | nil => rfl
    | cons c p ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  induction L with
  | nil => rfl
  | cons s L ih => rw [List.map_cons, List.sum_cons, ← ih, ← h]; rfl

/-! ### The theorem -/

/-- The packed sums of one piece. -/
theorem packed_piece {α η : P2 ℤ} {m v D : ℕ} {L : List (ℕ × List ℤ)}
    (hL : ∀ s ∈ L, s.2.length ≤ D + 1)
    (hs : (L.map fun s => s.1 * nrm (coefs α η m s.2 D)).sum < 2 ^ v) :
    let x := khom (far α η ((v + 1) * L.length)) m (packs (v + 1) (D + 1) L) D
    let y := khom (far α η 0) m (packs (v + 1) (D + 1) L) D
    let H := 2 ^ v * ones (v + 1) (L.length * (D + 1))
    let M := 2 ^ ((v + 1) * L.length) - 1
    absDigits v H M x.re y.re + absDigits v H M x.im y.im =
      digN (2 ^ (v + 1)) (L.map fun s => s.1 * nrm (coefs α η m s.2 D)) := by
  intro x y H M
  have hb : 0 < v + 1 := Nat.succ_pos v
  -- the coefficients of one part
  have key : ∀ (φ : P2 ℤ → ℤ), (∀ c, (φ c).natAbs ≤ size2 c) → ∀ X Y : ℤ,
      X = dig (2 ^ (v + 1)) (L.map fun s => s.1 * dig (2 ^ ((v + 1) * L.length))
        ((coefs α η m s.2 D).map φ)) →
      Y = dig (2 ^ (v + 1)) (L.map fun s => s.1 * dig 1 ((coefs α η m s.2 D).map φ)) →
      absDigits v H M X Y = ∑ e ∈ range L.length, (2 ^ (v + 1)) ^ e *
        ((L.getD e (0, [])).1 *
          (((coefs α η m (L.getD e (0, [])).2 D).map φ).map Int.natAbs).sum) := by
    intro φ hφ X Y hX hY
    set c : ℕ → ℕ → ℤ := fun e k => ((L.getD e (0, [])).1 : ℤ) *
      ((coefs α η m (L.getD e (0, [])).2 D).map φ).getD k 0 with hc
    have hlen : ∀ e, ((coefs α η m (L.getD e (0, [])).2 D).map φ).length ≤ D + 1 := by
      intro e
      rw [List.length_map, length_coefs]
      by_cases he : e < L.length
      · rw [getD_lt _ _ he]; exact hL _ (List.getElem_mem he)
      · rw [getD_ge _ _ (by omega)]; simp
    have hcs : ∀ e, ∑ k ∈ range (D + 1), (c e k).natAbs = (L.getD e (0, [])).1 *
        (((coefs α η m (L.getD e (0, [])).2 D).map φ).map Int.natAbs).sum := by
      intro e
      rw [← sum_natAbs (hlen e), mul_sum]
      exact sum_congr rfl fun k _ => by rw [hc]; simp [Int.natAbs_mul]
    have hnrm : ∀ l : List (P2 ℤ), ((l.map φ).map Int.natAbs).sum ≤ nrm l := by
      intro l; induction l with
      | nil => simp [nrm]
      | cons a l ih =>
        have := hφ a
        simp only [nrm, List.map_cons, List.sum_cons] at ih ⊢; omega
    have hlt : ∀ e, ∑ k ∈ range (D + 1), (c e k).natAbs < 2 ^ v := by
      intro e
      rw [hcs]
      by_cases he : e < L.length
      · rw [getD_lt _ _ he]
        refine lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ (hnrm _)) ?_) hs
        exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map.2 ⟨_, List.getElem_mem he, rfl⟩)
      · rw [getD_ge _ _ (by omega)]; simp
    have h1 := absDigits_eq (N := L.length) hlt
    have hones : (2 : ℕ) ^ v * ∑ i ∈ range (L.length * (D + 1)), (2 ^ (v + 1)) ^ i = H := by
      change _ = 2 ^ v * ones (v + 1) (L.length * (D + 1))
      rw [ones_eq hb]
    have hM : ((2 : ℕ) ^ (v + 1)) ^ L.length - 1 = M := by
      change _ = 2 ^ ((v + 1) * L.length) - 1
      rw [pow_mul]
    have hd : ∀ B : ℤ, ∀ e, ∑ k ∈ range (D + 1), B ^ k * c e k = ((L.getD e (0, [])).1 : ℤ) *
        dig B ((coefs α η m (L.getD e (0, [])).2 D).map φ) := by
      intro B e
      rw [dig_sum, sum_getD_of_le (hlen e) (fun i x => B ^ i * x) (by simp), mul_sum]
      exact sum_congr rfl fun k _ => by rw [hc]; ring
    have hget : ∀ g : ℕ × List ℤ → ℤ, dig (2 ^ (v + 1)) (L.map g) =
        ∑ e ∈ range L.length, ((2 : ℤ) ^ (v + 1)) ^ e * g (L.getD e (0, [])) := by
      intro g
      rw [dig_sum, List.length_map]
      refine sum_congr rfl fun e he => ?_
      have he := mem_range.1 he
      rw [getD_lt _ _ (by simpa using he), List.getElem_map,
        getD_lt _ _ he]
    rw [hones, hM] at h1
    rw [hX, hY, hget, hget]
    refine Eq.trans ?_ (h1.trans (sum_congr rfl fun e _ => by rw [hcs]))
    refine congrArg₂ _ (sum_congr rfl fun e _ => ?_) (sum_congr rfl fun e _ => ?_)
    · rw [hd, pow_mul]
    · have := hd 1 e
      simp only [one_pow, one_mul] at this
      rw [this]
  have hx : ∀ B : ℤ, ∀ n : ℕ, B = 2 ^ n → khom (far α η n) m (packs (v + 1) (D + 1) L) D =
      ⟨dig (2 ^ (v + 1)) (L.map fun s => s.1 * dig B ((coefs α η m s.2 D).map P2.re)),
        dig (2 ^ (v + 1)) (L.map fun s => s.1 * dig B ((coefs α η m s.2 D).map P2.im))⟩ := by
    intro B n hB
    rw [khom_packs _ _ _ _ _ _ hL]
    have h : ∀ s : ℕ × List ℤ, khom (far α η n) m s.2 D = lev B (coefs α η m s.2 D) := by
      intro s; rw [lev_coefs, hB]; rfl
    simp only [h]; rfl
  have h1 := hx _ _ (rfl : ((2 : ℤ) ^ ((v + 1) * L.length)) = _)
  have h2 := hx 1 0 (by simp)
  rw [key P2.re (fun c => Nat.le_add_right _ _) x.re y.re (congrArg P2.re h1) (congrArg P2.re h2),
    key P2.im (fun c => Nat.le_add_left _ _) x.im y.im (congrArg P2.im h1) (congrArg P2.im h2),
    ← sum_add_distrib, digN_sum, List.length_map]
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  rw [getD_lt (L.map _) _ (by simpa using he), List.getElem_map,
    getD_lt _ _ he, ← mul_add, ← mul_add]
  refine congrArg _ (congrArg _ ?_)
  induction coefs α η m L[e].2 D with
  | nil => simp [nrm]
  | cons a l ih =>
    simp only [nrm, List.map_cons, List.sum_cons] at ih ⊢
    have : size2 a = a.re.natAbs + a.im.natAbs := rfl
    omega

/-- **The fast test implies the test of the growth.** -/
theorem growTest_of_packed {P : Panel} {S : List RowD} {N Y w D : ℕ} {l : Leg}
    (h : packedGrow P S N Y w D l = true) : growTest P S N Y l = true := by
  rw [packedGrow, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hN, hw, hS⟩, h⟩ := h
  replace hN : S.length = N := Nat.eq_of_beq_eq_true hN
  replace hw : 1 ≤ w := Nat.le_of_ble_eq_true hw
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [bindN_eq, bindP_eq, withPacks_eq, withHom_eq] at h
  have ht : ∀ t < l.s, ∀ i < N, growRow P N l t Y (S.getD i ⟨[], []⟩) (P.wt.getD i 0) = true := by
    intro t ht i hi
    have h1 := all_get h t ht
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    obtain ⟨⟨h0, h1⟩, h2⟩ := h1
    set α := piece (P.along l) l.s t with hα
    set η := (P.along l).η with hη
    set m := Nat.mul l.s (P.along l).m with hm
    set L := slots P.wt S with hL
    set z : ℕ × List ℤ → ℕ := fun s => s.1 * nrm (coefs α η m s.2 D) with hz
    have hdeg : ∀ s ∈ L, s.2.length ≤ D + 1 := by
      intro s hs
      obtain ⟨r, hr, e, he, rfl⟩ := mem_slots hs
      obtain ⟨h3, h4⟩ := shapeTest_get hS r hr
      exact ((entTest_get h3) e he).2.trans (by omega)
    have h3 : (L.map z).sum < 2 ^ v := by
      have h4 : total L * (m + (size2 α + size2 η)) ^ D < 2 ^ v := by
        have := Nat.le_of_ble_eq_true h1
        exact this
      refine lt_of_le_of_lt ?_ h4
      rw [total_eq, ← List.sum_map_mul_right]
      refine List.sum_le_sum fun s hs => ?_
      rw [hz]; dsimp only
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (nrm_coefs rfl _ _ (hdeg s hs))
    have h5 := packed_piece (v := v) hdeg h3
    dsimp only at h5
    have h6 : cutRows (v + 1) (packedRow D Y (l.G.getD t 0) α η m) S P.wt
        (digN (2 ^ (v + 1)) (L.map z)) = true := by
      rw [← h5]; exact h2
    have h7 := cutRows_get (z := z) (by
      change (L.map z).sum < _
      have : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
      omega) h6 i (by omega)
    set r := S.getD i ⟨[], []⟩ with hr
    have hrS : r ∈ S := by
      rw [hr, getD_lt _ _ (by omega : i < S.length)]; exact List.getElem_mem _
    obtain ⟨h8, h9⟩ := shapeTest_get hS r hrS
    rw [packedRow, bindN_eq, Bool.and_eq_true, Bool.and_eq_true] at h7
    obtain ⟨⟨h10, h11⟩, h12⟩ := h7
    simp only [growRow, Bool.and_eq_true]
    refine ⟨⟨h10, h11, h8⟩, ?_⟩
    refine Nat.ble_eq_true_of_le ?_
    set A := (r.ent.map fun e => z (P.wt.getD e.1 0, e.2)).sum with hA
    set δ := lowProd α η m r.den with hδ
    set d := deg r.den with hd
    have h13 : m ^ (D - d) * rowSum α η m d P.wt r.ent ≤ 2 * A := by
      rw [hA]
      have hE : ∀ E : List (ℕ × List ℤ), (∀ e ∈ E, e.1 < N ∧ e.2.length ≤ d + 1) →
          m ^ (D - d) * rowSum α η m d P.wt E ≤
            2 * (E.map fun e => z (P.wt.getD e.1 0, e.2)).sum := by
        intro E; induction E with
        | nil => intro _; simp [rowSum]
        | cons e E ih =>
        intro hent
        have h14 : rowSum α η m d P.wt (e :: E) =
          upSum (coefs α η m e.2 d) * P.wt.getD e.1 0 + rowSum α η m d P.wt E := rfl
        have h15 := ih fun e he => hent e (List.mem_cons_of_mem _ he)
        have h16 := upSum_coefs α η m (D - d) e.2 d (hent e List.mem_cons_self).2
        rw [Nat.add_sub_cancel' h9] at h16
        have h17 := upSum_le (coefs α η m e.2 D)
        rw [h16] at h17
        rw [h14, List.map_cons, List.sum_cons]
        have h18 := Nat.mul_le_mul_right (P.wt.getD e.1 0) h17
        have h19 : z (P.wt.getD e.1 0, e.2) = P.wt.getD e.1 0 * nrm (coefs α η m e.2 D) := rfl
        rw [h19]
        nlinarith
      exact hE r.ent (entTest_get h8)
    have hmpos : 0 < m ^ (D - d) := Nat.pow_pos (Nat.le_of_ble_eq_true h0)
    have h14 : upper η * (2 * A) * 10 ^ r.den.length * Y ≤
        4 * l.G.getD t 0 * (P.wt.getD i 0 * (m * δ * m ^ (D - d))) := Nat.le_of_ble_eq_true h12
    change upper η * rowSum α η m d P.wt r.ent * 10 ^ r.den.length * Y ≤
      4 * l.G.getD t 0 * (P.wt.getD i 0 * (m * δ))
    refine le_of_mul_le_mul_left ?_ hmpos
    calc m ^ (D - d) * (upper η * rowSum α η m d P.wt r.ent * 10 ^ r.den.length * Y)
        = upper η * (m ^ (D - d) * rowSum α η m d P.wt r.ent) * 10 ^ r.den.length * Y := by ring
      _ ≤ upper η * (2 * A) * 10 ^ r.den.length * Y := by gcongr
      _ ≤ _ := h14
      _ = m ^ (D - d) * (4 * l.G.getD t 0 * (P.wt.getD i 0 * (m * δ))) := by ring
  have hall : ∀ (n : ℕ) (f : ℕ → Bool), (∀ i < n, f i = true) →
      (Nat.rec true (fun i ih => and (f i) ih) n : Bool) = true := by
    intro n f; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      change (f n && _) = true
      rw [h n (Nat.lt_succ_self n), ih fun i hi => h i (hi.trans (Nat.lt_succ_self n))]; rfl
  exact hall l.s _ fun t h1 => hall N _ fun i h2 => ht t h1 i h2

end

end QED.Quadrature.ComplexPanel
