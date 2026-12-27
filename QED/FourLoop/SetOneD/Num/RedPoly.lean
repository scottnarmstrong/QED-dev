/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedGood
public import QED.Quadrature.ListPoly
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq

/-!
# Polynomials in `t = d - 4` and `s`, to a finite order in `t`

The kernel checks of the reduction compute with polynomials in two variables `t` and `s`, and only
their coefficients up to a fixed power of `t` matter. A polynomial is represented by a number `Po`:
its value at the point `s = 2^W + 1`, `t = 2^(W D)`, modulo `2^(W D J)`, with a bound for the sum
of the absolute values of the coefficients of the powers of `s - 1` and `t`, and a bound for the
degree in `s`. (With `s = 2^W` most of these numbers would end with many zeros. The kernel finds
terms in its cache by a value which depends on the last digits only, and would become slow.) The
functions with the ending `K` are evaluated by the kernel; they continue with the evaluated
result. `Rp` says that a number represents a function, and `Rp.divisible` that a function whose
number is divisible by `2^(W D i)` is `t^i` times a polynomial.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-! ### Values -/

/-- The value of a polynomial: the entry of index `i` is the coefficient of `t ^ i`, a polynomial
in `s`. -/
noncomputable def pv (p : List (List ℤ)) (t s : ℝ) : ℝ := p.foldr (fun r v => ev r s + t * v) 0

@[simp] theorem pv_nil (t s : ℝ) : pv [] t s = 0 := rfl
theorem pv_cons (r : List ℤ) (p : List (List ℤ)) (t s : ℝ) :
    pv (r :: p) t s = ev r s + t * pv p t s := rfl

/-- The product of the powers of some polynomials. -/
noncomputable def mon : List (List (List ℤ)) → List ℕ → ℝ → ℝ → ℝ
  | f :: F, k :: e, t, s => pv f t s ^ k * mon F e t s
  | _, _, _, _ => 1

/-! ### Numbers for polynomials -/

/-- **A number for a polynomial**: the residue of the value, a bound for the coefficients and a
bound for the degree in `s`. -/
structure Po where
  /-- The residue of the value at the large point. -/
  v : ℕ
  /-- The bound for the sum of the absolute values of the coefficients. -/
  n : ℕ
  /-- The bound for the degree in `s`. -/
  e : ℕ

/-- The number for zero. -/
def Po.o : Po := ⟨nat_lit 0, nat_lit 0, nat_lit 0⟩

/-- **The number represents the function `a`** of `t` and `s`. -/
def Rp (W D J : ℕ) (q : Po) (a : ℝ → ℝ → ℝ) : Prop :=
  ∃ v : ℤ, GoodP W D q.e (fun _ s => s - 1 : ℝ → ℝ → ℝ) (fun t _ => t) v q.n a ∧
    v ≡ q.v [ZMOD 2 ^ (W * D * J)]

section Rp

variable {W D J : ℕ} {p q : Po} {a b : ℝ → ℝ → ℝ}

theorem Rp.zero : Rp W D J .o 0 := ⟨0, GoodP.zero 0, rfl⟩

theorem Rp.of_eq (h : Rp W D J p a) (e : ∀ t s, a t s = b t s) : Rp W D J p b := by
  rwa [show b = a from funext fun t => funext fun s => (e t s).symm]

/-- A number with the bound `0` represents zero. -/
theorem Rp.eq_zero (h : Rp W D J p a) (h0 : p.n = 0) : a = 0 := by
  obtain ⟨v, ⟨l, -, h2, -, h4⟩, -⟩ := h
  rw [h0, Nat.le_zero] at h2
  rw [← h4]
  clear h4
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [nrm_cons, Nat.add_eq_zero_iff, Int.natAbs_eq_zero] at h2
    rw [evL_cons, ih h2.2, h2.1]
    simp

/-- **Divisibility by a power of `t`.** -/
theorem Rp.divisible (h : Rp W D J p a) {i : ℕ} (hi : i ≤ J) (hv : 2 ^ (W * D * i) ∣ p.v)
    (he : p.e < D) (hn : 2 * p.n < 2 ^ W) :
    ∃ l : List (ℕ × ℕ × ℤ), ∀ t s, a t s = t ^ i * evL l (s - 1) t := by
  obtain ⟨v, ⟨l, h1, h2, h3, h4⟩, h5⟩ := h
  set x : ℝ → ℝ → ℝ := fun _ s => s - 1
  set y : ℝ → ℝ → ℝ := fun t _ => t
  have key : ∀ (K : Type) [CommRing K] (x y : K) (l : List (ℕ × ℕ × ℤ)), evL l x y =
      evL (l.filter fun u => u.2.1 < i) x y +
        y ^ i * evL ((l.filter fun u => ¬ u.2.1 < i).map fun u => (u.1, u.2.1 - i, u.2.2)) x
            y := by
    intro K _ x y l
    induction l with
    | nil => simp
    | cons u l ih =>
      by_cases hu : u.2.1 < i
      · simp only [List.filter_cons, hu, decide_true, ite_true, not_true_eq_false, decide_false,
          Bool.false_eq_true, ite_false, evL_cons, ih]
        ring
      · have h6 : y ^ u.2.1 = y ^ i * y ^ (u.2.1 - i) := by
          rw [← pow_add, Nat.add_sub_cancel' (not_lt.1 hu)]
        simp only [List.filter_cons, hu, decide_true, ite_true, not_false_eq_true, decide_false,
          Bool.false_eq_true, ite_false, List.map_cons, evL_cons, ih, h6]
        ring
  have hf : nrm (l.filter fun u => u.2.1 < i) ≤ nrm l := by
    clear h1 h2 h3 h4
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.filter_cons]
      split_ifs
      · rw [nrm_cons, nrm_cons]; exact Nat.add_le_add_left ih _
      · rw [nrm_cons]; exact ih.trans (Nat.le_add_left _ _)
  have h6 : ((2 : ℤ) ^ (W * D)) ^ i ∣ v := by
    rw [← pow_mul]
    have h7 : (2 : ℤ) ^ (W * D * i) ∣ 2 ^ (W * D * J) := pow_dvd_pow _ (Nat.mul_le_mul_left _ hi)
    have h8 : (2 : ℤ) ^ (W * D * i) ∣ p.v := by exact_mod_cast hv
    exact (h5.of_dvd h7).dvd_iff.2 h8
  have h7 : evL (l.filter fun u => u.2.1 < i) x y = 0 := by
    set m := l.filter fun u => u.2.1 < i with hm
    have hD : ∀ u ∈ m, u.1 < D := fun u hu => (h3 u (List.mem_of_mem_filter hu)).trans_lt he
    have hE : ∀ u ∈ m, u.2.1 < i := fun u hu => by simpa using (List.mem_filter.1 hu).2
    have h8 : ((2 : ℤ) ^ (W * D)) ^ i ∣ evL m ((2 : ℤ) ^ W) (2 ^ (W * D)) := by
      have h9 := key ℤ ((2 : ℤ) ^ W) (2 ^ (W * D)) l
      rw [h1] at h9
      exact (Int.dvd_iff_dvd_of_dvd_add (h9 ▸ h6)).2 (dvd_mul_right _ _)
    have hc : ∀ (l : List (ℕ × ℕ × ℤ)) (i j k), |cf l i j k| ≤ nrm l := by
      intro l i j k
      induction l with
      | nil => simp [cf]
      | cons t l ih =>
        have h5 : cf (t :: l) i j k = (if t.1 = i ∧ t.2.1 = j then t.2.2 else 0) + cf l i j k :=
            rfl
        rw [h5, nrm_cons]
        push_cast
        refine (abs_add_le _ _).trans (add_le_add ?_ ih)
        split_ifs
        · exact le_rfl
        · simp
    have h0 := eq_zero_of_dvd (W := W) (D := D) (E := i) (F := 1) (a := cf m)
      (fun a _ j _ k _ => ?_) ?_
    · rw [← boxSum_cf x y m hD hE, boxSum_congr x y 1 h0, boxSum_zero]
    · have h5 := hc m a j k
      have h6 : (nrm m : ℤ) ≤ p.n := by exact_mod_cast hf.trans h2
      have h7 : (2 * p.n : ℤ) < 2 ^ W := by exact_mod_cast hn
      linarith
    · have h5 : boxSum D i 1 (cf m) ((2 : ℤ) ^ W) (2 ^ (W * D)) (2 ^ (W * D * i)) =
          boxSum D i 1 (cf m) ((2 : ℤ) ^ W) (2 ^ (W * D)) 1 := by simp [boxSum]
      rw [h5, boxSum_cf _ _ m hD hE, mul_one, pow_mul]
      exact h8
  refine ⟨(l.filter fun u => ¬ u.2.1 < i).map fun u => (u.1, u.2.1 - i, u.2.2), fun t s => ?_⟩
  have h8 := key _ x y l
  rw [h7, zero_add, h4] at h8
  rw [h8]
  have h9 : ∀ m : List (ℕ × ℕ × ℤ), evL m x y t s = evL m (s - 1) t := by
    intro m
    induction m with
    | nil => rfl
    | cons u m ih => rw [evL_cons, evL_cons, ← ih]; rfl
  rw [← h9]
  rfl

end Rp

/-! ### Operations -/

/-- What an operation does: it continues with a number for the function `a`. -/
def Gives (W D J : ℕ) (f : (Po → Bool) → Bool) (a : ℝ → ℝ → ℝ) : Prop :=
  ∀ c, f c = true → ∃ q, c q = true ∧ Rp W D J q a

/-- The product. `M` is the modulus. -/
noncomputable def mulK (M : ℕ) (p q : Po) (c : Po → Bool) : Bool :=
  force (Nat.mod (Nat.mul p.v q.v) M) fun v => force (Nat.mul p.n q.n) fun n =>
    force (Nat.add p.e q.e) fun e => c ⟨v, n, e⟩

/-- The sum. -/
noncomputable def addK (p q : Po) (c : Po → Bool) : Bool :=
  force (Nat.add p.v q.v) fun v => force (Nat.add p.n q.n) fun n =>
    cif Nat.ble p.e q.e then c ⟨v, n, q.e⟩ else c ⟨v, n, p.e⟩

/-- The negative. `N` is the modulus minus one. -/
noncomputable def negK (N : ℕ) (p : Po) (c : Po → Bool) : Bool :=
  force (Nat.mul p.v N) fun v => c ⟨v, p.n, p.e⟩

/-- A natural number. -/
def Po.nat (k : ℕ) : Po := ⟨k, k, nat_lit 0⟩

section

variable {W D J : ℕ} {p q : Po} {a b : ℝ → ℝ → ℝ}

theorem mulK_ok (h : Rp W D J p a) (h' : Rp W D J q b) :
    Gives W D J (mulK (2 ^ (W * D * J)) p q) (a * b) := by
  intro c H
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨v', h1', h2'⟩ := h'
  simp only [mulK, force_eq] at H
  refine ⟨_, H, v * v', h1.mul h1', (h2.mul h2').trans ?_⟩
  have e : ((Nat.mod (Nat.mul p.v q.v) (2 ^ (W * D * J)) : ℕ) : ℤ) =
      (p.v * q.v : ℤ) % 2 ^ (W * D * J) := by
    change ((p.v * q.v % 2 ^ (W * D * J) : ℕ) : ℤ) = _
    push_cast; rfl
  simp only [e]
  exact (Int.mod_modEq _ _).symm

theorem addK_ok (h : Rp W D J p a) (h' : Rp W D J q b) : Gives W D J (addK p q) (a + b) := by
  intro c H
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨v', h1', h2'⟩ := h'
  have H' : (cif Nat.ble p.e q.e then c ⟨p.v + q.v, p.n + q.n, q.e⟩
      else c ⟨p.v + q.v, p.n + q.n, p.e⟩ : Bool) = true := by
    simp only [addK, force_eq] at H
    exact H
  have h3 : v + v' ≡ ((p.v + q.v : ℕ) : ℤ) [ZMOD 2 ^ (W * D * J)] := by
    push_cast; exact h2.add h2'
  rcases QED.DimReg.GaussCert.cond_true H' with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact ⟨_, h5, _, (h1.mono (Nat.le_of_ble_eq_true h4)).add h1', h3⟩
  · refine ⟨_, h5, _, h1.add (h1'.mono ?_), h3⟩
    exact (Nat.lt_of_not_le fun h => by rw [Nat.ble_eq_true_of_le h] at h4; cases h4).le

theorem negK_ok (h : Rp W D J p a) : Gives W D J (negK (2 ^ (W * D * J) - 1) p) (-a) := by
  intro c H
  obtain ⟨v, h1, h2⟩ := h
  simp only [negK, force_eq] at H
  refine ⟨_, H, v * (-1), by simpa using h1.mul (GoodP.int (e := 0) (-1)), ?_⟩
  change v * (-1) ≡ ((p.v * (2 ^ (W * D * J) - 1) : ℕ) : ℤ) [ZMOD _]
  rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]
  refine h2.mul ?_
  push_cast
  exact (Int.modEq_iff_dvd.2 ⟨1, by ring⟩)

theorem nat_ok (k : ℕ) : Rp W D J (.nat k) fun _ _ => k :=
  ⟨k, by
    have h := GoodP.int (K := ℝ → ℝ → ℝ) (W := W) (D := D) (e := 0) (x := fun _ s => s - 1)
      (y := fun t _ => t) (k : ℤ)
    rw [Int.natAbs_natCast] at h
    exact h, rfl⟩

end

/-! ### Reading polynomials -/

/-- The value of a list of coefficients at the large point `X`. -/
noncomputable def valS (X : ℕ) (r : List ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) (Int.ofNat (nat_lit 0))
    (fun c _ ih => Int.add c (Int.mul (Int.ofNat X) ih)) r

/-- Continues with the value of a polynomial at the large point. -/
noncomputable def valT (X Y : ℕ) (p : List (List ℤ)) : (ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => (ℤ → Bool) → Bool) (fun c => c (Int.ofNat (nat_lit 0)))
    (fun r _ ih c => ih fun v => forceZ (valS X r) fun w =>
      forceZ (Int.add w (Int.mul (Int.ofNat Y) v)) c) p

/-- A bound for the sum of the absolute values of the coefficients of the powers of `s - 1`. -/
noncomputable def nrmS (r : List ℤ) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0)
    (fun c _ ih => Nat.add (Int.natAbs c) (Nat.mul (nat_lit 2) ih)) r

/-- A bound for the sum of the absolute values of the coefficients. -/
noncomputable def nrmT (p : List (List ℤ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun r _ ih => Nat.add (nrmS r) ih) p

/-- The length. -/
noncomputable def lenS (r : List ℤ) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun _ _ ih => Nat.succ ih) r

/-- The largest length of a coefficient, if it is above `m`. -/
noncomputable def lenT (p : List (List ℤ)) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun m c => c m)
    (fun r _ ih m c => force (lenS r) fun k => cif Nat.ble k m then ih m c else ih k c) p

/-- Reads a polynomial. -/
noncomputable def loadK (X Y M N : ℕ) (p : List (List ℤ)) (c : Po → Bool) : Bool :=
  force (nrmT p) fun n => lenT p (nat_lit 0) fun e => valT X Y p fun v =>
    Int.rec (motive := fun _ => Bool) (fun v => force (Nat.mod v M) fun v => c ⟨v, n, e⟩)
      (fun v => force (Nat.mod (Nat.mul (Nat.succ v) N) M) fun v => c ⟨v, n, e⟩) v

section

variable {W D J : ℕ}

local notation "xx" => (fun _ s => s - 1 : ℝ → ℝ → ℝ)
local notation "yy" => (fun t _ => t : ℝ → ℝ → ℝ)

theorem valS_ok (r : List ℤ) : GoodP W D (lenS r) xx yy (valS (2 ^ W + 1) r) (nrmS r)
    (fun _ s => ev r s) := by
  induction r with
  | nil => exact GoodP.zero 0
  | cons c r ih =>
    have h := (GoodP.int (W := W) (D := D) (e := lenS (c :: r)) (x := xx) (y := yy) c).add
      (ih.mul ((GoodP.intX 1).add (GoodP.int (e := 1) 1)))
    convert h using 1
    · change c + ((2 ^ W + 1 : ℕ) : ℤ) * valS (2 ^ W + 1) r = _
      push_cast; ring
    · change c.natAbs + 2 * nrmS r = _
      simp [mul_comm]
    · funext t s
      simp [ev_cons, mul_comm]

theorem lenT_ok (p : List (List ℤ)) : ∀ (m : ℕ) (c : ℕ → Bool), lenT p m c = true →
    ∃ e, c e = true ∧ m ≤ e ∧ ∀ r ∈ p, lenS r ≤ e := by
  induction p with
  | nil => exact fun m c h => ⟨m, h, le_rfl, by simp⟩
  | cons r p ih =>
    intro m c h
    have h' : (force (lenS r) fun k => cif Nat.ble k m then lenT p m c else lenT p k c : Bool) =
      true := h
    rw [force_eq] at h'
    rcases QED.DimReg.GaussCert.cond_true h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨e, h3, h4, h5⟩ := ih _ _ h2
      exact ⟨e, h3, h4, List.forall_mem_cons.2 ⟨(Nat.le_of_ble_eq_true h1).trans h4, h5⟩⟩
    · obtain ⟨e, h3, h4, h5⟩ := ih _ _ h2
      have h6 : m < lenS r :=
        Nat.lt_of_not_le fun h => by rw [Nat.ble_eq_true_of_le h] at h1; cases h1
      exact ⟨e, h3, h6.le.trans h4, List.forall_mem_cons.2 ⟨h4, h5⟩⟩

theorem valT_ok {e : ℕ} (p : List (List ℤ)) (h : ∀ r ∈ p, lenS r ≤ e) (c : ℤ → Bool)
    (H : valT (2 ^ W + 1) (2 ^ (W * D)) p c = true) :
    ∃ v, c v = true ∧ GoodP W D e xx yy v (nrmT p) (pv p) := by
  induction p generalizing c with
  | nil => exact ⟨0, H, GoodP.zero 0⟩
  | cons r p ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨v, h1, h2⟩ := ih h.2 _ H
    rw [forceZ_eq, forceZ_eq] at h1
    refine ⟨_, h1, ?_⟩
    have h3 := ((valS_ok (W := W) (D := D) r).mono h.1).add (h2.mul (GoodP.intY (e := 0) 1))
    convert h3 using 1
    · change valS (2 ^ W + 1) r + ((2 ^ (W * D) : ℕ) : ℤ) * v = _
      push_cast; ring
    · change nrmS r + nrmT p = _
      simp
    · funext t s
      simp [pv_cons, mul_comm]

theorem loadK_ok (p : List (List ℤ)) : Gives W D J
    (loadK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) p) (pv p) := by
  intro c h
  rw [loadK, force_eq] at h
  obtain ⟨e, h1, -, h2⟩ := lenT_ok p _ _ h
  obtain ⟨v, h1, h3⟩ := valT_ok (W := W) (D := D) p h2 _ h1
  rcases v with v | v
  · simp only [force_eq] at h1
    refine ⟨_, h1, _, h3, ?_⟩
    change (v : ℤ) ≡ ((v % 2 ^ (W * D * J) : ℕ) : ℤ) [ZMOD _]
    push_cast
    exact (Int.mod_modEq _ _).symm
  · simp only [force_eq] at h1
    refine ⟨_, h1, _, h3, ?_⟩
    change Int.negSucc v ≡ (((v + 1) * (2 ^ (W * D * J) - 1) % 2 ^ (W * D * J) : ℕ) : ℤ) [ZMOD _]
    rw [Int.natCast_mod, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow, Int.negSucc_eq]
    push_cast
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    exact Int.modEq_iff_dvd.2 ⟨v + 1, by ring⟩

end

end QED.FourLoop.QuenchedLoop.Num.Red
