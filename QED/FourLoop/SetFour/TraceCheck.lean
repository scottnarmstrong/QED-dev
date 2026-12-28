/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceLists
public import QED.FourLoop.SetFour.TraceRead
public import QED.FourLoop.SetFour.TraceShare

/-!
# The comparison of a trace with its lists

* `checkRun_eq`: if the comparison succeeds, the polynomial that the program computes is the value
  of the lists of labels;
* `leDigits_le`: the comparison of all digits of two labels at the same time;
* `fits`: the check of the sizes of the labels and of the coefficients.
-/

@[expose] public section

open Finset
open QED.FourLoop.TraceKernel (Pol Tab Tabs Read)

namespace QED.FourLoop.TraceModel

theorem cond_true {a c : Bool} (h : Bool.rec (motive := fun _ => Bool) false a c = true) :
    c = true ∧ a = true := by
  cases c
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

/-! ### The comparison -/

theorem value_append {M : ℕ} (b : ℕ) (key : ℕ → ℕ) (v : ℕ → ZMod M) (l l' : List (ℕ × List ℤ)) :
    value b key v (l ++ l') = value b key v l + value b key v l' := by
  rw [value, List.map_append, List.sum_append, value, value]

theorem value_flatMap {M : ℕ} (b : ℕ) (key : ℕ → ℕ) (v : ℕ → ZMod M) (l : List Tab) :
    (l.map fun t => value b key v (entries t)).sum = value b key v (l.flatMap entries) := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, value_append]

/-- **The comparison.** `P₀` is what the program computes. -/
theorem checkRun_eq {M b u n : ℕ} (hM : 0 < M) {r : Read} {loop : (Pol → Bool) → Bool} {l : Tabs}
    {P₀ : AddMonoidAlgebra (ZMod M) ℕ}
    (hl : ∀ f, loop f = true → ∃ p, PolRel (RepMod M) p P₀ ∧ f p = true)
    (h : TraceKernel.checkRun M b u r n loop l = true) :
    P₀ = (((tabs l).flatMap entries).map fun e => AddMonoidAlgebra.single (r.key e.1)
      ((u : ZMod M) * 2 ^ r.pos e.1 * (((poly e.2).eval (b : ℤ) : ℤ) : ZMod M))).sum := by
  obtain ⟨p, hp, h1⟩ := hl _ h
  rw [forceP_eq] at h1
  have hv : ∀ k c, ((((c <<< r.pos k) % M) * u : ℕ) : ZMod M) =
      (u : ZMod M) * 2 ^ r.pos k * c := fun k c => by
    rw [Nat.cast_mul, ZMod.natCast_mod, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  obtain ⟨q, h2, h3⟩ := sumTabs_rel hM (f := TraceKernel.same p)
    (W := fun t => value b r.key (fun k => (u : ZMod M) * 2 ^ r.pos k) (entries t))
    (fun t => evalTab_rel hM hv t) h1
  rw [value_flatMap] at h3
  exact polRel_unique hp (eq_of_same h2 ▸ h3)

/-! ### All digits at the same time -/

/-- The number with `n` digits `a` in base `256`. -/
def rep (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => a + 256 * rep a n

theorem land_rep {a : ℕ} (ha : a < 256) (x n : ℕ) :
    x &&& rep a (n + 1) = (x % 256 &&& a) + 256 * (x / 256 &&& rep a n) := by
  have h1 := Nat.div_add_mod (x &&& rep a (n + 1)) (2 ^ 8)
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow] at h1
  have h2 : rep a (n + 1) % 2 ^ 8 = a := by rw [rep]; omega
  have h3 : rep a (n + 1) / 2 ^ 8 = rep a n := by rw [rep]; omega
  rw [h2, h3] at h1
  rw [← h1, add_comm]
  norm_num

theorem land_low (x n : ℕ) : x &&& rep 15 (n + 1) = x % 16 + 256 * (x / 256 &&& rep 15 n) := by
  rw [land_rep (by norm_num), show 15 = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 4 = 16 by norm_num, Nat.mod_mod_of_dvd _ (by norm_num)]

theorem rep_le (n : ℕ) : rep 15 n ≤ rep 16 n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [rep, rep]; omega

theorem even_le (n : ℕ) : ∀ x y : ℕ,
    ((y &&& rep 15 n) + rep 16 n - (x &&& rep 15 n)) &&& rep 16 n = rep 16 n →
      ∀ i < n, x / 256 ^ i % 16 ≤ y / 256 ^ i % 16 := by
  induction n with
  | zero => exact fun _ _ _ i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro x y h i hi
    have hx : x / 256 &&& rep 15 n ≤ rep 16 n := Nat.and_le_right.trans (rep_le n)
    have e : (y &&& rep 15 (n + 1)) + rep 16 (n + 1) - (x &&& rep 15 (n + 1)) =
        (y % 16 + 16 - x % 16) +
          256 * ((y / 256 &&& rep 15 n) + rep 16 n - (x / 256 &&& rep 15 n)) := by
      rw [land_low, land_low, rep]
      omega
    rw [e, land_rep (by norm_num)] at h
    have h1 : (y % 16 + 16 - x % 16 + 256 * ((y / 256 &&& rep 15 n) + rep 16 n -
        (x / 256 &&& rep 15 n))) % 256 = y % 16 + 16 - x % 16 := by omega
    have h2 : (y % 16 + 16 - x % 16 + 256 * ((y / 256 &&& rep 15 n) + rep 16 n -
        (x / 256 &&& rep 15 n))) / 256 = (y / 256 &&& rep 15 n) + rep 16 n -
          (x / 256 &&& rep 15 n) := by omega
    rw [h1, h2, rep] at h
    have h3 : (y % 16 + 16 - x % 16) &&& 16 ≤ 16 := Nat.and_le_right
    have h4 : (y % 16 + 16 - x % 16) &&& 16 = 16 := by omega
    have h5 : ((y / 256 &&& rep 15 n) + rep 16 n - (x / 256 &&& rep 15 n)) &&& rep 16 n =
        rep 16 n := by omega
    cases i with
    | zero =>
      have key : ∀ a < 16, ∀ b < 16, (b + 16 - a) &&& 16 = 16 → a ≤ b := by decide
      simpa using key _ (Nat.mod_lt x (by norm_num)) _ (Nat.mod_lt y (by norm_num)) h4
    | succ i =>
      have h6 := ih _ _ h5 i (by omega)
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ'] at h6

theorem leEven_le {x y : ℕ} (h : TraceKernel.leEven x y = true) {i : ℕ} (hi : i < 8) :
    x / 256 ^ i % 16 ≤ y / 256 ^ i % 16 := by
  refine even_le 8 x y ?_ i hi
  have e1 : rep 15 8 = 1085102592571150095 := by decide
  have e2 : rep 16 8 = 1157442765409226768 := by decide
  rw [e1, e2]
  exact Nat.eq_of_beq_eq_true h

theorem pow_even (i : ℕ) : 16 ^ (2 * i) = 256 ^ i := by
  rw [pow_mul]
  norm_num

theorem pow_odd (i : ℕ) : 16 ^ (2 * i + 1) = 2 ^ 4 * 256 ^ i := by
  rw [pow_succ', pow_even]
  norm_num

/-- A test of two halves. The functions are variables, so that nothing is computed here. -/
theorem halves {F f : ℕ → ℕ → Bool} (hF : F = fun x y => Bool.rec (motive := fun _ => Bool) false
    (f (Nat.shiftRight x (nat_lit 4)) (Nat.shiftRight y (nat_lit 4))) (f x y)) {x y : ℕ}
    (h : F x y = true) : f x y = true ∧
      f (Nat.shiftRight x (nat_lit 4)) (Nat.shiftRight y (nat_lit 4)) = true := by
  subst hF
  exact cond_true h

attribute [local irreducible] TraceKernel.leEven in
/-- **The comparison of all digits.** -/
theorem leDigits_le {x y : ℕ} (h : TraceKernel.leDigits x y = true) {a : ℕ} (ha : a < 16) :
    x / 16 ^ a % 16 ≤ y / 16 ^ a % 16 := by
  obtain ⟨h1, h2⟩ := halves (F := TraceKernel.leDigits) (f := TraceKernel.leEven) rfl h
  obtain ⟨i, rfl | rfl⟩ := a.even_or_odd'
  · rw [pow_even]
    exact leEven_le h1 (by omega)
  · have h3 := leEven_le h2 (i := i) (by omega)
    have e (z : ℕ) : z / 16 ^ (2 * i + 1) = z >>> 4 / 256 ^ i := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_odd]
    rw [e, e]
    exact h3

/-! ### The check of the sizes -/

/-- The conditions for the label and the number of the coefficients of an entry. -/
def FitsEntry (A lo up hd : ℕ) (e : ℕ × List ℤ) : Prop := e.2.length ≤ hd + 1 ∧
  (∀ a < 16, lo / 16 ^ a % 16 ≤ e.1 / 16 ^ a % 16 ∧ e.1 / 16 ^ a % 16 ≤ up / 16 ^ a % 16) ∧
  ∑ a ∈ range 11, e.1 / 16 ^ a % 16 ≤ A

/-- What an entry adds to the bound for the power `j`. -/
def cost (A j : ℕ) (e : ℕ × List ℤ) : ℤ :=
  |e.2.getD j 0| * 2 ^ (A - ∑ a ∈ range 11, e.1 / 16 ^ a % 16)

/-- The result of the check, if the sum before the entries `L` is `a`. -/
def FitsAll (A lo up hd b a : ℕ) (L : List (ℕ × List ℤ)) : Prop :=
  (∀ e ∈ L, FitsEntry A lo up hd e) ∧ ∀ j, (a : ℤ) + (L.map (cost A j)).sum < b

theorem abs_digit_le (x w : ℕ) : |((x % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1)| ≤ 2 ^ (w - 1) := by
  have h1 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
  have h2 : 2 ^ w ≤ 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : ((x % 2 ^ w : ℕ) : ℤ) ≤ 2 * 2 ^ (w - 1) := by exact_mod_cast (h1.trans_le h2).le
  rw [abs_le]
  constructor <;> [have := Int.natCast_nonneg (x % 2 ^ w); skip] <;> linarith

theorem getD_le {s B j : ℕ} {f : ℕ → ℤ} (hf : ∀ i, |f i| ≤ B) :
    |((List.range s).map f).getD j 0| ≤ B := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : (List.range s)[j]? with
  | none => simp
  | some i => simpa using hf i

/-- The program of the check, with variables for the comparison and the sum of the digits. -/
noncomputable def fitsF (le : ℕ → ℕ → Bool) (ds : ℕ → ℕ) (A lo up hd b : ℕ) (l : Tabs) : Bool :=
  Tabs.rec (motive := fun _ => ℕ → Bool) (fun a => Nat.blt a b) (fun t _ next a =>
    Tab.rec (motive := fun _ => ℕ → Bool) (fun a => TraceKernel.step (next a))
      (fun n kb s w x _ ih a => TraceKernel.force (Nat.add kb (Nat.mul s w)) fun e =>
        Bool.rec (motive := fun _ => Bool) false
          (Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ a => TraceKernel.step (ih a))
            (fun _ ih x a => TraceKernel.force (TraceKernel.low kb x) fun k =>
              TraceKernel.force (ds k) fun q =>
              Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
                (Bool.rec (motive := fun _ => Bool) false (TraceKernel.force (Nat.add a
                  (Nat.pow (nat_lit 2) (Nat.add (Nat.pred w) (Nat.sub A q)))) fun a =>
                    TraceKernel.force (Nat.shiftRight x e) fun x => ih x a)
                  (Nat.ble q A)) (le k up)) (le lo k)) n x a)
          (Nat.ble s (Nat.succ hd))) t a) l (nat_lit 0)

attribute [local irreducible] TraceKernel.leDigits TraceKernel.digSum TraceKernel.low in
theorem checkFits_eq : TraceKernel.checkFits = fun r lo up hd b l =>
    fitsF TraceKernel.leDigits TraceKernel.digSum r.two lo up hd b l := rfl

section

variable {le : ℕ → ℕ → Bool} {ds : ℕ → ℕ} {A lo up hd b : ℕ}

theorem fits_loop (hle : ∀ x y, le x y = true → ∀ a < 16, x / 16 ^ a % 16 ≤ y / 16 ^ a % 16)
    (hds : ∀ k, ds k = ∑ a ∈ range 11, k / 16 ^ a % 16) {kb s w : ℕ} (hs : s ≤ hd + 1)
    {next : ℕ → Bool} {L : List (ℕ × List ℤ)}
    (hn : ∀ a, next a = true → FitsAll A lo up hd b a L) (n : ℕ) :
    ∀ x a : ℕ, Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ a => TraceKernel.step (next a))
      (fun _ ih x a => TraceKernel.force (TraceKernel.low kb x) fun k =>
        TraceKernel.force (ds k) fun q =>
        Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (TraceKernel.force (Nat.add a (Nat.pow (nat_lit 2)
              (Nat.add (Nat.pred w) (Nat.sub A q)))) fun a =>
              TraceKernel.force (Nat.shiftRight x (Nat.add kb (Nat.mul s w))) fun x => ih x a)
            (Nat.ble q A)) (le k up)) (le lo k)) n x a = true →
      FitsAll A lo up hd b a (block n kb s w x ++ L) := by
  induction n with
  | zero => intro x a h; exact hn a h
  | succ n ih =>
    intro x a h
    obtain ⟨h1, h⟩ := cond_true (c := le lo (TraceKernel.low kb x)) h
    obtain ⟨h2, h⟩ := cond_true (c := le (TraceKernel.low kb x) up) h
    obtain ⟨h3, h⟩ := cond_true
      (c := Nat.ble (ds (TraceKernel.low kb x)) A) h
    obtain ⟨h4, h5⟩ := ih _ _ h
    have h6 := Nat.le_of_ble_eq_true h3
    rw [show x.shiftRight (kb.add (s.mul w)) = x / 2 ^ (kb + s * w) from
      Nat.shiftRight_eq_div_pow ..] at h4 h5
    rw [hds] at h5 h6
    rw [block_succ, List.cons_append]
    refine ⟨fun e he => ?_, fun j => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨by simpa using hs, fun a ha => ⟨hle _ _ h1 a ha, hle _ _ h2 a ha⟩, h6⟩
      · exact h4 e he
    · rw [List.map_cons, List.sum_cons]
      refine lt_of_le_of_lt ?_ (h5 j)
      rw [← add_assoc]
      refine add_le_add_left ?_ _
      have h7 := getD_le (s := s) (B := 2 ^ (w - 1)) (j := j) (f := fun j =>
        ((x / 2 ^ (kb + j * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1))
        fun i => by exact_mod_cast abs_digit_le _ w
      have h8 : (((Nat.add a (Nat.pow (nat_lit 2) (Nat.add (Nat.pred w) (Nat.sub A
          (∑ i ∈ range 11, TraceKernel.low kb x / 16 ^ i % 16))))) : ℕ) : ℤ) =
          a + 2 ^ (w - 1) * 2 ^ (A - ∑ i ∈ range 11, x % 2 ^ kb / 16 ^ i % 16) := by
        rw [← pow_add]
        exact_mod_cast rfl
      rw [h8]
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) _
      exact_mod_cast h7

theorem fitsF_spec (hle : ∀ x y, le x y = true → ∀ a < 16, x / 16 ^ a % 16 ≤ y / 16 ^ a % 16)
    (hds : ∀ k, ds k = ∑ a ∈ range 11, k / 16 ^ a % 16) {l : Tabs}
    (h : fitsF le ds A lo up hd b l = true) :
    (∀ e ∈ (tabs l).flatMap entries, FitsEntry A lo up hd e) ∧
      ∀ j, (((tabs l).flatMap entries).map (cost A j)).sum < (b : ℤ) := by
  let row (next : ℕ → Bool) (t : Tab) : ℕ → Bool :=
    Tab.rec (motive := fun _ => ℕ → Bool) (fun a => TraceKernel.step (next a))
      (fun n kb s w x _ ih a => TraceKernel.force (Nat.add kb (Nat.mul s w)) fun e =>
        Bool.rec (motive := fun _ => Bool) false
          (Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ a => TraceKernel.step (ih a))
            (fun _ ih x a => TraceKernel.force (TraceKernel.low kb x) fun k =>
              TraceKernel.force (ds k) fun q =>
              Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
                (Bool.rec (motive := fun _ => Bool) false (TraceKernel.force (Nat.add a
                  (Nat.pow (nat_lit 2) (Nat.add (Nat.pred w) (Nat.sub A q)))) fun a =>
                    TraceKernel.force (Nat.shiftRight x e) fun x => ih x a)
                  (Nat.ble q A)) (le k up)) (le lo k)) n x a)
          (Nat.ble s (Nat.succ hd))) t
  have hrow (next : ℕ → Bool) (L : List (ℕ × List ℤ))
      (hn : ∀ a, next a = true → FitsAll A lo up hd b a L) (t : Tab) :
      ∀ a, row next t a = true → FitsAll A lo up hd b a (entries t ++ L) := by
    induction t with
    | nil => exact hn
    | cons n kb s w x t ih =>
      intro a h
      obtain ⟨h1, h2⟩ := cond_true (c := Nat.ble s (Nat.succ hd)) h
      rw [entries_cons, List.append_assoc]
      exact fits_loop hle hds (Nat.le_of_ble_eq_true h1) ih n x a h2
  let all (l : Tabs) : ℕ → Bool := Tabs.rec (motive := fun _ => ℕ → Bool)
    (fun a => Nat.blt a b) (fun t _ next a => row next t a) l
  have hall (l : Tabs) : ∀ a, all l a = true →
      FitsAll A lo up hd b a ((tabs l).flatMap entries) := by
    induction l with
    | nil =>
      intro a h
      refine ⟨fun _ h => absurd h List.not_mem_nil, fun j => ?_⟩
      have h1 : a < b := Nat.le_of_ble_eq_true h
      simpa [tabs] using h1
    | cons t l ih =>
      intro a h
      rw [tabs_cons, List.flatMap_cons]
      exact hrow _ _ ih t a h
  obtain ⟨h1, h2⟩ := hall l 0 h
  exact ⟨h1, fun j => by simpa using h2 j⟩

end

theorem two_mk (K mask a1 c1 w1 a2 c2 w2 A : ℕ) : (Read.mk K mask a1 c1 w1 a2 c2 w2 A).two = A :=
  rfl

/-- **The check of the lists of a trace.** -/
theorem fits {K mask a1 c1 w1 a2 c2 w2 A lo up hd b : ℕ} {l : Tabs}
    (h : TraceKernel.checkFits (.mk K mask a1 c1 w1 a2 c2 w2 A) lo up hd b l = true) :
    (∀ e ∈ (tabs l).flatMap entries, FitsEntry A lo up hd e) ∧
      ∀ j, (((tabs l).flatMap entries).map (cost A j)).sum < (b : ℤ) := by
  rw [checkFits_eq] at h
  beta_reduce at h
  rw [two_mk] at h
  have h1 : ∀ x y, TraceKernel.leDigits x y = true → ∀ a < 16,
      x / 16 ^ a % 16 ≤ y / 16 ^ a % 16 := fun x y h a ha => leDigits_le h ha
  have h2 : ∀ k, TraceKernel.digSum k = ∑ a ∈ range 11, k / 16 ^ a % 16 := fun k => digSum_eq k
  exact fitsF_spec h1 h2 h

end QED.FourLoop.TraceModel

end
