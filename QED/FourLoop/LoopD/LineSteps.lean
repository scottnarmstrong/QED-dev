/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceOpen
public import QED.FourLoop.LoopD.LineRun
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Group IV(d): the pairings of the program

The meaning of the numbers in `LineRun`, and the first part of the proof that the program computes a
product of two traces.

* `dec`, `fac`: the letters and factors with a number; `place`: the letters in the places of the
  photons; `monoVal`: the value of a monomial;
* `keyVal`, `treeVal`: the value of a key and of a number in the tree, for a second word `L`;
* `Adds`: **a part of the program adds a value to the tree**;
* `sumS`: the sum over the pairings of a word, for any function of the letters in the places;
  `openS_eq_sumS`: it gives the product of two traces;
* `pairs_adds`: **the program `pairs` adds this sum**;
* `pairsIn_adds`: **the program `pairsIn` adds the part of the sum that belongs to a class**.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopD.LineRun

/-! ### Lists and digits -/

theorem beq_iff (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem ble_iff (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

theorem now_eq (n : ℕ) (f : ℕ → Bool) : now n f = f n := rfl

theorem putThen_eq (q z : ℕ) (l : List ℕ) (f : List ℕ → Bool) :
    putThen q z l f = f (l.map (putN q z)) := by
  induction l generalizing f with
  | nil => rfl
  | cons y l ih =>
    change Bool.rec (motive := fun _ => Bool) (putThen q z l fun l => f (y :: l))
      (putThen q z l fun l => f (z :: l)) (Nat.beq y q) = _
    rw [ih, ih, List.map_cons, putN, beq_iff]
    by_cases h : y = q
    · rw [decide_eq_true h, ite_eq_left h]
    · rw [decide_eq_false h, ite_eq_right h]

theorem revThen_eq (pre l : List ℕ) (f : List ℕ → Bool) :
    revThen pre l f = f (pre.reverse ++ l) := by
  induction pre generalizing l with
  | nil => rfl
  | cons y pre ih =>
    change revThen pre (y :: l) f = _
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

/-- Four letters less than `16`. -/
def Four (A : List ℕ) : Prop := A.length = 4 ∧ ∀ c ∈ A, c < 16

theorem Four.put {A : List ℕ} (h : Four A) (q : ℕ) {z : ℕ} (hz : z < 16) :
    Four (A.map (putN q z)) := by
  refine ⟨by rw [List.length_map, h.1], fun c hc => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
  rw [putN]
  split_ifs
  · exact hz
  · exact h.2 y hy

theorem four_digits {A : List ℕ} (h : Four A) :
    lettersCode A < 65536 ∧ fourDigits (lettersCode A) = A := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, b, c, e, rfl⟩ : ∃ a b c e, A = [a, b, c, e] := by
    match A, h1 with
    | [a, b, c, e], _ => exact ⟨a, b, c, e, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h2
  obtain ⟨ha, hb, hc, he⟩ := h2
  have h0 : lettersCode [a, b, c, e] = a + 16 * (b + 16 * (c + 16 * (e + 16 * 0))) := rfl
  rw [h0]
  refine ⟨by omega, ?_⟩
  simp only [fourDigits, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem fourDigits_four (a : ℕ) : Four (fourDigits a) := by
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [fourDigits, List.mem_cons, List.not_mem_nil, or_false] at hc
  omega

theorem unmix_mix {n : ℕ} (h : n < 2 ^ 116) : unmix (mix n) = n := by
  change n * 51344255012061248331478605928713949 % 2 ^ 116 *
    82770634882560810525026154056415605 % 2 ^ 116 = n
  rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod]
  norm_num
  omega

section Mono

variable {R : Type*} [CommRing R]

/-- The value of the monomial `k` for the values `x` of the first `n` factors. -/
def monoVal : ℕ → (ℕ → R) → ℕ → R
  | 0, _, _ => 1
  | n + 1, x, k => x 0 ^ (k % 32) * monoVal n (fun i => x (i + 1)) (k / 32)

theorem digitSum_succ (n k : ℕ) : digitSum (n + 1) k = k % 32 + digitSum n (k / 32) := rfl

/-- One more factor. -/
theorem mono_add {n i : ℕ} (hi : i < n) (x : ℕ → R) (k : ℕ) (h : digitSum n k < 31) :
    monoVal n x (k + 32 ^ i) = x i * monoVal n x k ∧
      digitSum n (k + 32 ^ i) = digitSum n k + 1 := by
  induction n generalizing i x k with
  | zero => omega
  | succ n ih =>
    rw [digitSum_succ] at h
    rcases i with _ | i
    · have h1 : (k + 32 ^ 0) % 32 = k % 32 + 1 := by omega
      have h2 : (k + 32 ^ 0) / 32 = k / 32 := by omega
      rw [digitSum_succ, digitSum_succ, monoVal, monoVal, h1, h2, pow_succ]
      exact ⟨by ring, by ring⟩
    · have h1 : (k + 32 ^ (i + 1)) % 32 = k % 32 := by rw [pow_succ]; omega
      have h2 : (k + 32 ^ (i + 1)) / 32 = k / 32 + 32 ^ i := by rw [pow_succ]; omega
      obtain ⟨h3, h4⟩ := ih (i := i) (by omega) (fun i => x (i + 1)) (k / 32) (by omega)
      rw [digitSum_succ, digitSum_succ, monoVal, monoVal, h1, h2, h3, h4]
      exact ⟨by ring, by ring⟩

/-- A factor that occurs is removed. -/
theorem mono_sub {n i : ℕ} (hi : i < n) (x : ℕ → R) (k : ℕ) (h : k / 32 ^ i % 32 ≠ 0) :
    ∃ k', k = k' + 32 ^ i ∧ monoVal n x k = x i * monoVal n x k' ∧
      digitSum n k = digitSum n k' + 1 := by
  induction n generalizing i x k with
  | zero => omega
  | succ n ih =>
    rcases i with _ | i
    · rw [pow_zero, Nat.div_one] at h
      have h1 : k % 32 = (k - 1) % 32 + 1 := by omega
      have h2 : k / 32 = (k - 1) / 32 := by omega
      refine ⟨k - 1, by rw [pow_zero]; omega, ?_, ?_⟩
      · rw [monoVal, monoVal, h1, h2, pow_succ]; ring
      · rw [digitSum_succ, digitSum_succ, h1, h2]; ring
    · have h0 : k / 32 / 32 ^ i % 32 ≠ 0 := by
        rwa [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
      obtain ⟨k', h1, h2, h3⟩ := ih (i := i) (by omega) (fun i => x (i + 1)) (k / 32) h0
      have h4 : (k % 32 + 32 * k') % 32 = k % 32 := by omega
      have h5 : (k % 32 + 32 * k') / 32 = k' := by omega
      refine ⟨k % 32 + 32 * k', by rw [pow_succ]; omega, ?_, ?_⟩
      · rw [monoVal, monoVal, h4, h5, h2]; ring
      · rw [digitSum_succ, digitSum_succ, h4, h5, h3]; ring

end Mono

/-! ### The meaning of the numbers -/

section Value

variable {V R : Type*} [CommRing R] (d : R) (B : V → V → R) (u : ℕ → V) (L : List (Factor V))

/-- The letter with the number `c`. -/
def dec (c : ℕ) : Letter V := if c < 4 then .vec (u c) else .idx (c - 4)

/-- The factor with the number `c`. -/
def fac (c : ℕ) : Factor V := if c < 16 then .site (dec u c) else .prop (u (c - 16))

/-- The letter in the place of the photon `q`. -/
def place (A : List ℕ) (q : ℕ) : Letter V := if h : q < A.length then dec u A[q] else .idx q

/-- The factors of the monomials. -/
def factorVal (i : ℕ) : R := if i < 3 then B (u i) (u i) + 1 else
  if i < 19 then B (u ((i - 3) / 4)) (u ((i - 3) % 4)) else d

/-- The value of a monomial. -/
abbrev mono (k : ℕ) : R := monoVal 20 (factorVal d B u) k

/-- The trace of `L` with letters in the places of the photons. -/
def word (A : List ℕ) : R := wordTrace d B 1 (L.map (Factor.sub (place u A)))

/-- The value of a key. -/
def keyVal (k : ℕ) (A : List ℕ) : R := mono d B u k * word d B u L A

/-- The value of a number in the tree. -/
noncomputable def treeVal (n : ℕ) : R :=
  keyVal d B u L (unmix n / 65536) (fourDigits (unmix n % 65536))

/-- **A part of the program adds the value `v` to the tree.** -/
def Adds (g : Tree → (Tree → Bool) → Bool) (v : R) : Prop :=
  ∀ t f, g t f = true → ∃ t', f t' = true ∧
    t'.val (treeVal d B u L) = v + t.val (treeVal d B u L)

variable {d B u L}

theorem Adds.seq {g h : Tree → (Tree → Bool) → Bool} {v w : R} (hg : Adds d B u L g v)
    (hh : Adds d B u L h w) : Adds d B u L (fun t f => g t fun t => h t f) (v + w) :=
  fun t f e => by
    obtain ⟨t₁, h1, h2⟩ := hg t _ e
    obtain ⟨t₂, h3, h4⟩ := hh t₁ _ h1
    exact ⟨t₂, h3, by rw [h4, h2]; ring⟩

theorem Adds.id : Adds d B u L (fun t f => f t) 0 := fun t f h => ⟨t, h, by simp⟩

theorem Adds.congr {g : Tree → (Tree → Bool) → Bool} {v w : R} (hg : Adds d B u L g v)
    (h : v = w) : Adds d B u L g w := h ▸ hg

theorem insertThen_adds (k p m : ℕ) (t : Tree) (f : Tree → Bool) (h : insertThen k p m t f = true)
    {R : Type*} [CommRing R] (F : ℕ → R) :
    ∃ t', f t' = true ∧ t'.val F = ((p : R) - m) * F k + t.val F := by
  induction t generalizing f with
  | leaf => exact ⟨_, h, by simp [Tree.val]⟩
  | node l k' p' m' r hl hr =>
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (f (.node l k' (p' + p) (m' + m) r))
        (insertThen k p m r fun r => f (.node l k' p' m' r)) (Nat.ble (k' + 1) k))
      (insertThen k p m l fun l => f (.node l k' p' m' r)) (Nat.ble (k + 1) k') = true at h
    rw [ble_iff, ble_iff] at h
    by_cases h1 : k + 1 ≤ k'
    · rw [decide_eq_true h1] at h
      obtain ⟨t', h2, h3⟩ := hl _ h
      exact ⟨_, h2, by rw [Tree.val, h3, Tree.val]; ring⟩
    · rw [decide_eq_false h1] at h
      by_cases h2 : k' + 1 ≤ k
      · rw [decide_eq_true h2] at h
        obtain ⟨t', h3, h4⟩ := hr _ h
        exact ⟨_, h3, by rw [Tree.val, h4, Tree.val]; ring⟩
      · rw [decide_eq_false h2] at h
        obtain rfl : k = k' := by omega
        exact ⟨_, h, by rw [Tree.val, Tree.val]; push_cast; ring⟩

/-- A condition of the program that holds. -/
theorem lt_of_check {n N : ℕ} {b : Bool} (h : Bool.rec (motive := fun _ => Bool) false b
    (Nat.ble (Nat.succ n) N) = true) : n < N ∧ b = true := by
  rcases h1 : Nat.ble (Nat.succ n) N with _ | _
  · rw [h1] at h
    exact absurd h Bool.false_ne_true
  · rw [h1] at h
    exact ⟨Nat.le_of_ble_eq_true h1, h⟩

theorem addKey_adds {A : List ℕ} (hA : Four A) (k p m : ℕ) :
    Adds d B u L (addKey A k p m) (((p : R) - m) * keyVal d B u L k A) := fun t f h => by
  obtain ⟨h1, h2⟩ := four_digits hA
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.add (Nat.mul 65536 k) (lettersCode A) := ⟨_, rfl⟩
  rw [addKey, now_eq, ← hn] at h
  have hn' : n = 65536 * k + lettersCode A := hn
  obtain ⟨h0, h⟩ := lt_of_check h
  rw [now_eq] at h
  obtain ⟨t', h4, h5⟩ := insertThen_adds _ p m t f h (treeVal d B u L)
  refine ⟨t', h4, ?_⟩
  rw [h5, treeVal, unmix_mix h0, show n / 65536 = k by omega,
    show n % 65536 = lettersCode A by omega, h2]

/-! ### Letters in places -/

theorem dec_put {q : ℕ} (hq : 4 ≤ q) (z y : ℕ) :
    dec u (putN q z y) = Letter.put (q - 4) (dec u z) (dec u y) := by
  rw [putN]
  by_cases h : y = q
  · rw [ite_eq_left h, h, dec, dec, ite_eq_right (c := q < 4) (by omega), Letter.put,
      ite_eq_left rfl]
  · rw [ite_eq_right h, dec]
    split_ifs with h1
    · rfl
    · rw [Letter.put, ite_eq_right (by omega)]

/-- A word with the photons `0, …, 3` only. -/
def Photons (b : List (Letter V)) : Prop := ∀ q, 4 ≤ q → count q b = 0

theorem Photons.lt {b : List (Letter V)} (h : Photons b) {q : ℕ} (hq : Letter.idx q ∈ b) :
    q < 4 := by
  by_contra h1
  have h2 := List.countP_eq_zero.1 (h q (by omega)) _ hq
  simp at h2

theorem map_dec_put {q : ℕ} (hq : 4 ≤ q) (z : ℕ) (l : List ℕ) :
    (l.map (putN q z)).map (dec u) = (l.map (dec u)).map (Letter.put (q - 4) (dec u z)) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun y _ => dec_put hq z y

theorem place_put {q : ℕ} (hq : 4 ≤ q) (z : ℕ) {A : List ℕ} (hA : Four A) {b : List (Letter V)}
    (hb : Photons b) : (b.map (Letter.sub (place u A))).map (Letter.put (q - 4) (dec u z)) =
      b.map (Letter.sub (place u (A.map (putN q z)))) := by
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  rcases x with v | r
  · rfl
  · have h1 := hb.lt hx
    have h2 : r < A.length := by rw [hA.1]; exact h1
    simp only [Function.comp_apply, Letter.sub, place, h2, List.length_map, dite_true,
      List.getElem_map]
    exact (dec_put hq z _).symm

/-! ### The product with the second word -/

variable (d B u L)

/-- The product of the traces of the letters `l` and of `L`, with the letters `A` in the places of
the photons. -/
def openS (l A : List ℕ) : R :=
  ev (fun b => openTrace d B (l.map (dec u)) (b.map (Letter.sub (place u A)))) 1 L

/-- The term in which the letters `a` and `z` are paired. -/
def termS (A : List ℕ) (a z : ℕ) (q : List ℕ) : R :=
  ev (fun b => pairing d B (dec u a) (dec u z) *
    openTrace d B (joined (dec u a) (dec u z) (q.map (dec u)))
      (joined (dec u a) (dec u z) (b.map (Letter.sub (place u A))))) 1 L

theorem ev_con {α : Type*} (G : α → List α → List (Letter V) → R) (M : R) (w : List (Factor V))
    (l : List α) : ev (fun b => con (fun z m => G z m b) l) M w =
      con (fun z m => ev (G z m) M w) l := by
  induction l generalizing G with
  | nil => simp [con, ev]
  | cons z l ih =>
    simp only [con]
    rw [ev_sub, ih fun y m => G y (z :: m)]

theorem openS_cons (a : ℕ) (r A : List ℕ) :
    openS d B u L (a :: r) A = -con (termS d B u L A a) r := by
  simp only [openS, List.map_cons, openTrace_cons, con_map]
  simp only [← neg_one_mul (con _ r)]
  rw [ev_mul, ev_con]
  rfl

theorem openS_nil (A : List ℕ) : openS d B u L [] A = 4 * word d B u L A := by
  simp only [openS, List.map_nil, openTrace_nil]
  rw [ev_mul, word, wordTrace_eq_ev, ev_map_sub]

variable {d B u L}

theorem openS_single (a : ℕ) (A : List ℕ) : openS d B u L [a] A = 0 := by
  rw [openS_cons, con, neg_zero]

/-! ### The sum over the pairings -/

variable (d B u)

/-- The letters `q` after `a` and `z` have been paired. -/
def joinN (a z : ℕ) (q : List ℕ) : List ℕ :=
  if a < 4 then if z < 4 then q else q.map (putN z a) else if a = z then q else q.map (putN a z)

/-- **The sum over the pairings** of the letters `l`, for a function `H` of the letters in the
places of the photons at the end. -/
def sumS (H : List ℕ → R) : ℕ → List ℕ → List ℕ → R
  | 0, _, A => H A
  | _ + 1, [], A => H A
  | n + 1, a :: r, A => -con (fun z q => pairing d B (dec u a) (dec u z) *
      sumS H n (joinN a z q) (joinN a z A)) r

variable {d B u}

theorem length_joinN (a z : ℕ) (q : List ℕ) : (joinN a z q).length = q.length := by
  rw [joinN]; split_ifs <;> simp

theorem joinN_lt {a z : ℕ} (ha : a < 16) (hz : z < 16) {q : List ℕ} (h : ∀ c ∈ q, c < 16) :
    ∀ c ∈ joinN a z q, c < 16 := by
  have key {r y : ℕ} (hy : y < 16) : ∀ c ∈ q.map (putN r y), c < 16 := fun c hc => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    rw [putN]; split_ifs
    · exact hy
    · exact h x hx
  rw [joinN]
  split_ifs
  exacts [h, key ha, h, key hz]

theorem Four.join {A : List ℕ} (h : Four A) {a z : ℕ} (ha : a < 16) (hz : z < 16) :
    Four (joinN a z A) := ⟨by rw [length_joinN, h.1], joinN_lt ha hz h.2⟩

theorem mem_of_perm {z a : ℕ} {q r : List ℕ} (h : (z :: q).Perm r) (hr : ∀ c ∈ a :: r, c < 16) :
    a < 16 ∧ z < 16 ∧ ∀ c ∈ q, c < 16 :=
  ⟨hr a (by simp), hr z (List.mem_cons_of_mem _ (h.subset (by simp))), fun c hc =>
    hr c (List.mem_cons_of_mem _ (h.subset (by simp [hc])))⟩

theorem sumS_congr {H H' : List ℕ → R} (h : ∀ A, Four A → H A = H' A) (n : ℕ) (l A : List ℕ)
    (hl : ∀ c ∈ l, c < 16) (hA : Four A) : sumS d B u H n l A = sumS d B u H' n l A := by
  induction n generalizing l A with
  | zero => exact h A hA
  | succ n ih =>
    rcases l with _ | ⟨a, r⟩
    · exact h A hA
    · rw [sumS, sumS]
      refine congrArg _ (con_congr fun z q hq => ?_)
      obtain ⟨h1, h2, h3⟩ := mem_of_perm hq hl
      rw [ih _ _ (joinN_lt h1 h2 h3) (hA.join h1 h2)]

theorem sumS_sum {ι : Type*} (s : Finset ι) (H : ι → List ℕ → R) (n : ℕ) (l A : List ℕ) :
    sumS d B u (fun A => ∑ i ∈ s, H i A) n l A = ∑ i ∈ s, sumS d B u (H i) n l A := by
  induction n generalizing l A with
  | zero => rfl
  | succ n ih =>
    rcases l with _ | ⟨a, r⟩
    · rfl
    · simp only [sumS, ih, Finset.mul_sum, con_sum, Finset.sum_neg_distrib]

variable (hB : ∀ v w, B v w = B w v) (hL : ∀ q, 4 ≤ q → countF q L = 0)

include hL in
/-- **The sum over the pairings is the product of the two traces.** -/
theorem openS_eq_sumS (n : ℕ) (l A : List ℕ) (hl : l.length ≤ 2 * n) (hl' : ∀ c ∈ l, c < 16)
    (hA : Four A) : openS d B u L l A = sumS d B u (fun A => 4 * word d B u L A) n l A := by
  have h0 (A : List ℕ) : openS d B u L [] A = 4 * word d B u L A := openS_nil d B u L A
  induction n generalizing l A with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact h0 A
  | succ n ih =>
    rcases l with _ | ⟨a, r⟩
    · exact h0 A
    · rw [openS_cons, sumS]
      refine congrArg _ (con_congr fun z q hq => ?_)
      obtain ⟨h1, h2, h3⟩ := mem_of_perm hq hl'
      have h4 := length_lt_of_perm hq
      have h5 := hq.length_eq
      simp only [List.length_cons] at hl h5
      rw [← ih _ _ (by rw [length_joinN]; omega) (joinN_lt h1 h2 h3) (hA.join h1 h2), termS, ev_mul,
        openS]
      refine congrArg _ (ev_congr fun b hb => ?_)
      have hb' : Photons b := fun q hq => (hb q).trans (hL q hq)
      rw [joinN, joinN]
      split_ifs with e1 e2 e3
      · simp only [dec, e1, e2, ite_true, joined]
      · rw [map_dec_put (by omega), ← place_put (by omega) a hA hb']
        simp only [dec, e1, e2, ite_true, ite_false, joined]
      · subst e3
        simp only [dec, e1, ite_false, joined, put_self]
      · rw [map_dec_put (by omega), ← place_put (by omega) z hA hb']
        have e4 (l : List (Letter V)) : joined (dec u a) (dec u z) l =
            l.map (Letter.put (a - 4) (dec u z)) := by
          rw [dec, ite_eq_right e1]; rcases dec u z with v | r <;> rfl
        rw [e4, e4]

/-! ### The classes -/

/-- The class, written with conditions. -/
theorem cls_eq (A : List ℕ) :
    cls A = if first A ≤ 2 then 0 else if first A ≤ 3 then 1 else 2 := by
  change Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) 2 1
    (Nat.ble (first A) 3)) 0 (Nat.ble (first A) 2) = _
  rw [ble_iff, ble_iff]
  by_cases h1 : first A ≤ 2 <;> by_cases h2 : first A ≤ 3 <;> simp [h1, h2]

/-- The first letter does not change any more. -/
def Settled (l A : List ℕ) : Prop := first A ≤ 3 ∨ first A ∉ l

noncomputable instance (l A : List ℕ) : Decidable (Settled l A) := by unfold Settled; infer_instance

theorem has_eq (c : ℕ) (l : List ℕ) : has c l = decide (c ∈ l) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    change Bool.rec (motive := fun _ => Bool) (has c l) true (Nat.beq y c) = _
    rw [ih, beq_iff]
    by_cases h : y = c
    · simp [h]
    · simp [h, Ne.symm h]

/-- The three cases of the program. -/
theorem choose_eq (cl : ℕ) (l A : List ℕ) (x y z : Bool) : choose cl l A x y z =
    if Settled l A then if cls A = cl then y else z else x := by
  change Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) z y (Nat.beq (cls A) cl))
      x (has (first A) l))
    (Bool.rec (motive := fun _ => Bool) z y (Nat.beq (cls A) cl)) (Nat.ble (first A) 3) = _
  rw [beq_iff, ble_iff, has_eq]
  by_cases h1 : first A ≤ 3
  · rw [decide_eq_true h1, ite_eq_left (.inl h1)]
    by_cases h2 : cls A = cl <;> simp [h2]
  · rw [decide_eq_false h1]
    by_cases h2 : first A ∈ l
    · rw [ite_eq_right fun h => h.elim h1 fun h => h h2, decide_eq_true h2]
    · rw [ite_eq_left (.inr h2), decide_eq_false h2]
      by_cases h3 : cls A = cl <;> simp [h3]

theorem settled_join {a z : ℕ} {q r A : List ℕ} (hA : Four A) (hq : (z :: q).Perm r)
    (h : Settled (a :: r) A) : Settled (joinN a z q) (joinN a z A) ∧ cls (joinN a z A) = cls A := by
  obtain ⟨h1, -⟩ := hA
  obtain ⟨x, b, c, e, rfl⟩ : ∃ a b c e, A = [a, b, c, e] := by
    match A, h1 with
    | [a, b, c, e], _ => exact ⟨a, b, c, e, rfl⟩
  have hf (x b c e : ℕ) : first [x, b, c, e] = x := rfl
  rw [Settled, hf] at h
  -- a replacement of an index of the word by a letter of the word
  have key {i y : ℕ} (hi : 4 ≤ i) (hi' : i ∈ a :: r) (hy : y ∈ a :: r) :
      Settled (q.map (putN i y)) ([x, b, c, e].map (putN i y)) ∧
        cls ([x, b, c, e].map (putN i y)) = cls [x, b, c, e] := by
    have hx : x ≠ i := by
      rcases h with h | h
      · omega
      · exact fun e => h (e ▸ hi')
    have hx' : putN i y x = x := ite_eq_right hx
    simp only [List.map_cons, List.map_nil, hx']
    refine ⟨?_, by rw [cls_eq, cls_eq, hf, hf]⟩
    rw [Settled, hf]
    by_cases h3 : x ≤ 3
    · exact .inl h3
    · refine .inr fun h4 => ?_
      obtain ⟨t, ht, e1⟩ := List.mem_map.1 h4
      rw [putN] at e1
      split_ifs at e1
      · exact h.resolve_left h3 (e1 ▸ hy)
      · exact h.resolve_left h3 (List.mem_cons_of_mem _ (hq.subset
          (List.mem_cons_of_mem _ (e1 ▸ ht))))
  have hz : z ∈ a :: r := List.mem_cons_of_mem _ (hq.subset (by simp))
  have same : Settled q [x, b, c, e] := h.imp id fun h h1 =>
    h (List.mem_cons_of_mem _ (hq.subset (List.mem_cons_of_mem _ h1)))
  rw [joinN, joinN]
  split_ifs
  · exact ⟨same, rfl⟩
  · exact key (by omega) hz (by simp)
  · exact ⟨same, rfl⟩
  · exact key (by omega) (by simp) hz

/-- A function of the letters, restricted to a class. -/
noncomputable def onClass (cl : ℕ) (H : List ℕ → R) (A : List ℕ) : R :=
  if cls A = cl then H A else 0

theorem sumS_settled {cl : ℕ} (H : List ℕ → R) (n : ℕ) (l A : List ℕ) (hl : ∀ c ∈ l, c < 16)
    (hA : Four A) (h : Settled l A) : sumS d B u (onClass cl H) n l A =
      if cls A = cl then sumS d B u H n l A else 0 := by
  induction n generalizing l A with
  | zero => rfl
  | succ n ih =>
    rcases l with _ | ⟨a, r⟩
    · rfl
    · have key : sumS d B u (onClass cl H) (n + 1) (a :: r) A = -con (fun z q =>
          (if cls A = cl then 1 else 0) * (pairing d B (dec u a) (dec u z) *
            sumS d B u H n (joinN a z q) (joinN a z A))) r := by
        rw [sumS]
        refine congrArg _ (con_congr fun z q hq => ?_)
        obtain ⟨h1, h2, h3⟩ := mem_of_perm hq hl
        obtain ⟨h4, h5⟩ := settled_join hA hq h
        rw [ih _ _ (joinN_lt h1 h2 h3) (hA.join h1 h2) h4, h5]
        split_ifs <;> ring
      rw [key, con_mul, sumS]
      split_ifs <;> ring

theorem cls_lt (A : List ℕ) : cls A < 3 := by rw [cls_eq]; split_ifs <;> omega

/-- The classes together give the whole sum. -/
theorem sum_classes (H : List ℕ → R) (n : ℕ) (l A : List ℕ) (hl : ∀ c ∈ l, c < 16) (hA : Four A) :
    ∑ cl ∈ Finset.range 3, sumS d B u (onClass cl H) n l A = sumS d B u H n l A := by
  rw [← sumS_sum]
  refine sumS_congr (fun A _ => ?_) n l A hl hA
  simp only [onClass]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (cls_lt A))]

/-! ### The program -/

include hB in
theorem mono_dot {a z k : ℕ} (ha : a < 4) (hz : z < 4) (hk : digitSum 20 k < 31) :
    mono d B u (k + dotCode a z) = B (u a) (u z) * mono d B u k ∧
      digitSum 20 (k + dotCode a z) = digitSum 20 k + 1 := by
  have key {a z : ℕ} (ha : a < 4) (hz : z < 4) :
      mono d B u (k + 32 ^ (3 + (4 * a + z))) = B (u a) (u z) * mono d B u k ∧
        digitSum 20 (k + 32 ^ (3 + (4 * a + z))) = digitSum 20 k + 1 := by
    have h := mono_add (i := 3 + (4 * a + z)) (by omega) (factorVal d B u) k hk
    rwa [factorVal, ite_eq_right (by omega), ite_eq_left (by omega),
      show (3 + (4 * a + z) - 3) / 4 = a by omega, show (3 + (4 * a + z) - 3) % 4 = z by omega]
      at h
  have e : dotCode a z = Bool.rec (motive := fun _ => ℕ)
      (Nat.pow 32 (Nat.add 3 (Nat.add (Nat.mul 4 z) a)))
      (Nat.pow 32 (Nat.add 3 (Nat.add (Nat.mul 4 a) z))) (Nat.ble a z) := rfl
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq] at e
  rw [e, ble_iff]
  by_cases h : a ≤ z
  · rw [decide_eq_true h]; exact key ha hz
  · rw [decide_eq_false h, hB]; exact key hz ha

theorem mono_dim {k : ℕ} (hk : digitSum 20 k < 31) :
    mono d B u (k + 32 ^ 19) = d * mono d B u k ∧
      digitSum 20 (k + 32 ^ 19) = digitSum 20 k + 1 :=
  mono_add (i := 19) (by omega) (factorVal d B u) k hk

include hB in
/-- The program pairs two letters: the letters, the places and the monomial after it. -/
theorem pairThen_eq (go : List ℕ → List ℕ → ℕ → Bool) {a z k : ℕ} (q A : List ℕ)
    (hk : digitSum 20 k < 31) : ∃ k', pairThen go a z q A k = go (joinN a z q) (joinN a z A) k' ∧
      mono d B u k' = pairing d B (dec u a) (dec u z) * mono d B u k ∧
      digitSum 20 k' ≤ digitSum 20 k + 1 := by
  rw [pairThen, now_eq, now_eq, beq_iff, ble_iff, ble_iff, Nat.add_eq, Nat.add_eq, Nat.pow_eq]
  simp only [putThen_eq]
  by_cases h1 : a < 4
  · rw [decide_eq_true (show a ≤ 3 by omega)]
    by_cases h2 : z < 4
    · obtain ⟨h3, h4⟩ := mono_dot (d := d) (u := u) hB h1 h2 hk
      rw [decide_eq_true (show z ≤ 3 by omega)]
      refine ⟨_, by simp only [joinN, h1, h2, ite_true], ?_, h4.le⟩
      rw [h3, dec, dec, ite_eq_left h1, ite_eq_left h2, pairing]
    · rw [decide_eq_false (show ¬z ≤ 3 by omega)]
      refine ⟨k, by simp only [joinN, h1, h2, ite_true, ite_false], ?_, by omega⟩
      rw [dec, dec, ite_eq_left h1, ite_eq_right h2, pairing_vec_idx, one_mul]
  · rw [decide_eq_false (show ¬a ≤ 3 by omega)]
    by_cases h2 : a = z
    · subst h2
      obtain ⟨h3, h4⟩ := mono_dim (d := d) (B := B) (u := u) hk
      rw [decide_eq_true rfl]
      refine ⟨_, by simp only [joinN, h1, ite_true, ite_false], ?_, h4.le⟩
      rw [h3, dec, ite_eq_right h1, pairing, ite_eq_left rfl]
    · rw [decide_eq_false h2]
      refine ⟨k, by simp only [joinN, h1, h2, ite_false], ?_, by omega⟩
      rw [dec, dec, ite_eq_right h1]
      split_ifs with h3
      · rw [pairing_idx_vec, one_mul]
      · rw [pairing, ite_eq_right (by omega), one_mul]

/-- What is known of the letters, the places, and the monomial. -/
structure Small (n : ℕ) (l A : List ℕ) (k : ℕ) : Prop where
  letters : ∀ c ∈ l, c < 16
  four : Four A
  sum : digitSum 20 k + n ≤ 30

include hB in
theorem pairLoop_adds {n : ℕ} {go : Run} {S : List ℕ → List ℕ → R} {a k N : ℕ} {A : List ℕ}
    (ha : a < 16) (hgo : ∀ q' A' k' p m, q'.length = N → Small n q' A' k' → Adds d B u L
      (go q' A' k' (4 * p) (4 * m)) (((p : R) - m) * mono d B u k' * S q' A'))
    (r pre : List ℕ) (p m : ℕ) (hN : r = [] ∨ pre.length + r.length = N + 1)
    (hs : Small (n + 1) (pre ++ r) A k) :
    Adds d B u L (pairLoop go a A k r pre (4 * p) (4 * m))
      (((p : R) - m) * mono d B u k * con (fun z q => pairing d B (dec u a) (dec u z) *
        S (joinN a z (pre.reverse ++ q)) (joinN a z A)) r) := by
  induction r generalizing pre p m with
  | nil => exact Adds.id.congr (by rw [con, mul_zero])
  | cons z r ih =>
    have hN := hN.resolve_left (by simp)
    simp only [List.length_cons] at hN
    have hz := hs.letters z (by simp)
    have hs' : ∀ c ∈ pre.reverse ++ r, c < 16 := fun c hc => hs.letters c (by
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hc ⊢; tauto)
    have h2 := ih (z :: pre) m p (.inr (by simp only [List.length_cons]; omega))
      ⟨fun c hc => hs.letters c (by
        simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto), hs.four, hs.sum⟩
    intro t f h
    have h' : revThen pre r (fun q => pairThen (fun q A' k' => go q A' k' (4 * p) (4 * m) t fun t =>
      pairLoop go a A k r (z :: pre) (4 * m) (4 * p) t f) a z q A k) = true := h
    have hsum := hs.sum
    obtain ⟨k', h3, h4, h5⟩ := pairThen_eq (d := d) (u := u) hB (a := a) (z := z)
      (fun q A' k' => go q A' k' (4 * p) (4 * m) t fun t =>
        pairLoop go a A k r (z :: pre) (4 * m) (4 * p) t f) (pre.reverse ++ r) A
          (k := k) (by omega)
    rw [revThen_eq, h3] at h'
    have h1 := hgo (joinN a z (pre.reverse ++ r)) (joinN a z A) k' p m
      (by rw [length_joinN, List.length_append, List.length_reverse]; omega)
      ⟨joinN_lt ha hz hs', hs.four.join ha hz, by omega⟩
    refine ((h1.seq h2).congr ?_) t f h'
    rw [con, h4]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    ring

include hB in
/-- **The program adds the sum over the pairings.** -/
theorem pairs_adds (n : ℕ) (l A : List ℕ) (k p m : ℕ) (hl : l.length ≤ 2 * n)
    (hs : Small n l A k) : Adds d B u L (pairs n l A k (4 * p) (4 * m))
      (((p : R) - m) * mono d B u k * sumS d B u (fun A => 4 * word d B u L A) n l A) := by
  have h0 (A : List ℕ) (hA : Four A) (k p m : ℕ) : Adds d B u L (addKey A k (4 * p) (4 * m))
      (((p : R) - m) * mono d B u k * (4 * word d B u L A)) := by
    refine (addKey_adds hA k _ _).congr ?_
    rw [keyVal]; push_cast; ring
  induction n generalizing l A k p m with
  | zero => exact h0 A hs.four k p m
  | succ n ih =>
    rcases l with _ | ⟨a, r⟩
    · exact h0 A hs.four k p m
    · simp only [List.length_cons] at hl
      have h1 := pairLoop_adds (N := r.length - 1) (go := pairs n) hB (hs.letters a (by simp))
        (fun q' A' k' p m hq hs' => ih q' A' k' p m (by omega) hs') r [] m p
        (by rcases r with _ | ⟨b, r⟩ <;> simp)
        ⟨fun c hc => hs.letters c (List.mem_cons_of_mem _ hc), hs.four, hs.sum⟩
      refine h1.congr ?_
      rw [sumS]
      simp only [List.reverse_nil, List.nil_append]
      ring

include hB in
/-- **The program adds the sum over the pairings in the class.** -/
theorem pairsIn_adds (cl n : ℕ) (l A : List ℕ) (k p m : ℕ) (hl : l.length ≤ 2 * n)
    (hs : Small n l A k) : Adds d B u L (pairsIn cl n l A k (4 * p) (4 * m))
      (((p : R) - m) * mono d B u k *
        sumS d B u (onClass cl fun A => 4 * word d B u L A) n l A) := by
  -- the cases in which the class is known
  have case {n : ℕ} {l A : List ℕ} {k p m : ℕ} {g : Tree → (Tree → Bool) → Bool}
      (hl : l.length ≤ 2 * n) (hs : Small n l A k) (hg : ¬Settled l A → Adds d B u L g
        (((p : R) - m) * mono d B u k *
          sumS d B u (onClass cl fun A => 4 * word d B u L A) n l A)) :
      Adds d B u L (fun t f => choose cl l A (g t f) (pairs n l A k (4 * p) (4 * m) t f) (f t))
        (((p : R) - m) * mono d B u k *
          sumS d B u (onClass cl fun A => 4 * word d B u L A) n l A) := by
    simp only [choose_eq]
    by_cases h1 : Settled l A
    · rw [sumS_settled _ n l A hs.letters hs.four h1]
      by_cases h2 : cls A = cl
      · simp only [h1, h2, ite_true]
        exact pairs_adds hB n l A k p m hl hs
      · simp only [h1, h2, ite_true, ite_false, mul_zero]
        exact Adds.id
    · simp only [h1, ite_false]
      exact hg h1
  induction n generalizing l A k p m with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact case (g := fun _ _ => false) hl hs fun h => absurd (Or.inr (by simp)) h
  | succ n ih =>
    rcases l with _ | ⟨a, r⟩
    · exact case (n := n + 1) (g := fun _ _ => false) (by simp) hs fun h =>
        absurd (Or.inr (by simp)) h
    · refine case (n := n + 1) hl hs fun _ => ?_
      simp only [List.length_cons] at hl
      have h1 := pairLoop_adds (N := r.length - 1) (go := pairsIn cl n) hB
        (hs.letters a (by simp)) (fun q' A' k' p m hq hs' => ih q' A' k' p m (by omega) hs') r [] m
          p (by rcases r with _ | ⟨b, r⟩ <;> simp)
        ⟨fun c hc => hs.letters c (List.mem_cons_of_mem _ hc), hs.four, hs.sum⟩
      refine h1.congr ?_
      rw [sumS]
      simp only [List.reverse_nil, List.nil_append]
      ring

end Value

end QED.FourLoop.LoopD.LineRun

end
