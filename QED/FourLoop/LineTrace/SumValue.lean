/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Sum

/-!
# The value of a list of labels

A label is a number with `14` digits to the base `16`; the digit `i` is the exponent of the label
`z i`, plus `6`. The variables of a run are `u j = 1 / (2 * z (j - 1))`.

* `lab z y`: the monomial of the label `y`;
* `listAt z x A`: the value of a list of labels with polynomials;
* `Fam.Of`: the comparison of the places in a sum with the variables of a run;
* `Fam.value`: **the list of a product has the value of the product**;
* `listAt_of_labels`: lists with the same sum for each label have the same value;
* `Fam.label_ok`: the labels of the list have the right last digits.
-/

@[expose] public section

namespace QED.FourLoop.LineTrace

variable {R : Type*} [CommRing R]

/-- The digit `i` of a label. -/
def digitAt (y i : ℕ) : ℕ := y / 16 ^ i % 16

/-- The monomial of a label. -/
def lab (z : ℕ → Rˣ) (y : ℕ) : Rˣ := ((List.range 14).map fun i =>
    z i ^ ((digitAt y i : ℤ) - 6)).prod

/-- The value of a list of labels with polynomials. -/
def listAt (z : ℕ → Rˣ) (x : R) (A : List (ℕ × List ℤ)) : R :=
  (A.map fun e => polyAt e.2 x * (lab z e.1 : R)).sum

/-! ### Digits -/

/-- A number from its digits. -/
def ofDig (g : ℕ → ℕ) (κ : ℕ) : ℕ → ℕ
  | 0 => κ
  | n + 1 => g 0 + 16 * ofDig (fun i => g (i + 1)) κ n

/-- The number `ofDig g κ n` is `κ * 16 ^ n` plus the sum of the digits `g i` at their places. -/
theorem ofDig_eq (g : ℕ → ℕ) (κ n : ℕ) :
    ofDig g κ n = κ * 16 ^ n + ((List.range n).map fun i => g i * 16 ^ i).sum := by
  induction n generalizing g with
  | zero => rw [ofDig, List.range_zero, List.map_nil, List.sum_nil, pow_zero, mul_one, add_zero]
  | succ n ih =>
    rw [ofDig, ih, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, mul_add,
      ← List.sum_map_mul_left]
    have h : ((List.range n).map fun i => 16 * (g (i + 1) * 16 ^ i)) =
        (List.range n).map ((fun i => g i * 16 ^ i) ∘ Nat.succ) :=
      List.map_congr_left fun i _ => by rw [Function.comp_apply, Nat.succ_eq_add_one]; ring
    rw [h]
    ring

/-- For digits below `16`, the first `n` digits of `ofDig g κ n` are `g`, and the rest of the number
is `κ`. -/
theorem ofDig_digit {g : ℕ → ℕ} {κ n : ℕ} (h : ∀ i < n, g i < 16) :
    ofDig g κ n / 16 ^ n = κ ∧ ∀ i < n, digitAt (ofDig g κ n) i = g i := by
  induction n generalizing g with
  | zero => exact ⟨by rw [ofDig, pow_zero, Nat.div_one], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (g := fun i => g (i + 1)) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
    have h0 := h 0 (Nat.succ_pos n)
    have h3 : ofDig g κ (n + 1) / 16 = ofDig (fun i => g (i + 1)) κ n := by rw [ofDig]; omega
    refine ⟨by rw [pow_succ', ← Nat.div_div_eq_div_mul, h3, h1], fun i hi => ?_⟩
    cases i with
    | zero => rw [digitAt, pow_zero, Nat.div_one, ofDig]; omega
    | succ i =>
      rw [digitAt, pow_succ', ← Nat.div_div_eq_div_mul, h3]
      exact h2 i (Nat.lt_of_succ_lt_succ hi)

/-- The digits of a sum over all places, and the monomial. -/
theorem lab_of_places (z : ℕ → Rˣ) {V : List (ℕ × ℕ)} (hp : (V.map Prod.fst).Perm (List.range 14))
    (hv : ∀ p ∈ V, p.2 < 16) (κ : ℕ) :
    let y := κ * 16 ^ 14 + (V.map fun p => p.2 * 16 ^ p.1).sum
    y / 16 ^ 14 = κ ∧ (∀ p ∈ V, digitAt y p.1 = p.2) ∧
      lab z y = (V.map fun p => z p.1 ^ ((p.2 : ℤ) - 6)).prod := by
  intro y
  have hn : (V.map Prod.fst).Nodup := hp.nodup_iff.2 List.nodup_range
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ p ∈ V, g p.1 = p.2 := by
    clear * - hn
    induction V with
    | nil => exact ⟨fun _ => 0, fun _ h => absurd h List.not_mem_nil⟩
    | cons p V ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      obtain ⟨g, hg⟩ := ih hn.2
      refine ⟨Function.update g p.1 p.2, List.forall_mem_cons.2 ⟨Function.update_self ..,
        fun q hq => ?_⟩⟩
      rw [Function.update_of_ne, hg q hq]
      exact fun e => hn.1 (e ▸ List.mem_map_of_mem hq)
  have hg16 : ∀ i < 14, g i < 16 := fun i hi => by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 (hp.mem_iff.2 (List.mem_range.2 hi))
    rw [hg p hp']; exact hv p hp'
  have hy : y = ofDig g κ 14 := by
    rw [ofDig_eq, ← ((hp.map fun i => g i * 16 ^ i).sum_eq), List.map_map]
    refine congrArg (κ * 16 ^ 14 + ·) (congrArg List.sum (List.map_congr_left fun p hp => ?_))
    rw [Function.comp_apply, hg p hp]
  obtain ⟨h1, h2⟩ := ofDig_digit (κ := κ) hg16
  have h3 : ∀ p ∈ V, p.1 < 14 := fun p h => List.mem_range.1 (hp.mem_iff.1 (List.mem_map_of_mem h))
  refine ⟨by rw [hy, h1], fun p h => by rw [hy, h2 _ (h3 p h), hg p h], ?_⟩
  rw [lab, ← ((hp.map fun i => z i ^ ((digitAt y i : ℤ) - 6)).prod_eq), List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p h => ?_)
  rw [Function.comp_apply, hy, h2 _ (h3 p h), hg p h]

/-! ### The variables of a run -/

/-- The places of variables: the exponent for the digit `0` is `b (j - 1) + l`, the digit of the
label is
larger by `6`. -/
def plcs (b : ℕ → ℕ) (J : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  J.map fun e => (16 ^ (e.1 - 1), b (e.1 - 1) + e.2 + 6)

variable (two : Rˣ) (z : ℕ → Rˣ)

/-- The variables of the run. -/
def runVar (j : ℕ) : Rˣ := two⁻¹ * (z (j - 1))⁻¹

/-- For each variable of a list, the label of a term has a digit at the place of this variable, and
the product of the powers of these variables is the product of the monomials of the label, of
the run and of the other factors, with a power of `two`. -/
theorem places_value (b : ℕ → ℕ) (y : ℕ) {J : List (ℕ × ℕ)} {k : ℕ}
    (hm : MovedOk y (plcs b J)) (ho : okv (moved y (plcs b J)) k) :
    ∃ V : List (ℕ × ℕ), V.map Prod.fst = J.map (fun e => e.1 - 1) ∧
      yv (moved y (plcs b J)) k = (V.map fun p => p.2 * 16 ^ p.1).sum ∧
      (∀ p ∈ V, p.2 + 6 ≤ capOf (16 ^ p.1)) ∧
      (V.map fun p => z p.1 ^ ((p.2 : ℤ) - 6)).prod =
        (J.map fun e => z (e.1 - 1) ^ b (e.1 - 1)).prod *
          (J.map fun e => z (e.1 - 1) ^ ((digitAt y (e.1 - 1) : ℤ) - 6)).prod *
          mono (runVar two z) (expo J k) *
          two ^ ((sv (moved y (plcs b J)) k : ℤ) - (J.map Prod.snd).sum) := by
  induction J generalizing k with
  | nil =>
    refine ⟨[], rfl, rfl, fun _ h => absurd h List.not_mem_nil, ?_⟩
    simp [plcs, moved, sv, expo, mono_zero]
  | cons e J ih =>
    obtain ⟨j, l⟩ := e
    have h1 := List.forall_mem_cons.1 hm
    obtain ⟨V, h2, h3, h4, h5⟩ := ih h1.2 ho.2
    have h6 : 6 ≤ b (j - 1) + l + 6 + digitAt y (j - 1) ∧
        b (j - 1) + l + 6 + digitAt y (j - 1) ≤ capOf (16 ^ (j - 1)) := h1.1
    have h7 : k % 16 ≤ b (j - 1) + l + 6 + digitAt y (j - 1) - 6 := ho.1
    refine ⟨(j - 1, b (j - 1) + l + 6 + digitAt y (j - 1) - 6 - k % 16) :: V, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.map_cons, h2]
    · rw [List.map_cons, List.sum_cons, ← h3]; rfl
    · refine List.forall_mem_cons.2 ⟨?_, h4⟩
      dsimp only
      omega
    · have h8 : sv (moved y (plcs b ((j, l) :: J))) k =
          k % 16 + sv (moved y (plcs b J)) (k / 16) := rfl
      have h9 : ((b (j - 1) + l + 6 + digitAt y (j - 1) - 6 - k % 16 : ℕ) : ℤ) - 6 =
          b (j - 1) + ((digitAt y (j - 1) : ℤ) - 6) + (l - (k % 16 : ℕ)) := by omega
      have h10 (n : ℤ) : z (j - 1) ^ n = runVar two z j ^ (-n) * two ^ (-n) := by
        rw [← mul_zpow, runVar, mul_right_comm, inv_mul_cancel, one_mul, inv_zpow', neg_neg]
      rw [List.map_cons, List.prod_cons, h5, h8, expo, mono_add, mono_single, h9,
        zpow_add, zpow_add,
        h10 (l - (k % 16 : ℕ)), neg_sub, List.map_cons,
        List.prod_cons, List.map_cons, List.prod_cons,
        List.map_cons, List.sum_cons, zpow_natCast]
      have h11 : ((k % 16 + sv (moved y (plcs b J)) (k / 16) : ℕ) : ℤ) -
          ((l + (J.map Prod.snd).sum : ℕ) : ℤ) = ((k % 16 : ℕ) - l : ℤ) +
            ((sv (moved y (plcs b J)) (k / 16) : ℤ) - ((J.map Prod.snd).sum : ℕ)) := by
        push_cast; ring
      rw [h11, zpow_add]
      simp only [mul_assoc, mul_left_comm]

/-- **The comparison of a product with a run.** The labels of the other factors have the exponents
`b`, the list `r` contains the variables that do not occur in the coefficients. -/
structure Fam.Of (f : Fam) (L : Lay) (b : ℕ → ℕ) (r : List ℕ) (κ : ℕ) : Prop where
  K : f.K = plcs b L.K
  P : f.P = plcs b (L.P.map fun p => (p.1, p.2.1))
  R : f.R = plcs b (r.map fun j => (j, 0))
  Y : f.Y = κ * 16 ^ 14
  all : ((L.K.map fun e : ℕ × ℕ => e.1 - 1) ++ (L.P.map fun p : ℕ × ℕ × ℕ => p.1 - 1) ++
    r.map fun j => j - 1).Perm
    (List.range 14)

/-- The sum of the bounds in a layout. -/
def Lay.low (L : Lay) : ℕ := (L.K.map Prod.snd).sum + (L.P.map fun p => p.2.1).sum

/-- The largest digit at a place is at most `21`. -/
theorem capOf_le (w : ℕ) : capOf w ≤ 21 := by
  rw [capOf]; cases Nat.ble w (16 ^ 10) <;> decide

/-- The code `0` without lower bounds gives the monomial without variables. -/
theorem expo_zero_low (r : List ℕ) : expo (r.map fun j => (j, 0)) 0 = 0 := by
  induction r with
  | nil => rfl
  | cons j r ih =>
    rw [List.map_cons, expo, Nat.zero_div, ih]
    simp

/-- The digits of the code `0` have the sum zero. -/
theorem sv_zero (J : List (ℕ × ℕ)) : sv J 0 = 0 := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [sv, Nat.zero_div, ih]

/-- The digits of the code `0` are within every bound. -/
theorem okv_zero (J : List (ℕ × ℕ)) : okv J 0 := by
  induction J with
  | nil => exact trivial
  | cons j J ih => exact ⟨Nat.zero_le _, by rw [Nat.zero_div]; exact ih⟩

/-- A product of factors can be grouped by their kind. -/
theorem regroup {G : Type*} [CommGroup G] (a a' a'' c c' c'' m m' t t' : G) :
    a * c * m * t * (a' * c' * m' * t') * (a'' * c'') =
      a * a' * a'' * (c * c' * c'') * (m * m') * (t * t') := by
  simp only [mul_left_comm, mul_comm]

/-- The label of a term, and its monomial. -/
theorem Fam.term_value {f : Fam} {L : Lay} {b : ℕ → ℕ} {r : List ℕ} {κ : ℕ} (hf : f.Of L b r κ)
    {y k c : ℕ} {a : List ℤ} (hK : MovedOk y f.K) (hP : MovedOk y f.P) (hR : MovedOk y f.R)
    (h1 : okv (moved y f.K) k) (h2 : okv (moved y f.P) c) :
    let q := (f.part (y, a)).label k c
    q / 16 ^ 14 = κ ∧ (∀ i < 14, 11 ≤ i → digitAt q i ≤ 6) ∧
      lab z q = ((List.range 14).map fun i => z i ^ b i).prod * lab z y *
        mono (runVar two z) (L.expT k c) *
        two ^ (((f.part (y, a)).digits k c : ℤ) - L.low) := by
  intro q
  rw [hf.K] at hK h1
  rw [hf.P] at hP h2
  rw [hf.R] at hR
  obtain ⟨V1, a1, b1, c1, d1⟩ := places_value two z b y hK h1
  obtain ⟨V2, a2, b2, c2, d2⟩ := places_value two z b y hP h2
  obtain ⟨V3, a3, b3, c3, d3⟩ := places_value two z b y hR (okv_zero _)
  have hq : q = κ * 16 ^ 14 + ((V1 ++ V2 ++ V3).map fun p => p.2 * 16 ^ p.1).sum := by
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, ← b1, ← b2, ← b3,
      ← hf.K, ← hf.P, ← hf.R, ← hf.Y]
    change f.Y + yv (moved y f.R) 0 + yv (moved y f.K) k + yv (moved y f.P) c = _
    ring
  have hp : ((V1 ++ V2 ++ V3).map Prod.fst).Perm (List.range 14) := by
    rw [List.map_append, List.map_append, a1, a2, a3, List.map_map, List.map_map]
    exact hf.all
  have hc : ∀ p ∈ V1 ++ V2 ++ V3, p.2 + 6 ≤ capOf (16 ^ p.1) := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      exacts [c1 p hp, c2 p hp]
    · exact c3 p hp
  obtain ⟨h3, h4, h5⟩ := lab_of_places z hp (fun p hp => by
    have := hc p hp
    have := capOf_le (16 ^ p.1)
    omega) κ
  rw [← hq] at h3 h4 h5
  refine ⟨h3, fun i hi hi' => ?_, ?_⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 (hp.mem_iff.2 (List.mem_range.2 hi))
    have h6 : capOf (16 ^ p.1) = 12 := by
      have : Nat.ble (16 ^ p.1) (16 ^ 10) = false := by
        rw [← Bool.not_eq_true]
        intro h
        exact absurd (Nat.le_of_ble_eq_true h)
          (not_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      rw [capOf, this]
      rfl
    have := hc p hp'
    rw [h4 p hp']
    omega
  · have hall (g : ℕ → Rˣ) : ((List.range 14).map g).prod =
        (L.K.map fun e => g (e.1 - 1)).prod * (L.P.map fun p => g (p.1 - 1)).prod *
          (r.map fun j => g (j - 1)).prod := by
      rw [← ((hf.all.map g).prod_eq), List.map_append, List.map_append, List.prod_append,
        List.prod_append, List.map_map, List.map_map, List.map_map]
      rfl
    have h7 : ((f.part (y, a)).digits k c : ℤ) =
        sv (moved y (plcs b L.K)) k + sv (moved y (plcs b (L.P.map fun p => (p.1, p.2.1)))) c := by
      rw [← hf.K, ← hf.P]; exact Nat.cast_add _ _
    rw [h5, List.map_append, List.map_append, List.prod_append, List.prod_append, d1, d2, d3,
      expo_zero_low, mono_zero, mul_one, sv_zero, hall fun i => z i ^ b i, lab,
      hall fun i => z i ^ ((digitAt y i : ℤ) - 6), Lay.expT, mono_add, h7, Lay.low]
    simp only [List.map_map]
    have h8 : ((r.map (Prod.snd ∘ fun j => (j, 0))).sum : ℕ) = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      rfl
    rw [h8, Nat.cast_zero, sub_zero, zpow_zero, mul_one, Nat.cast_add, add_sub_add_comm, zpow_add]
    exact regroup ..

/-- The value of a concatenation of lists over `l` is the sum of the values. -/
theorem listAt_flatMap {α : Type*} (x : R) (l : List α) (g : α → List (ℕ × List ℤ)) :
    listAt z x (l.flatMap g) = (l.map fun a => listAt z x (g a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, listAt, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ← ih]
    rfl

/-- **The list of a product has the value of the product.** -/
theorem Fam.value {f : Fam} {L : Lay} {b : ℕ → ℕ} {r : List ℕ} {κ : ℕ} (hf : f.Of L b r κ)
    (h2 : (two : R) = 2) (ho : f.Ok) (hE : L.low ≤ f.E) (x : R) :
    listAt z x f.list = 2 ^ (f.E - L.low) *
      (((List.range 14).map fun i => z i ^ b i).prod : Rˣ) * listAt z x f.A *
        L.valueAt f.T (x + 4) (runVar two z) := by
  rw [Fam.list, listAt_flatMap, listAt, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨hK, hP, hR, h3⟩ := ho e he
  rw [Part.list, listAt_flatMap, Lay.valueAt, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  rw [listAt, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  obtain ⟨h4, h5, h6⟩ := h3 g hg u hu
  have h7 := (Fam.term_value two z hf (y := e.1) (a := e.2) hK hP hR h4 h5).2.2
  have h8 : (2 : R) ^ (f.E - (f.part e).digits g.1 u.1) *
      ((two ^ (((f.part e).digits g.1 u.1 : ℤ) - L.low) : Rˣ) : R) = 2 ^ (f.E - L.low) := by
    rw [← h2, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    have h6 : (f.part e).digits g.1 u.1 ≤ f.E := h6
    congr 2
    omega
  have h9 : polyAt (mulL (f.part e).a (scaleL (2 ^ ((f.part e).E - (f.part e).digits g.1 u.1))
      (shiftL u.2))) x = polyAt e.2 x *
        (2 ^ (f.E - (f.part e).digits g.1 u.1) * polyAt u.2 (x + 4)) := by
    rw [polyAt_mulL, polyAt_scaleL, polyAt_shiftL]
    push_cast
    rfl
  change polyAt (mulL _ _) x * (lab z ((f.part (e.1, e.2)).label g.1 u.1) : R) = _
  rw [h9, h7, ← h8]
  push_cast
  ring

/-- **The labels of the list have the right last digits.** -/
theorem Fam.label_ok {f : Fam} {L : Lay} {b : ℕ → ℕ} {r : List ℕ} {κ : ℕ} (hf : f.Of L b r κ)
    (ho : f.Ok) : ∀ u ∈ f.list, u.1 / 16 ^ 14 = κ ∧ ∀ i < 14, 11 ≤ i → digitAt u.1 i ≤ 6 := by
  intro u hu
  obtain ⟨e, he, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  obtain ⟨hK, hP, hR, h3⟩ := ho e he
  obtain ⟨h4, h5, -⟩ := h3 g hg v hv
  have h7 := Fam.term_value (R := ℚ) 1 1 hf (y := e.1) (a := e.2) hK hP hR h4 h5
  exact ⟨h7.1, h7.2.1⟩

/-- The value of a list of labels is the sum, over a set that contains all its labels, of the
coefficients of each label times its monomial. -/
theorem listAt_eq_sum (x : R) {A : List (ℕ × List ℤ)} {F : Finset ℕ} (h : ∀ e ∈ A, e.1 ∈ F) :
    listAt z x A = ∑ y ∈ F, polyAt (atLabel A y) x * (lab z y : R) := by
  induction A with
  | nil => exact (Finset.sum_eq_zero fun y _ => zero_mul _).symm
  | cons e A ih =>
    rw [List.forall_mem_cons] at h
    have h1 : listAt z x (e :: A) = polyAt e.2 x * (lab z e.1 : R) + listAt z x A := by
      rw [listAt, List.map_cons, List.sum_cons]; rfl
    have h2 (y : ℕ) : polyAt (atLabel (e :: A) y) x =
        (if e.1 = y then polyAt e.2 x else 0) + polyAt (atLabel A y) x := by
      change polyAt (if e.1 = y then addL e.2 (atLabel A y) else atLabel A y) x = _
      split_ifs
      · exact polyAt_addL x _ _
      · exact (zero_add _).symm
    rw [h1, ih h.2]
    simp only [h2, add_mul, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [Finset.sum_eq_single_of_mem e.1 h.1 fun y _ hy =>
      by rw [ite_eq_right (Ne.symm hy), zero_mul],
      ite_eq_left rfl]

/-- **Lists with the same sum for each label have the same value**, with a common factor `m`. -/
theorem listAt_of_labels {m : ℕ} {A B : List (ℕ × List ℤ)} (x : R)
    (h : ∀ y, (m : R) * polyAt (atLabel A y) x = polyAt (atLabel B y) x) :
    (m : R) * listAt z x A = listAt z x B := by
  classical
  let F : Finset ℕ := ((A ++ B).map Prod.fst).toFinset
  have hF (e : ℕ × List ℤ) (he : e ∈ A ++ B) : e.1 ∈ F :=
    List.mem_toFinset.2 (List.mem_map_of_mem he)
  rw [listAt_eq_sum z x (F := F) fun e he => hF e (List.mem_append_left _ he),
    listAt_eq_sum z x (F := F) fun e he => hF e (List.mem_append_right _ he), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, h y]

end QED.FourLoop.LineTrace

end
