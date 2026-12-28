/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineLanesRun

/-!
# Computations in all lanes at once

The numbers of a pattern in `Prob.mkCv` contain one lane of 12 bits for each set of lines. A lane
needs the smallest or the largest number of lines which the set has in common with a list of
monomials. Here one number contains these counts of one monomial for all sets, and the smallest and
the largest values are found in all lanes at once, monomial by monomial.

* `lan`: a function of the sets of lines in lanes;
* `lan_add`, `lan_mul`, `lan_land`, `lan_congr`: computations with lanes;
* `minA`, `maxA`, `lan_min`, `lan_max`: **the smaller and the larger value in each lane**;
* `cntW`, `cntW_eq`: the counts of one monomial in all lanes;
* `foldA_min`, `foldA_max`: the smallest and the largest count for a list of monomials.
-/

@[expose] public section

open QED.Algebra.CompactCert (dgt force force_eq rec_eq land_split)
open QED.Algebra.RowCert.ByLabel (Digs)

namespace QED.DimReg.GaussCert

/-! ### Lanes -/

/-- The values of `F` for all sets which consist of `s` and some of the lines, in lanes. -/
def lan (F : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], s => F s
  | i :: l, s => lan F l s + 2 ^ (12 * 2 ^ l.length) * lan F l (Nat.lor s (2 ^ i))

theorem testBit_lor_pow (s i j : ℕ) :
    Nat.testBit (Nat.lor s (2 ^ i)) j = (Nat.testBit s j || decide (i = j)) := by
  change Nat.testBit (s ||| 2 ^ i) j = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

/-- The set `s'` contains `s` and otherwise only lines of `l`. -/
def Btw (l : List ℕ) (s s' : ℕ) : Prop :=
  ∀ j, (Nat.testBit s j = true → Nat.testBit s' j = true) ∧
    (Nat.testBit s' j = true → Nat.testBit s j = true ∨ j ∈ l)

theorem Btw.refl (l : List ℕ) (s : ℕ) : Btw l s s := fun _ => ⟨id, .inl⟩

theorem Btw.left {l : List ℕ} {i s s' : ℕ} (h : Btw l s s') : Btw (i :: l) s s' :=
  fun j => ⟨(h j).1, fun hj => ((h j).2 hj).imp_right (.tail _)⟩

theorem Btw.right {l : List ℕ} {i s s' : ℕ} (h : Btw l (Nat.lor s (2 ^ i)) s') :
    Btw (i :: l) s s' := fun j => by
  have h1 := h j
  rw [testBit_lor_pow, Bool.or_eq_true, decide_eq_true_eq] at h1
  refine ⟨fun hj => h1.1 (.inl hj), fun hj => ?_⟩
  rcases h1.2 hj with (h2 | h2) | h2
  · exact .inl h2
  · exact .inr (List.mem_cons.2 (.inl h2.symm))
  · exact .inr (.tail _ h2)

theorem lan_congr {F G : ℕ → ℕ} : ∀ {l : List ℕ} {s : ℕ}, (∀ s', Btw l s s' → F s' = G s') →
    lan F l s = lan G l s
  | [], s, h => h s (.refl _ _)
  | i :: l, s, h => by
    rw [lan, lan, lan_congr fun s' hs => h s' hs.left, lan_congr fun s' hs => h s' hs.right]

/-- Two functions which differ by one for the empty set only. -/
theorem lan_zero {F G : ℕ → ℕ} : ∀ {l : List ℕ}, (∀ s, s ≠ 0 → Btw l 0 s → F s = G s) →
    F 0 = G 0 + 1 → lan F l 0 = lan G l 0 + 1
  | [], _, h => h
  | i :: l, h, h0 => by
    have h1 : lan F l (Nat.lor 0 (2 ^ i)) = lan G l (Nat.lor 0 (2 ^ i)) :=
      lan_congr fun s hs => h s (fun h2 => by
        have h3 := (hs i).1 (by rw [testBit_lor_pow, decide_eq_true rfl, Bool.or_true])
        rw [h2, Nat.zero_testBit] at h3
        exact Bool.false_ne_true h3) hs.right
    rw [lan, lan, lan_zero (fun s hs hb => h s hs hb.left) h0, h1]
    ring

theorem lan_add (F G : ℕ → ℕ) : ∀ (l : List ℕ) (s : ℕ),
    lan (fun s => F s + G s) l s = lan F l s + lan G l s
  | [], _ => rfl
  | i :: l, s => by
    rw [lan, lan, lan, lan_add F G l, lan_add F G l]
    ring

theorem lan_mul (c : ℕ) (F : ℕ → ℕ) : ∀ (l : List ℕ) (s : ℕ),
    lan (fun s => c * F s) l s = c * lan F l s
  | [], _ => rfl
  | i :: l, s => by
    rw [lan, lan, lan_mul c F l, lan_mul c F l]
    ring

theorem lan_one : ∀ (l : List ℕ) (s : ℕ), lan (fun _ => 1) l s = laneOnes l.length
  | [], _ => rfl
  | i :: l, s => by rw [lan, lan_one l, lan_one l, List.length_cons, laneOnes]

theorem lan_const (c : ℕ) (l : List ℕ) (s : ℕ) :
    lan (fun _ => c) l s = c * laneOnes l.length := by
  rw [← lan_one l s, ← lan_mul]
  simp

theorem lan_sub {F G : ℕ → ℕ} {l : List ℕ} {s : ℕ} (h : ∀ s', Btw l s s' → G s' ≤ F s') :
    lan F l s - lan G l s = lan (fun s => F s - G s) l s := by
  have h1 : lan F l s = lan (fun s => F s - G s) l s + lan G l s := by
    rw [← lan_add]
    exact lan_congr fun s' hs => (Nat.sub_add_cancel (h s' hs)).symm
  rw [h1, Nat.add_sub_cancel]

theorem lan_lt {F : ℕ → ℕ} : ∀ {l : List ℕ} {s : ℕ}, (∀ s', Btw l s s' → F s' < 4096) →
    lan F l s < 2 ^ (12 * 2 ^ l.length)
  | [], s, h => (h s (.refl _ _)).trans_eq (by norm_num)
  | i :: l, s, h => by
    have h1 := lan_lt (l := l) (s := s) fun s' hs => h s' hs.left
    have h2 := lan_lt (l := l) (s := Nat.lor s (2 ^ i)) fun s' hs => h s' hs.right
    rw [lan, List.length_cons, lane_two]
    nlinarith

/-- The bits of two numbers, each in two parts. -/
theorem land_two {p a a' b b' : ℕ} (ha : a < 2 ^ p) (hb : b < 2 ^ p) :
    Nat.land (a + 2 ^ p * a') (b + 2 ^ p * b') = Nat.land a b + 2 ^ p * Nat.land a' b' := by
  have hp : 0 < 2 ^ p := Nat.two_pow_pos p
  have h1 : (a + 2 ^ p * a') &&& (b + 2 ^ p * b') = (a &&& (b + 2 ^ p * b')) +
      2 ^ p * (a' &&& (b + 2 ^ p * b') / 2 ^ p) := land_split ha a' (b + 2 ^ p * b')
  have h2 : (b + 2 ^ p * b') / 2 ^ p = b' := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb, zero_add]
  have h3 : a &&& (b + 2 ^ p * b') = a &&& b := by
    rw [Nat.and_comm, land_split hb b' a, Nat.div_eq_of_lt ha, Nat.and_zero, mul_zero, add_zero,
      Nat.and_comm]
  rw [h2, h3] at h1
  exact h1

theorem lan_land {F G : ℕ → ℕ} (hF : ∀ s, F s < 4096) (hG : ∀ s, G s < 4096) :
    ∀ (l : List ℕ) (s : ℕ), Nat.land (lan F l s) (lan G l s) =
      lan (fun s => Nat.land (F s) (G s)) l s
  | [], _ => rfl
  | i :: l, s => by
    rw [lan, lan, lan, land_two (lan_lt fun s' _ => hF s') (lan_lt fun s' _ => hG s'),
      lan_land hF hG l, lan_land hF hG l]

/-! ### The smaller and the larger value in each lane -/

theorem bit_land : ∀ x < 4096, Nat.land x 2048 = 2048 * (if 2048 ≤ x then 1 else 0) ∧
    Nat.land x 2047 = x % 2048 := fun x hx => by
  have h1 : x &&& 2047 = x % 2048 := Nat.and_two_pow_sub_one_eq_mod x 11
  refine ⟨?_, h1⟩
  have h2 : x &&& 2 ^ 11 = 2 ^ 11 * (x.testBit 11).toNat := by
    rw [Nat.and_two_pow, mul_comm]
  have h3 : x.testBit 11 = decide (2048 ≤ x) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩ <;> omega
  change x &&& 2 ^ 11 = _
  rw [h2, h3]
  by_cases h : 2048 ≤ x <;> simp [h]

noncomputable section

/-- The difference `a - b` in each lane, `0` if it is negative; `H` has the highest bits. -/
def posP (H a b : Nat) : Nat :=
  force (Nat.sub (Nat.add a H) b) fun d =>
    Nat.land d (Nat.mul (Nat.shiftRight (Nat.land d H) 11) 2047)

/-- The smaller value in each lane. -/
def minA (H a b : Nat) : Nat := Nat.sub a (posP H a b)

/-- The larger value in each lane. -/
def maxA (H a b : Nat) : Nat := Nat.add b (posP H a b)

end

variable {F G : ℕ → ℕ} {l : List ℕ} {s : ℕ}

theorem lan_pos (hF : ∀ s, F s < 2048) (hG : ∀ s, G s < 2048) :
    posP (2048 * laneOnes l.length) (lan F l s) (lan G l s) = lan (fun s => F s - G s) l s := by
  have h1 : Nat.sub (Nat.add (lan F l s) (2048 * laneOnes l.length)) (lan G l s) =
      lan (fun s => F s + 2048 - G s) l s := by
    rw [Nat.add_eq, ← lan_const 2048 l s, ← lan_add]
    exact lan_sub fun s' _ => (hG s').le.trans (Nat.le_add_left _ _)
  have h2 (s : ℕ) : F s + 2048 - G s < 4096 := by have := hF s; omega
  have h3 : Nat.land (lan (fun s => F s + 2048 - G s) l s) (2048 * laneOnes l.length) =
      2048 * lan (fun s => if 2048 ≤ F s + 2048 - G s then 1 else 0) l s := by
    rw [← lan_const 2048 l s, lan_land h2 fun _ => by norm_num, ← lan_mul]
    exact lan_congr fun s' _ => (bit_land _ (h2 s')).1
  rw [posP, force_eq, h1, h3]
  have h4 (x : ℕ) : Nat.shiftRight (2048 * x) 11 = x := by
    change (2048 * x) >>> 11 = x
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left x (by norm_num)
  rw [h4, Nat.mul_eq, mul_comm, ← lan_mul, lan_land h2 fun s => by split_ifs <;> norm_num]
  refine lan_congr fun s' _ => ?_
  have h5 := hF s'
  split_ifs with h
  · rw [mul_one, (bit_land _ (h2 s')).2]
    omega
  · rw [mul_zero]
    exact (Nat.and_zero _).trans (by omega)

theorem lan_min (hF : ∀ s, F s < 2048) (hG : ∀ s, G s < 2048) :
    minA (2048 * laneOnes l.length) (lan F l s) (lan G l s) =
      lan (fun s => min (F s) (G s)) l s := by
  rw [minA, lan_pos hF hG]
  exact (lan_sub fun s' _ => Nat.sub_le _ _).trans (lan_congr fun s' _ => by omega)

theorem lan_max (hF : ∀ s, F s < 2048) (hG : ∀ s, G s < 2048) :
    maxA (2048 * laneOnes l.length) (lan F l s) (lan G l s) =
      lan (fun s => max (F s) (G s)) l s := by
  rw [maxA, lan_pos hF hG, Nat.add_eq, ← lan_add]
  exact lan_congr fun s' _ => by omega

/-! ### The counts of a monomial in all lanes -/

/-- The weight of a line in a list, `0` if it does not occur. -/
def wtL (i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: l => if i = e.1 then e.2 else wtL i l

/-- The sum of the weights of the lines of a monomial which are in the set `s`. -/
def cntE (es : List (ℕ × ℕ)) (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: m => (bif Nat.testBit s i then wtL i es else 0) + cntE es s m

noncomputable section

/-- The number which belongs to the place `b`, and `0` if there is none. -/
def getW (W : Digs) (b : Nat) : Nat :=
  Digs.rec (motive := fun _ => Nat) 0 (fun b' x _ ih => cif Nat.beq b b' then x else ih) W

/-- The sum of the numbers of the lines of a monomial. -/
def cntW (W : Digs) (m : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun i _ ih => Nat.add (getW W (Nat.mul 4 i)) ih) m

end

theorem wtL_eq_zero {i : ℕ} : ∀ {es : List (ℕ × ℕ)}, i ∉ es.map Prod.fst → wtL i es = 0
  | [], _ => rfl
  | e :: es, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [wtL, ite_eq_right h.1, wtL_eq_zero h.2]

theorem lan_bit_true {i c : ℕ} : ∀ {l : List ℕ} {s : ℕ}, Nat.testBit s i = true →
    lan (fun s => bif Nat.testBit s i then c else 0) l s = c * laneOnes l.length
  | [], s, h => by simp [lan, h, laneOnes]
  | j :: l, s, h => by
    rw [lan, lan_bit_true h, lan_bit_true (by rw [testBit_lor_pow, h, Bool.true_or]),
      List.length_cons, laneOnes]
    ring

theorem lan_bit_false {i c : ℕ} (h : Nat.testBit s i = false) (hi : i ∉ l) :
    lan (fun s => bif Nat.testBit s i then c else 0) l s = 0 := by
  refine (lan_congr (G := fun _ => 0) fun s' hs => ?_).trans ((lan_const 0 l s).trans (zero_mul _))
  cases h1 : Nat.testBit s' i
  · rfl
  · rcases (hs i).2 h1 with h2 | h2
    · rw [h] at h2; exact absurd h2 Bool.false_ne_true
    · exact absurd h2 hi

/-- **The number of a line** has its weight in the lanes of the sets which contain it. -/
theorem getW_laneDigs {i : ℕ} : ∀ {es : List (ℕ × ℕ)} (c : ℕ) {s : ℕ}, (es.map Prod.fst).Nodup →
    Nat.testBit s i = false → getW (laneDigs es c) (Nat.mul 4 i) =
      c * lan (fun s => bif Nat.testBit s i then wtL i es else 0) (es.map Prod.fst) s
  | [], c, s, _, h => by
    change 0 = _
    simp [lan, h]
  | e :: es, c, s, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    change (cif Nat.beq (4 * i) (4 * e.1) then _ else getW (laneDigs es _) (Nat.mul 4 i)) = _
    rw [rec_eq, List.map_cons, lan]
    by_cases h1 : i = e.1
    · subst h1
      rw [ite_eq_left (beq_of_eq rfl)]
      simp only [wtL, ite_true]
      rw [lan_bit_false h hn.1,
        lan_bit_true (by rw [testBit_lor_pow, decide_eq_true rfl, Bool.or_true]), List.length_map]
      ring
    · rw [ite_eq_right fun h2 => h1 (by have := Nat.eq_of_beq_eq_true h2; omega)]
      simp only [wtL, ite_eq_right h1]
      have h2 : Nat.testBit (Nat.lor s (2 ^ e.1)) i = false := by
        rw [testBit_lor_pow, h, Bool.false_or]
        exact decide_eq_false fun h3 => h1 h3.symm
      have h3 := getW_laneDigs 1 hn.2 h
      have h4 := getW_laneDigs 1 hn.2 h2
      rw [one_mul] at h3 h4
      rw [← h3, ← h4, getW_laneDigs _ hn.2 h, ← h3, List.length_map]
      ring

/-- **The counts of a monomial** for all sets of lines. -/
theorem cntW_eq {es : List (ℕ × ℕ)} (hn : (es.map Prod.fst).Nodup) : ∀ m : List ℕ,
    cntW (laneDigs es 1) m = lan (fun s => cntE es s m) (es.map Prod.fst) 0
  | [] => ((lan_const 0 _ 0).trans (zero_mul _)).symm
  | i :: m => by
    change Nat.add (getW _ _) (cntW (laneDigs es 1) m) = _
    rw [getW_laneDigs 1 hn (Nat.zero_testBit i), cntW_eq hn m, one_mul, Nat.add_eq, ← lan_add]
    rfl

/-! ### Lists of monomials -/

noncomputable section

/-- The values of the monomials of a list, joined with `op`. -/
def foldA (op : Nat → Nat → Nat) (W : Digs) (M : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun v => v)
    (fun m _ ih v => force (cntW W m) fun c => force (op v c) fun v => ih v) M

end

theorem foldA_eq {op : ℕ → ℕ → ℕ} {o : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ)}
    (hn : (es.map Prod.fst).Nodup)
    (hop : ∀ F G : ℕ → ℕ, (∀ s, F s < 2048) → (∀ s, G s < 2048) →
      op (lan F (es.map Prod.fst) 0) (lan G (es.map Prod.fst) 0) =
        lan (fun s => o (F s) (G s)) (es.map Prod.fst) 0)
    (ho : ∀ a b, a < 2048 → b < 2048 → o a b < 2048) :
    ∀ {M : List (List ℕ)} {F : ℕ → ℕ}, (∀ s, F s < 2048) → (∀ m ∈ M, ∀ s, cntE es s m < 2048) →
      foldA op (laneDigs es 1) M (lan F (es.map Prod.fst) 0) =
        lan (fun s => M.foldl (fun v m => o v (cntE es s m)) (F s)) (es.map Prod.fst) 0
  | [], _, _, _ => rfl
  | m :: M, F, hF, hM => by
    have hm := hM m List.mem_cons_self
    change (force (cntW (laneDigs es 1) m) fun c => force (op (lan F (es.map Prod.fst) 0) c)
      fun v => foldA op (laneDigs es 1) M v) = _
    rw [force_eq, force_eq, cntW_eq hn, hop F _ hF hm,
      foldA_eq hn hop ho (fun s => ho _ _ (hF s) (hm s))
        fun m hm' => hM m (List.mem_cons_of_mem _ hm')]
    rfl

end QED.DimReg.GaussCert

end
