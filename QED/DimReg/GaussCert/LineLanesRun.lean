/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineLanes

/-!
# The numbers of a pattern, computed fast

`Prob.mkCv` counts, for each set of lines, its lines in each base and in each monomial. Here one
number contains these counts for all bases and monomials, one byte for each. A line which is added
to the set adds a fixed number to it. The largest and the smallest count of a segment are found by
comparing all bytes at once.

* `packB`: the packed counts; `minP`, `maxP`: the smallest and the largest byte of a segment;
* `Acc`, `Segs`, `Chs`, `CvAux`: the data for a pattern, stored as numbers;
* `Prob.runCv`: the program, and `Prob.runCv_eq`: it computes `Prob.mkCv`;
* `Prob.leafRun`, `Prob.CvOk.of_run`: **the test of the numbers of a pattern**.
-/

@[expose] public section

open QED.Algebra.CompactCert (dgt force force_eq rec_eq land_split)
open QED.Algebra.RowCert.ByLabel (Digs)

namespace QED.DimReg.GaussCert

/-! ### Packed counts -/

/-- The values of `f` on a list, in bytes. -/
def packB (f : List ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | b :: l => f b + 256 * packB f l

theorem packB_congr {f g : List ℕ → ℕ} : ∀ {l : List (List ℕ)}, (∀ b ∈ l, f b = g b) →
    packB f l = packB g l
  | [], _ => rfl
  | b :: l, h => by
    rw [packB, packB, h b List.mem_cons_self,
      packB_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem packB_add (f g : List ℕ → ℕ) : ∀ l : List (List ℕ),
    packB (fun b => f b + g b) l = packB f l + packB g l
  | [] => rfl
  | b :: l => by
    rw [packB, packB, packB, packB_add f g l]
    ring

theorem packB_mul (c : ℕ) : ∀ l : List (List ℕ),
    packB (fun _ => c) l = c * packB (fun _ => 1) l
  | [] => rfl
  | b :: l => by
    rw [packB, packB, packB_mul c l]
    ring

theorem packB_append (f : List ℕ → ℕ) : ∀ a b : List (List ℕ),
    packB f (a ++ b) = packB f a + 256 ^ a.length * packB f b
  | [], b => by simp [packB]
  | x :: a, b => by
    rw [List.cons_append, packB, packB, packB_append f a b, List.length_cons, pow_succ]
    ring

theorem packB_lt {f : List ℕ → ℕ} : ∀ {l : List (List ℕ)}, (∀ b ∈ l, f b < 256) →
    packB f l < 256 ^ l.length
  | [], _ => by simp [packB]
  | b :: l, h => by
    have h1 := h b List.mem_cons_self
    have h2 := packB_lt fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [packB, List.length_cons, pow_succ]
    omega

/-- The bytes behind the first ones. -/
theorem packB_shift {f : List ℕ → ℕ} {a b : List (List ℕ)} (h : ∀ x ∈ a, f x < 256) :
    Nat.shiftRight (packB f (a ++ b)) (8 * a.length) = packB f b := by
  have e : (2 : ℕ) ^ (8 * a.length) = 256 ^ a.length := by rw [pow_mul]; norm_num
  change packB f (a ++ b) >>> (8 * a.length) = _
  rw [Nat.shiftRight_eq_div_pow, e, packB_append, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (packB_lt h), zero_add]

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact Nat.beq_refl b

theorem byte_land : ∀ a < 256, (a &&& 128 = 128 ↔ 128 ≤ a) ∧ (a &&& 128 = 0 ↔ a < 128) := by
  decide +kernel

/-- The highest bits of the bytes in a segment, compared with all and with none. -/
theorem packB_land {f : List ℕ → ℕ} (R : ℕ) : ∀ {l : List (List ℕ)}, (∀ b ∈ l, f b < 256) →
    (Nat.land (packB f l + 256 ^ l.length * R) (128 * packB (fun _ => 1) l) =
        128 * packB (fun _ => 1) l ↔ ∀ b ∈ l, 128 ≤ f b) ∧
      (Nat.land (packB f l + 256 ^ l.length * R) (128 * packB (fun _ => 1) l) = 0 ↔
        ∀ b ∈ l, f b < 128)
  | [], _ => by
    have h : Nat.land (packB f [] + 256 ^ ([] : List (List ℕ)).length * R)
        (128 * packB (fun _ => 1) []) = 0 := Nat.and_zero _
    rw [h]
    simp [packB]
  | b :: l, h => by
    have h1 := h b List.mem_cons_self
    obtain ⟨h2, h3⟩ := packB_land (f := f) R fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨h4, h5⟩ := byte_land _ h1
    have e1 : packB f (b :: l) + 256 ^ (b :: l).length * R =
        f b + 2 ^ 8 * (packB f l + 256 ^ l.length * R) := by
      rw [packB, List.length_cons, pow_succ]
      ring
    have e2 : 128 * packB (fun _ => 1) (b :: l) = 128 + 2 ^ 8 * (128 * packB (fun _ => 1) l) := by
      rw [packB]
      ring
    have e3 : Nat.land (f b + 2 ^ 8 * (packB f l + 256 ^ l.length * R))
        (128 + 2 ^ 8 * (128 * packB (fun _ => 1) l)) = (f b &&& 128) +
          2 ^ 8 * Nat.land (packB f l + 256 ^ l.length * R) (128 * packB (fun _ => 1) l) := by
      have h6 := land_split (p := 8) h1 (packB f l + 256 ^ l.length * R)
        (128 + 2 ^ 8 * (128 * packB (fun _ => 1) l))
      have h7 : (128 + 2 ^ 8 * (128 * packB (fun _ => 1) l)) / 2 ^ 8 =
        128 * packB (fun _ => 1) l := by omega
      have h8 : f b &&& (128 + 2 ^ 8 * (128 * packB (fun _ => 1) l)) = f b &&& 128 := by
        rw [Nat.and_comm, land_split (p := 8) (a := 128) (by norm_num),
          show f b / 2 ^ 8 = 0 from Nat.div_eq_of_lt h1,
          Nat.and_zero, mul_zero, add_zero, Nat.and_comm]
      rw [h7, h8] at h6
      exact h6
    have h9 : f b &&& 128 ≤ 128 := Nat.and_le_right
    have h10 : Nat.land (packB f l + 256 ^ l.length * R) (128 * packB (fun _ => 1) l) ≤
      128 * packB (fun _ => 1) l := Nat.and_le_right
    rw [e1, e2, e3, List.forall_mem_cons, List.forall_mem_cons, ← h2, ← h3, ← h4, ← h5]
    constructor <;> constructor <;> intro h11 <;> omega

noncomputable section

/-- The smallest byte of a segment, up to `n + v`: the number `y` has the bytes plus `128 - v`. -/
def minScan (o G n y v : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ v => v) (fun _ ih y v =>
    force (Nat.sub y o) fun y => cif Nat.beq (Nat.land y G) G then
      force (Nat.succ v) fun v => ih y v else v) n y v

/-- The largest byte of a segment, up to `n + v`. -/
def maxScan (o G n y v : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ v => v) (fun _ ih y v =>
    force (Nat.sub y o) fun y => cif Nat.beq (Nat.land y G) 0 then v else
      force (Nat.succ v) fun v => ih y v) n y v

/-- The smallest byte; the segment has the ones `o` and the highest bits `G`. -/
def minP (o G x : Nat) : Nat := force (Nat.add x G) fun y => minScan o G 15 y 0

/-- The largest byte. -/
def maxP (o G x : Nat) : Nat := force (Nat.add x G) fun y => maxScan o G 15 y 0

end

section

variable {f : List ℕ → ℕ} {l : List (List ℕ)} {R : ℕ}

theorem scan_step {v : ℕ} (hv : v < 128) :
    Nat.sub (packB (fun b => f b + (128 - v)) l + 256 ^ l.length * R) (packB (fun _ => 1) l) =
      packB (fun b => f b + (128 - (v + 1))) l + 256 ^ l.length * R := by
  have h : packB (fun b => f b + (128 - v)) l =
      packB (fun b => f b + (128 - (v + 1))) l + packB (fun _ => 1) l := by
    rw [← packB_add]
    exact packB_congr fun b _ => by omega
  rw [h, Nat.sub_eq]
  omega

theorem minScan_eq (hf : ∀ b ∈ l, f b ≤ 100) : ∀ n v : ℕ, v + n ≤ 100 → (∀ b ∈ l, v ≤ f b) →
    (∃ b ∈ l, f b ≤ v + n) →
    minScan (packB (fun _ => 1) l) (128 * packB (fun _ => 1) l) n
      (packB (fun b => f b + (128 - v)) l + 256 ^ l.length * R) v = leastL f l
  | 0, v, _, h1, ⟨b, hb, h2⟩ => by
    obtain ⟨c, hc, h3⟩ := exists_leastL (f := f) (List.ne_nil_of_mem hb)
    have h4 := leastL_le (f := f) hb
    have h5 := h1 c hc
    change v = _
    omega
  | n + 1, v, hn, h1, ⟨b, hb, h2⟩ => by
    change (force (Nat.sub _ _) fun y => cif Nat.beq (Nat.land y _) _ then
      force (Nat.succ v) fun v => minScan _ _ n y v else v) = _
    rw [force_eq, scan_step (by omega), rec_eq, force_eq]
    have h3 := (packB_land (f := fun b => f b + (128 - (v + 1))) R (l := l) fun b hb => by
      have := hf b hb
      omega).1
    split_ifs with h4
    · have h5 := h3.1 (Nat.eq_of_beq_eq_true h4)
      exact minScan_eq hf n (v + 1) (by omega) (fun b hb => by have := h5 b hb; omega)
        ⟨b, hb, by omega⟩
    · have h5 : ¬ ∀ b ∈ l, 128 ≤ f b + (128 - (v + 1)) := fun h6 =>
        h4 (beq_of_eq (h3.2 h6))
      push Not at h5
      obtain ⟨c, hc, h6⟩ := h5
      obtain ⟨d, hd, h7⟩ := exists_leastL (f := f) (List.ne_nil_of_mem hb)
      have h8 := leastL_le (f := f) hc
      have h9 := h1 d hd
      omega

theorem maxL_le {m : ℕ} : ∀ {l : List (List ℕ)}, (∀ b ∈ l, f b ≤ m) → maxL f l ≤ m
  | [], _ => Nat.zero_le _
  | b :: _, h => Nat.max_le.2 ⟨h b List.mem_cons_self,
      maxL_le fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem maxScan_eq (hf : ∀ b ∈ l, f b ≤ 100) : ∀ n v : ℕ, v + n ≤ 100 → v ≤ maxL f l →
    (∀ b ∈ l, f b ≤ v + n) →
    maxScan (packB (fun _ => 1) l) (128 * packB (fun _ => 1) l) n
      (packB (fun b => f b + (128 - v)) l + 256 ^ l.length * R) v = maxL f l
  | 0, v, _, h1, h2 => le_antisymm h1 (maxL_le h2)
  | n + 1, v, hn, h1, h2 => by
    change (force (Nat.sub _ _) fun y => cif Nat.beq (Nat.land y _) 0 then v else
      force (Nat.succ v) fun v => maxScan _ _ n y v) = _
    rw [force_eq, scan_step (by omega), rec_eq, force_eq]
    have h3 := (packB_land (f := fun b => f b + (128 - (v + 1))) R (l := l) fun b hb => by
      have := hf b hb
      omega).2
    split_ifs with h4
    · have h5 := h3.1 (Nat.eq_of_beq_eq_true h4)
      exact le_antisymm h1 (maxL_le fun b hb => by have := h5 b hb; omega)
    · have h5 : ¬ ∀ b ∈ l, f b + (128 - (v + 1)) < 128 := fun h6 =>
        h4 (beq_of_eq (h3.2 h6))
      push Not at h5
      obtain ⟨c, hc, h6⟩ := h5
      have h8 := le_maxL (f := f) hc
      exact maxScan_eq hf n (v + 1) (by omega) (by omega) fun b hb => by
        have := h2 b hb
        omega

theorem add_guard : packB f l + 256 ^ l.length * R + 128 * packB (fun _ => 1) l =
    packB (fun b => f b + (128 - 0)) l + 256 ^ l.length * R := by
  rw [packB_add, show packB (fun _ => 128 - 0) l = _ from packB_mul 128 l]
  ring

theorem minP_eq (h0 : l ≠ []) (hf : ∀ b ∈ l, f b ≤ 15) :
    minP (packB (fun _ => 1) l) (128 * packB (fun _ => 1) l)
      (packB f l + 256 ^ l.length * R) = leastL f l := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l h0
  rw [minP, force_eq, Nat.add_eq, add_guard]
  exact minScan_eq (fun b hb => (hf b hb).trans (by norm_num)) 15 0 (by norm_num)
    (fun _ _ => Nat.zero_le _) ⟨b, hb, by rw [zero_add]; exact hf b hb⟩

theorem maxP_eq (hf : ∀ b ∈ l, f b ≤ 15) :
    maxP (packB (fun _ => 1) l) (128 * packB (fun _ => 1) l)
      (packB f l + 256 ^ l.length * R) = maxL f l := by
  rw [maxP, force_eq, Nat.add_eq, add_guard]
  exact maxScan_eq (fun b hb => (hf b hb).trans (by norm_num)) 15 0 (by norm_num)
    (Nat.zero_le _) fun b hb => by rw [zero_add]; exact hf b hb

end

/-- Counts for two sets without a common line. -/
theorem cntM_lor {s t : ℕ} (h : ∀ i, Nat.testBit s i = true → Nat.testBit t i = false) :
    ∀ b : List ℕ, cntM (Nat.lor s t) b = cntM s b + cntM t b
  | [] => rfl
  | i :: b => by
    have h1 : Nat.testBit (Nat.lor s t) i = (Nat.testBit s i || Nat.testBit t i) :=
      Nat.testBit_or _ _ _
    have h2 := h i
    rw [cntM, cntM, cntM, h1, cntM_lor h b]
    cases hs : Nat.testBit s i <;> cases ht : Nat.testBit t i
    · rfl
    · exact Nat.add_succ _ _ |>.symm
    · exact (Nat.succ_add _ _).symm
    · rw [h2 hs] at ht
      exact absurd ht Bool.false_ne_true

theorem cntM_le (s : ℕ) : ∀ b : List ℕ, cntM s b ≤ b.length
  | [] => le_rfl
  | i :: b => by
    have h := cntM_le s b
    rw [cntM, List.length_cons]
    cases Nat.testBit s i
    · exact h.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ h

/-! ### The program -/

/-- For each line the factor of its lanes, its weight, and the numbers which it adds. -/
inductive Acc where
  /-- No line. -/
  | nil
  /-- A line. -/
  | cons (K w x y : Nat) (r : Acc)

/-- For each factor the place of its monomials in the packed counts, the ones, the highest bits. -/
inductive Segs where
  /-- No factor. -/
  | nil
  /-- A factor. -/
  | cons (p o G : Nat) (r : Segs)

/-- For each choice the number of its factors, and the factors. -/
inductive Chs where
  /-- No choice. -/
  | nil
  /-- A choice. -/
  | cons (j : Nat) (s : Segs) (r : Chs)

/-- The data for the program. -/
structure CvAux where
  /-- The lines of the lower and of the upper inequalities. -/
  low : Acc
  up : Acc
  /-- The ones and the highest bits for the bases. -/
  o : Nat
  G : Nat
  /-- The choices. -/
  chs : Chs

noncomputable section

/-- The smaller of two numbers. -/
def minN (a b : Nat) : Nat := force a fun a => force b fun b => cif Nat.ble a b then a else b

theorem minN_eq (a b : ℕ) : minN a b = Nat.min a b := by
  rw [minN, force_eq, force_eq, rec_eq]
  split_ifs with h
  · exact (Nat.min_eq_left (Nat.le_of_ble_eq_true h)).symm
  · exact (Nat.min_eq_right (Nat.le_of_not_le fun h1 => h (Nat.ble_eq_true_of_le h1))).symm

/-- The lanes, with the packed counts in the accumulators. -/
def laneRun (g : Nat → Nat → Nat → Nat) (l : Acc) : Nat → Nat → Nat → Nat :=
  Acc.rec (motive := fun _ => Nat → Nat → Nat → Nat) g (fun K w x y _ ih q X Y =>
    Nat.add (ih q X Y) (Nat.mul K (force (Nat.add q w) fun q => force (Nat.add X x) fun X =>
      force (Nat.add Y y) fun Y => ih q X Y))) l

/-- The sum of the smallest counts of the factors. -/
def segMin (X : Nat) (s : Segs) : Nat :=
  Segs.rec (motive := fun _ => Nat) 0 (fun p o G _ ih =>
    Nat.add (force (Nat.shiftRight X p) fun x => minP o G x) ih) s

/-- The sum of the largest counts of the factors. -/
def segMax (X : Nat) (s : Segs) : Nat :=
  Segs.rec (motive := fun _ => Nat) 0 (fun p o G _ ih =>
    Nat.add (force (Nat.shiftRight X p) fun x => maxP o G x) ih) s

/-- The constant of a lower inequality, from the packed counts. -/
def runLow (o G : Nat) (c : Chs) (q X : Nat) : Nat :=
  cif Nat.beq q 0 then 2048 else force (minP o G X) fun b =>
    Chs.rec (motive := fun _ => Nat) 2048 (fun j s _ ih => minN (Nat.sub
      (Nat.add (Nat.add 2047 (segMin X s)) q) (Nat.mul (Nat.add 2 j) b)) ih) c

/-- The constant of an upper inequality, from the packed counts. -/
def runUp (o G : Nat) (c : Chs) (q X Y : Nat) : Nat :=
  cif Nat.beq q 0 then 2048 else force (maxP o G X) fun b => force (Nat.add X Y) fun Z =>
    Chs.rec (motive := fun _ => Nat) 2048 (fun j s _ ih => minN (Nat.sub
      (Nat.add 2047 (Nat.mul (Nat.mul 2 (Nat.add 2 j)) b)) (Nat.add q (segMax Z s))) ih) c

/-- The factor of the excess, from the packed counts. -/
def runExc (o G X Y : Nat) : Nat :=
  minN 8 (Nat.sub (Nat.mul 2 (maxP o G X)) (force (Nat.add X Y) fun Z => maxP o G Z))

/-- The equality of the data for lines. -/
def accEq (a : Acc) : Acc → Bool :=
  Acc.rec (motive := fun _ => Acc → Bool)
    (fun b => Acc.rec (motive := fun _ => Bool) true (fun _ _ _ _ _ _ => false) b)
    (fun K w x y _ ih a' => Acc.rec (motive := fun _ => Bool) false (fun K' w' x' y' r _ =>
      Nat.beq K K' && Nat.beq w w' && Nat.beq x x' && Nat.beq y y' && ih r) a') a

/-- The equality of the data for factors. -/
def segsEq (a : Segs) : Segs → Bool :=
  Segs.rec (motive := fun _ => Segs → Bool)
    (fun b => Segs.rec (motive := fun _ => Bool) true (fun _ _ _ _ _ => false) b)
    (fun p o G _ ih a' => Segs.rec (motive := fun _ => Bool) false (fun p' o' G' r _ =>
      Nat.beq p p' && Nat.beq o o' && Nat.beq G G' && ih r) a') a

/-- The equality of the data for choices. -/
def chsEq (a : Chs) : Chs → Bool :=
  Chs.rec (motive := fun _ => Chs → Bool)
    (fun b => Chs.rec (motive := fun _ => Bool) true (fun _ _ _ _ => false) b)
    (fun j s _ ih a' => Chs.rec (motive := fun _ => Bool) false (fun j' s' r _ =>
      Nat.beq j j' && segsEq s s' && ih r) a') a

end

theorem accEq_eq : ∀ {a b : Acc}, accEq a b = true → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => absurd h Bool.false_ne_true
  | .cons .., .nil, h => absurd h Bool.false_ne_true
  | .cons K w x y r, .cons K' w' x' y' r', h => by
    have h' : (Nat.beq K K' && Nat.beq w w' && Nat.beq x x' && Nat.beq y y' && accEq r r') =
      true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, accEq_eq h5]

theorem segsEq_eq : ∀ {a b : Segs}, segsEq a b = true → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => absurd h Bool.false_ne_true
  | .cons .., .nil, h => absurd h Bool.false_ne_true
  | .cons p o G r, .cons p' o' G' r', h => by
    have h' : (Nat.beq p p' && Nat.beq o o' && Nat.beq G G' && segsEq r r') = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      segsEq_eq h4]

theorem chsEq_eq : ∀ {a b : Chs}, chsEq a b = true → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => absurd h Bool.false_ne_true
  | .cons .., .nil, h => absurd h Bool.false_ne_true
  | .cons j s r, .cons j' s' r', h => by
    have h' : (Nat.beq j j' && segsEq s s' && chsEq r r') = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    rw [Nat.eq_of_beq_eq_true h1, segsEq_eq h2, chsEq_eq h3]

/-! ### The data of a pattern -/

/-- The data for the lines; `all` are the bases and all monomials. -/
def accOf (Q ph : ℕ) (all : List (List ℕ)) : List (ℕ × ℕ) → Acc
  | [] => .nil
  | i :: l => .cons (2 ^ (12 * 2 ^ l.length)) (Q * i.2) (packB (cntM (2 ^ i.1)) all)
      (packB (cntM (Nat.land (2 ^ i.1) ph)) all) (accOf Q ph all l)

/-- The data for the factors, with `n` lists before them. -/
def segsOf (n : ℕ) : List (List (List ℕ)) → Segs
  | [] => .nil
  | M :: l => .cons (8 * n) (packB (fun _ => 1) M) (128 * packB (fun _ => 1) M)
      (segsOf (n + M.length) l)

/-- The data for the choices, with `n` lists before them. -/
def chsOf (n : ℕ) : List (ℕ × ℕ × List (List (List ℕ))) → Chs
  | [] => .nil
  | c :: l => .cons c.1 (segsOf n c.2.2) (chsOf (n + c.2.2.flatten.length) l)

/-- The bases and all monomials. -/
def allL (cs : List (List ℕ)) (chs : List (ℕ × ℕ × List (List (List ℕ)))) : List (List ℕ) :=
  cs ++ chs.flatMap fun c => c.2.2.flatten

/-- The data of a pattern. -/
def mkAux (ph : ℕ) (cs : List (List ℕ)) (chs : List (ℕ × ℕ × List (List (List ℕ))))
    (l us : List (ℕ × ℕ)) : CvAux :=
  { low := accOf 1 ph (allL cs chs) l, up := accOf 8 ph (allL cs chs) us
    o := packB (fun _ => 1) cs, G := 128 * packB (fun _ => 1) cs, chs := chsOf cs.length chs }

noncomputable section

/-- The equality of the data. -/
def CvAux.eq (a b : CvAux) : Bool :=
  accEq a.low b.low && accEq a.up b.up && Nat.beq a.o b.o && Nat.beq a.G b.G && chsEq a.chs b.chs

/-- **The numbers of a base label**, computed with the data `a`. -/
def Prob.runCv (P : Prob) (N : ℕ) (a : CvAux) (κ : ℕ) : CvLeaf :=
  let k := κ / 16 ^ N
  let ls := P.posL N κ
  let chs := P.choices k ls (numsL N κ)
  let l := ls.map fun i => (i, 1)
  let us := P.upL N κ
  { base := κ, m := (ls.map fun i => 7 * 16 ^ i).sum, n := ls.length
    v := (chs.map fun c => c.2.1).foldr Nat.max 0
    cl := laneRun (fun q X _ => runLow a.o a.G a.chs q X) a.low 0 0 0
    gl := 2048 * laneOnes l.length, low := laneDigs l 1
    cu := laneRun (runUp a.o a.G a.chs) a.up 0 0 0
    d := laneRun (fun _ X Y => runExc a.o a.G X Y) a.up 0 0 0
    gu := 2048 * laneOnes us.length, up := laneDigs us 1 }

/-- The data `a` belongs to the base label, and the program can be used. -/
def Prob.auxOk (P : Prob) (N : ℕ) (bs : ℕ → List (List ℕ)) (a : CvAux) (κ : ℕ) : Bool :=
  let ls := P.posL N κ
  let cs := posBases N bs κ
  let chs := P.choices (κ / 16 ^ N) ls (numsL N κ)
  let us := P.upL N κ
  (mkAux ((P.sec (κ / 16 ^ N)).phot P.L) cs chs (ls.map fun i => (i, 1)) us).eq a &&
    (allL cs chs).all (fun b => Nat.ble b.length 7) && decide (us.map Prod.fst).Nodup &&
      us.all fun e => Nat.blt 0 e.2

/-- **The test of the numbers of a pattern.** -/
def Prob.leafRun (P : Prob) (N : ℕ) (bs : ℕ → List (List ℕ)) (a : CvAux) (l : CvLeaf) : Bool :=
  P.baseOk N bs l.base l.m && P.auxOk N bs a l.base && (P.runCv N a l.base).eq l

end

/-! ### Correctness -/

section

variable {ph : ℕ} {all : List (List ℕ)}

theorem laneRun_eq {g : ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℕ → ℕ} {Q : ℕ} (hQ : 0 < Q)
    (h : ∀ s q, (q = 0 ↔ s = 0) →
      g q (packB (cntM s) all) (packB (cntM (Nat.land s ph)) all) = f s q) :
    ∀ (l : List (ℕ × ℕ)) (s q : ℕ), (l.map Prod.fst).Nodup → (∀ e ∈ l, 0 < e.2) →
      (∀ e ∈ l, Nat.testBit s e.1 = false) → (q = 0 ↔ s = 0) →
        laneRun g (accOf Q ph all l) q (packB (cntM s) all) (packB (cntM (Nat.land s ph)) all) =
          lanes f Q l s q
  | [], s, q, _, _, _, hq => h s q hq
  | e :: l, s, q, hn, hw, hs, hq => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hw' := fun e he => hw e (List.mem_cons_of_mem _ he)
    have hs' := fun e he => hs e (List.mem_cons_of_mem _ he)
    have h1 : ∀ i, Nat.testBit s i = true → Nat.testBit (2 ^ e.1) i = false := fun i hi => by
      rw [Nat.testBit_two_pow]
      refine decide_eq_false fun h2 => ?_
      rw [← h2, hs e List.mem_cons_self] at hi
      exact Bool.false_ne_true hi
    have h2 : packB (cntM s) all + packB (cntM (2 ^ e.1)) all =
        packB (cntM (Nat.lor s (2 ^ e.1))) all := by
      rw [← packB_add]
      exact packB_congr fun b _ => (cntM_lor h1 b).symm
    have h3 : packB (cntM (Nat.land s ph)) all + packB (cntM (Nat.land (2 ^ e.1) ph)) all =
        packB (cntM (Nat.land (Nat.lor s (2 ^ e.1)) ph)) all := by
      rw [← packB_add]
      refine packB_congr fun b _ => ?_
      have h4 : Nat.land (Nat.lor s (2 ^ e.1)) ph =
          Nat.lor (Nat.land s ph) (Nat.land (2 ^ e.1) ph) := Nat.and_or_distrib_right _ _ _
      rw [h4]
      refine (cntM_lor (fun i hi => ?_) b).symm
      have h5 : Nat.testBit (Nat.land s ph) i = (Nat.testBit s i && Nat.testBit ph i) :=
        Nat.testBit_and _ _ _
      have h6 : Nat.testBit (Nat.land (2 ^ e.1) ph) i =
        (Nat.testBit (2 ^ e.1) i && Nat.testBit ph i) := Nat.testBit_and _ _ _
      rw [h5, Bool.and_eq_true] at hi
      rw [h6, h1 i hi.1, Bool.false_and]
    have h7 : Nat.lor s (2 ^ e.1) ≠ 0 := fun h8 => by
      have h9 : Nat.testBit (Nat.lor s (2 ^ e.1)) e.1 = true := by
        change Nat.testBit (s ||| 2 ^ e.1) e.1 = true
        rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
      rw [h8, Nat.zero_testBit] at h9
      exact Bool.false_ne_true h9
    have h10 := Nat.mul_pos hQ (hw e List.mem_cons_self)
    change Nat.add (laneRun g (accOf Q ph all l) q _ _) (Nat.mul _ (force (Nat.add q (Q * e.2))
      fun q => force (Nat.add (packB (cntM s) all) _) fun X =>
        force (Nat.add (packB (cntM (Nat.land s ph)) all) _) fun Y =>
          laneRun g (accOf Q ph all l) q X Y)) = _
    rw [force_eq, force_eq, force_eq, Nat.add_eq, Nat.add_eq, Nat.add_eq, Nat.add_eq, h2, h3,
      laneRun_eq hQ h l s q hn.2 hw' hs' hq,
      laneRun_eq hQ h l _ _ hn.2 hw' (fun e' he' => by
        change Nat.testBit (s ||| 2 ^ e.1) e'.1 = false
        rw [Nat.testBit_or, hs' e' he', Bool.false_or, Nat.testBit_two_pow]
        exact decide_eq_false fun h8 => hn.1 (h8 ▸ List.mem_map_of_mem he'))
        (iff_of_false (by omega) h7)]
    rfl

variable {f : List ℕ → ℕ}

theorem segMin_eq (hf : ∀ b, b ∈ all → f b ≤ 15) : ∀ (Ms : List (List (List ℕ)))
    (a c : List (List ℕ)), all = a ++ Ms.flatten ++ c → (∀ M ∈ Ms, M ≠ []) →
      segMin (packB f all) (segsOf a.length Ms) = sumL (leastL f) Ms
  | [], _, _, _, _ => rfl
  | M :: Ms, a, c, he, hM => by
    have e1 : all = a ++ (M ++ (Ms.flatten ++ c)) := by
      rw [he, List.flatten_cons]
      simp only [List.append_assoc]
    have h1 := segMin_eq hf Ms (a ++ M) c (by rw [e1]; simp only [List.append_assoc])
      fun M hM' => hM M (List.mem_cons_of_mem _ hM')
    rw [List.length_append] at h1
    change Nat.add (force (Nat.shiftRight (packB f all) (8 * a.length)) fun x => minP _ _ x)
      (segMin (packB f all) (segsOf (a.length + M.length) Ms)) = leastL f M + sumL (leastL f) Ms
    rw [force_eq, h1, Nat.add_eq]
    congr 1
    conv_lhs => rw [e1]
    rw [packB_shift fun b hb => (hf b (by rw [e1]; exact List.mem_append_left _ hb)).trans_lt
      (by norm_num), packB_append]
    exact minP_eq (hM M List.mem_cons_self) fun b hb =>
      hf b (by rw [e1]; exact List.mem_append_right _ (List.mem_append_left _ hb))

theorem segMax_eq (hf : ∀ b, b ∈ all → f b ≤ 15) : ∀ (Ms : List (List (List ℕ)))
    (a c : List (List ℕ)), all = a ++ Ms.flatten ++ c →
      segMax (packB f all) (segsOf a.length Ms) = sumL (maxL f) Ms
  | [], _, _, _ => rfl
  | M :: Ms, a, c, he => by
    have e1 : all = a ++ (M ++ (Ms.flatten ++ c)) := by
      rw [he, List.flatten_cons]
      simp only [List.append_assoc]
    have h1 := segMax_eq hf Ms (a ++ M) c (by rw [e1]; simp only [List.append_assoc])
    rw [List.length_append] at h1
    change Nat.add (force (Nat.shiftRight (packB f all) (8 * a.length)) fun x => maxP _ _ x)
      (segMax (packB f all) (segsOf (a.length + M.length) Ms)) = maxL f M + sumL (maxL f) Ms
    rw [force_eq, h1, Nat.add_eq]
    congr 1
    conv_lhs => rw [e1]
    rw [packB_shift fun b hb => (hf b (by rw [e1]; exact List.mem_append_left _ hb)).trans_lt
      (by norm_num), packB_append]
    exact maxP_eq fun b hb =>
      hf b (by rw [e1]; exact List.mem_append_right _ (List.mem_append_left _ hb))

/-- The smallest value over the choices, computed with the places of the factors. -/
theorem chs_eq {F : ℕ → Segs → ℕ} {G : ℕ × ℕ × List (List (List ℕ)) → ℕ} :
    ∀ (chs : List (ℕ × ℕ × List (List (List ℕ)))) (a : List (List ℕ)),
      all = a ++ (chs.flatMap fun c => c.2.2.flatten) →
      (∀ c ∈ chs, ∀ a b, all = a ++ c.2.2.flatten ++ b → F c.1 (segsOf a.length c.2.2) = G c) →
      Chs.rec (motive := fun _ => Nat) 2048 (fun j s _ ih => minN (F j s) ih)
        (chsOf a.length chs) = least2048 G chs
  | [], _, _, _ => rfl
  | c :: chs, a, he, h => by
    rw [List.flatMap_cons, ← List.append_assoc] at he
    have h1 := chs_eq chs (a ++ c.2.2.flatten) he fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [List.length_append] at h1
    change minN (F c.1 (segsOf a.length c.2.2)) (Chs.rec (motive := fun _ => Nat) 2048
      (fun j s _ ih => minN (F j s) ih) (chsOf (a.length + c.2.2.flatten.length) chs)) = _
    rw [h1, minN_eq, h c List.mem_cons_self a _ he]
    rfl

end

section

variable {ph s q : ℕ} {cs : List (List ℕ)} {chs : List (ℕ × ℕ × List (List (List ℕ)))}

theorem runLow_eq (h7 : ∀ b ∈ allL cs chs, b.length ≤ 7) (hcs : cs ≠ [])
    (hne : ∀ c ∈ chs, ∀ M ∈ c.2.2, M ≠ []) (hq : q = 0 ↔ s = 0) :
    runLow (packB (fun _ => 1) cs) (128 * packB (fun _ => 1) cs) (chsOf cs.length chs) q
      (packB (cntM s) (allL cs chs)) = laneLow cs chs s q := by
  have hf : ∀ b ∈ allL cs chs, cntM s b ≤ 15 := fun b hb =>
    ((cntM_le s b).trans (h7 b hb)).trans (by norm_num)
  rw [runLow, laneLow, rec_eq, force_eq]
  by_cases hs : s = 0
  · rw [ite_eq_left (beq_of_eq (hq.2 hs)), hs]
    rfl
  · have h1 : Nat.beq s 0 = false := Bool.eq_false_iff.2 fun h => hs (Nat.eq_of_beq_eq_true h)
    rw [ite_eq_right fun h => hs (hq.1 (Nat.eq_of_beq_eq_true h)), h1, Bool.cond_false]
    refine chs_eq (all := allL cs chs) (F := fun j t => Nat.sub (Nat.add (Nat.add 2047
      (segMin _ t)) q) (Nat.mul (Nat.add 2 j) _)) chs cs rfl fun c hc a b he => ?_
    have h2 : minP (packB (fun _ => 1) cs) (128 * packB (fun _ => 1) cs)
        (packB (cntM s) (allL cs chs)) = leastL (cntM s) cs := by
      rw [allL, packB_append]
      exact minP_eq hcs fun b hb => hf b (List.mem_append_left _ hb)
    change Nat.sub (Nat.add (Nat.add 2047 (segMin _ (segsOf a.length c.2.2))) q) _ = _
    rw [segMin_eq hf c.2.2 a b he (hne c hc), h2]
    rfl

theorem maxP_bases {f : List ℕ → ℕ} (hf : ∀ b ∈ allL cs chs, f b ≤ 15) :
    maxP (packB (fun _ => 1) cs) (128 * packB (fun _ => 1) cs) (packB f (allL cs chs)) =
      maxL f cs := by
  rw [allL, packB_append]
  exact maxP_eq fun b hb => hf b (List.mem_append_left _ hb)

theorem runUp_eq (h7 : ∀ b ∈ allL cs chs, b.length ≤ 7) (hq : q = 0 ↔ s = 0) :
    runUp (packB (fun _ => 1) cs) (128 * packB (fun _ => 1) cs) (chsOf cs.length chs) q
      (packB (cntM s) (allL cs chs)) (packB (cntM (Nat.land s ph)) (allL cs chs)) =
        laneUp ph cs chs s q := by
  have hf : ∀ b ∈ allL cs chs, cntM s b ≤ 15 := fun b hb =>
    ((cntM_le s b).trans (h7 b hb)).trans (by norm_num)
  have hg : ∀ b ∈ allL cs chs, cntM s b + cntM (Nat.land s ph) b ≤ 15 := fun b hb => by
    have h1 := cntM_le s b
    have h2 := cntM_le (Nat.land s ph) b
    have h3 := h7 b hb
    omega
  rw [runUp, laneUp, rec_eq, force_eq, force_eq, Nat.add_eq, ← packB_add]
  by_cases hs : s = 0
  · rw [ite_eq_left (beq_of_eq (hq.2 hs)), hs]
    rfl
  · have h1 : Nat.beq s 0 = false := Bool.eq_false_iff.2 fun h => hs (Nat.eq_of_beq_eq_true h)
    rw [ite_eq_right fun h => hs (hq.1 (Nat.eq_of_beq_eq_true h)), h1, Bool.cond_false]
    refine chs_eq (all := allL cs chs) (F := fun j t => Nat.sub (Nat.add 2047
      (Nat.mul (Nat.mul 2 (Nat.add 2 j)) _)) (Nat.add q (segMax _ t))) chs cs rfl
        fun c hc a b he => ?_
    rw [segMax_eq hg c.2.2 a b he, maxP_bases hf]
    rfl

theorem runExc_eq (h7 : ∀ b ∈ allL cs chs, b.length ≤ 7) :
    runExc (packB (fun _ => 1) cs) (128 * packB (fun _ => 1) cs)
      (packB (cntM s) (allL cs chs)) (packB (cntM (Nat.land s ph)) (allL cs chs)) =
        laneExc ph cs s := by
  have hf : ∀ b ∈ allL cs chs, cntM s b ≤ 15 := fun b hb =>
    ((cntM_le s b).trans (h7 b hb)).trans (by norm_num)
  have hg : ∀ b ∈ allL cs chs, cntM s b + cntM (Nat.land s ph) b ≤ 15 := fun b hb => by
    have h1 := cntM_le s b
    have h2 := cntM_le (Nat.land s ph) b
    have h3 := h7 b hb
    omega
  rw [runExc, minN_eq, force_eq, Nat.add_eq, ← packB_add, maxP_bases hf, maxP_bases hg]
  rfl

end

variable {P : Prob} {N : ℕ} {bs : ℕ → List (List ℕ)} {κ : ℕ} {a : CvAux} {l : CvLeaf}

theorem CvAux.eq_of_eq {a b : CvAux} (h : a.eq b = true) : a = b := by
  simp only [CvAux.eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  cases a
  cases b
  simp only [CvAux.mk.injEq]
  exact ⟨accEq_eq h1, accEq_eq h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
    chsEq_eq h5⟩

/-- **The program computes the numbers of the base label.** -/
theorem Prob.runCv_eq (hcs : posBases N bs κ ≠ []) (h : P.auxOk N bs a κ = true) :
    P.runCv N a κ = P.mkCv N bs κ := by
  simp only [Prob.auxOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := (CvAux.eq_of_eq h1).symm
  subst h1
  have h2 := fun b hb => Nat.le_of_ble_eq_true (h2 b hb)
  have h4 := fun b hb => Nat.le_of_ble_eq_true (h4 b hb)
  have h5 : ∀ c ∈ P.choices (κ / 16 ^ N) (P.posL N κ) (numsL N κ), ∀ M ∈ c.2.2, M ≠ [] := by
    intro c hc M hM h6
    have h7 := (List.mem_filter.1 hc).2
    rw [Bool.not_eq_true', List.any_eq_false] at h7
    exact h7 M hM (by rw [h6]; rfl)
  have h6 : ((P.posL N κ).map fun i => ((i, 1) : ℕ × ℕ)).map Prod.fst = P.posL N κ := by
    rw [List.map_map]
    exact List.map_id _
  have h7 : (P.posL N κ).Nodup := List.nodup_range.filter _
  have h0 (all : List (List ℕ)) : packB (cntM 0) all = 0 := by
    have h8 : ∀ b, cntM 0 b = 0 := fun b => by
      induction b with
      | nil => rfl
      | cons i b ih => rw [cntM, Nat.zero_testBit, Bool.cond_false, ih]
    rw [packB_congr (g := fun _ => 0) fun b _ => h8 b, packB_mul, zero_mul]
  have h9 (ph : ℕ) : Nat.land 0 ph = 0 := Nat.zero_and _
  have hz : ∀ e : ℕ × ℕ, Nat.testBit 0 e.1 = false := fun e => Nat.zero_testBit _
  have r1 := laneRun_eq (ph := (P.sec (κ / 16 ^ N)).phot P.L) (Q := 1) one_pos
    (g := fun q X _ => runLow _ _ _ q X) (fun s q hq => runLow_eq h2 hcs h5 hq)
    ((P.posL N κ).map fun i => (i, 1)) 0 0 (by rw [h6]; exact h7)
    (fun e he => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; exact one_pos)
    (fun e _ => hz e) Iff.rfl
  have r2 := laneRun_eq (ph := (P.sec (κ / 16 ^ N)).phot P.L) (Q := 8) (by norm_num)
    (fun s q hq => runUp_eq h2 hq) (P.upL N κ) 0 0 h3 h4 (fun e _ => hz e) Iff.rfl
  have r3 := laneRun_eq (ph := (P.sec (κ / 16 ^ N)).phot P.L) (Q := 8) (by norm_num)
    (g := fun _ X Y => runExc _ _ X Y) (fun s q hq => runExc_eq h2) (P.upL N κ) 0 0 h3 h4
    (fun e _ => hz e) Iff.rfl
  rw [h9, h0] at r1 r2 r3
  simp only [Prob.runCv, Prob.mkCv, CvLeaf.mk.injEq, true_and, and_true]
  exact ⟨r1, r2, r3⟩

/-- **The test of the numbers of a pattern is correct.** -/
theorem Prob.CvOk.of_run (h : P.leafRun N bs a l = true) : P.CvOk N bs l := by
  rw [Prob.leafRun, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, ?_⟩
  rw [← Prob.runCv_eq (fun h4 => ?_) h2]
  · exact h3
  · simp only [Prob.baseOk, Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h5 := h1.1.1.1.2
    rw [h4] at h5
    exact absurd h5 (by decide)

end QED.DimReg.GaussCert

end
