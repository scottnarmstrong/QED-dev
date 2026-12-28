/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelCore
public import QED.DimReg.GaussCert.LineConv

/-!
# The check of convergence for many labels with the same lines

`Prob.packConv` goes through all sets of lines for each label. For labels with the same lines and
the same numerators the conditions are linear inequalities in the powers. One number contains the
constants of all inequalities, in lanes of 12 bits, one lane for each set of lines. For a label the
number for each line is multiplied by the power of the line, and all inequalities are read off
from one bit in each lane.

The base label has the power one on each line. A label is the base label plus a number `x`, whose
digits are the powers minus one, at most `7`.

* `lanes`, `lanes_spec`: a function of the sets of lines, packed in lanes, and what the bits say;
* `CvLeaf`, `CvLeaf.ok`: the numbers for one base label, and **the test of a label**;
* `Prob.mkCv`, `Prob.CvOk`: the numbers which belong to a base label, computed with the program;
* `Prob.CvOk.sound`: **a label which passes the test passes `Prob.packConv`**.
-/

@[expose] public section

open QED.Algebra.CompactCert (dgt force force_eq rec_eq land_split)
open QED.Algebra.RowCert.ByLabel (Digs)

namespace QED.DimReg.GaussCert

/-! ### Lanes -/

/-- The values of `f` for all subsets of the lines, in lanes of 12 bits. The first argument of `f`
is the mask of the subset, the second is `Q` times the sum of its weights. -/
def lanes (f : ℕ → ℕ → ℕ) (Q : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], s, q => f s q
  | i :: l, s, q => lanes f Q l s q +
      2 ^ (12 * 2 ^ l.length) * lanes f Q l (Nat.lor s (2 ^ i.1)) (q + Q * i.2)

/-- The number one in each of `2 ^ n` lanes. -/
def laneOnes : ℕ → ℕ
  | 0 => 1
  | n + 1 => laneOnes n + 2 ^ (12 * 2 ^ n) * laneOnes n

/-- For each line its weight in the lanes of the sets which contain it, times `m`. -/
def laneDigs : List (ℕ × ℕ) → ℕ → Digs
  | [], _ => .nil
  | i :: l, m => .cons (4 * i.1) (m * (i.2 * (2 ^ (12 * 2 ^ l.length) * laneOnes l.length)))
      (laneDigs l (m * (1 + 2 ^ (12 * 2 ^ l.length))))

/-- The sum over the lines of a number `A i` times the weight in the lanes. -/
def laneLin (A : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | i :: l => A i.1 * (i.2 * (2 ^ (12 * 2 ^ l.length) * laneOnes l.length)) +
      (1 + 2 ^ (12 * 2 ^ l.length)) * laneLin A l

theorem lanes_add_mul (f d : ℕ → ℕ → ℕ) (Q c : ℕ) : ∀ (l : List (ℕ × ℕ)) (s q : ℕ),
    lanes (fun s q => f s q + c * d s q) Q l s q = lanes f Q l s q + c * lanes d Q l s q
  | [], _, _ => rfl
  | i :: l, s, q => by
    simp only [lanes, lanes_add_mul f d Q c l]
    ring

theorem lane_two (n : ℕ) : 2 ^ (12 * 2 ^ (n + 1)) = 2 ^ (12 * 2 ^ n) * 2 ^ (12 * 2 ^ n) := by
  rw [← pow_add]
  ring_nf

theorem guard_lt : ∀ n, 2048 * laneOnes n < 2 ^ (12 * 2 ^ n)
  | 0 => by norm_num [laneOnes]
  | n + 1 => by
    have h := guard_lt n
    rw [lane_two, laneOnes]
    nlinarith

/-- **The bits of the lanes.** If the value and the added number are `2048` or more for each set,
`g` holds for each set. The relation `R` connects the weight of `g` with the two numbers. -/
theorem lanes_spec {f : ℕ → ℕ → ℕ} {Q B : ℕ} {A : ℕ → ℕ} {M : ℕ × ℕ → ℕ}
    {R : ℕ → ℕ → ℕ → Prop} {g : ℕ → ℕ → Bool} (hf : ∀ s q, f s q ≤ B)
    (h : ∀ s q r w, R q r w → B + r < 4096 → 2048 ≤ f s q + r → g s w = true) :
    ∀ l : List (ℕ × ℕ), (∀ e ∈ l, ∀ q r w, R q r w → R (q + Q * e.2) (r + A e.1 * e.2) (w + M e)) →
      ∀ s q r w, R q r w → B + r + (l.map fun e => A e.1 * e.2).sum < 4096 →
        lanes f Q l s q + r * laneOnes l.length + laneLin A l < 2 ^ (12 * 2 ^ l.length) ∧
          (Nat.land (lanes f Q l s q + r * laneOnes l.length + laneLin A l)
              (2048 * laneOnes l.length) = 2048 * laneOnes l.length →
            subsOk g (l.map fun e => (e.1, M e)) s w = true)
  | [], _, s, q, r, w, hR, hB => by
    have h1 := hf s q
    simp only [List.map_nil, List.sum_nil, add_zero] at hB
    simp only [lanes, laneOnes, laneLin, List.length_nil, mul_one, add_zero, pow_zero]
    refine ⟨by omega, fun h2 => h s q r w hR hB ?_⟩
    have h3 : 2048 ≤ f s q + r := by
      conv_lhs => rw [← h2]
      exact Nat.and_le_left
    exact h3
  | e :: l, hl, s, q, r, w, hR, hB => by
    simp only [List.map_cons, List.sum_cons] at hB
    have hl' := fun e' he => hl e' (List.mem_cons_of_mem _ he)
    obtain ⟨a1, a2⟩ := lanes_spec hf h l hl' s q r w hR (by omega)
    obtain ⟨b1, b2⟩ := lanes_spec hf h l hl' (Nat.lor s (2 ^ e.1)) (q + Q * e.2)
      (r + A e.1 * e.2) (w + M e) (hl e List.mem_cons_self q r w hR) (by omega)
    set T₁ := lanes f Q l s q + r * laneOnes l.length + laneLin A l
    set T₂ := lanes f Q l (Nat.lor s (2 ^ e.1)) (q + Q * e.2) +
      (r + A e.1 * e.2) * laneOnes l.length + laneLin A l with hT₂
    have hT : lanes f Q (e :: l) s q + r * laneOnes (e :: l).length + laneLin A (e :: l) =
        T₁ + 2 ^ (12 * 2 ^ l.length) * T₂ := by
      simp only [lanes, laneOnes, laneLin, List.length_cons, T₁, hT₂]
      ring
    rw [hT, List.length_cons, lane_two]
    refine ⟨by nlinarith, fun h2 => ?_⟩
    have g1 := guard_lt l.length
    have hG : 2048 * laneOnes (l.length + 1) = 2048 * laneOnes l.length +
        2 ^ (12 * 2 ^ l.length) * (2048 * laneOnes l.length) := by
      rw [laneOnes]
      ring
    set G := 2048 * laneOnes l.length
    set X := 2 ^ (12 * 2 ^ l.length)
    have hX : 0 < X := by positivity
    have e1 : (G + X * G) / X = G := by
      rw [Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt g1, zero_add]
    have e2 : T₁ &&& (G + X * G) = T₁ &&& G := by
      rw [Nat.and_comm, land_split g1 G T₁, Nat.div_eq_of_lt a1, Nat.and_zero, mul_zero,
        add_zero, Nat.and_comm]
    have h3 : (T₁ &&& G) + X * (T₂ &&& G) = G + X * G := by
      have h4 := land_split a1 T₂ (G + X * G)
      rw [e1, e2] at h4
      rw [← h4, ← hG]
      exact h2
    have h5 : T₁ &&& G ≤ G := Nat.and_le_right
    have h6 : T₂ &&& G ≤ G := Nat.and_le_right
    have h7 : T₂ &&& G = G := by
      refine le_antisymm h6 (not_lt.1 fun h8 => ?_)
      nlinarith [Nat.mul_le_mul_left X (Nat.succ_le_of_lt h8)]
    have h8 : T₁ &&& G = G := by
      rw [h7] at h3
      omega
    simp only [List.map_cons, subsOk, Bool.and_eq_true]
    exact ⟨a2 h8, b2 h7⟩

/-! ### The test -/

noncomputable section

/-- The sum over the lines for the lower inequalities, and the sum of the digits. -/
def lowRun (x : Nat) (l : Digs) : Nat → Nat → (Nat → Nat → Bool) → Bool :=
  Digs.rec (motive := fun _ => Nat → Nat → (Nat → Nat → Bool) → Bool) (fun t r k => k t r)
    (fun b c _ ih t r k => force (Nat.mod (Nat.shiftRight x b) 16) fun a =>
      force (Nat.add t (Nat.mul a c)) fun t => force (Nat.add r a) fun r => ih t r k) l

/-- The sum over the lines for the upper inequalities, with the digits `7 - a`. -/
def upRun (x : Nat) (l : Digs) : Nat → (Nat → Bool) → Bool :=
  Digs.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun t k => k t)
    (fun b c _ ih t k =>
      force (Nat.add t (Nat.mul (Nat.sub 7 (Nat.mod (Nat.shiftRight x b) 16)) c)) fun t =>
        ih t k) l

/-- The numbers for the labels with the same lines and numerators as `base`. -/
structure CvLeaf where
  /-- The base label. -/
  base : Nat
  /-- The mask of the digits which can be added. -/
  m : Nat
  /-- The number of the lines. -/
  n : Nat
  /-- The excess is the sum of the powers minus `v`. -/
  v : Nat
  /-- The constants of the lower inequalities, and their guard bits. -/
  cl : Nat
  gl : Nat
  /-- The weights of the lines in the lower inequalities. -/
  low : Digs
  /-- The constants of the upper inequalities, the factors of the excess, and the guard bits. -/
  cu : Nat
  d : Nat
  gu : Nat
  /-- The weights of the lines in the upper inequalities. -/
  up : Digs

/-- **The test of a label.** -/
def CvLeaf.ok (l : CvLeaf) (κ : Nat) : Bool :=
  cif Nat.ble l.base κ then force (Nat.sub κ l.base) fun x =>
    cif Nat.beq (Nat.land x l.m) x then lowRun x l.low l.cl 0 fun t r =>
      cif Nat.beq (Nat.land t l.gl) l.gl then cif Nat.ble r 100 then
        force (Nat.sub (Nat.add r l.n) l.v) fun c =>
          upRun x l.up (Nat.add l.cu (Nat.mul c l.d)) fun t => Nat.beq (Nat.land t l.gu) l.gu
      else false else false
    else false
  else false

/-- The equality of two lists of weights. -/
def digsEq (a : Digs) : Digs → Bool :=
  Digs.rec (motive := fun _ => Digs → Bool)
    (fun b => Digs.rec (motive := fun _ => Bool) true (fun _ _ _ _ => false) b)
    (fun b c _ ih a' => Digs.rec (motive := fun _ => Bool) false
      (fun b' c' r _ => Nat.beq b b' && Nat.beq c c' && ih r) a') a

/-- The equality of the numbers. -/
def CvLeaf.eq (a b : CvLeaf) : Bool :=
  Nat.beq a.base b.base && Nat.beq a.m b.m && Nat.beq a.n b.n && Nat.beq a.v b.v &&
    Nat.beq a.cl b.cl && Nat.beq a.gl b.gl && Nat.beq a.cu b.cu && Nat.beq a.d b.d &&
      Nat.beq a.gu b.gu && digsEq a.low b.low && digsEq a.up b.up

end

/-! ### The numbers of a base label -/

/-- The smallest value of `f` on a list, at most `2048`. -/
def least2048 {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 2048
  | a :: l => Nat.min (f a) (least2048 f l)

/-- The choices for which every factor has a monomial: the number of the factors, the number which
is subtracted from the sum of the powers, and the monomials of the factors. -/
def Prob.choices (P : Prob) (k : ℕ) (ls z : List ℕ) : List (ℕ × ℕ × List (List (List ℕ))) :=
  (((groups z).flatMap typesL).map fun ch => (ch.length,
    (2 + ch.length) * (P.L + 1) - Nat.succ (ch.map fun g => degT P.L g.2 - g.1.length).sum,
    ch.map fun g => P.mons k ls g.1 g.2)).filter fun c => !(c.2.2.any fun M => M.isEmpty)

/-- The constant of a lower inequality; it holds if this and the digits of the set are `2048`. -/
def laneLow (cs : List (List ℕ)) (chs : List (ℕ × ℕ × List (List (List ℕ)))) (s q : ℕ) : ℕ :=
  bif Nat.beq s 0 then 2048 else least2048 (fun c =>
    (2047 + sumL (leastL (cntM s)) c.2.2 + q) - (2 + c.1) * leastL (cntM s) cs) chs

/-- The constant of an upper inequality. -/
def laneUp (ph : ℕ) (cs : List (List ℕ)) (chs : List (ℕ × ℕ × List (List (List ℕ)))) (s q : ℕ) :
    ℕ :=
  bif Nat.beq s 0 then 2048 else least2048 (fun c => (2047 + 2 * (2 + c.1) * maxL (cntM s) cs) -
    (q + sumL (maxL fun b => cntM s b + cntM (Nat.land s ph) b) c.2.2)) chs

/-- The factor of the excess in an upper inequality, at most `8`. -/
def laneExc (ph : ℕ) (cs : List (List ℕ)) (s : ℕ) : ℕ :=
  Nat.min 8 (2 * maxL (cntM s) cs - maxL (fun b => cntM s b + cntM (Nat.land s ph) b) cs)

/-- The lines with positive powers. -/
def Prob.posL (P : Prob) (N κ : ℕ) : List ℕ :=
  (List.range (P.sec (κ / 16 ^ N)).N).filter fun i => Nat.blt 0 (dgt κ i - 6)

/-- The bases of the lines with positive powers. -/
def posBases (N : ℕ) (bs : ℕ → List (List ℕ)) (κ : ℕ) : List (List ℕ) :=
  (bs (κ / 16 ^ N)).filter fun b => b.all fun i => Nat.blt 0 (dgt κ i - 6)

/-- The lines of the upper inequalities with their weights. -/
def Prob.upL (P : Prob) (N κ : ℕ) : List (ℕ × ℕ) :=
  (P.posL N κ).filterMap ((P.sec (κ / 16 ^ N)).weight P.L fun _ => 1)

/-- **The numbers of a base label.** The list `bs k` are all bases of the family `k`. -/
def Prob.mkCv (P : Prob) (N : ℕ) (bs : ℕ → List (List ℕ)) (κ : ℕ) : CvLeaf :=
  let k := κ / 16 ^ N
  let ls := P.posL N κ
  let cs := posBases N bs κ
  let chs := P.choices k ls (numsL N κ)
  let l := ls.map fun i => (i, 1)
  let us := P.upL N κ
  let ph := (P.sec k).phot P.L
  { base := κ, m := (ls.map fun i => 7 * 16 ^ i).sum, n := ls.length
    v := (chs.map fun c => c.2.1).foldr Nat.max 0
    cl := lanes (laneLow cs chs) 1 l 0 0, gl := 2048 * laneOnes l.length, low := laneDigs l 1
    cu := lanes (laneUp ph cs chs) 8 us 0 0
    d := lanes (fun s _ => laneExc ph cs s) 8 us 0 0
    gu := 2048 * laneOnes us.length, up := laneDigs us 1 }

/-- The conditions on a base label with the mask `m`: the positive powers are one, there are bases
and at most two numerators, and the sums of the weights are not too large for the lanes. -/
def Prob.baseOk (P : Prob) (N : ℕ) (bs : ℕ → List (List ℕ)) (κ m : ℕ) : Bool :=
  ((List.range N).all fun i => Nat.ble (dgt κ i) 7 &&
      (Nat.blt i (P.sec (κ / 16 ^ N)).N || Nat.ble (dgt κ i) 6) &&
        Nat.beq (dgt m i) (bif Nat.beq (dgt κ i) 7 then 7 else 0)) &&
    Nat.ble (P.sec (κ / 16 ^ N)).N N && Nat.blt m (16 ^ N) && !(posBases N bs κ).isEmpty &&
      Nat.ble (numsL N κ).length 2 &&
        Nat.ble (8 * (P.posL N κ).length + 7 * ((P.upL N κ).map Prod.snd).sum) 1000 &&
          (bs (κ / 16 ^ N)).all fun b => b.all fun i => Nat.blt i N

/-- The numbers are those of a base label. -/
def Prob.CvOk (P : Prob) (N : ℕ) (bs : ℕ → List (List ℕ)) (l : CvLeaf) : Prop :=
  P.baseOk N bs l.base l.m = true ∧ (P.mkCv N bs l.base).eq l = true

/-! ### Soundness -/

theorem lowRun_eq {x : ℕ} {k : ℕ → ℕ → Bool} : ∀ (l : List (ℕ × ℕ)) (m t r : ℕ),
    lowRun x (laneDigs l m) t r k =
      k (t + m * laneLin (dgt x) l) (r + (l.map fun e => dgt x e.1).sum)
  | [], _, _, _ => rfl
  | e :: l, m, t, r => by
    have h1 : Nat.mod (Nat.shiftRight x (4 * e.1)) 16 = dgt x e.1 := by
      rw [← QED.Algebra.CompactCert.digit_eq]; rfl
    change (force (Nat.mod (Nat.shiftRight x (4 * e.1)) 16) fun a =>
      force (Nat.add t (Nat.mul a _)) fun t => force (Nat.add r a) fun r =>
        lowRun x (laneDigs l _) t r k) = _
    rw [force_eq, force_eq, force_eq, h1, lowRun_eq l]
    congr 1
    · simp only [laneLin, Nat.add_eq, Nat.mul_eq]
      ring
    · simp only [Nat.add_eq, List.map_cons, List.sum_cons]
      ring

theorem upRun_eq {x : ℕ} {k : ℕ → Bool} : ∀ (l : List (ℕ × ℕ)) (m t : ℕ),
    upRun x (laneDigs l m) t k = k (t + m * laneLin (fun i => 7 - dgt x i) l)
  | [], _, _ => rfl
  | e :: l, m, t => by
    have h1 : Nat.mod (Nat.shiftRight x (4 * e.1)) 16 = dgt x e.1 := by
      rw [← QED.Algebra.CompactCert.digit_eq]; rfl
    change (force (Nat.add t (Nat.mul (Nat.sub 7 (Nat.mod (Nat.shiftRight x (4 * e.1)) 16)) _))
      fun t => upRun x (laneDigs l _) t k) = _
    rw [force_eq, h1, upRun_eq l]
    congr 1
    simp only [laneLin, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    ring

theorem digsEq_eq : ∀ {a b : Digs}, digsEq a b = true → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _ _, h => absurd h Bool.false_ne_true
  | .cons _ _ _, .nil, h => absurd h Bool.false_ne_true
  | .cons b c r, .cons b' c' r', h => by
    have h' : (Nat.beq b b' && Nat.beq c c' && digsEq r r') = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rw [Nat.eq_of_beq_eq_true h'.1.1, Nat.eq_of_beq_eq_true h'.1.2, digsEq_eq h'.2]

theorem CvLeaf.eq_of_eq {a b : CvLeaf} (h : a.eq b = true) : a = b := by
  simp only [CvLeaf.eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  cases a
  cases b
  simp only [CvLeaf.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
    Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6, digsEq_eq h10,
    Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8, Nat.eq_of_beq_eq_true h9, digsEq_eq h11⟩

/-- Digits are added without a carry if each sum is less than 16. -/
theorem div_add_pow {a b : ℕ} : ∀ i, (∀ j < i, dgt a j + dgt b j < 16) →
    (a + b) / 16 ^ i = a / 16 ^ i + b / 16 ^ i
  | 0, _ => by simp
  | i + 1, h => by
    have h1 := div_add_pow i fun j hj => h j (hj.trans i.lt_succ_self)
    have h2 := h i i.lt_succ_self
    simp only [dgt] at h2
    rw [pow_succ, ← Nat.div_div_eq_div_mul, h1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    omega

theorem dgt_add_eq {a b i : ℕ} (h : ∀ j ≤ i, dgt a j + dgt b j < 16) :
    dgt (a + b) i = dgt a i + dgt b i := by
  have h1 := div_add_pow i fun j hj => h j hj.le
  have h2 := h i le_rfl
  simp only [dgt] at h2 ⊢
  rw [h1]
  omega

theorem dgt_land_eq (a b i : ℕ) : dgt (Nat.land a b) i = Nat.land (dgt a i) (dgt b i) := by
  have e : (16 : ℕ) ^ i = 2 ^ (4 * i) := by rw [pow_mul]; norm_num
  change (a &&& b) / 16 ^ i % 2 ^ 4 = (a / 16 ^ i % 2 ^ 4) &&& (b / 16 ^ i % 2 ^ 4)
  rw [e, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem least2048_le {α : Type} {f : α → ℕ} : ∀ {l : List α}, least2048 f l ≤ 2048
  | [] => le_rfl
  | _ :: _ => (Nat.min_le_right _ _).trans least2048_le

theorem least2048_le_of_mem {α : Type} {f : α → ℕ} : ∀ {l : List α} {a : α}, a ∈ l →
    least2048 f l ≤ f a
  | _ :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (least2048_le_of_mem h)

theorem le_foldr_max : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.foldr Nat.max 0
  | _ :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (le_foldr_max h).trans (Nat.le_max_right _ _)

theorem minL_mem {f : List ℕ → ℕ} : ∀ (l : List (List ℕ)) (m : ℕ),
    minL f m l = m ∨ ∃ b ∈ l, f b = minL f m l
  | [], _ => .inl rfl
  | b :: l, m => by
    rcases minL_mem (f := f) l (Nat.min m (f b)) with h | ⟨c, hc, h⟩
    · rcases Nat.le_total m (f b) with h1 | h1
      · exact .inl (h.trans (Nat.min_eq_left h1))
      · exact .inr ⟨b, List.mem_cons_self, (h.trans (Nat.min_eq_right h1)).symm⟩
    · exact .inr ⟨c, List.mem_cons_of_mem _ hc, h⟩

theorem exists_leastL {f : List ℕ → ℕ} : ∀ {l : List (List ℕ)}, l ≠ [] →
    ∃ b ∈ l, f b = leastL f l
  | [], h => absurd rfl h
  | b :: l, _ => by
    rcases minL_mem (f := f) l (f b) with h | ⟨c, hc, h⟩
    · exact ⟨b, List.mem_cons_self, h.symm⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

section

variable {cs : List (List ℕ)} {chs : List (ℕ × ℕ × List (List (List ℕ)))}
  {c : ℕ × ℕ × List (List (List ℕ))} {ph s q r w : ℕ}

theorem lowOk_of_lane (hcs : cs ≠ []) (hc : c ∈ chs) (hw : w = q + r) (hr : r < 2048)
    (h : 2048 ≤ laneLow cs chs s q + r) : lowOk cs c.2.2 c.1 s w = true := by
  rw [laneLow] at h
  rw [lowOk]
  cases hs : Nat.beq s 0
  · rw [hs, Bool.cond_false] at h
    have h1 := h.trans (Nat.add_le_add_right (least2048_le_of_mem hc) r)
    obtain ⟨b, hb, h2⟩ := exists_leastL (f := cntM s) hcs
    rw [← h2] at h1
    simp only [Bool.false_or, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨b, hb, Nat.ble_eq_true_of_le (by simp only [Nat.succ_eq_add_one]; omega)⟩
  · rfl

theorem upOk_of_lane {e e' : ℕ} (hc : c ∈ chs) (hw : w + r = q) (hr : r + e * 8 < 2048)
    (he : e ≤ e') (h : 2048 ≤ laneUp ph cs chs s q + e * laneExc ph cs s + r) :
    upOk cs c.2.2 ph c.1 e' s w = true := by
  rw [laneUp] at h
  rw [upOk]
  cases hs : Nat.beq s 0
  · rw [hs, Bool.cond_false] at h
    have h0 : laneExc ph cs s ≤ 8 := Nat.min_le_left _ _
    have h0' := Nat.mul_le_mul_left e h0
    have h1 := h.trans (Nat.add_le_add_right (Nat.add_le_add_right (least2048_le_of_mem hc) _) r)
    have h2 := (Nat.mul_le_mul_left e (Nat.min_le_right 8 (2 * maxL (cntM s) cs -
      maxL (fun b => cntM s b + cntM (Nat.land s ph) b) cs))).trans (Nat.mul_le_mul_right _ he)
    change e * laneExc ph cs s ≤ _ at h2
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
    rcases Nat.eq_zero_or_pos e' with h3 | h3
    · rw [h3, zero_mul] at h2
      have h4 : w + sumL (maxL fun b => cntM s b + cntM (Nat.land s ph) b) c.2.2 <
          2 * (2 + c.1) * maxL (cntM s) cs := by omega
      have h5 : 0 < maxL (cntM s) cs := Nat.pos_of_ne_zero fun h6 => by
        rw [h6, mul_zero] at h4
        exact Nat.not_lt_zero _ h4
      obtain ⟨b, hb, h6⟩ := exists_maxL h5
      exact .inl ⟨b, hb, Nat.ble_eq_true_of_le (by rw [h6]; exact h4)⟩
    · exact .inr ⟨Nat.ble_eq_true_of_le h3, Nat.ble_eq_true_of_le (by
        simp only [Nat.succ_eq_add_one]; omega)⟩
  · rfl

end

theorem laneLow_le {cs : List (List ℕ)} {chs : List (ℕ × ℕ × List (List (List ℕ)))} (s q : ℕ) :
    laneLow cs chs s q ≤ 2048 := by
  rw [laneLow]
  cases Nat.beq s 0
  · exact least2048_le
  · exact le_rfl

theorem laneUp_le {ph : ℕ} {cs : List (List ℕ)} {chs : List (ℕ × ℕ × List (List (List ℕ)))}
    (s q : ℕ) : laneUp ph cs chs s q ≤ 2048 := by
  rw [laneUp]
  cases Nat.beq s 0
  · exact least2048_le
  · exact le_rfl

theorem sum_mul_le {A : ℕ → ℕ} {b : ℕ} (hA : ∀ i, A i ≤ b) : ∀ l : List (ℕ × ℕ),
    (l.map fun e => A e.1 * e.2).sum ≤ b * (l.map Prod.snd).sum
  | [] => Nat.zero_le _
  | e :: l => by
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hA _)) (sum_mul_le hA l)

theorem sum_succ_eq {n a : ℕ → ℕ} : ∀ {l : List ℕ}, (∀ i ∈ l, n i = 1 + a i) →
    (l.map n).sum = (l.map a).sum + l.length
  | [], _ => rfl
  | i :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h i List.mem_cons_self, sum_succ_eq fun i hi => h i (List.mem_cons_of_mem _ hi)]
    ring

theorem weight_eq {S : Sec} {L : ℕ} (n : ℕ → ℕ) (i : ℕ) :
    S.weight L n i = (S.weight L (fun _ => 1) i).map fun e => (e.1, n e.1 * e.2) := by
  rw [Sec.weight, Sec.weight]
  cases decide ((S.var i).u.getD L 0 = 0) <;>
    cases (decide ((S.var i).a = 0) && decide ((S.var i).b = 0)) <;>
      simp [mul_comm]

variable {P : Prob} {N : ℕ} {bs : ℕ → List (List ℕ)} {l : CvLeaf} {κ : ℕ}

/-- **A label which passes the test passes `Prob.packConv`**, and it has the family of the base
label. -/
theorem Prob.CvOk.sound (h : P.CvOk N bs l) (hκ : l.ok κ = true) :
    κ / 16 ^ N = l.base / 16 ^ N ∧ P.packConv N bs κ = true := by
  obtain ⟨hb, he⟩ := h
  have he := CvLeaf.eq_of_eq he
  generalize hκ₀ : l.base = κ₀ at hb he
  subst he
  clear hκ₀
  -- the conditions on the base label
  simp only [Prob.baseOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := hb
  have b2 := Nat.le_of_ble_eq_true b2
  have b3 := Nat.le_of_ble_eq_true b3
  have b6 := Nat.le_of_ble_eq_true b6
  have b4 : posBases N bs κ₀ ≠ [] := fun h => by rw [h] at b4; exact absurd b4 (by decide)
  -- the test
  simp only [CvLeaf.ok, rec_eq, force_eq] at hκ
  split_ifs at hκ with c1 c2
  have c1 : κ₀ ≤ κ := Nat.le_of_ble_eq_true c1
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le c1
  have hx : Nat.sub (κ₀ + x) κ₀ = x := Nat.add_sub_cancel_left _ _
  change Nat.beq (Nat.land (Nat.sub (κ₀ + x) κ₀) _) (Nat.sub (κ₀ + x) κ₀) = true at c2
  change lowRun (Nat.sub (κ₀ + x) κ₀) _ _ _ _ = true at hκ
  rw [hx] at c2 hκ
  have c2 := Nat.eq_of_beq_eq_true c2
  -- the digits
  have d1 (i : ℕ) (hi : i < N) : dgt κ₀ i ≤ 7 ∧ dgt x i ≤ 7 ∧ (dgt κ₀ i ≠ 7 → dgt x i = 0) ∧
      (i < (P.sec (κ₀ / 16 ^ N)).N ∨ dgt κ₀ i ≤ 6) := by
    obtain ⟨⟨a1, a2⟩, a3⟩ := b1 i hi
    have a3 := Nat.eq_of_beq_eq_true a3
    have a4 : dgt x i = Nat.land (dgt x i) (dgt (P.mkCv N bs κ₀).m i) := by
      rw [← dgt_land_eq]
      exact congrArg (dgt · i) c2.symm
    rw [a3] at a4
    refine ⟨Nat.le_of_ble_eq_true a1, ?_, fun a5 => ?_,
      a2.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true⟩
    · rw [a4]
      refine Nat.and_le_right.trans ?_
      cases Nat.beq (dgt κ₀ i) 7 <;> simp
    · rw [a4]
      have a6 : Nat.beq (dgt κ₀ i) 7 = false := Bool.eq_false_iff.2 fun a7 =>
        a5 (Nat.eq_of_beq_eq_true a7)
      rw [a6]
      exact Nat.and_zero _
  have d2 (i : ℕ) (hi : i < N) : dgt κ₀ i + dgt x i < 16 := by
    obtain ⟨a1, a2, -⟩ := d1 i hi
    omega
  have d3 (i : ℕ) (hi : i < N) : dgt (κ₀ + x) i = dgt κ₀ i + dgt x i :=
    dgt_add_eq fun j hj => d2 j (hj.trans_lt hi)
  have d4 : (κ₀ + x) / 16 ^ N = κ₀ / 16 ^ N := by
    have a1 : x ≤ (P.mkCv N bs κ₀).m := by
      conv_lhs => rw [← c2]
      exact Nat.and_le_right
    rw [div_add_pow N d2, Nat.div_eq_of_lt (a1.trans_lt b3), add_zero]
  refine ⟨d4, ?_⟩
  have d5 (i : ℕ) (hi : i < N) : Nat.blt 0 (dgt (κ₀ + x) i - 6) = Nat.blt 0 (dgt κ₀ i - 6) := by
    obtain ⟨a1, a2, a3, -⟩ := d1 i hi
    rw [d3 i hi]
    rcases eq_or_ne (dgt κ₀ i) 7 with a4 | a4
    · rw [a4, show 7 + dgt x i - 6 = dgt x i + 1 by omega]
      rfl
    · rw [a3 a4, add_zero]
  have e1 : P.posL N (κ₀ + x) = P.posL N κ₀ := by
    rw [Prob.posL, Prob.posL, d4]
    exact List.filter_congr fun i hi => d5 i ((List.mem_range.1 hi).trans_le b2)
  have e2 : numsL N (κ₀ + x) = numsL N κ₀ := by
    refine List.flatMap_congr fun i hi => ?_
    obtain ⟨a1, a2, a3, -⟩ := d1 i (List.mem_range.1 hi)
    rw [d3 i (List.mem_range.1 hi)]
    rcases eq_or_ne (dgt κ₀ i) 7 with a4 | a4
    · rw [a4, show 6 - (7 + dgt x i) = 0 by omega]
    · rw [a3 a4, add_zero]
  have e3 : posBases N bs (κ₀ + x) = posBases N bs κ₀ := by
    rw [posBases, posBases, d4]
    refine List.filter_congr fun b hb => ?_
    have a1 := b7 b hb
    refine Bool.eq_iff_iff.2 ?_
    simp only [List.all_eq_true]
    exact forall₂_congr fun i hi => by rw [d5 i (Nat.le_of_ble_eq_true (a1 i hi))]
  -- the powers of the lines
  have f1 (i : ℕ) (hi : i ∈ P.posL N κ₀) : dgt (κ₀ + x) i - 6 = 1 + dgt x i := by
    obtain ⟨a1, a2⟩ := List.mem_filter.1 hi
    have a3 := (List.mem_range.1 a1).trans_le b2
    have a4 : 0 < dgt κ₀ i - 6 := Nat.le_of_ble_eq_true a2
    obtain ⟨a5, -⟩ := d1 i a3
    rw [d3 i a3]
    omega
  have f2 (i : ℕ) (hi : i ∈ P.posL N κ₀) : dgt x i ≤ 7 :=
    (d1 i ((List.mem_range.1 (List.mem_filter.1 hi).1).trans_le b2)).2.1
  have f3 := sum_succ_eq f1
  -- the lanes
  set n : ℕ → ℕ := fun i => dgt (κ₀ + x) i - 6 with hn
  set k := κ₀ / 16 ^ N with hk
  set ls := P.posL N κ₀ with hls
  set cs := posBases N bs κ₀ with hcs
  set chs := P.choices k ls (numsL N κ₀) with hchs
  set ph := (P.sec k).phot P.L with hph
  set us := P.upL N κ₀ with hus
  have hκ := (lowRun_eq (ls.map fun i => (i, 1)) 1
    (lanes (laneLow cs chs) 1 _ 0 0) 0).symm.trans hκ
  simp only [List.map_map, Function.comp_def, zero_add, one_mul] at hκ
  split_ifs at hκ with c3 c4
  have c3 := Nat.eq_of_beq_eq_true c3
  have c4 := Nat.le_of_ble_eq_true c4
  have hκ := (upRun_eq us 1 _).symm.trans hκ
  have hκ := Nat.eq_of_beq_eq_true hκ
  set r := (ls.map fun i => dgt x i).sum with hr
  set v := (chs.map fun c => c.2.1).foldr Nat.max 0 with hv
  set c := Nat.sub (Nat.add r ls.length) v with hc
  have c5 : c ≤ r + ls.length := Nat.sub_le _ _
  have hlow : (ls.map fun i => ((i, 1) : ℕ × ℕ)).length = ls.length := List.length_map _
  have c6 : (us.map fun e => (7 - dgt x e.1) * e.2).sum ≤ 7 * (us.map Prod.snd).sum :=
    sum_mul_le (A := fun i => 7 - dgt x i) (fun _ => Nat.sub_le _ _) us
  have hup : ((ls.filterMap ((P.sec k).weight P.L n))) = us.map fun e => (e.1, n e.1 * e.2) := by
    rw [hus, Prob.upL, List.map_filterMap]
    exact List.filterMap_congr fun i _ => weight_eq n i
  have hus' (e : ℕ × ℕ) (he : e ∈ us) : e.1 ∈ ls := by
    obtain ⟨i, hi, h1⟩ := List.mem_filterMap.1 he
    rw [Sec.weight] at h1
    cases h2 : decide (((P.sec k).var i).u.getD P.L 0 = 0) <;>
      cases h3 : (decide (((P.sec k).var i).a = 0) && decide (((P.sec k).var i).b = 0)) <;>
        rw [h2, h3] at h1 <;> simp at h1 <;> rw [← h1] <;> exact hi
  -- the inequalities
  rw [Prob.packConv]
  change (_ && (Nat.ble (numsL N (κ₀ + x)).length 2 && ((groups (numsL N (κ₀ + x))).flatMap
    typesL).all (P.choiceOk ((κ₀ + x) / 16 ^ N) (posBases N bs (κ₀ + x)) (P.posL N (κ₀ + x)) n))) =
      true
  rw [e1, e2, e3, d4]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  refine ⟨fun a ha => ?_, b5, fun ch hch => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := d1 a ha
    refine a4.imp Nat.ble_eq_true_of_le fun a5 => Nat.ble_eq_true_of_le ?_
    rw [d3 a ha, a3 (by omega)]
    exact a5
  rw [Prob.choiceOk]
  cases hany : (ch.map fun g => P.mons k ls g.1 g.2).any fun M => M.isEmpty
  swap
  · rfl
  set Ms := ch.map fun g => P.mons k ls g.1 g.2 with hMs
  set t := (ch.map fun g => degT P.L g.2 - g.1.length).sum with ht
  have hc : (ch.length, (2 + ch.length) * (P.L + 1) - Nat.succ t, Ms) ∈ chs :=
    List.mem_filter.2 ⟨List.mem_map.2 ⟨ch, hch, rfl⟩, by simp only [hany, Bool.not_false]⟩
  have c7 : (2 + ch.length) * (P.L + 1) - Nat.succ t ≤ v :=
    le_foldr_max (List.mem_map.2 ⟨_, hc, rfl⟩)
  have c8 : c ≤ Nat.succ ((ls.map n).sum + t) - (2 + ch.length) * (P.L + 1) := by
    have h1 : c = r + ls.length - v := rfl
    rw [h1, f3]
    omega
  simp only [Bool.false_or, Bool.and_eq_true]
  constructor
  · have low := (lanes_spec (f := laneLow cs chs) (Q := 1) (B := 2048) (A := dgt x)
      (M := fun e => n e.1) (R := fun q r w => w = q + r) (g := lowOk cs Ms ch.length)
      laneLow_le (fun s q r w h1 h2 h3 => lowOk_of_lane b4 hc h1 (by omega) h3)
      (ls.map fun i => (i, 1)) (fun e he q r w h1 => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        have := f1 i hi
        simp only [hn, h1, this]
        ring) 0 0 0 0 rfl (by
        simp only [List.map_map, Function.comp_def, mul_one]
        omega)).2
    rw [List.map_map] at low
    refine low ?_
    rw [zero_mul, add_zero]
    exact c3
  · have up := (lanes_spec (f := fun s q => laneUp ph cs chs s q + c * laneExc ph cs s) (Q := 8)
      (B := 2048 + c * 8) (A := fun i => 7 - dgt x i) (M := fun e => n e.1 * e.2)
      (R := fun q r w => w + r = q) (g := upOk cs Ms ph ch.length _)
      (fun s q => Nat.add_le_add (laneUp_le s q) (Nat.mul_le_mul_left _ (Nat.min_le_left _ _)))
      (fun s q r w h1 h2 h3 => upOk_of_lane hc h1 (by omega) c8 h3) us (fun e he q r w h1 => by
        have h2 := f1 e.1 (hus' e he)
        have h3 := f2 e.1 (hus' e he)
        have h4 : n e.1 + (7 - dgt x e.1) = 8 := by
          simp only [hn]
          omega
        rw [← h1, ← h4]
        ring) 0 0 0 0 rfl (by omega)).2
    rw [hup]
    refine up ?_
    rw [zero_mul, add_zero, lanes_add_mul (laneUp ph cs chs) (fun s _ => laneExc ph cs s) 8 c]
    rw [one_mul] at hκ
    change Nat.land (_ + _ + laneLin (fun i => 7 - dgt (Nat.sub (κ₀ + x) κ₀) i) us) _ = _ at hκ
    rw [hx] at hκ
    exact hκ

end QED.DimReg.GaussCert

end
