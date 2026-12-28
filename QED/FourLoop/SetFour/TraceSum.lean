/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableMass
public import QED.FourLoop.SetFour.TraceLists

/-!
# The checked sum of lists of labels

The target of a reduction is a sum of lists of labels, each with a coefficient `± c ∏ (d - r)`.

* `Coef`: such a coefficient; `Parts`: the lists with their coefficients, where a list may be
  replaced by its derivative in the loop mass;
* `checkParts`: **the check**, one evaluation at `d = 2 ^ 60 + 4` modulo `2 ^ 361 - 1` with a bound
  for the coefficients;
* `checkParts_eq`: if the check succeeds, the sum of the lists with their coefficients is `u` times
  the list `goal`, whose coefficients are polynomials in `d - 4`;
* `ord_injOn`: the order of the labels in the program separates them.
-/

@[expose] public section

noncomputable section

open Finset
open QED.FourLoop.TraceKernel (Pol Tab Tabs force forceP merge adM timesP cells weight sumTabs same)
open QED.FourLoop.TracePack (abs_digits_lt digits_eq_zero)
open QED.FourLoop.LoopB.Table (slope slope_add slope_single OneLabel)

namespace QED.FourLoop.TraceModel

/-- `t` if `b` is true, else `e`; the kernel computes `b` first. -/
macro "kif " b:term " then " t:term " else " e:term : term =>
  `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ### The program -/

/-- A coefficient: `c` times the product of `d - r` over the list, with the sign `-` if `neg`. -/
inductive Coef | mk (neg : Bool) (c : ℕ) (r : List ℕ)

/-- The coefficient as a polynomial in the dimension. -/
def Coef.poly (q : Coef) : Polynomial ℤ := Coef.rec (fun neg c r =>
  Polynomial.C (bif neg then -(c : ℤ) else c) *
    (r.map fun a : ℕ => Polynomial.X - Polynomial.C (a : ℤ)).prod) q

/-- The value at `d = z` modulo `M`. -/
def Coef.val (M z : ℕ) (q : Coef) : ℕ := Coef.rec (fun neg c r =>
  force (List.rec (motive := fun _ => ℕ) c
    (fun a _ ih => Nat.mod (Nat.mul (Nat.add z (Nat.mul (Nat.pred M) a)) ih) M) r) fun v =>
      kif neg then Nat.sub M (Nat.mod v M) else v) q

/-- A bound for the coefficients of the powers of `d - 4`. -/
def Coef.size (q : Coef) : ℕ := Coef.rec (fun _ c r => List.rec (motive := fun _ => ℕ) c
  (fun a _ ih => Nat.mul (Nat.succ (Nat.add (Nat.sub a (nat_lit 4)) (Nat.sub (nat_lit 4) a))) ih)
    r) q

/-- The degree. -/
def Coef.deg (q : Coef) : ℕ := Coef.rec (fun _ _ r => List.rec (motive := fun _ => ℕ) (nat_lit 0)
  (fun _ _ ih => Nat.succ ih) r) q

/-- Lists with coefficients: `plain` stands for the sum of the at most `2 ^ n` lists `l` times `q`,
`deriv` for the derivative of this sum, for the lines `a`, `b`, `c`. -/
inductive Parts | nil
  | plain (q : Coef) (n : ℕ) (l : Tabs) (r : Parts)
  | deriv (q : Coef) (a b c n : ℕ) (l : Tabs) (r : Parts)

/-- The value of the lists at `d = z` modulo `M` is added to a polynomial. -/
def run (M z : ℕ) (o : ℕ → ℕ) (ps : Parts) : Pol → (Pol → Bool) → Bool :=
  Parts.rec (motive := fun _ => Pol → (Pol → Bool) → Bool) (fun p f => f p)
    (fun q n l _ ih p f => sumTabs (cells M z o fun _ => nat_lit 1) (adM M) n l fun s l =>
      kif l.none then force (q.val M z) fun v => forceP (merge (adM M) p (timesP M v s)) fun p =>
        ih p f else false)
    (fun q a b c n l _ ih p f => sumTabs (TraceKernel.slope M z o a b c) (adM M) n l fun s l =>
      kif l.none then force (q.val M z) fun v => forceP (merge (adM M) p (timesP M v s)) fun p =>
        ih p f else false) ps

/-- A bound for the coefficients of one list, which is large if the degree is above `5`. -/
def partSize (kb k : ℕ) (q : Coef) (l : Tabs) : ℕ :=
  kif Nat.ble q.deg (nat_lit 5) then kif Nat.ble (nat_lit 1) q.size then Nat.mul (Nat.mul k q.size)
    (weight (nat_lit 5) kb (Nat.succ (Nat.sub (nat_lit 5) q.deg)) l)
  else nat_lit 18446744073709551616 else nat_lit 18446744073709551616

/-- A bound for the coefficients of the sum. -/
def Parts.size (ps : Parts) : ℕ := Parts.rec (motive := fun _ => ℕ) (nat_lit 0)
  (fun q _ l _ ih => Nat.add (partSize (nat_lit 56) (nat_lit 1) q l) ih)
  (fun q _ _ _ _ l _ ih => Nat.add (partSize (nat_lit 64) (nat_lit 128) q l) ih) ps

/-- **The check of the sum**: the sum of the lists with their coefficients is `u` times the list
`goal`, whose coefficients are polynomials in `d - 4`. The numbers are computed modulo
`M = 2 ^ 361 - 1` at `d = z = 2 ^ 60 + 4`. -/
def checkParts (o : ℕ → ℕ) (ps : Parts) (u : ℕ) (goal : Tab) : Bool :=
  force (Nat.sub (Nat.pow (nat_lit 2) (nat_lit 361)) (nat_lit 1)) fun M =>
  force (nat_lit 1152921504606846980) fun z =>
  kif Nat.blt (Nat.add ps.size (Nat.mul (Nat.succ u)
      (weight (nat_lit 1) (nat_lit 56) (nat_lit 6) (.cons goal .nil))))
      (nat_lit 288230376151711744) then
    run M z o ps .nil fun p =>
      forceP (timesP M u (cells M (Nat.sub z (nat_lit 4)) o (fun _ => nat_lit 1) goal)) fun q =>
        same p q
  else false

/-! ### Small polynomials -/

section Small

variable {n m B D : ℕ} {P Q : Polynomial ℤ}

/-- In powers of `d - 4` the degree is at most `n`, and the sum of the absolute values of the
coefficients is at most `B`. -/
def Small (n B : ℕ) (P : Polynomial ℤ) : Prop := ∃ R : Polynomial ℕ,
  (∀ i, ((Polynomial.taylor 4 P).coeff i).natAbs ≤ R.coeff i) ∧ R.eval 1 ≤ B ∧ R.natDegree ≤ n

theorem Small.mono (h : Small n B P) (hn : n ≤ m) (hB : B ≤ D) : Small m D P := by
  obtain ⟨R, h1, h2, h3⟩ := h
  exact ⟨R, h1, h2.trans hB, h3.trans hn⟩

theorem small_zero (n B : ℕ) : Small n B 0 := ⟨0, by simp, by simp, by simp⟩

theorem Small.add (h : Small n B P) (h' : Small n D Q) : Small n (B + D) (P + Q) := by
  obtain ⟨R, h1, h2, h3⟩ := h
  obtain ⟨R', h1', h2', h3'⟩ := h'
  refine ⟨R + R', fun i => ?_, ?_, Polynomial.natDegree_add_le_of_degree_le h3 h3'⟩
  · rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h1 i) (h1' i))
  · rw [Polynomial.eval_add]
    exact Nat.add_le_add h2 h2'

theorem Small.mul (h : Small n B P) (h' : Small m D Q) : Small (n + m) (B * D) (P * Q) := by
  obtain ⟨R, h1, h2, h3⟩ := h
  obtain ⟨R', h1', h2', h3'⟩ := h'
  refine ⟨R * R', fun i => ?_, ?_, Polynomial.natDegree_mul_le_of_le h3 h3'⟩
  · rw [Polynomial.taylor_mul, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (h1 _) (h1' _)
  · rw [Polynomial.eval_mul]
    exact Nat.mul_le_mul h2 h2'

theorem small_C (c : ℤ) : Small 0 c.natAbs (Polynomial.C c) := by
  refine ⟨Polynomial.C c.natAbs, fun i => ?_, by simp, by simp⟩
  rw [Polynomial.taylor_C, Polynomial.coeff_C, Polynomial.coeff_C]
  split <;> simp

theorem small_X (a : ℤ) : Small 1 ((4 - a).natAbs + 1) (Polynomial.X - Polynomial.C a) := by
  refine ⟨Polynomial.X + Polynomial.C (4 - a).natAbs, fun i => ?_, ?_, ?_⟩
  · have h : Polynomial.taylor 4 (Polynomial.X - Polynomial.C a) =
        Polynomial.X + Polynomial.C (4 - a) := by
      rw [map_sub, Polynomial.taylor_X, Polynomial.taylor_C, add_sub_assoc, ← Polynomial.C_sub]
    rw [h, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_C]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_) <;> split <;> simp
  · simp [add_comm]
  · exact Polynomial.natDegree_X_add_C _ |>.le

theorem Small.pow (h : Small 1 B P) (k : ℕ) : Small k (B ^ k) (P ^ k) := by
  induction k with
  | zero => simpa using small_C 1
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Small.neg (h : Small n B P) : Small n B (-P) := by
  obtain ⟨R, h1, h2⟩ := h
  exact ⟨R, fun i => by rw [map_neg, Polynomial.coeff_neg, Int.natAbs_neg]; exact h1 i, h2⟩

theorem small_sum {ι : Type*} {s : Finset ι} {f : ι → Polynomial ℤ} {b : ι → ℕ}
    (h : ∀ i ∈ s, Small n (b i) (f i)) : Small n (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact small_zero _ _
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- **A small polynomial is zero if its value is zero** at `2 ^ 60 + 4` modulo `2 ^ 361 - 1`. -/
theorem Small.eq_zero (h : Small 5 B P) (hB : B < 2 ^ 60)
    (hz : (2 : ℤ) ^ 361 - 1 ∣ P.eval (2 ^ 60 + 4)) : P = 0 := by
  obtain ⟨R, h1, h2, h3⟩ := h
  set c : ℕ → ℤ := fun i => (Polynomial.taylor 4 P).coeff i with hc
  have hR (i : ℕ) : R.coeff i ≤ B := by
    refine le_trans ?_ h2
    rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one]
    by_cases hi : i ≤ R.natDegree
    · exact single_le_sum (f := R.coeff) (fun _ _ => Nat.zero_le _) (mem_range_succ_iff.2 hi)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; exact Nat.zero_le _
  have h4 (i : ℕ) : |c i| < 2 ^ 60 := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ((h1 i).trans (hR i)).trans_lt hB
  have h5 (i : ℕ) (hi : 6 ≤ i) : c i = 0 := by
    have h6 := h1 i
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := R) (by omega)] at h6
    exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 h6)
  have h6 : P.eval (2 ^ 60 + 4) = ∑ i ∈ range 6, c i * 2 ^ (60 * i) := by
    rw [← Polynomial.taylor_eval, Polynomial.eval_eq_sum_range' (n := 6)]
    · exact sum_congr rfl fun i _ => by rw [pow_mul]
    · refine Nat.lt_succ_iff.2 (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => h5 i hi)
  have h7 := abs_digits_lt 60 c h4 6
  have h10 : (2 : ℤ) ^ (60 * 6) < 2 ^ 361 - 1 := by
    have h11 : (1 : ℤ) < 2 ^ (60 * 6) := one_lt_pow₀ one_lt_two (by norm_num)
    have h12 : (2 : ℤ) ^ 361 = 2 ^ (60 * 6) * 2 := pow_succ 2 360
    rw [h12]
    generalize (2 : ℤ) ^ (60 * 6) = A at h11 ⊢
    omega
  have h8 : ∑ i ∈ range 6, c i * 2 ^ (60 * i) = 0 :=
    Int.eq_zero_of_abs_lt_dvd (h6 ▸ hz) (h7.trans h10)
  have h9 := digits_eq_zero 60 c h4 6 h8
  refine Polynomial.taylor_injective (4 : ℤ) ?_
  rw [map_zero]
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : i < 6
  · exact h9 i hi
  · exact h5 i (not_lt.1 hi)

end Small

/-! ### The coefficients -/

theorem small_coef (q : Coef) : Small q.deg q.size q.poly := by
  obtain ⟨neg, c, r⟩ := q
  have h : Small (Coef.mk neg c r).deg (Coef.mk neg c r).size
      (Polynomial.C (c : ℤ) * (r.map fun a : ℕ => Polynomial.X - Polynomial.C (a : ℤ)).prod) := by
    induction r with
    | nil => simpa [Coef.deg, Coef.size] using small_C c
    | cons a r ih =>
      have h1 := ((small_X (a : ℤ)).mono le_rfl (D := (a - 4) + (4 - a) + 1) (by omega)).mul ih
      rw [List.map_cons, List.prod_cons, mul_left_comm]
      exact h1.mono (by rw [add_comm]; exact le_rfl) le_rfl
  cases neg
  · exact h
  · have h1 := h.neg
    rw [← neg_mul, ← Polynomial.C_neg] at h1
    exact h1

theorem coef_val {M : ℕ} (hM : 0 < M) (z : ℕ) (q : Coef) :
    ((q.val M z : ℕ) : ZMod M) = ((q.poly.eval (z : ℤ) : ℤ) : ZMod M) := by
  obtain ⟨neg, c, r⟩ := q
  have hp : ((M.pred : ℕ) : ZMod M) = -1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [Nat.pred_succ, eq_neg_iff_add_eq_zero]
    exact_mod_cast ZMod.natCast_self (k + 1)
  set v : ℕ := List.rec (motive := fun _ => ℕ) c
    (fun a _ ih => Nat.mod (Nat.mul (Nat.add z (Nat.mul (Nat.pred M) a)) ih) M) r with hv
  have h : (v : ZMod M) = c * (r.map fun a : ℕ => (z : ZMod M) - a).prod := by
    rw [hv]
    clear hv v
    induction r with
    | nil => simp
    | cons a r ih =>
      refine (ZMod.natCast_mod _ M).trans ?_
      rw [Nat.mul_eq, Nat.cast_mul, ih, Nat.add_eq, Nat.cast_add, Nat.mul_eq, Nat.cast_mul, hp,
        List.map_cons, List.prod_cons]
      ring
  have h1 : (((r.map fun a : ℕ => Polynomial.X - Polynomial.C (a : ℤ)).prod.eval (z : ℤ) : ℤ) :
      ZMod M) = (r.map fun a : ℕ => (z : ZMod M) - a).prod := by
    rw [Polynomial.eval_list_prod, List.map_map, Int.cast_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
    simp
  cases neg
  · change (v : ZMod M) = (((Polynomial.C (c : ℤ) * _).eval (z : ℤ) : ℤ) : ZMod M)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Int.cast_mul, h1, h, Int.cast_natCast]
  · change ((M - v % M : ℕ) : ZMod M) =
      (((Polynomial.C (-(c : ℤ)) * _).eval (z : ℤ) : ℤ) : ZMod M)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Int.cast_mul, h1, Int.cast_neg, Int.cast_natCast,
      Nat.cast_sub (Nat.mod_lt _ hM).le, ZMod.natCast_self, ZMod.natCast_mod, h]
    ring

/-! ### The bound -/

/-- The bound for the coefficients of one list. -/
def tabWeight (g : ℕ) (t : Tab) : ℕ :=
  Tab.rec 0 (fun n _ s w _ _ ih => n * s * (2 ^ (w - 1) * g ^ (s - 1)) + ih) t

/-- All labels have `kb0` bits, and there are at most `m` powers. -/
def TabOk (kb0 m : ℕ) (t : Tab) : Prop :=
  Tab.rec True (fun _ kb s _ _ _ ih => (kb = kb0 ∧ s ≤ m) ∧ ih) t

theorem weight_inner (g kb0 m : ℕ) (next : ℕ → ℕ) (t : Tab) : ∀ a : ℕ,
    Tab.rec (motive := fun _ => ℕ → ℕ) (fun a => TraceKernel.step (next a))
      (fun n kb s w _ _ ih a =>
        kif Nat.beq kb kb0 then kif Nat.ble s m then
          force (Nat.add a (Nat.mul (Nat.mul n s) (Nat.mul (Nat.pow (nat_lit 2) (Nat.pred w))
            (Nat.pow g (Nat.pred s))))) ih
        else nat_lit 18446744073709551616 else nat_lit 18446744073709551616) t a < 2 ^ 58 →
      TabOk kb0 m t ∧ next (a + tabWeight g t) < 2 ^ 58 ∧ Tab.rec (motive := fun _ => ℕ → ℕ)
        (fun a => TraceKernel.step (next a))
        (fun n kb s w _ _ ih a =>
          kif Nat.beq kb kb0 then kif Nat.ble s m then
            force (Nat.add a (Nat.mul (Nat.mul n s) (Nat.mul (Nat.pow (nat_lit 2) (Nat.pred w))
              (Nat.pow g (Nat.pred s))))) ih
          else nat_lit 18446744073709551616 else nat_lit 18446744073709551616) t a =
        next (a + tabWeight g t) := by
  induction t with
  | nil => exact fun a h => ⟨trivial, h, rfl⟩
  | cons n kb s w x t ih =>
    intro a h
    by_cases h1 : kb = kb0
    · by_cases h2 : s ≤ m
      · simp only [show Nat.beq kb kb0 = true by simpa using h1,
          show Nat.ble s m = true by simpa using h2] at h ⊢
        obtain ⟨h3, h4, h5⟩ := ih _ h
        refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
        rw [show a + tabWeight g (.cons n kb s w x t) =
          a + n * s * (2 ^ (w - 1) * g ^ (s - 1)) + tabWeight g t from (add_assoc _ _ _).symm]
        exact ⟨h4, h5⟩
      · simp only [show Nat.beq kb kb0 = true by simpa using h1, ble_false h2] at h
        exact absurd h (by norm_num)
    · simp only [beq_false h1] at h
      exact absurd h (by norm_num)

/-- The bound, with a number from which the sum starts. -/
def weightAcc (g kb0 m : ℕ) (l : Tabs) : ℕ → ℕ :=
  Tabs.rec (motive := fun _ => ℕ → ℕ) (fun a => a)
    (fun t _ next a => Tab.rec (motive := fun _ => ℕ → ℕ) (fun a => TraceKernel.step (next a))
      (fun n kb s w _ _ ih a =>
        kif Nat.beq kb kb0 then kif Nat.ble s m then
          force (Nat.add a (Nat.mul (Nat.mul n s) (Nat.mul (Nat.pow (nat_lit 2) (Nat.pred w))
            (Nat.pow g (Nat.pred s))))) ih
        else nat_lit 18446744073709551616 else nat_lit 18446744073709551616) t a) l

theorem weightAcc_spec {g kb0 m : ℕ} (l : Tabs) : ∀ {a : ℕ}, weightAcc g kb0 m l a < 2 ^ 58 →
    (∀ t ∈ tabs l, TabOk kb0 m t) ∧
      a + ((tabs l).map (tabWeight g)).sum = weightAcc g kb0 m l a := by
  induction l with
  | nil => exact fun _ => ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | cons t l ih =>
    intro a h
    obtain ⟨h1, h2, h3⟩ := weight_inner g kb0 m (weightAcc g kb0 m l) t a h
    obtain ⟨h4, h5⟩ := ih h2
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      exacts [h1, h4 u hu]
    · rw [tabs_cons, List.map_cons, List.sum_cons, ← add_assoc, h5]
      exact h3.symm

/-- **The meaning of the bound.** -/
theorem weight_spec {g kb0 m : ℕ} {l : Tabs} (h : weight g kb0 m l < 2 ^ 58) :
    (∀ t ∈ tabs l, TabOk kb0 m t) ∧ ((tabs l).map (tabWeight g)).sum ≤ weight g kb0 m l := by
  obtain ⟨h1, h2⟩ := weightAcc_spec l (a := 0) h
  exact ⟨h1, by rw [zero_add] at h2; exact h2.le⟩

/-- The linear map `φ` multiplies the bounds by at most `k`, if `Y` is put for the variable. -/
def Bounded (Y : Polynomial ℤ) (k : ℕ) (φ : (ℕ →₀ Polynomial ℤ) →+ (ℕ →₀ Polynomial ℤ)) : Prop :=
  ∀ ⦃n b : ℕ⦄ ⦃P : Polynomial ℤ⦄, Small n b (P.comp Y) →
    ∀ κ κ', Small n (k * b) (φ (.single κ P) κ')

/-- The coefficients of an entry are small. -/
theorem small_poly {g m : ℕ} {Y : Polynomial ℤ} (hY : Small 1 g Y) (hg : 0 < g) {s : ℕ} (hs : s ≤ m)
    (kb w x : ℕ) : Small (m - 1) (s * (2 ^ (w - 1) * g ^ (s - 1)))
      ((poly ((List.range s).map fun j =>
        ((x / 2 ^ (kb + j * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1))).comp Y) := by
  rw [poly_range, Polynomial.sum_comp]
  refine (small_sum (b := fun _ => 2 ^ (w - 1) * g ^ (s - 1)) fun j hj => ?_).mono le_rfl
    (by rw [sum_const, card_range, smul_eq_mul])
  have hj := mem_range.1 hj
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp]
  refine ((small_C _).mul (hY.pow j)).mono (by omega) (Nat.mul_le_mul ?_
    (Nat.pow_le_pow_right hg (by omega)))
  have h4 := Nat.mod_lt (x / 2 ^ (kb + j * w)) (pow_pos two_pos w)
  have h5 : 2 ^ w ≤ 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
  have h6 : ((2 : ℤ) ^ (w - 1)) = ((2 ^ (w - 1) : ℕ) : ℤ) := by push_cast; rfl
  rw [h6]
  omega

theorem labels_cons (n kb s w x : ℕ) (t : Tab) : labels (.cons n kb s w x t) =
    ((block n kb s w x).map fun e => Finsupp.single e.1 (poly e.2)).sum + labels t := by
  rw [labels, entries_cons, List.map_append, List.sum_append, labels]

/-- **A bound for the coefficients of a list**, after a linear map. -/
theorem small_labels {g kb0 m k : ℕ} {Y : Polynomial ℤ} (hY : Small 1 g Y) (hg : 0 < g)
    {φ : (ℕ →₀ Polynomial ℤ) →+ (ℕ →₀ Polynomial ℤ)} (hφ : Bounded Y k φ) {t : Tab}
    (h : TabOk kb0 m t) (κ : ℕ) : Small (m - 1) (k * tabWeight g t) (φ (labels t) κ) := by
  induction t with
  | nil =>
    rw [show labels .nil = 0 from rfl, map_zero]
    exact small_zero _ _
  | cons n kb s w x t ih =>
    obtain ⟨⟨rfl, hs⟩, h⟩ := h
    have key : ∀ (n x : ℕ), Small (m - 1) (k * (n * s * (2 ^ (w - 1) * g ^ (s - 1))))
        (φ ((block n kb s w x).map fun e => Finsupp.single e.1 (poly e.2)).sum κ) := by
      intro n
      induction n with
      | zero =>
        intro x
        rw [block_zero, List.map_nil, List.sum_nil, map_zero]
        exact small_zero _ _
      | succ n ihn =>
        intro x
        rw [block_succ, List.map_cons, List.sum_cons, map_add, Finsupp.add_apply]
        exact ((hφ (small_poly hY hg hs kb w x) _ κ).add (ihn _)).mono le_rfl
          (le_of_eq (by ring))
    rw [labels_cons, map_add, Finsupp.add_apply]
    exact ((key n x).add (ih h)).mono le_rfl (le_of_eq (mul_add _ _ _).symm)

/-- The labels of a list have `kb0` bits. -/
theorem label_lt {kb0 m : ℕ} {t : Tab} (h : TabOk kb0 m t) (κ : ℕ) :
    labels t κ ≠ 0 → κ < 2 ^ kb0 := by
  induction t with
  | nil => exact fun h => absurd rfl h
  | cons n kb s w x t ih =>
    obtain ⟨⟨rfl, hs⟩, h⟩ := h
    have key : ∀ (n x : ℕ), ((block n kb s w x).map fun e => Finsupp.single e.1 (poly e.2)).sum κ ≠
        0 → κ < 2 ^ kb := by
      intro n
      induction n with
      | zero => exact fun x h => absurd rfl h
      | succ n ihn =>
        intro x h4
        rw [block_succ, List.map_cons, List.sum_cons, Finsupp.add_apply] at h4
        by_cases hκ : x % 2 ^ kb = κ
        · exact hκ ▸ Nat.mod_lt _ (pow_pos two_pos kb)
        · rw [Finsupp.single_apply, ite_eq_right hκ, zero_add] at h4
          exact ihn _ h4
    intro h5
    rw [labels_cons, Finsupp.add_apply] at h5
    by_cases h6 : ((block n kb s w x).map fun e => Finsupp.single e.1 (poly e.2)).sum κ = 0
    · rw [h6, zero_add] at h5
      exact ih h h5
    · exact key n x h6

/-- The sum of several lists. -/
def sumLabels (l : Tabs) : ℕ →₀ Polynomial ℤ := ((tabs l).map labels).sum

/-- The bound for the sum of several lists. -/
theorem small_sumLabels {g kb0 m k : ℕ} {l : Tabs} (h : weight g kb0 m l < 2 ^ 58)
    {Y : Polynomial ℤ} (hY : Small 1 g Y) (hg : 0 < g)
    {φ : (ℕ →₀ Polynomial ℤ) →+ (ℕ →₀ Polynomial ℤ)} (hφ : Bounded Y k φ) (κ : ℕ) :
    Small (m - 1) (k * weight g kb0 m l) (φ (sumLabels l) κ) := by
  obtain ⟨h1, h2⟩ := weight_spec h
  suffices H : ∀ L : List Tab, (∀ t ∈ L, TabOk kb0 m t) →
      Small (m - 1) (k * (L.map (tabWeight g)).sum) (φ (L.map labels).sum κ) from
    (H _ h1).mono le_rfl (Nat.mul_le_mul_left k h2)
  intro L
  induction L with
  | nil =>
    intro _
    rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, map_zero]
    exact small_zero _ _
  | cons t L ih =>
    intro hL
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, map_add, Finsupp.add_apply]
    exact ((small_labels hY hg hφ (hL t List.mem_cons_self) κ).add
      (ih fun t ht => hL t (List.mem_cons_of_mem _ ht))).mono le_rfl
        (le_of_eq (mul_add _ _ _).symm)

theorem sumLabels_lt {g kb0 m : ℕ} {l : Tabs} (h : weight g kb0 m l < 2 ^ 58) (κ : ℕ) :
    sumLabels l κ ≠ 0 → κ < 2 ^ kb0 := by
  have h1 := (weight_spec h).1
  rw [sumLabels]
  revert h1
  induction tabs l with
  | nil => exact fun _ h => absurd rfl h
  | cons t L ih =>
    intro h1 h7
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply] at h7
    by_cases h8 : labels t κ = 0
    · rw [h8, zero_add] at h7
      exact ih (fun t ht => h1 t (List.mem_cons_of_mem _ ht)) h7
    · exact label_lt (h1 t List.mem_cons_self) κ h8

/-! ### Lists as polynomials modulo `M` -/

section Image

variable (M z : ℕ) (o : ℕ → ℕ)

/-- The value of a polynomial at `z` modulo `M`. -/
def ev : Polynomial ℤ →+* ZMod M := (Int.castRingHom (ZMod M)).comp (Polynomial.evalRingHom (z : ℤ))

theorem ev_apply (P : Polynomial ℤ) : ev M z P = ((P.eval (z : ℤ) : ℤ) : ZMod M) := rfl

/-- The list `L` with the keys `o κ` and the values at `z` modulo `M`. -/
def img : (ℕ →₀ Polynomial ℤ) →+ AddMonoidAlgebra (ZMod M) ℕ :=
  Finsupp.liftAddHom fun κ => (AddMonoidAlgebra.singleAddHom (o κ)).comp (ev M z).toAddMonoidHom

theorem img_single (κ : ℕ) (P : Polynomial ℤ) :
    img M z o (.single κ P) = .single (o κ) (ev M z P) := by
  simp [img]

/-- The product of all coefficients with `q`. -/
def scale (q : Polynomial ℤ) : (ℕ →₀ Polynomial ℤ) →+ (ℕ →₀ Polynomial ℤ) :=
  Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft q)

theorem scale_apply (q : Polynomial ℤ) (L : ℕ →₀ Polynomial ℤ) (κ : ℕ) :
    scale q L κ = q * L κ := by
  simp [scale]

theorem img_scale (q : Polynomial ℤ) (L : ℕ →₀ Polynomial ℤ) :
    img M z o (scale q L) = .single 0 (ev M z q) * img M z o L := by
  induction L using Finsupp.induction_linear with
  | zero => simp
  | add L L' h h' => rw [map_add, map_add, map_add, mul_add, h, h']
  | single κ P =>
    have e : scale q (.single κ P) = .single κ (q * P) := by simp [scale]
    rw [e, img_single, img_single, AddMonoidAlgebra.single_mul_single, zero_add, map_mul]

theorem coeff_img (L : ℕ →₀ Polynomial ℤ) (j : ℕ) :
    (img M z o L).coeff j = L.sum fun κ P => if o κ = j then ev M z P else 0 := by
  classical
  induction L using Finsupp.induction_linear with
  | zero => simp
  | add L L' h h' =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, h',
      Finsupp.sum_add_index' (by simp) fun κ P Q => by split <;> simp]
  | single κ P =>
    rw [img_single, Finsupp.sum_single_index (by simp), AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]

variable {M z o}

/-- If the keys separate the labels, all values are zero if the polynomial is zero. -/
theorem ev_eq_zero {s : Set ℕ} (ho : Set.InjOn o s) {L : ℕ →₀ Polynomial ℤ}
    (hL : ∀ κ, L κ ≠ 0 → κ ∈ s) (h : img M z o L = 0) (κ : ℕ) : ev M z (L κ) = 0 := by
  by_cases h0 : L κ = 0
  · rw [h0, map_zero]
  have h1 := coeff_img M z o L (o κ)
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.sum,
    sum_eq_single_of_mem κ (Finsupp.mem_support_iff.2 h0) fun κ' h2 h3 =>
      ite_eq_right fun h4 => h3 (ho (hL _ (Finsupp.mem_support_iff.1 h2)) (hL κ h0) h4),
    ite_eq_left rfl] at h1
  exact h1.symm

theorem value_labels (t : Tab) : value (M := M) z o (fun _ => 1) (entries t) =
    img M z o (labels t) := by
  rw [labels, map_list_sum, List.map_map, value]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [Function.comp, img_single, one_mul, ev_apply]

/-- **The values of the labels of a list.** -/
theorem cells_rel (hM : 0 < M) (t : Tab) :
    PolRel (RepMod M) (cells M z o (fun _ => 1) t) (img M z o (labels t)) := by
  rw [← value_labels]
  exact evalTab_rel hM (fun k c => by rw [Nat.mul_eq, mul_one, one_mul]) t

theorem timesP_rel (hM : 0 < M) (v : ℕ) {p : Pol} {P : AddMonoidAlgebra (ZMod M) ℕ}
    (hp : PolRel (RepMod M) p P) : PolRel (RepMod M) (timesP M v p) (.single 0 (v : ZMod M) * P) :=
  PolRel.map (f := fun x => x * v % M) rfl (fun _ _ _ => rfl)
    (fun {x a} hx => repMod_mod hM (by rw [Nat.cast_mul, hx.1, mul_comm])) hp

/-! ### The derivative -/

theorem dig_eq_div (k a : ℕ) : TraceKernel.dig k a = k / 16 ^ a % 16 := by
  have h : TraceKernel.dig k a = (k >>> (4 * a)) &&& (2 ^ 4 - 1) := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem low_eq (k : ℕ) : Nat.land k (nat_lit 1152921504606846975) = k % 2 ^ 60 :=
  Nat.and_two_pow_sub_one_eq_mod k 60

theorem dig_mod (k : ℕ) {a : ℕ} (ha : a < 15) : k % 2 ^ 60 / 16 ^ a % 16 = k / 16 ^ a % 16 :=
  LoopB.Table.dgt_mod k ha

/-- **The derivative of a list.** -/
theorem slope_rel (hM : 15 ≤ M) {a b c : ℕ} (ha : a < 15) (hb : b < 15) (hc : c < 15) (t : Tab) :
    PolRel (RepMod M) (TraceKernel.slope M z o a b c t) (img M z o (slope a b c (labels t))) := by
  have hM0 : 0 < M := by omega
  have key (k n m : ℕ) (hm : m ≤ 15) : (((M + n - m : ℕ) : ℕ) : ZMod M) = (n : ZMod M) - m := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
  have h1 (i : ℕ) := evalTab_rel (b := z) (key := fun k => o (k % 2 ^ 60 + 16 ^ i))
    (val := fun k c => c * (M + 2 * (k / 16 ^ i % 16) - 12))
    (v := fun k => ((2 * (k / 16 ^ i % 16) : ℕ) : ZMod M) - ((12 : ℕ) : ZMod M)) hM0
    (fun k c => by rw [Nat.cast_mul, key k _ 12 (by norm_num), mul_comm]) t
  have h2 := evalTab_rel (b := z) (key := fun k => o (k % 2 ^ 60))
    (val := fun k c => c * (M + k / 16 ^ 15 % 16 - 15))
    (v := fun k => ((k / 16 ^ 15 % 16 : ℕ) : ZMod M) - ((15 : ℕ) : ZMod M)) hM0
    (fun k c => by rw [Nat.cast_mul, key k _ 15 le_rfl, mul_comm]) t
  have h3 := merge_rel (arith_mod hM0 0) (merge_rel (arith_mod hM0 0) (h1 a) (h1 b))
    (merge_rel (arith_mod hM0 0) (h1 c) h2)
  have e1 : TraceKernel.slope M z o a b c t = merge (adM M)
      (merge (adM M) (TraceKernel.evalTab M z (fun k => o (k % 2 ^ 60 + 16 ^ a))
        (fun k x => x * (M + 2 * (k / 16 ^ a % 16) - 12)) t)
        (TraceKernel.evalTab M z (fun k => o (k % 2 ^ 60 + 16 ^ b))
        (fun k x => x * (M + 2 * (k / 16 ^ b % 16) - 12)) t))
      (merge (adM M) (TraceKernel.evalTab M z (fun k => o (k % 2 ^ 60 + 16 ^ c))
        (fun k x => x * (M + 2 * (k / 16 ^ c % 16) - 12)) t)
        (TraceKernel.evalTab M z (fun k => o (k % 2 ^ 60))
        (fun k x => x * (M + k / 16 ^ 15 % 16 - 15)) t)) := by
    simp only [TraceKernel.slope, TraceKernel.cells, low_eq, dig_eq_div, Nat.add_eq, Nat.mul_eq,
      Nat.sub_eq, Nat.pow_eq]
  rw [e1]
  convert h3 using 1
  unfold labels
  generalize entries t = l
  induction l with
  | nil =>
    have h0 : slope a b c 0 = 0 := Finsupp.sum_zero_index
    simp [value, h0]
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, slope_add, map_add, ih, slope_single]
    have e2 (n : ℕ) (P : Polynomial ℤ) : ev M z (Polynomial.C (2 * ((n : ℤ) - 6)) * P) =
        (((2 * n : ℕ) : ZMod M) - ((12 : ℕ) : ZMod M)) * ev M z P := by
      rw [map_mul]
      refine congrArg (· * _) ?_
      rw [ev_apply, Polynomial.eval_C]
      push_cast
      ring
    have e3 (n : ℕ) (P : Polynomial ℤ) : ev M z (Polynomial.C ((n : ℤ) - 15) * P) =
        ((n : ZMod M) - ((15 : ℕ) : ZMod M)) * ev M z P := by
      rw [map_mul]
      refine congrArg (· * _) ?_
      rw [ev_apply, Polynomial.eval_C]
      push_cast
      ring
    simp only [value, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, map_add, add_zero,
      img_single, dig_mod _ ha, dig_mod _ hb, dig_mod _ hc, e2, e3, ← ev_apply]
    abel

end Image

/-! ### The meaning of the check -/

section Check

variable {M z : ℕ} {o : ℕ → ℕ}

/-- The coefficients and the lists that they multiply. -/
def Parts.terms (ps : Parts) : List (Polynomial ℤ × (ℕ →₀ Polynomial ℤ)) :=
  Parts.rec [] (fun q _ l _ ih => (q.poly, sumLabels l) :: ih)
    (fun q a b c _ l _ ih => (q.poly, slope a b c (sumLabels l)) :: ih) ps

/-- The sum of lists with coefficients. -/
def combine (l : List (Polynomial ℤ × (ℕ →₀ Polynomial ℤ))) : ℕ →₀ Polynomial ℤ :=
  (l.map fun e => scale e.1 e.2).sum

/-- The lines of the derivatives are among the digits of a label, and the labels of the derivatives
have fourteen digits. -/
def Parts.Ok (ps : Parts) : Prop :=
  Parts.rec True (fun _ _ _ _ ih => ih)
    (fun _ a b c _ l _ ih => ((a < 15 ∧ b < 15 ∧ c < 15) ∧
      ∀ κ, slope a b c (sumLabels l) κ ≠ 0 → κ < 16 ^ 14) ∧ ih) ps

theorem combine_cons (e : Polynomial ℤ × (ℕ →₀ Polynomial ℤ))
    (l : List (Polynomial ℤ × (ℕ →₀ Polynomial ℤ))) :
    combine (e :: l) = scale e.1 e.2 + combine l := by
  rw [combine, List.map_cons, List.sum_cons, combine]

theorem slope_sum (a b c : ℕ) (l : List (ℕ →₀ Polynomial ℤ)) :
    slope a b c l.sum = (l.map (slope a b c)).sum := by
  induction l with
  | nil => exact Finsupp.sum_zero_index
  | cons L l ih => rw [List.sum_cons, slope_add, ih, List.map_cons, List.sum_cons]

/-- One list with its coefficient is added. -/
theorem step_rel (hM : 0 < M) {q : Coef} {p s : Pol} {P : AddMonoidAlgebra (ZMod M) ℕ}
    {L : ℕ →₀ Polynomial ℤ} (hp : PolRel (RepMod M) p P) (hs : PolRel (RepMod M) s (img M z o L)) :
    PolRel (RepMod M) (merge (adM M) p (timesP M (q.val M z) s))
      (P + img M z o (scale q.poly L)) := by
  have h := merge_rel (arith_mod hM 0) hp (timesP_rel hM (q.val M z) hs)
  rw [img_scale, ev_apply, ← coef_val hM]
  exact h

/-- **The value of all lists.** -/
theorem parts_rel (hM : 15 ≤ M) (ps : Parts) (hok : ps.Ok) : ∀ {p : Pol}
    {P : AddMonoidAlgebra (ZMod M) ℕ} {f : Pol → Bool}, PolRel (RepMod M) p P →
      run M z o ps p f = true →
        ∃ q, f q = true ∧ PolRel (RepMod M) q (P + img M z o (combine ps.terms)) := by
  have hM0 : 0 < M := by omega
  induction ps with
  | nil =>
    intro p P f hp h
    refine ⟨p, h, ?_⟩
    rw [show combine Parts.nil.terms = 0 from rfl, map_zero, add_zero]
    exact hp
  | plain q n l r ih =>
    intro p P f hp h
    obtain ⟨s, h1, h2⟩ := sumTabs_rel hM0 (fun t => cells_rel (z := z) (o := o) hM0 t)
      (f := fun s => force (q.val M z) fun v => forceP (merge (adM M) p (timesP M v s)) fun p =>
        run M z o r p f) h
    rw [force_eq, forceP_eq] at h1
    have h3 : ((tabs l).map fun t => img M z o (labels t)).sum = img M z o (sumLabels l) := by
      rw [sumLabels, map_list_sum, List.map_map]; rfl
    rw [h3] at h2
    obtain ⟨u, h4, h5⟩ := ih hok (step_rel hM0 (q := q) hp h2) h1
    refine ⟨u, h4, ?_⟩
    rw [show combine (Parts.plain q n l r).terms = scale q.poly (sumLabels l) + combine r.terms from
      combine_cons _ _, map_add, ← add_assoc]
    exact h5
  | deriv q a b c n l r ih =>
    intro p P f hp h
    obtain ⟨⟨⟨ha, hb, hc⟩, _⟩, hok⟩ := hok
    obtain ⟨s, h1, h2⟩ := sumTabs_rel hM0
      (fun t => slope_rel (z := z) (o := o) hM ha hb hc t)
      (f := fun s => force (q.val M z) fun v => forceP (merge (adM M) p (timesP M v s)) fun p =>
        run M z o r p f) h
    rw [force_eq, forceP_eq] at h1
    have h3 : ((tabs l).map fun t => img M z o (slope a b c (labels t))).sum =
        img M z o (slope a b c (sumLabels l)) := by
      rw [sumLabels, slope_sum, map_list_sum, List.map_map, List.map_map]; rfl
    rw [h3] at h2
    obtain ⟨u, h4, h5⟩ := ih hok (step_rel hM0 (q := q) hp h2) h1
    refine ⟨u, h4, ?_⟩
    rw [show combine (Parts.deriv q a b c n l r).terms =
      scale q.poly (slope a b c (sumLabels l)) + combine r.terms from
      combine_cons _ _, map_add, ← add_assoc]
    exact h5

/-- What the bound of one list means. -/
theorem partSize_spec {kb k : ℕ} {q : Coef} {l : Tabs} (h : partSize kb k q l < 2 ^ 58) :
    q.deg ≤ 5 ∧ partSize kb k q l = k * q.size * weight 5 kb (5 - q.deg + 1) l ∧ 1 ≤ q.size := by
  by_cases h1 : q.deg ≤ 5
  · by_cases h2 : 1 ≤ q.size
    · refine ⟨h1, ?_, h2⟩
      rw [partSize, show Nat.ble q.deg 5 = true by simpa using h1,
        show Nat.ble 1 q.size = true by simpa using h2]
      rfl
    · rw [partSize, show Nat.ble q.deg 5 = true by simpa using h1, ble_false h2] at h
      exact absurd h (by norm_num)
  · rw [partSize, ble_false h1] at h
    exact absurd h (by norm_num)

/-- The derivative of a list as an additive map. -/
def slopeHom (a b c : ℕ) : (ℕ →₀ Polynomial ℤ) →+ (ℕ →₀ Polynomial ℤ) where
  toFun := slope a b c
  map_zero' := Finsupp.sum_zero_index
  map_add' := slope_add a b c

/-- The polynomials in `d - 4` as polynomials in `d`. -/
def back : (ℕ →₀ Polynomial ℤ) →+ (ℕ →₀ Polynomial ℤ) :=
  Finsupp.mapRange.addMonoidHom (Polynomial.compRingHom (Polynomial.X - 4)).toAddMonoidHom

theorem back_apply (L : ℕ →₀ Polynomial ℤ) (κ : ℕ) :
    back L κ = (L κ).comp (Polynomial.X - 4) := by simp [back]

theorem small_single {n b : ℕ} {P : Polynomial ℤ} (h : Small n b P) (κ κ' : ℕ) :
    Small n b (Finsupp.single κ P κ') := by
  classical
  rw [Finsupp.single_apply]
  split
  exacts [h, small_zero _ _]

theorem bounded_id : Bounded Polynomial.X 1 (AddMonoidHom.id _) := fun n b P h κ κ' => by
  rw [Polynomial.comp_X] at h
  rw [one_mul]
  exact small_single h κ κ'

theorem bounded_back : Bounded (Polynomial.X - 4) 1 back := fun n b P h κ κ' => by
  classical
  rw [one_mul, back_apply, Finsupp.single_apply]
  split
  · exact h
  · rw [Polynomial.zero_comp]; exact small_zero _ _

theorem bounded_slope (a b c : ℕ) : Bounded Polynomial.X 128 (slopeHom a b c) := by
  intro n B P h κ κ'
  rw [Polynomial.comp_X] at h
  have h1 (x : ℕ) (r : ℕ) : Small n (18 * B)
      (Finsupp.single r (Polynomial.C (2 * ((x % 16 : ℕ) - 6 : ℤ)) * P) κ') :=
    small_single (((small_C _).mul h).mono (by omega)
      (Nat.mul_le_mul_right _ (by have := Nat.mod_lt x (show 0 < 16 by norm_num); omega))) _ _
  have h2 (x : ℕ) (r : ℕ) : Small n (15 * B)
      (Finsupp.single r (Polynomial.C ((x % 16 : ℕ) - 15 : ℤ) * P) κ') :=
    small_single (((small_C _).mul h).mono (by omega)
      (Nat.mul_le_mul_right _ (by have := Nat.mod_lt x (show 0 < 16 by norm_num); omega))) _ _
  change Small n _ (slope a b c (.single κ P) κ')
  rw [slope_single]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finsupp.add_apply]
  exact (((h1 _ _).add ((h1 _ _).add (h1 _ _))).add (h2 _ _)).mono le_rfl (by omega)

theorem small_X4 : Small 1 1 (Polynomial.X - 4 : Polynomial ℤ) := small_X 4

theorem small_X5 : Small 1 5 (Polynomial.X : Polynomial ℤ) := by
  have h := small_X 0
  rw [Polynomial.C_0, sub_zero Polynomial.X] at h
  exact h

/-- A bound for one list with its coefficient. -/
theorem small_part {kb k : ℕ} {q : Coef} {l : Tabs}
    {φ : (ℕ →₀ Polynomial ℤ) →+ (ℕ →₀ Polynomial ℤ)} (hφ : Bounded Polynomial.X k φ) (hk : 1 ≤ k)
    (h : partSize kb k q l < 2 ^ 58) (κ : ℕ) :
    Small 5 (partSize kb k q l) (scale q.poly (φ (sumLabels l)) κ) ∧
      weight 5 kb (5 - q.deg + 1) l < 2 ^ 58 := by
  obtain ⟨h1, h2, h3⟩ := partSize_spec h
  rw [h2] at h ⊢
  have h4 : weight 5 kb (5 - q.deg + 1) l < 2 ^ 58 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos hk h3)) h
  refine ⟨?_, h4⟩
  rw [scale_apply]
  exact ((small_coef q).mul (small_sumLabels h4 small_X5 (by norm_num) hφ κ)).mono (by omega)
    (le_of_eq (by ring))

/-- **The bound for the sum**, and the labels of the sum. -/
theorem small_combine (ps : Parts) (hok : ps.Ok) (h : ps.size < 2 ^ 58) (κ : ℕ) :
    Small 5 ps.size (combine ps.terms κ) ∧ (combine ps.terms κ ≠ 0 → κ < 16 ^ 14) := by
  induction ps with
  | nil => exact ⟨small_zero _ _, fun h => absurd rfl h⟩
  | plain q n l r ih =>
    have e : (Parts.plain q n l r).size = partSize 56 1 q l + r.size := rfl
    rw [e] at h ⊢
    obtain ⟨h1, h2⟩ := ih hok (by omega)
    obtain ⟨h3, h4⟩ := small_part bounded_id le_rfl (show partSize 56 1 q l < 2 ^ 58 by omega) κ
    rw [show combine (Parts.plain q n l r).terms = scale q.poly (sumLabels l) + combine r.terms from
      combine_cons _ _, Finsupp.add_apply]
    refine ⟨h3.add h1, fun h5 => ?_⟩
    by_cases h6 : sumLabels l κ = 0
    · rw [scale_apply, h6, mul_zero, zero_add] at h5
      exact h2 h5
    · exact (sumLabels_lt h4 κ h6).trans_le (by norm_num)
  | deriv q a b c n l r ih =>
    have e : (Parts.deriv q a b c n l r).size = partSize 64 128 q l + r.size := rfl
    rw [e] at h ⊢
    obtain ⟨h1, h2⟩ := ih hok.2 (by omega)
    obtain ⟨h3, h4⟩ := small_part (bounded_slope a b c) (by norm_num)
      (show partSize 64 128 q l < 2 ^ 58 by omega) κ
    rw [show combine (Parts.deriv q a b c n l r).terms =
      scale q.poly (slope a b c (sumLabels l)) + combine r.terms from
      combine_cons _ _, Finsupp.add_apply]
    refine ⟨h3.add h1, fun h5 => ?_⟩
    by_cases h6 : slope a b c (sumLabels l) κ = 0
    · rw [scale_apply, h6, mul_zero, zero_add] at h5
      exact h2 h5
    · exact hok.1.2 κ h6

theorem two_pow_eq {M a e c E : ℕ} (ha : a = 2) (he : e = E) (hc : c = 1)
    (h : M = Nat.sub (Nat.pow a e) c) : M = 2 ^ E - 1 := by
  subst ha he hc
  exact h

theorem fifteen_le {M e : ℕ} (h : M = 2 ^ e - 1) (he : 4 ≤ e) : 15 ≤ M := by
  have h1 : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right two_pos he
  omega

theorem cast_two_pow {M e : ℕ} (h : M = 2 ^ e - 1) : (M : ℤ) = 2 ^ e - 1 := by
  rw [h, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rfl

theorem exists_of_force {α : Type} {n : ℕ} {f : ℕ → α} {a : α}
    (h : TraceKernel.force n f = a) : ∃ m, m = n ∧ f m = a := ⟨n, rfl, h⟩

/-- **The check of the sum.** If it succeeds, the sum of the lists with their coefficients is `u`
times the list `goal`, whose coefficients are polynomials in `d - 4`. -/
theorem checkParts_eq (ho : Set.InjOn o {κ | κ < 16 ^ 14}) {ps : Parts} (hok : ps.Ok) {u : ℕ}
    {goal : Tab} (h : checkParts o ps u goal = true) :
    combine ps.terms = scale (Polynomial.C (u : ℤ)) (back (labels goal)) := by
  rw [checkParts] at h
  generalize he : (nat_lit 361) = e at h
  obtain ⟨M, hM0, h⟩ := exists_of_force h
  have hM := two_pow_eq (E := 361) rfl he.symm rfl hM0
  set z : ℕ := 1152921504606846980 with hz
  have hb : ps.size + (u + 1) * weight 1 56 6 (.cons goal .nil) < 2 ^ 58 ∧
      run M z o ps .nil (fun p => forceP (timesP M u (cells M (z - 4) o (fun _ => 1) goal))
        fun q => same p q) = true := by
    change Bool.rec (motive := fun _ => Bool) false
        (run M z o ps .nil fun p => forceP (timesP M u (cells M (z - 4) o (fun _ => 1) goal))
          fun q => same p q)
        (Nat.blt (ps.size + (u + 1) * weight 1 56 6 (.cons goal .nil)) 288230376151711744) =
      true at h
    by_cases h2 : ps.size + (u + 1) * weight 1 56 6 (.cons goal .nil) < 288230376151711744
    · rw [show Nat.blt _ _ = true from Nat.ble_eq_true_of_le h2] at h
      exact ⟨h2, h⟩
    · rw [blt_false h2] at h
      exact absurd h (by simp)
  obtain ⟨h1, h2⟩ := hb
  have hM1 : 15 ≤ M := fifteen_le hM (by norm_num)
  have hM2 : 0 < M := by omega
  have hw : weight 1 56 6 (.cons goal .nil) ≤ (u + 1) * weight 1 56 6 (.cons goal .nil) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos u)
  have hg : weight 1 56 6 (.cons goal .nil) < 2 ^ 58 := by omega
  have hs : sumLabels (.cons goal .nil) = labels goal := by
    rw [sumLabels, tabs_cons, List.map_cons, List.sum_cons]
    exact add_zero _
  obtain ⟨p, h3, h4⟩ := parts_rel hM1 ps hok .nil h2
  rw [forceP_eq] at h3
  have h5 := eq_of_same h3
  rw [zero_add] at h4
  have h6 := timesP_rel hM2 u (cells_rel (z := z - 4) (o := o) hM2 goal)
  have e1 : img M (z - 4) o (labels goal) = img M z o (back (labels goal)) := by
    generalize labels goal = L
    induction L using Finsupp.induction_linear with
    | zero => simp
    | add L L' h h' => rw [map_add, map_add, map_add, h, h']
    | single κ P =>
      have e : back (.single κ P) = .single κ (P.comp (Polynomial.X - 4)) := by simp [back]
      rw [e, img_single, img_single, ev_apply, ev_apply, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_ofNat, hz]
      norm_num
  have e2 : (u : ZMod M) = ev M z (Polynomial.C (u : ℤ)) := by simp [ev]
  rw [e1, e2, ← img_scale, ← h5] at h6
  have h7 := polRel_unique h4 h6
  rw [← sub_eq_zero, ← map_sub] at h7
  rw [← sub_eq_zero]
  ext1 κ
  have h8 (κ : ℕ) : Small 5 (ps.size + u * weight 1 56 6 (.cons goal .nil))
      ((combine ps.terms - scale (Polynomial.C (u : ℤ)) (back (labels goal))) κ) := by
    rw [Finsupp.sub_apply, sub_eq_add_neg]
    refine (small_combine ps hok (by omega) κ).1.add (Small.neg ?_)
    rw [scale_apply, ← hs]
    have h9 := (small_C (u : ℤ)).mul (small_sumLabels hg small_X4 one_pos bounded_back κ)
    exact h9.mono (by norm_num) (by rw [one_mul, Int.natAbs_natCast])
  have h9 : ev M z ((combine ps.terms -
      scale (Polynomial.C (u : ℤ)) (back (labels goal))) κ) = 0 := by
    refine ev_eq_zero ho (fun κ hκ => ?_) h7 κ
    by_cases h10 : combine ps.terms κ = 0
    · rw [Finsupp.sub_apply, h10, zero_sub, neg_ne_zero, scale_apply, back_apply] at hκ
      have h11 : sumLabels (.cons goal .nil) κ ≠ 0 := fun h => hκ (by
        rw [← hs, h, Polynomial.zero_comp, mul_zero])
      exact (sumLabels_lt hg κ h11).trans_le (by norm_num)
    · exact (small_combine ps hok (by omega) κ).2 h10
  rw [Finsupp.zero_apply]
  refine (h8 κ).eq_zero (lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_succ u)) _) (h1.trans (by norm_num))) ?_
  rw [ev_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at h9
  have e3 : ((M : ℕ) : ℤ) = 2 ^ 361 - 1 := cast_two_pow hM
  have e4 : (2 : ℤ) ^ 60 + 4 = (z : ℤ) := by rw [hz]; norm_num
  rw [← e3, e4]
  exact h9

theorem scale_eq (q : Polynomial ℤ) (L : ℕ →₀ Polynomial ℤ) :
    scale q L = Finsupp.mapRange (fun P => q * P) (mul_zero _) L := by
  ext1 κ
  rw [scale_apply, Finsupp.mapRange_apply]

theorem back_eq (L : ℕ →₀ Polynomial ℤ) :
    back L = Finsupp.mapRange (fun P => P.comp (Polynomial.X - 4)) Polynomial.zero_comp L := by
  ext1 κ
  rw [back_apply, Finsupp.mapRange_apply]

theorem combine_ofFn {n : ℕ} (q : Fin n → Polynomial ℤ) (L : Fin n → ℕ →₀ Polynomial ℤ) :
    combine (List.ofFn fun j => (q j, L j)) =
      ∑ j, Finsupp.mapRange (fun P => q j * P) (mul_zero _) (L j) := by
  rw [combine, List.map_ofFn, List.sum_ofFn]
  exact sum_congr rfl fun j _ => scale_eq _ _

/-- **The order of the labels in the program separates them**: `mask` contains all bits of the
fourteen digits except those of the digits `a1` and `a2`. -/
theorem ord_injOn {mask a1 a2 : ℕ}
    (h : ∀ i < 56, mask.testBit i = true ∨ i / 4 = a1 ∨ i / 4 = a2) :
    Set.InjOn (TraceKernel.ord mask a1 a2) {κ | κ < 16 ^ 14} := by
  intro k hk k' hk' e
  have e1 (k : ℕ) : TraceKernel.ord mask a1 a2 k =
      (mask - (k &&& mask)) * 256 + (TraceKernel.dig k a1 * 16 + TraceKernel.dig k a2) := by
    change (mask - (k &&& mask)) <<< 8 + (TraceKernel.dig k a1 <<< 4 + TraceKernel.dig k a2) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hd (k a : ℕ) : TraceKernel.dig k a < 16 := by
    rw [dig_eq_div]; exact Nat.mod_lt _ (by norm_num)
  have hm (k : ℕ) : k &&& mask ≤ mask := Nat.and_le_right
  rw [e1, e1] at e
  have h1 := hd k a1
  have h2 := hd k a2
  have h3 := hd k' a1
  have h4 := hd k' a2
  have h5 := hm k
  have h6 := hm k'
  have h7 : k &&& mask = k' &&& mask := by omega
  have h8 : TraceKernel.dig k a1 = TraceKernel.dig k' a1 := by omega
  have h9 : TraceKernel.dig k a2 = TraceKernel.dig k' a2 := by omega
  have key (a i : ℕ) (hi : i / 4 = a) (h : TraceKernel.dig k a = TraceKernel.dig k' a) :
      k.testBit i = k'.testBit i := by
    have h10 (k : ℕ) : k.testBit i = (TraceKernel.dig k a).testBit (i % 4) := by
      rw [dig_eq_div, show (16 : ℕ) ^ a = 2 ^ (4 * a) by rw [pow_mul]; norm_num,
        show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        decide_eq_true (Nat.mod_lt i (by norm_num)), Bool.true_and,
        show i % 4 + 4 * a = i by omega]
    rw [h10, h10 k', h]
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 56
  · rcases h i hi with h10 | h10 | h10
    · have h11 := congrArg (fun k => k.testBit i) h7
      simpa only [Nat.testBit_and, h10, Bool.and_true] using h11
    · exact key a1 i h10 h8
    · exact key a2 i h10 h9
  · have h12 : 16 ^ 14 ≤ 2 ^ i :=
      le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (not_lt.1 hi))
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk h12),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hk' h12)]

end Check

end QED.FourLoop.TraceModel

end

end
