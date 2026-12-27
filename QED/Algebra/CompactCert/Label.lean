/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Arith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Compact certificates: packed index vectors and coefficients

An index vector with `N` components between `-6` and `9` is packed into `N` digits of 4 bits. This
module proves what the kernel functions of `QED.Algebra.CompactCert.Core` compute with them: the
label of a term of a relation (`label_eq`), the coefficient of the term (`aff_codeAt`), and the test
for the sectors which vanish (`isZero_sound`).
-/

@[expose] public section

namespace QED.Algebra.CompactCert

/-! ### Digits -/

/-- The digit `j` of `k` in base 16. -/
def dgt (k j : ℕ) : ℕ := k / 16 ^ j % 16

theorem digit_eq (k j : ℕ) : digit k j = dgt k j := by
  change (k >>> (4 * j)) % 16 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; rfl

theorem dgt_zero (k : ℕ) : dgt k 0 = k % 16 := by simp [dgt]

theorem dgt_succ (k j : ℕ) : dgt k (j + 1) = dgt (k / 16) j := by
  unfold dgt; rw [pow_succ', Nat.div_div_eq_div_mul]

theorem dgt_lt (k j : ℕ) : dgt k j < 16 := Nat.mod_lt _ (by norm_num)

theorem lim_eq (N : ℕ) : lim N = 16 ^ N := by
  change 1 <<< (4 * N) = _
  rw [Nat.one_shiftLeft, pow_mul]; rfl

/-- The index vector packed as `k`. -/
def idx (N k : ℕ) (j : Fin N) : ℤ := (dgt k j : ℤ) - 6

/-- The vector with the components `l`. -/
def vec (N : ℕ) (l : List ℤ) (j : Fin N) : ℤ := l.getD j 0

/-- The number of the relation of a row. -/
def opOf (N k : ℕ) : ℕ := k / 16 ^ N

theorem inner_sound (m : ℕ) : ∀ N k, inner m N k = true → ∀ j < N, m ≤ dgt k j ∧ dgt k j + m ≤ 14
  | 0, _, _, j, hj => absurd hj j.not_lt_zero
  | N + 1, k, h, j, hj => by
    have h1 : force (k % 16) (fun d => (cif Nat.ble m d then cif Nat.ble (Nat.add d m) 14 then
      force (k >>> 4) (inner m N) else false else false : Bool)) = true := h
    rw [force_eq, rec_eq, rec_eq, force_eq] at h1
    split_ifs at h1 with h2 h3
    rw [Nat.ble_eq] at h2 h3
    rcases j with _ | j
    · rw [dgt_zero]; exact ⟨h2, h3⟩
    · rw [dgt_succ]
      rw [Nat.shiftRight_eq_div_pow] at h1
      exact inner_sound m N _ h1 j (by omega)

theorem shOk_cons {m N : ℕ} {s : ℤ} {l : List ℤ} (h : shOk m (N + 1) (s :: l) = true) :
    s.natAbs ≤ m ∧ shOk m N l = true := by
  have h1 : (Nat.beq (List.rec 0 (fun _ _ n => n + 1) l + 1) (N + 1) && (Nat.ble s.natAbs m &&
    (List.rec true (fun s _ ih => Bool.and (Nat.ble (Int.natAbs s) m) ih) l : Bool))) = true := h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h1
  refine ⟨h1.2.1, ?_⟩
  have h2 : (Nat.beq (List.rec 0 (fun _ _ n => n + 1) l) N &&
    (List.rec true (fun s _ ih => Bool.and (Nat.ble (Int.natAbs s) m) ih) l : Bool)) = true := by
    simp only [Bool.and_eq_true, Nat.beq_eq]
    exact ⟨Nat.succ_injective h1.1, h1.2.2⟩
  exact h2

theorem shOk_nil {m N : ℕ} (h : shOk m N [] = true) : N = 0 := by
  have h1 : (Nat.beq 0 N && true) = true := h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h1
  exact h1.1.symm

theorem shOk_zero {m : ℕ} {s : ℤ} {l : List ℤ} : shOk m 0 (s :: l) ≠ true := by
  intro h
  have h1 : (Nat.beq (List.rec 0 (fun _ _ n => n + 1) l + 1) 0 && _) = true := h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h1
  exact absurd h1.1 (Nat.succ_ne_zero _)

theorem shPack_cons (s : ℤ) (l : List ℤ) : shPack (s :: l) = (s + 6).toNat + 16 * shPack l := rfl

theorem zeroLab_succ (N : ℕ) : zeroLab (N + 1) = 6 + 16 * zeroLab N := rfl

/-- The shifted label. -/
theorem shift_exists {m : ℕ} (hm : m ≤ 6) : ∀ (N : ℕ) (sh : List ℤ) (k : ℕ),
    shOk m N sh = true → (∀ j < N, m ≤ dgt k j ∧ dgt k j + m ≤ 14) →
    ∃ l, l < 16 ^ N ∧ l + zeroLab N = k % 16 ^ N + shPack sh ∧
      ∀ j < N, (dgt l j : ℤ) = dgt k j + sh.getD j 0 ∧ dgt l j ≤ 14
  | N, [], k, h, _ => by
    obtain rfl := shOk_nil h
    exact ⟨0, by simp, by simp [Nat.mod_one]; rfl, fun j hj => absurd hj j.not_lt_zero⟩
  | 0, s :: sh, k, h, _ => absurd h shOk_zero
  | N + 1, s :: sh, k, h, hk => by
    obtain ⟨hs, hsh⟩ := shOk_cons h
    obtain ⟨l, hl, e, hd⟩ := shift_exists hm N sh (k / 16) hsh fun j hj => by
      rw [← dgt_succ]; exact hk (j + 1) (by omega)
    have h0 := hk 0 (by omega)
    rw [dgt_zero] at h0
    obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = (k % 16 : ℕ) + s :=
      ⟨((k % 16 : ℕ) + s).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hc14 : c ≤ 14 := by omega
    have hdiv : (c + 16 * l) / 16 = l := by omega
    refine ⟨c + 16 * l, by rw [pow_succ']; omega, ?_, fun j hj => ?_⟩
    · rw [pow_succ', Nat.mod_mul, zeroLab_succ, shPack_cons]
      have : ((s + 6).toNat : ℤ) = s + 6 := Int.toNat_of_nonneg (by omega)
      omega
    · rcases j with _ | j
      · rw [dgt_zero, dgt_zero, List.getD_cons_zero]
        omega
      · rw [dgt_succ, dgt_succ, List.getD_cons_succ, hdiv]
        exact hd j (by omega)

theorem Term.delta_eq (N : ℕ) (t : Term) :
    t.delta N = (t.op + 1) * 16 ^ N + zeroLab N - shPack t.sh := by
  rw [← lim_eq]; rfl

/-- The label of the term `t` in the row `k`. -/
noncomputable def labOf (N k : ℕ) (t : Term) : ℕ := k + lim N - t.delta N

/-- The label of a term of the row `k`: it is in range, it determines `delta`, and it is the shifted
index vector. -/
theorem label_eq {m N k : ℕ} (hm : m ≤ 6) (hk : inner m N k = true) {t : Term}
    (ht : shOk m N t.sh = true) (ho : t.op = opOf N k) :
    labOf N k t < lim N ∧ k + lim N - labOf N k t = t.delta N ∧
      (∀ j < N, dgt (labOf N k t) j ≤ 14) ∧ idx N (labOf N k t) = idx N k + vec N t.sh := by
  obtain ⟨l, hl, e, hd⟩ := shift_exists hm N t.sh k ht (inner_sound m N k hk)
  have h1 := Nat.div_add_mod k (16 ^ N)
  have hL : labOf N k t = l := by
    rw [labOf, Term.delta_eq, lim_eq, ho, opOf, add_mul, one_mul, mul_comm (k / 16 ^ N)]
    omega
  refine ⟨by rw [hL, lim_eq]; exact hl, ?_, fun j hj => hL ▸ (hd j hj).2, ?_⟩
  · rw [hL, Term.delta_eq, lim_eq, ho, opOf, add_mul, one_mul, mul_comm (k / 16 ^ N)]
    omega
  · funext j
    have := (hd j j.2).1
    rw [hL]
    simp only [idx, vec, Pi.add_apply]
    omega

/-- A label in range which is reached from the row `k` by the number `delta` of a term belongs to
this term, and the term belongs to the relation of the row. -/
theorem label_unique {m N k l : ℕ} (hm : m ≤ 6) (hk : inner m N k = true) {t : Term}
    (ht : shOk m N t.sh = true) (hl : l < lim N) (hd : t.delta N = k + lim N - l) :
    t.op = opOf N k ∧ labOf N k t = l := by
  obtain ⟨l', hl', e, -⟩ := shift_exists hm N t.sh k ht (inner_sound m N k hk)
  have h1 := Nat.div_add_mod k (16 ^ N)
  have h2 : labOf N k t = l := by rw [labOf, hd]; omega
  refine ⟨show t.op = k / 16 ^ N from ?_, h2⟩
  rw [Term.delta_eq, lim_eq, add_mul, one_mul] at hd
  rw [lim_eq] at hl
  have h3 : 16 ^ N * t.op + l = 16 ^ N * (k / 16 ^ N) + l' := by
    rw [mul_comm (16 ^ N) t.op]; omega
  have h4 := congrArg (· / 16 ^ N) h3
  have hp : 0 < 16 ^ N := pow_pos (by norm_num) N
  simpa only [Nat.mul_add_div hp, Nat.div_eq_of_lt hl, Nat.div_eq_of_lt hl', add_zero] using h4

/-! ### Coefficients -/

section Coeff

variable {K : Type*} [CommRing K]

/-- One of `1, x, y, z`. -/
def var (x y z : K) : ℕ → K
  | 0 => 1
  | 1 => x
  | 2 => y
  | _ => z

/-- The component `j` of an index vector, or `1` if there is no such component. -/
def comp {N : ℕ} (n : Fin N → ℤ) (j : ℕ) : ℤ := if h : j < N then n ⟨j, h⟩ else 1

/-- The coefficient of a term at the index vector `n`. -/
def Term.coeff {N : ℕ} (t : Term) (x y z : K) (n : Fin N → ℤ) : K :=
  (t.lin.map fun u => (u.2.2 : K) * comp n u.2.1 * var x y z u.1).sum

/-- The sum which `Term.code` computes. -/
def codeZ (N k : ℕ) (lin : List (ℕ × ℕ × ℤ)) : ℤ :=
  List.rec (motive := fun _ => ℤ) (9223512776490647552 : ℤ) (fun u _ ih =>
    u.2.2 * ((2 ^ (16 * u.1) : ℕ) : ℤ) * comp (idx N k) u.2.1 + ih) lin

/-- The sum in `Term.code`, as it is written there. -/
noncomputable def codeI (N k : ℕ) (lin : List (ℕ × ℕ × ℤ)) : ℤ :=
  List.rec (motive := fun _ => ℤ) (Int.ofNat zeroCode) (fun u _ ih =>
    Int.add (Int.mul (Int.mul u.2.2 (Int.ofNat (Nat.shiftLeft 1 (Nat.mul 16 u.1))))
      (cif Nat.blt u.2.1 N then Int.subNatNat (digit k u.2.1) 6 else Int.ofNat 1)) ih) lin

theorem codeI_eq (N k : ℕ) : ∀ lin, codeI N k lin = codeZ N k lin
  | [] => rfl
  | u :: l => by
    have e1 : codeI N k (u :: l) = u.2.2 * ((1 <<< (16 * u.1) : ℕ) : ℤ) *
      (cif Nat.blt u.2.1 N then Int.subNatNat (digit k u.2.1) 6 else Int.ofNat 1 : ℤ) +
        codeI N k l := rfl
    have e2 : codeZ N k (u :: l) =
      u.2.2 * ((2 ^ (16 * u.1) : ℕ) : ℤ) * comp (idx N k) u.2.1 + codeZ N k l := rfl
    have e3 : (cif Nat.blt u.2.1 N then Int.subNatNat (digit k u.2.1) 6 else Int.ofNat 1 : ℤ) =
        comp (idx N k) u.2.1 := by
      rw [rec_eq]
      by_cases h : u.2.1 < N
      · have h' : Nat.blt u.2.1 N = true := by simpa using h
        rw [ite_eq_left h', comp, dite_eq_left h, digit_eq, Int.subNatNat_eq_coe]; rfl
      · have h' : ¬ Nat.blt u.2.1 N = true := by simpa using h
        rw [ite_eq_right h', comp, dite_eq_right h]; rfl
    rw [e1, e2, e3, Nat.one_shiftLeft, codeI_eq N k l]

theorem Term.code_eq (N k : ℕ) (t : Term) : t.code N k = (codeZ N k t.lin).toNat := by
  rw [← codeI_eq]; rfl

theorem comp_abs (N k j : ℕ) : |comp (idx N k) j| ≤ 9 := by
  unfold comp; split_ifs with h
  · have := dgt_lt k j
    simp only [idx]; rw [abs_le]; constructor <;> omega
  · norm_num

/-- The bound which is checked for the coefficients. -/
def linNorm (l : List (ℕ × ℕ × ℤ)) : ℕ :=
  List.rec 0 (fun u _ n => 9 * Int.natAbs u.2.2 + n) l

theorem codeZ_split (N k : ℕ) (x y z : K) : ∀ lin : List (ℕ × ℕ × ℤ), (∀ u ∈ lin, u.1 < 4) →
    ∃ a b c d : ℤ, codeZ N k lin = 9223512776490647552 + a + 65536 * b + 65536 ^ 2 * c +
        65536 ^ 3 * d ∧ |a| + |b| + |c| + |d| ≤ linNorm lin ∧
      (a + b * x + c * y + d * z : K) =
        (lin.map fun u => (u.2.2 : K) * comp (idx N k) u.2.1 * var x y z u.1).sum
  | [], _ => ⟨0, 0, 0, 0, by simp [codeZ], by simp [linNorm], by simp⟩
  | u :: lin, h => by
    obtain ⟨a, b, c, d, e1, e2, e3⟩ := codeZ_split N k x y z lin
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hu := h u List.mem_cons_self
    obtain ⟨i, j, w⟩ := u
    have hw : |w * comp (idx N k) j| ≤ 9 * (w.natAbs : ℤ) := by
      rw [abs_mul, Int.natCast_natAbs, mul_comm]
      exact mul_le_mul_of_nonneg_right (comp_abs N k j) (abs_nonneg w)
    have c1 : codeZ N k ((i, j, w) :: lin) =
      w * ((2 ^ (16 * i) : ℕ) : ℤ) * comp (idx N k) j + codeZ N k lin := rfl
    have c2 : (linNorm ((i, j, w) :: lin) : ℤ) = 9 * (w.natAbs : ℤ) + linNorm lin := by
      have : linNorm ((i, j, w) :: lin) = 9 * w.natAbs + linNorm lin := rfl
      rw [this]; push_cast; ring
    rw [c1, c2, e1, List.map_cons, List.sum_cons, ← e3]
    generalize comp (idx N k) j = v at *
    have t := fun r : ℤ => abs_add_le r (w * v)
    simp only at hu
    interval_cases i
    · exact ⟨a + w * v, b, c, d, by norm_num; ring, by linarith [t a],
        by push_cast [var]; ring⟩
    · exact ⟨a, b + w * v, c, d, by norm_num; ring, by linarith [t b],
        by push_cast [var]; ring⟩
    · exact ⟨a, b, c + w * v, d, by norm_num; ring, by linarith [t c],
        by push_cast [var]; ring⟩
    · exact ⟨a, b, c, d + w * v, by norm_num; ring, by linarith [t d],
        by push_cast [var]; ring⟩

theorem dig_split {a b c d : ℤ} (h : |a| + |b| + |c| + |d| ≤ 32000) (g : ℕ)
    (hg : g = (9223512776490647552 + a + 65536 * b + 65536 ^ 2 * c + 65536 ^ 3 * d).toNat) :
    affC g 0 = a ∧ affC g 16 = b ∧ affC g 32 = c ∧ affC g 48 = d := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hd := abs_nonneg d
  have ha' := abs_le.1 (show |a| ≤ 32000 by omega)
  have hb' := abs_le.1 (show |b| ≤ 32000 by omega)
  have hc' := abs_le.1 (show |c| ≤ 32000 by omega)
  have hd' := abs_le.1 (show |d| ≤ 32000 by omega)
  obtain ⟨a, rfl⟩ : ∃ a' : ℤ, a = a' - 32768 := ⟨a + 32768, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ a' : ℤ, b = a' - 32768 := ⟨b + 32768, by ring⟩
  obtain ⟨c, rfl⟩ : ∃ a' : ℤ, c = a' - 32768 := ⟨c + 32768, by ring⟩
  obtain ⟨d, rfl⟩ : ∃ a' : ℤ, d = a' - 32768 := ⟨d + 32768, by ring⟩
  lift a to ℕ using by omega
  lift b to ℕ using by omega
  lift c to ℕ using by omega
  lift d to ℕ using by omega
  have hg' : g = a + 65536 * b + 65536 ^ 2 * c + 65536 ^ 3 * d := by
    rw [hg]; omega
  have key : ∀ i, affC g i = ((g / 2 ^ i % 65536 : ℕ) : ℤ) - 32768 := fun i => by
    unfold affC
    have : dig g i = (g >>> i) % 65536 := rfl
    rw [this, Nat.shiftRight_eq_div_pow]
  simp only [key]
  norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem linOk_iff (l : List (ℕ × ℕ × ℤ)) :
    (List.rec true (fun u _ ih => Bool.and (Nat.blt u.1 4) ih) l : Bool) = true →
      ∀ u ∈ l, u.1 < 4 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    intro h
    have h' : (Nat.blt u.1 4 && _) = true := h
    rw [Bool.and_eq_true] at h'
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · simpa using h'.1
    · exact ih h'.2 v hv

theorem Term.ok_iff {m N : ℕ} {t : Term} (h : t.ok m N = true) :
    shOk m N t.sh = true ∧ (∀ u ∈ t.lin, u.1 < 4) ∧ linNorm t.lin ≤ 32000 := by
  have h' : (shOk m N t.sh && (_ && Nat.ble (linNorm t.lin) 32000)) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h'
  exact ⟨h'.1, linOk_iff _ h'.2.1, h'.2.2⟩

/-- The word of a coefficient denotes the coefficient. -/
theorem aff_code {m N k : ℕ} {t : Term} (h : t.ok m N = true) (x y z : K) :
    aff (t.code N k) x y z = t.coeff x y z (idx N k) := by
  obtain ⟨-, h2, h3⟩ := Term.ok_iff h
  obtain ⟨a, b, c, d, e1, e2, e3⟩ := codeZ_split N k x y z t.lin h2
  obtain ⟨ha, hb, hc, hd⟩ := dig_split (e2.trans (by exact_mod_cast h3)) (t.code N k)
    (by rw [Term.code_eq, e1])
  rw [aff, ha, hb, hc, hd, e3]; rfl

/-! ### The cached look-up of a coefficient -/

/-- The mask in `Term.mask`. -/
noncomputable def maskL (N : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℕ :=
  List.rec 0 (fun u _ ih => cif Nat.blt u.2.1 N
    then Nat.lor (Nat.shiftLeft 15 (Nat.mul 4 u.2.1)) ih else ih) l

theorem maskL_cons (N : ℕ) (u : ℕ × ℕ × ℤ) (l : List (ℕ × ℕ × ℤ)) :
    maskL N (u :: l) = if Nat.blt u.2.1 N = true then (15 <<< (4 * u.2.1)) ||| maskL N l
      else maskL N l :=
  rec_eq (Nat.blt u.2.1 N) ((15 <<< (4 * u.2.1)) ||| maskL N l) (maskL N l)

theorem testBit_mask (N j b : ℕ) (hj : j < N) (hb : b < 4) : ∀ l : List (ℕ × ℕ × ℤ),
    (∃ u ∈ l, u.2.1 = j) → (maskL N l).testBit (4 * j + b) = true
  | [], h => by simp at h
  | u :: l, h => by
    rw [maskL_cons]
    by_cases hu : u.2.1 = j
    · have h1 : Nat.blt u.2.1 N = true := by simpa [hu] using hj
      rw [ite_eq_left h1, Nat.testBit_or, hu, Nat.testBit_shiftLeft]
      have h3 : (15 : ℕ).testBit b = true := by interval_cases b <;> rfl
      simp [h3]
    · have h2 : ∃ u ∈ l, u.2.1 = j := by
        obtain ⟨v, hv, e⟩ := h
        rcases List.mem_cons.1 hv with rfl | hv
        · exact absurd e hu
        · exact ⟨v, hv, e⟩
      have ih := testBit_mask N j b hj hb l h2
      split_ifs
      · rw [Nat.testBit_or, ih, Bool.or_true]
      · exact ih

theorem dgt_testBit (k j b : ℕ) (hb : b < 4) : (dgt k j).testBit b = k.testBit (4 * j + b) := by
  have : dgt k j = k / 2 ^ (4 * j) % 2 ^ 4 := by rw [dgt, pow_mul]; rfl
  rw [this, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
  simp [hb]

theorem dgt_mask {N : ℕ} {t : Term} {u : ℕ × ℕ × ℤ} (hu : u ∈ t.lin) (hj : u.2.1 < N) (k : ℕ) :
    dgt (k &&& t.mask N) u.2.1 = dgt k u.2.1 := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < 4
  · rw [dgt_testBit _ _ _ hb, dgt_testBit _ _ _ hb, Nat.testBit_and]
    have : (t.mask N).testBit (4 * u.2.1 + b) = true :=
      testBit_mask N u.2.1 b hj hb t.lin ⟨u, hu, rfl⟩
    rw [this, Bool.and_true]
  · have h : ∀ k, (dgt k u.2.1).testBit b = false := fun k =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (dgt_lt k _)
        (show 2 ^ 4 ≤ 2 ^ b from Nat.pow_le_pow_right two_pos (by omega)))
    rw [h, h]

theorem codeZ_congr (N k k' : ℕ) : ∀ l : List (ℕ × ℕ × ℤ),
    (∀ u ∈ l, u.2.1 < N → dgt k u.2.1 = dgt k' u.2.1) → codeZ N k l = codeZ N k' l
  | [], _ => rfl
  | u :: l, h => by
    have ih := codeZ_congr N k k' l fun v hv => h v (List.mem_cons_of_mem _ hv)
    have e : ∀ k, codeZ N k (u :: l) =
      u.2.2 * ((2 ^ (16 * u.1) : ℕ) : ℤ) * comp (idx N k) u.2.1 + codeZ N k l := fun _ => rfl
    rw [e, e, ih]
    refine congrArg (fun a => u.2.2 * ((2 ^ (16 * u.1) : ℕ) : ℤ) * a + codeZ N k' l) ?_
    unfold comp; split_ifs with hj
    · simp only [idx, h u List.mem_cons_self hj]
    · rfl

theorem codeAt_eq (N k : ℕ) (t : Term) : t.codeAt N k = t.code N k := by
  unfold Term.codeAt
  rw [force_eq, Term.code_eq, Term.code_eq]
  exact congrArg Int.toNat (codeZ_congr N _ _ _ fun u hu hj => dgt_mask hu hj k)

theorem aff_codeAt {m N k : ℕ} {t : Term} (h : t.ok m N = true) (x y z : K) :
    aff (t.codeAt N k) x y z = t.coeff x y z (idx N k) := by
  rw [codeAt_eq, aff_code h]

theorem aff_zeroCode (x y z : K) : aff zeroCode x y z = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := dig_split (a := 0) (b := 0) (c := 0) (d := 0) (by simp) zeroCode
    (by norm_num [zeroCode])
  rw [aff, h0, h1, h2, h3]; simp

end Coeff

/-! ### Sectors -/

/-- One in every digit. -/
def onesN : ℕ → ℕ
  | 0 => 0
  | N + 1 => 1 + 16 * onesN N

theorem onesN_eq : ∀ N, 16 ^ N = 15 * onesN N + 1
  | 0 => rfl
  | N + 1 => by rw [pow_succ', onesN_eq N, onesN]; ring

theorem dgt_add_ones : ∀ (N l : ℕ), (∀ j < N, dgt l j ≤ 14) →
    ∀ j < N, dgt (l + onesN N) j = dgt l j + 1
  | 0, _, _, j, hj => absurd hj j.not_lt_zero
  | N + 1, l, h, j, hj => by
    have h0 := h 0 (by omega)
    rw [dgt_zero] at h0
    rw [onesN]
    rcases j with _ | j
    · rw [dgt_zero, dgt_zero]; omega
    · rw [dgt_succ, dgt_succ, show (l + (1 + 16 * onesN N)) / 16 = l / 16 + onesN N by omega]
      exact dgt_add_ones N (l / 16) (fun i hi => by rw [← dgt_succ]; exact h _ (by omega)) j
        (by omega)

theorem dgt_eight : ∀ (N j : ℕ), j < N → dgt (8 * onesN N) j = 8
  | 0, j, hj => absurd hj j.not_lt_zero
  | N + 1, j, hj => by
    rw [onesN]
    rcases j with _ | j
    · rw [dgt_zero]; omega
    · rw [dgt_succ, show 8 * (1 + 16 * onesN N) / 16 = 8 * onesN N by omega]
      exact dgt_eight N j (by omega)

theorem testBit_three (k j : ℕ) : k.testBit (4 * j + 3) = decide (8 ≤ dgt k j) := by
  rw [← dgt_testBit k j 3 (by norm_num)]
  have h := dgt_lt k j
  generalize dgt k j = d at *
  interval_cases d <;> rfl

theorem sector_testBit {N l j : ℕ} (h : ∀ j < N, dgt l j ≤ 14) (hj : j < N) :
    (sector N l).testBit (4 * j + 3) = decide (7 ≤ dgt l j) := by
  have e : lim N / 15 = onesN N := by rw [lim_eq, onesN_eq]; omega
  have : sector N l = (l + lim N / 15) &&& (8 * (lim N / 15)) := rfl
  rw [this, e, Nat.testBit_and, testBit_three, testBit_three, dgt_add_ones N l h j hj,
    dgt_eight N j hj]
  simp

/-- For one of the listed masks, no component in the mask is positive. The mask `z` contains the
component `j` if its bit `4 j + 3` is set. -/
def ZeroAt {N : ℕ} (zs : List ℕ) (n : Fin N → ℤ) : Prop :=
  ∃ z ∈ zs, ∀ j : Fin N, z.testBit (4 * j + 3) = true → n j ≤ 0

theorem zeroSec_sound (s : ℕ) : ∀ zs, zeroSec zs s = true → ∃ z ∈ zs, z &&& s = 0
  | [], h => by simp [zeroSec] at h
  | z :: zs, h => by
    have h' : (cif Nat.beq (z &&& s) 0 then true else zeroSec zs s : Bool) = true := h
    rw [rec_eq] at h'
    split_ifs at h' with h1
    · exact ⟨z, List.mem_cons_self, Nat.eq_of_beq_eq_true h1⟩
    · obtain ⟨w, hw, e⟩ := zeroSec_sound s zs h'
      exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

theorem isZero_sound {N l : ℕ} {zs : List ℕ} (h : ∀ j < N, dgt l j ≤ 14)
    (hz : isZero N zs l = true) : ZeroAt zs (idx N l) := by
  rw [isZero, force_eq] at hz
  obtain ⟨z, hz, e⟩ := zeroSec_sound _ _ hz
  refine ⟨z, hz, fun j hj => ?_⟩
  have h1 := congrArg (Nat.testBit · (4 * (j : ℕ) + 3)) e
  simp only [Nat.testBit_and, hj, Bool.true_and, Nat.zero_testBit, sector_testBit h j.2,
    decide_eq_false_iff_not] at h1
  simp only [idx]; omega

end QED.Algebra.CompactCert
