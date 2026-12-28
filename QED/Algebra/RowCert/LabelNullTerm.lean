/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelNull

/-!
# A combination of labels that is read off from the table of terms

A combination which only serves to prove others need not be written in Lean as a list of labels with
polynomials. Here it is defined from its terms in the table, which contain the labels and the values
of the polynomials at the large point of the box.

* `ByLabel.slot`: a digit in the base `2 ^ W`;
* `ByLabel.capOk`: the test of a mask. Its digits are below `2 ^ c`, where `c` is so small that the
  sum of all digits of a number below the mask can be computed as a remainder modulo `2 ^ W - 1`;
* `ByLabel.termSide`: **the combination** with the terms `q, q + 1, …` of the table;
* `ByLabel.termsRun`: the test of these terms. The digits are below the mask, the stored sums of
  the coefficients and the weights are correct, and no label is left out by the system;
* `ByLabel.termsRun_sound`: the template is this combination.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force force_eq rec_eq)

/-! ### Digits -/

/-- The digit `k` of `v` in the base `2 ^ W`. -/
def ByLabel.slot (W v k : ℕ) : ℕ := v / 2 ^ (W * k) % 2 ^ W

open ByLabel

theorem slot_land (W v M k : ℕ) : slot W (v &&& M) k = slot W v k &&& slot W M k := by
  rw [slot, Nat.and_div_two_pow, Nat.and_mod_two_pow, slot, slot]

theorem sum_slot (W v : ℕ) : ∀ n, ∑ k ∈ range n, slot W v k * (2 ^ W) ^ k = v % (2 ^ W) ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [sum_range_succ, sum_slot W v n, Nat.mod_pow_succ, slot, pow_mul, mul_comm]

theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∀ n,
    ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n, sum_range_succ]
    simp

theorem sum_modEq {m : ℕ} {f g : ℕ → ℕ} (h : ∀ k, f k ≡ g k [MOD m]) : ∀ n,
    ∑ k ∈ range n, f k ≡ ∑ k ∈ range n, g k [MOD m]
  | 0 => rfl
  | n + 1 => by
    rw [sum_range_succ, sum_range_succ]
    exact (sum_modEq h n).add (h n)

theorem sum_slot_mod {W v n : ℕ} (hv : v < (2 ^ W) ^ n)
    (hs : ∑ k ∈ range n, slot W v k < 2 ^ W - 1) :
    v % (2 ^ W - 1) = ∑ k ∈ range n, slot W v k := by
  have h1 : 2 ^ W ≡ 1 [MOD 2 ^ W - 1] :=
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl).symm
  have h2 : v ≡ ∑ k ∈ range n, slot W v k [MOD 2 ^ W - 1] := by
    conv_lhs => rw [← Nat.mod_eq_of_lt hv, ← sum_slot]
    refine sum_modEq (fun k => ?_) n
    simpa using (h1.pow k).mul_left (slot W v k)
  rw [h2, Nat.mod_eq_of_lt hs]

/-- **The test of the mask `M`** for the digits below `2 ^ c` of polynomials with the powers
`x ^ i`,
`i ≤ S - D`, and `y ^ j`, `j ≤ 1`. -/
def ByLabel.capOk (P : Box) (c M : ℕ) : Bool :=
  Nat.blt (Nat.mul (Nat.mul 2 P.S) (Nat.pow 2 c)) (Nat.pow 2 P.W) &&
    (Nat.blt M (Nat.pow (Nat.pow 2 P.W) (Nat.mul 2 P.S)) &&
      (List.range (Nat.mul 2 P.S)).all fun k => Nat.blt (slot P.W M k) (Nat.pow 2 c) &&
        (Nat.ble (Nat.add P.D (Nat.mod k P.S)) P.S || Nat.beq (slot P.W M k) 0))

section Digits

variable {P : Box} {c M v : ℕ}

/-- What the mask gives for a number `v`. -/
theorem slot_of_cap (hP : P.ok = true) (h : capOk P c M = true) (hv : v &&& M = v) :
    ∑ k ∈ range (2 * P.S), slot P.W v k * (2 ^ P.W) ^ k = v ∧
      v % (2 ^ P.W - 1) = ∑ k ∈ range (2 * P.S), slot P.W v k ∧
        ∀ k < 2 * P.S, P.S < P.D + k % P.S → slot P.W v k = 0 := by
  simp only [capOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h0 : 0 < P.S := by have := Box.dims hP; omega
  have h1 : 2 * P.S * 2 ^ c < 2 ^ P.W := Nat.blt_eq.mp h1
  have h2 : M < (2 ^ P.W) ^ (2 * P.S) := Nat.blt_eq.mp h2
  have hle (k : ℕ) : slot P.W v k ≤ slot P.W M k := by
    conv_lhs => rw [← hv, slot_land]
    exact Nat.and_le_right
  have hM : v < (2 ^ P.W) ^ (2 * P.S) := (hv ▸ Nat.and_le_right).trans_lt h2
  have h4 : ∑ k ∈ range (2 * P.S), slot P.W v k < 2 ^ P.W - 1 := by
    have h5 : ∑ k ∈ range (2 * P.S), slot P.W v k ≤ ∑ _k ∈ range (2 * P.S), (2 ^ c - 1) :=
      sum_le_sum fun k hk => (hle k).trans
        (Nat.le_sub_one_of_lt (Nat.blt_eq.mp (h3 k (mem_range.1 hk)).1))
    rw [sum_const, card_range, smul_eq_mul, Nat.mul_sub_one] at h5
    have h6 : 2 * P.S ≤ 2 * P.S * 2 ^ c := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  refine ⟨(sum_slot _ _ _).trans (Nat.mod_eq_of_lt hM), sum_slot_mod hM h4, fun k hk hk' => ?_⟩
  rcases (h3 k hk).2 with h5 | h5
  · exact absurd (Nat.le_of_ble_eq_true h5) (not_le.2 hk')
  · exact Nat.le_zero.1 ((hle k).trans (Nat.eq_of_beq_eq_true h5).le)

/-- The terms with the power `y ^ j` of the polynomial with the digits of `v`, times a sign. -/
def ByLabel.rowPoly (P : Box) (f : ℕ → ℤ) (v j : ℕ) : Poly :=
  (List.range (P.S - P.D + 1)).map fun i => (i, j, f (slot P.W v (i + P.S * j)))

/-- **The polynomial with the digits of `v`, minus the one with the digits of `v'`.** -/
def ByLabel.slotPoly (P : Box) (v v' : ℕ) : Poly :=
  (rowPoly P (fun a => (a : ℤ)) v 0 ++ rowPoly P (fun a => (a : ℤ)) v 1) ++
    (rowPoly P (fun a => -(a : ℤ)) v' 0 ++ rowPoly P (fun a => -(a : ℤ)) v' 1)

theorem mem_rowPoly {f : ℕ → ℤ} {j : ℕ} {u : ℕ × ℕ × ℤ} (h : u ∈ rowPoly P f v j) :
    u.1 ≤ P.S - P.D ∧ u.2.1 = j := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact ⟨Nat.lt_succ_iff.1 (List.mem_range.1 hi), rfl⟩

theorem mem_slotPoly {v' : ℕ} {u : ℕ × ℕ × ℤ} (h : u ∈ slotPoly P v v') :
    u.1 ≤ P.S - P.D ∧ u.2.1 ≤ 1 := by
  rw [slotPoly, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with (h | h) | (h | h) <;> exact (mem_rowPoly h).imp_right fun h => h.le.trans (by simp)

theorem value_append (c : Cfg) (f : ℤ → ℕ) (p p' : Poly) :
    c.value f (p ++ p') = c.value f p + c.value f p' := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons u p ih =>
    change f u.2.2 * (c.X ^ u.1 * c.Y ^ u.2.1) + c.value f (p ++ p') =
      f u.2.2 * (c.X ^ u.1 * c.Y ^ u.2.1) + c.value f p + _
    rw [ih, add_assoc]

theorem normP_append (f : ℤ → ℕ) (p p' : Poly) : normP f (p ++ p') = normP f p + normP f p' := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons u p ih =>
    change f u.2.2 + normP f (p ++ p') = f u.2.2 + normP f p + _
    rw [ih, add_assoc]

theorem value_eq_sum (c : Cfg) (f : ℤ → ℕ) (p : Poly) :
    c.value f p = (p.map fun u => f u.2.2 * (c.X ^ u.1 * c.Y ^ u.2.1)).sum := by
  induction p with
  | nil => rfl
  | cons u p ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

theorem normP_eq_sum (f : ℤ → ℕ) (p : Poly) : normP f p = (p.map fun u => f u.2.2).sum := by
  induction p with
  | nil => rfl
  | cons u p ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

/-- A sum over all digits, if only those with the powers `x ^ i`, `i ≤ S - D`, are not zero. -/
theorem sum_slots (hD : 1 ≤ P.D) (hS : P.D ≤ P.S) {F : ℕ → ℕ}
    (h0 : ∀ k < 2 * P.S, P.S < P.D + k % P.S → F k = 0) :
    ∑ i ∈ range (P.S - P.D + 1), F (i + P.S * 0) + ∑ i ∈ range (P.S - P.D + 1), F (i + P.S * 1) =
      ∑ k ∈ range (2 * P.S), F k := by
  have key (j : ℕ) (hj : j < 2) : ∑ i ∈ range (P.S - P.D + 1), F (i + P.S * j) =
      ∑ i ∈ range P.S, F (i + P.S * j) := by
    refine sum_subset (range_subset_range.2 (by omega)) fun i hi hi' => ?_
    rw [mem_range] at hi hi'
    refine h0 _ ?_ ?_
    · have : P.S * j ≤ P.S * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      omega
  rw [key 0 two_pos, key 1 one_lt_two, two_mul, sum_range_add]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_comm P.S]

/-- The values and the sums of the coefficients of the polynomial. -/
theorem slotPoly_spec (hP : P.ok = true) (h : capOk P c M = true) {v' : ℕ} (hv : v &&& M = v)
    (hv' : v' &&& M = v') :
    P.cfg.value posI (slotPoly P v v') = v ∧ P.cfg.value negI (slotPoly P v v') = v' ∧
      normP posI (slotPoly P v v') = v % (2 ^ P.W - 1) ∧
        normP negI (slotPoly P v v') = v' % (2 ^ P.W - 1) := by
  obtain ⟨-, -, -, hD, hS, -⟩ := Box.dims hP
  have hX : P.cfg.X = 2 ^ P.W := Nat.one_shiftLeft _
  have hY : P.cfg.Y = 2 ^ (P.W * P.S) := Nat.one_shiftLeft _
  have e1 (a : ℕ) : posI (a : ℤ) = a := rfl
  have e2 (a : ℕ) : negI (a : ℤ) = 0 := rfl
  have e3 (a : ℕ) : posI (-(a : ℤ)) = 0 := by cases a <;> rfl
  have e4 (a : ℕ) : negI (-(a : ℤ)) = a := by cases a <;> rfl
  have hv1 (f : ℤ → ℕ) (g : ℕ → ℤ) (w j : ℕ) : P.cfg.value f (rowPoly P g w j) =
      ∑ i ∈ range (P.S - P.D + 1),
        f (g (slot P.W w (i + P.S * j))) * (2 ^ P.W) ^ (i + P.S * j) := by
    rw [value_eq_sum, rowPoly, List.map_map, sum_map_range]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    rw [hX, hY, pow_add, pow_mul (2 ^ P.W) P.S j, ← pow_mul 2 P.W P.S]
  have hn1 (f : ℤ → ℕ) (g : ℕ → ℤ) (w j : ℕ) : normP f (rowPoly P g w j) =
      ∑ i ∈ range (P.S - P.D + 1), f (g (slot P.W w (i + P.S * j))) := by
    rw [normP_eq_sum, rowPoly, List.map_map, sum_map_range]
    rfl
  obtain ⟨a1, a2, a3⟩ := slot_of_cap hP h hv
  obtain ⟨b1, b2, b3⟩ := slot_of_cap hP h hv'
  simp only [slotPoly, value_append, normP_append, hv1, hn1, e1, e2, e3, e4, zero_mul,
    sum_const_zero, add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_slots (F := fun k => slot P.W v k * (2 ^ P.W) ^ k) hD hS
      fun k hk hk' => by rw [a3 k hk hk', zero_mul], a1]
  · rw [sum_slots (F := fun k => slot P.W v' k * (2 ^ P.W) ^ k) hD hS
      fun k hk hk' => by rw [b3 k hk hk', zero_mul], b1]
  · rw [sum_slots (F := slot P.W v) hD hS a3, a2]
  · rw [sum_slots (F := slot P.W v') hD hS b3, b2]

end Digits

/-! ### The terms -/

/-- The label and the polynomial of the term `x`. The number `b` is that of the shift zero. -/
noncomputable def ByLabel.termPair (P : Box) (b : ℕ) (x : Term) : ℕ × Poly :=
  Term.rec (motive := fun _ => ℕ × Poly) (fun _ _ => (0, [])) (fun _ _ => (0, []))
    (fun _ _ => (0, [])) (fun _ _ => (0, [])) (fun _ _ _ => (0, [])) (fun _ _ _ => (0, []))
    (fun _ _ _ _ _ => (0, [])) (fun _ _ _ _ => (0, []))
    (fun d p _ p' _ => (d - b, slotPoly P (p >>> 64) (p' >>> 64))) (0, []) x

/-- **The combination with the `n` terms `q, q + 1, …`** of the template `o`. -/
noncomputable def ByLabel.termSide (P : Box) (look : ℕ → Term) (o q n : ℕ) : Side :=
  (List.range n).map fun i => termPair P ((2 ^ 20 - o) * R0) (look (q + i))

/-- The test of a term. Continues with its weight. -/
noncomputable def ByLabel.termRun (zero : ℕ → Bool) (M m b : ℕ) (x : Term) (k : ℕ → Bool) :
    Bool :=
  Term.rec (motive := fun _ => Bool) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ => false)
    (fun d p q p' q' => cif Nat.ble b d then force (Nat.sub d b) fun L =>
      cif Nat.blt L (nat_lit 4611686018427387904) then cif zero L then false else
        force (Nat.shiftRight p (nat_lit 64)) fun v => cif Nat.beq (Nat.land v M) v then
          cif Nat.beq (Nat.mod v m) q then
            force (Nat.shiftRight p' (nat_lit 64)) fun v' => cif Nat.beq (Nat.land v' M) v' then
              cif Nat.beq (Nat.mod v' m) q' then force (Nat.add q q') fun s =>
                cif Nat.ble s (nat_lit 68719476736) then
                  force (Nat.succ (Nat.shiftRight s (nat_lit 12))) k
                else false else false else false else false else false else false else false)
    false x

/-- **The test of the `n` terms** `q, q + 1, …` of the template `o`, with the sum `w` of their
weights and the mask `M`. -/
noncomputable def ByLabel.termsRun (P : Box) (zero : ℕ → Bool) (M : ℕ) (look : ℕ → Term)
    (o q n w : ℕ) : Bool :=
  cif Nat.blt o (nat_lit 1048576) then
    force (Nat.mul (Nat.sub (nat_lit 1048576) o) R0) fun b =>
      force (Nat.sub (Nat.pow (nat_lit 2) P.W) (nat_lit 1)) fun m =>
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ s => Nat.beq s w)
          (fun _ ih q s => termRun zero M m b (look q) fun a => force (Nat.succ q) fun q =>
            force (Nat.add s a) fun s => step (ih q s)) n q (nat_lit 0) else false

variable {P : Box} {zero : ℕ → Bool} {c M o b : ℕ}

theorem termRun_sound (hP : P.ok = true) (hM : capOk P c M = true) (ho : o < 2 ^ 20)
    (hb : b = (2 ^ 20 - o) * R0) {x : Term} {k : ℕ → Bool}
    (h : termRun zero M (2 ^ P.W - 1) b x k = true) :
    ((bkD P o (termPair P b x)).d = x.d ∧ (bkD P o (termPair P b x)).Runs P.cfg x ∧
      (bkD P o (termPair P b x)).Good P) ∧ zero (termPair P b x).1 = false ∧
        k ((bkD P o (termPair P b x)).wt 0) = true := by
  cases x with
  | bk d p q p' q' =>
    obtain ⟨h1, h⟩ := of_cif h
    rw [force_eq] at h
    obtain ⟨h2, h⟩ := of_cif h
    cases h3 : zero (Nat.sub d b) with
    | true => rw [h3] at h; exact absurd h Bool.false_ne_true
    | false =>
    rw [h3] at h
    replace h : force (Nat.shiftRight p 64) _ = true := h
    rw [force_eq] at h
    obtain ⟨h4, h⟩ := of_cif h
    obtain ⟨h5, h⟩ := of_cif h
    rw [force_eq] at h
    obtain ⟨h6, h⟩ := of_cif h
    obtain ⟨h7, h⟩ := of_cif h
    rw [force_eq] at h
    obtain ⟨h8, h⟩ := of_cif h
    rw [force_eq] at h
    have h1 : b ≤ d := Nat.le_of_ble_eq_true h1
    have h2 : d - b < 2 ^ 62 := Nat.le_of_ble_eq_true h2
    have h5 : p >>> 64 % (2 ^ P.W - 1) = q := Nat.eq_of_beq_eq_true h5
    have h7 : p' >>> 64 % (2 ^ P.W - 1) = q' := Nat.eq_of_beq_eq_true h7
    have h8 : q + q' ≤ 2 ^ 36 := Nat.le_of_ble_eq_true h8
    obtain ⟨a1, a2, a3, a4⟩ := slotPoly_spec hP hM (Nat.eq_of_beq_eq_true h4)
      (Nat.eq_of_beq_eq_true h6)
    have a3 : normP posI (slotPoly P (p >>> 64) (p' >>> 64)) = q := a3.trans h5
    have a4 : normP negI (slotPoly P (p >>> 64) (p' >>> 64)) = q' := a4.trans h7
    have hD := (Box.dims hP).2.2.2.2.1
    have hd : (bkD P o (d - b, slotPoly P (p >>> 64) (p' >>> 64))).d = d :=
      shift_toNat ho (by rw [← hb]; omega)
    refine ⟨⟨hd, runs_bk hd a1.symm a3.symm a2.symm a4.symm,
      good_blk hP ho ?_ (fun u hu => ?_) ?_⟩, h3, ?_⟩
    · rw [Nat.abs_cast]
      exact_mod_cast h2
    · have := (mem_slotPoly hu).1
      omega
    · exact (congrArg₂ (· + ·) a3 a4).trans_le h8
    · have e : (bkD P o (d - b, slotPoly P (p >>> 64) (p' >>> 64))).wt 0 =
          ((q + q') >>> 12).succ := by
        change 1 + (normP posI (slotPoly P (p >>> 64) (p' >>> 64)) +
          normP negI (slotPoly P (p >>> 64) (p' >>> 64))) / 4096 = _
        rw [a3, a4, Nat.shiftRight_eq_div_pow, add_comm]
      exact e ▸ h
  | _ => exact absurd h Bool.false_ne_true

/-- **An accepted list of terms.** The template is the combination `termSide`, no label of it is
left out by the system, and the polynomials have at most the degree one in `y`. -/
theorem termsRun_sound (hP : P.ok = true) (hM : capOk P c M = true) {look : ℕ → Term} {q n w : ℕ}
    (h : termsRun P zero M look o q n w = true) : o < 2 ^ 20 ∧
      IsTpl P look o q n (fun _ => 0) (fun _ => w) (fun κ => κ = 0)
        (fun _ => sideF (termSide P look o q n)) ∧
      (∀ u ∈ termSide P look o q n, zero u.1 = false) ∧
        ∀ u ∈ termSide P look o q n, ∀ v ∈ u.2, v.2.1 ≤ 1 := by
  obtain ⟨h1, h⟩ := of_cif h
  rw [force_eq, force_eq] at h
  have ho : o < 2 ^ 20 := Nat.le_of_ble_eq_true h1
  set b := (2 ^ 20 - o) * R0 with hb
  have key : ∀ (n q s : ℕ), Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ s => Nat.beq s w)
      (fun _ ih q s => termRun zero M (2 ^ P.W - 1) b (look q) fun a => force (Nat.succ q) fun q =>
        force (Nat.add s a) fun s => step (ih q s)) n q s = true →
      (∀ i < n, ((bkD P o (termPair P b (look (q + i)))).d = (look (q + i)).d ∧
        (bkD P o (termPair P b (look (q + i)))).Runs P.cfg (look (q + i)) ∧
        (bkD P o (termPair P b (look (q + i)))).Good P) ∧
          zero (termPair P b (look (q + i))).1 = false) ∧
      s + ∑ i ∈ range n, (bkD P o (termPair P b (look (q + i)))).wt 0 = w := by
    intro n
    induction n with
    | zero => exact fun q s h => ⟨fun i hi => absurd hi (Nat.not_lt_zero i),
      Nat.eq_of_beq_eq_true h⟩
    | succ n ih =>
      intro q s h
      obtain ⟨h2, h3, h4⟩ := termRun_sound hP hM ho hb h
      rw [force_eq, force_eq] at h4
      obtain ⟨h5, h6⟩ := ih _ _ h4
      refine ⟨fun i hi => ?_, ?_⟩
      · cases i with
        | zero => exact ⟨h2, h3⟩
        | succ i =>
          have h7 := h5 i (Nat.lt_of_succ_lt_succ hi)
          rwa [show q.succ + i = q + (i + 1) by omega] at h7
      · rw [sum_range_succ', ← h6]
        simp only [show ∀ i, q.succ + i = q + (i + 1) by omega, Nat.add_eq, Nat.add_zero]
        omega
  obtain ⟨h2, h3⟩ := key n q 0 h
  refine ⟨ho, ⟨fun i => bkD P o (termPair P b (look (q + i))), fun i hi => ⟨rfl, (h2 i hi).1⟩, ?_⟩,
    fun u hu => ?_, fun u hu v hv => ?_⟩
  · rintro κ rfl
    refine ⟨?_, (Nat.zero_add _).symm.trans h3⟩
    rw [sideF, termSide, List.map_map, sum_map_range]
    refine sum_congr rfl fun i _ => ?_
    simp [bkD, TermD.lab, TermD.blk, hb]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
    exact (h2 i (List.mem_range.1 hi)).2
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    generalize look (q + i) = x at hv
    cases x with
    | bk d p q p' q' => exact (mem_slotPoly hv).2
    | _ => exact absurd hv List.not_mem_nil

end QED.Algebra.RowCert

end
