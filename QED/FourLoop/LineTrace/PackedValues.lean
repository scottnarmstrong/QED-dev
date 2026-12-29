/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedInstructionBlocks
public import QED.FourLoop.LineTrace.Trace

/-! # From the exact states to the states of LineTrace

A key is a code and fourteen exponents of scalar products, digits to the base 8; a coefficient is a
polynomial in `d - 4`. For given scalar products and a given dimension a sum of keys is a state of
LineTrace (`Phi`).

* `mon`: the product of the scalar products with the exponents of a key;
* `insT_phi`: **an instruction on a key is the operation of LineTrace on the code**, up to the grade
  `g`. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace (Data newT cutT tagT vecT openT closeT lift lift_single pas cutS
    cutS_eq)
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (NL)

/-! ### Constants of the program -/

theorem kv_gen : ∀ x < 5, ∀ m < 5, PackedTest.kv x m = 0 * 2 ^ PackedTest.E + PackedTest.gk x m :=
    by decide +kernel
theorem kv_idx : ∀ x < 5, ∀ q < 6, PackedTest.kv x (5 + q) = (x + 1) * 2 ^ (11 + 4 * q) *
    2 ^ PackedTest.E + 0 := by decide +kernel
theorem ko_gen : ∀ q < 6, ∀ m < 5, PackedTest.ko q m = (m + 1) * 2 ^ (11 + 4 * q) *
    2 ^ PackedTest.E + 0 := by decide +kernel
theorem ko_idx : ∀ q < 6, ∀ r < 6, PackedTest.ko q (5 + r) =
    ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) * 2 ^ PackedTest.E + 0 := by
      decide +kernel
/-- The generators of the scalar product with the number `p`. -/
def gpair : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3),
      (3, 4), (4, 4)]
theorem gk_cases : ∀ i < 5, ∀ j < 5, (i = 0 ∧ j = 0 ∧ PackedTest.gk i j = 0) ∨
    ∃ p < 14, PackedTest.gk i j = 8 ^ p ∧ gpair.getD p (0, 0) = (min i j, max i j) := by
      decide +kernel
theorem expo_lt : 2 ^ 42 + 2 ^ 42 = 2 ^ PackedTest.E := by decide +kernel
theorem digP_eq (q c : ℕ) : PackedTest.dig q c = QED.FourLoop.LineTrace.dig q c := by
  change c >>> (11 + 4 * q) &&& (2 ^ 4 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; rfl

attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### Exponents -/

theorem add_div_pow {e p p' : ℕ} (h : e / 8 ^ p % 8 ≤ 6) (hp : p < p') : (e + 8 ^ p) / 8 ^ p' =
    e / 8 ^ p' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hp
  rw [show p + n + 1 = p + (1 + n)
      by omega, pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (by positivity)]
  congr 1
  omega
theorem digit_add {e p : ℕ} (h : e / 8 ^ p % 8 ≤ 6) (p' : ℕ) :
    (e + 8 ^ p) / 8 ^ p' % 8 = e / 8 ^ p' % 8 + if p' = p then 1 else 0 := by
  rcases lt_trichotomy p' p with hp | rfl | hp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hp
    rw [ite_eq_right hp.ne, add_zero, show 8 ^ (p' + n + 1) = 8 * 8 ^ n *
        8 ^ p' by ring, Nat.add_mul_div_right _ _ (by positivity),
      Nat.add_mul_mod_self_left]
  · rw [ite_eq_left rfl, Nat.add_div_right _ (by positivity)]; omega
  · rw [ite_eq_right hp.ne', add_zero, add_div_pow h hp]

/-- The sum of the exponents. -/
def ds (e : ℕ) : ℕ := ∑ p ∈ range 14, e / 8 ^ p % 8
theorem digit_le {e p : ℕ} (hp : p < 14) : e / 8 ^ p % 8 ≤ ds e :=
  single_le_sum (f := fun p => e / 8 ^ p % 8) (fun _ _ => Nat.zero_le _) (mem_range.mpr hp)
theorem ds_add {e p : ℕ} (hp : p < 14) (h : e / 8 ^ p % 8 ≤ 6) : ds (e + 8 ^ p) = ds e + 1 := by
  rw [ds, ds, sum_congr rfl fun p' _ => digit_add h p', sum_add_distrib, sum_ite_eq',
      ite_eq_left (mem_range.mpr hp)]

/-- Exponents that can grow by one. -/
def Expo (e : ℕ) : Prop := e < 2 ^ 42 ∧ ds e ≤ 6
theorem Expo.lt {e : ℕ} (h : Expo e) : e < 2 ^ PackedTest.E := by
  rw [← expo_lt]
  exact h.1.trans_le (Nat.le_add_right _ _)
theorem Expo.add {e i j : ℕ} (h : Expo e) (hi : i < 5) (hj : j < 5) :
    e + PackedTest.gk i j < 2 ^ 42 ∧ ds (e + PackedTest.gk i j) ≤ ds e + 1 := by
  rcases gk_cases i hi j hj with ⟨_, _, h3⟩ | ⟨p, hp, h3, _⟩
  · rw [h3, add_zero]; exact ⟨h.1, Nat.le_succ _⟩
  · have h4 := (digit_le hp).trans h.2
    rw [h3, ds_add hp h4]
    refine ⟨?_, le_rfl⟩
    have h5 := add_div_pow h4 hp
    have h6 : e / 8 ^ 14 = 0 := Nat.div_eq_of_lt (by have := h.1; norm_num; omega)
    rw [h6] at h5
    have := (Nat.div_eq_zero_iff_lt (by positivity)).mp h5
    norm_num at this ⊢; exact this

section Data
variable {C : Type*} [CommRing C] (Δ : Data C)

/-- The scalar product with the number `p`. -/
def gv (p : ℕ) : C := Δ.gram (gpair.getD p (0, 0)).1 (gpair.getD p (0, 0)).2
/-- The monomial with the exponents `e`. -/
def mon (e : ℕ) : C := ∏ p ∈ range 14, gv Δ p ^ (e / 8 ^ p % 8)

variable {Δ} in
theorem mon_add (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1) {e i j : ℕ} (he : Expo e) (hi : i < 5)
    (hj : j < 5) :
    mon Δ (e + PackedTest.gk i j) = mon Δ e * Δ.gram i j := by
  rcases gk_cases i hi j hj with ⟨rfl, rfl, h3⟩ | ⟨p, hp, h3, h4⟩
  · rw [h3, add_zero, h1, mul_one]
  · have h5 := (digit_le hp).trans he.2
    have h6 : gv Δ p = Δ.gram i j := by
      rw [gv, h4]
      rcases le_total i j with e | e
      · rw [min_eq_left e, max_eq_right e]
      · rw [min_eq_right e, max_eq_left e, hs.comm]
    rw [h3, mon, mon, prod_congr rfl fun p' _ =>
        by rw [digit_add h5 p', pow_add], prod_mul_distrib, ← h6]
    congr 1
    rw [prod_eq_single p (fun p' _ h => by rw [ite_eq_right h, pow_zero]) fun h =>
        absurd (mem_range.mpr hp) h,
      ite_eq_left rfl, pow_one]

/-! ### The map -/

/-- The value of a coefficient. -/
noncomputable def ev : ℤ[X] →+* C := eval₂RingHom (Int.castRingHom C) (Δ.dim - 4)
/-- The value of a key. -/
noncomputable def kval (k : ℕ) : State C := .single (k / 2 ^ PackedTest.E)
    (mon Δ (k % 2 ^ PackedTest.E))
/-- **The state of LineTrace.** -/
noncomputable def Phi : St →+ State C := Finsupp.liftAddHom fun k =>
  (LinearMap.toSpanSingleton C (State C) (kval Δ k)).toAddMonoidHom.comp (ev Δ).toAddMonoidHom

theorem Phi_single (k : ℕ) (f : ℤ[X]) : Phi Δ (.single k f) = ev Δ f • kval Δ k := by
  rw [Phi, Finsupp.liftAddHom_apply_single]; rfl
theorem Phi_smul (f : ℤ[X]) (S : St) : Phi Δ (f • S) = ev Δ f • Phi Δ S := by
  induction S using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add S T hS hT => rw [smul_add, map_add, map_add, hS, hT, smul_add]
  | single k x => rw [Finsupp.smul_single, Phi_single, Phi_single, smul_eq_mul, map_mul, mul_smul]
theorem kval_key {c e : ℕ} (he : e < 2 ^ PackedTest.E) : kval Δ (c * 2 ^ PackedTest.E + e) =
    .single c (mon Δ e) := by
  rw [kval, key_code he, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]

/-! ### One letter -/

theorem ev_sign (n : ℕ) : ev Δ ((-1) ^ n) = (-1) ^ n := by rw [map_pow, map_neg, map_one]
theorem low_add {c y m : ℕ} (hy : 2 ^ 11 ∣ y) (hm : m < 11) : (c + y).testBit m = c.testBit m :=
  low_same (by
    change y &&& (2 ^ 11 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_zero_of_dvd hy) m hm
theorem grade_add_tag {c y : ℕ} (hy : 2 ^ 11 ∣ y) : QED.FourLoop.LineTrace.grade (c + y) =
    QED.FourLoop.LineTrace.grade c := by
  rw [QED.FourLoop.LineTrace.grade, QED.FourLoop.LineTrace.grade, QED.FourLoop.LineTrace.bits_congr
      fun j hj => low_add hy hj]

/-- The part of a code with at most `g` letters. -/
theorem cut_single (g c : ℕ) (x : C) :
    cutS g (.single c x) = if QED.FourLoop.LineTrace.grade c ≤ g then .single c x else 0 := by
  rw [cutS_eq, lift_single]
  split_ifs
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  · exact smul_zero x

/-- A contraction that leaves the digits `y` and the exponents `z`. -/
theorem phi_cut {g c e y z m : ℕ} (hm : m < 11) (hy : 2 ^ 11 ∣ y) (he : e < 2 ^ PackedTest.E)
    (hz : e + z < 2 ^ PackedTest.E) :
    Phi Δ (cutK g m (y * 2 ^ PackedTest.E + z) (c * 2 ^ PackedTest.E + e)) = mon Δ (e + z) • cutS g
        (tagT false m y c) := by
  rw [cutK, key_code he, tagT, gradeP]
  cases hb : c.testBit m with
  | false => rw [ite_eq_right fun h =>
        Bool.false_ne_true h.1, ite_eq_right Bool.false_ne_true, map_zero, map_zero, smul_zero]
  | true =>
    have hb' : (c + y).testBit m = true := (low_add hy hm).trans hb
    have h1 := QED.FourLoop.LineTrace.grade_sub hm hb'
    rw [grade_add_tag hy] at h1
    have h2 : c * 2 ^ PackedTest.E + e + (y * 2 ^ PackedTest.E + z) - 2 ^ (PackedTest.E + m) =
        (c + y - 2 ^ m) * 2 ^ PackedTest.E + (e + z) := by
      have h3 := Nat.mul_le_mul_right (2 ^ PackedTest.E) (Nat.ge_two_pow_of_testBit hb)
      rw [Nat.sub_mul, Nat.add_mul, pow_add, Nat.mul_comm (2 ^ PackedTest.E) (2 ^ m)]
      omega
    rw [ite_eq_left rfl, cut_single, h2]
    by_cases hg : QED.FourLoop.LineTrace.grade c ≤ g + 1
    · rw [ite_eq_left ⟨rfl, hg⟩, ite_eq_left (by omega), Phi_single, kval_key Δ hz, ev_sign,
          Finsupp.smul_single,
        Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
    · rw [ite_eq_right fun h => hg h.2, ite_eq_right (by omega), map_zero, smul_zero]

/-- A new letter. -/
theorem phi_new {g c e m : ℕ} (hm : m < 11) (he : e < 2 ^ PackedTest.E) :
    Phi Δ (newK g m (c * 2 ^ PackedTest.E + e)) = mon Δ e • cutS g (newT false m c) := by
  rw [newK, key_code he, newT, gradeP]
  cases hb : c.testBit m with
  | true => rw [ite_eq_right fun h =>
        Bool.false_ne_true h.1.symm, ite_eq_left rfl, map_zero, map_zero, smul_zero]
  | false =>
    have h1 := QED.FourLoop.LineTrace.grade_add hm hb
    have h2 : c * 2 ^ PackedTest.E + e + 2 ^ (PackedTest.E + m) = (c + 2 ^ m) * 2 ^ PackedTest.E +
        e := by
      rw [Nat.add_mul, pow_add, Nat.mul_comm (2 ^ PackedTest.E) (2 ^ m), Nat.add_right_comm]
    rw [ite_eq_right Bool.false_ne_true, cut_single, h1, h2]
    by_cases hg : QED.FourLoop.LineTrace.grade c + 1 ≤ g
    · rw [ite_eq_left ⟨rfl, hg⟩, ite_eq_left hg, Phi_single, kval_key Δ he, ev_sign,
          Finsupp.smul_single,
        Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
    · rw [ite_eq_right fun h => hg h.2, ite_eq_right hg, map_zero, smul_zero]

theorem phi_one {g c e : ℕ} (he : e < 2 ^ PackedTest.E) :
    Phi Δ (oneK g (c * 2 ^ PackedTest.E + e)) = mon Δ e • cutS g (.single c 1) := by
  rw [oneK, key_code he, gradeP, cut_single]
  split_ifs
  · rw [Phi_single, kval_key Δ he, map_one, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [map_zero, smul_zero]

theorem cut_x (s : Bool) (j : ℕ) (x : C) (c : ℕ) : cutT s j x c = x • tagT s j 0 c := by
  rw [cutT, tagT]
  split_ifs
  · rw [add_zero, Finsupp.smul_single, smul_eq_mul, mul_comm]
  · rw [smul_zero]

/-! ### The instructions -/

theorem tag_dvd (y q : ℕ) : 2 ^ 11 ∣ y * 2 ^ (11 + 4 * q) :=
    (pow_dvd_pow 2 (Nat.le_add_right _ _)).mul_left y
theorem Expo.gk {e i j : ℕ} (h : Expo e) (hi : i < 5) (hj : j < 5) : e + PackedTest.gk i j <
    2 ^ PackedTest.E := by
  rw [← expo_lt]; exact (h.add hi hj).1.trans_le (Nat.le_add_right _ _)

/-- The sum over the letters that can be new. -/
theorem new_sum {M : Type*} [AddCommMonoid M] {v : List ℕ} (hv : ∀ x ∈ v, x < 5) (hn : v.Nodup)
    (F : ℕ → M) :
    ∑ m ∈ range 11, (if m ∈ v then F m else 0) = (v.map F).sum := by
  rw [← List.sum_toFinset F hn, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext m
  rw [mem_filter, mem_range, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨(hv m h).trans (by norm_num), h⟩⟩

theorem list_smul_sum {ι M : Type*} [AddCommMonoid M] [DistribMulAction C M] (x : C) (l : List ι)
    (f : ι → M) :
    x • (l.map f).sum = (l.map fun a => x • f a).sum := by
  rw [List.smul_sum, List.map_map]; rfl

variable {Δ} in
/-- **The product with a sum of generators.** -/
theorem phi_vec (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1) {g c e : ℕ} (he : Expo e) {v : List ℕ}
    (hv : ∀ x ∈ v, x < 5)
    (hn : v.Nodup) {x : ℕ → C} (hx : ∀ j < 5, x j = (v.map fun i => Δ.gram i j).sum) :
    Phi Δ (vecK g v (c * 2 ^ PackedTest.E + e)) = mon Δ e • cutS g
        (vecT false (v.map fun i => (i, 1)) x c) := by
  rw [vecK, sum_add_distrib, new_sum hv hn, QED.FourLoop.LineTrace.sum_eleven, vecT]
  simp only [map_add, map_sum, map_list_sum, List.map_map, smul_add, Finset.smul_sum, list_smul_sum,
      Function.comp_def,
    Int.cast_one, one_smul]
  rw [add_comm, ← add_assoc]
  congr 1
  · congr 1
    · congr 1
      exact List.map_congr_left fun i hi => phi_new Δ ((hv i hi).trans (by norm_num)) he.lt
    · refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      rw [cut_x, hx j hj, map_smul, smul_smul, ← List.sum_map_mul_left, List.sum_smul, List.map_map]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [kv_gen i (hv i hi) j hj, phi_cut Δ (by omega) (dvd_zero _) he.lt (he.gk (hv i hi) hj),
        mon_add hs h1 he (hv i hi) hj, Function.comp_apply]
  · refine sum_congr rfl fun q hq => ?_
    have hq := mem_range.mp hq
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [kv_idx i (hv i hi) q hq, phi_cut Δ (by omega) (tag_dvd _ _) he.lt he.lt, add_zero]

/-- **The product with a new index.** -/
theorem phi_opn {g c e q : ℕ} (he : e < 2 ^ PackedTest.E) (hq : q < 6) :
    Phi Δ (opnK g q (c * 2 ^ PackedTest.E + e)) = mon Δ e • cutS g (openT false q c) := by
  rw [opnK, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr (by omega)),
      QED.FourLoop.LineTrace.sum_eleven, openT]
  simp only [map_add, map_sum, smul_add, Finset.smul_sum]
  rw [add_comm, ← add_assoc]
  congr 1
  · congr 1
    · exact phi_new Δ (by omega) he
    · refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      rw [ko_gen q hq j hj, phi_cut Δ (by omega) (tag_dvd _ _) he he, add_zero]
  · refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.mp hr
    rw [ko_idx q hq r hr, phi_cut Δ (by omega) (dvd_add (tag_dvd _ _) (tag_dvd _ _)) he he,
        add_zero]

/-! ### The closed index -/

theorem rem_gen {q t : ℕ} (h : t ≤ 5) : PackedTest.rem q t = t * 2 ^ (11 + 4 * q) := by
  rw [rem_eq, ite_eq_left h]; exact Nat.shiftLeft_eq _ _
theorem rem_idx {q r : ℕ} : PackedTest.rem q (8 + r) = (8 + r) * 2 ^ (11 + 4 * q) + (8 + q) *
    2 ^ (11 + 4 * r) := by
  rw [rem_eq, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  exact congrArg₂ _ (Nat.shiftLeft_eq _ _) (Nat.shiftLeft_eq _ _)

theorem rem_le {O : Finset ℕ} {b : ℕ} {t : ℕ → ℕ} (h : QED.FourLoop.LineTrace.Fits O b t) {q : ℕ}
    (hq : q < 6) :
    PackedTest.rem q (t q) ≤ QED.FourLoop.LineTrace.enc b t := by
  have h1 : t q * 2 ^ (11 + 4 * q) ≤ ∑ q ∈ range 6, t q * 2 ^ (11 + 4 * q) :=
    single_le_sum (f := fun q => t q * 2 ^ (11 + 4 * q)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hq)
  have h2 : ∑ q ∈ range 6, t q * 2 ^ (11 + 4 * q) ≤ QED.FourLoop.LineTrace.enc b t :=
      Nat.le_add_left _ _
  by_cases h0 : t q ≤ 5
  · rw [rem_gen h0]; exact h1.trans h2
  · by_cases hO : q ∈ O
    · rcases h.cases hq hO with ⟨_, h3⟩ | ⟨_, ⟨i, hi, h3⟩ | ⟨r, hr, hrq, _, h3, h4⟩⟩
      · omega
      · omega
      · refine le_trans ?_ h2
        rw [h3, rem_idx, ← h3, ← h4, ← sum_pair hrq.symm (f := fun q => t q * 2 ^ (11 + 4 * q))]
        refine sum_le_sum_of_subset fun x hx => ?_
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_range.mpr hq
        · rw [mem_singleton.mp hx]; exact mem_range.mpr hr
    · have := (h.of_notMem hq hO).2; omega

variable {Δ} in
/-- **The product with an open index, summed.** -/
theorem phi_cls (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1) {g e q : ℕ} (he : Expo e) (hq : q < 6)
    {O : Finset ℕ} {b : ℕ}
    {t : ℕ → ℕ} (h : QED.FourLoop.LineTrace.Fits O b t) :
    Phi Δ (clsK g q (QED.FourLoop.LineTrace.enc b t * 2 ^ PackedTest.E + e)) =
      mon Δ e • cutS g (closeT Δ.dim Δ.gram false q (QED.FourLoop.LineTrace.enc b t)) := by
  have hd : QED.FourLoop.LineTrace.dig q (QED.FourLoop.LineTrace.enc b t) = t q :=
    QED.FourLoop.LineTrace.dig_enc h.lt h.dig_lt hq
  have hr := rem_le h hq
  rw [clsK, key_code he.lt, closeT, digP_eq, hd, gradeP]
  have hk : QED.FourLoop.LineTrace.enc b t * 2 ^ PackedTest.E + e - PackedTest.rem q (t q) *
      2 ^ PackedTest.E =
      (QED.FourLoop.LineTrace.enc b t - PackedTest.rem q (t q)) * 2 ^ PackedTest.E + e := by
    have := Nat.mul_le_mul_right (2 ^ PackedTest.E) hr
    rw [Nat.sub_mul]; omega
  rw [hk]
  generalize QED.FourLoop.LineTrace.enc b t = c at *
  by_cases hb : c.testBit (5 + q) = true
  · have h2 := QED.FourLoop.LineTrace.grade_sub (by omega) hb
    have h3 : c * 2 ^ PackedTest.E + e - 2 ^ (PackedTest.E + (5 + q)) = (c - 2 ^ (5 + q)) *
        2 ^ PackedTest.E + e := by
      have h3 := Nat.mul_le_mul_right (2 ^ PackedTest.E) (Nat.ge_two_pow_of_testBit hb)
      rw [Nat.sub_mul, pow_add, Nat.mul_comm (2 ^ PackedTest.E) (2 ^ (5 + q))]
      omega
    rw [ite_eq_left hb, ite_eq_left hb, cut_single, h3]
    by_cases hg : QED.FourLoop.LineTrace.grade c ≤ g + 1
    · rw [ite_eq_left hg, ite_eq_left (by omega), Phi_single, kval_key Δ he.lt, map_mul, ev_sign,
          Finsupp.smul_single,
        Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
      congr 1
      have h4 : ev Δ (X + Polynomial.C (4 - ((QED.FourLoop.LineTrace.grade c - 1 : ℕ) : ℤ))) =
          Δ.dim - ((QED.FourLoop.LineTrace.grade c - 1 : ℕ) : C) := by
        rw [ev, map_add, coe_eval₂RingHom, eval₂_X, eval₂_C]
        simp only [eq_intCast, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
        ring
      rw [h4]; ring
    · rw [ite_eq_right hg, ite_eq_right (by omega), map_zero, smul_zero]
  · rw [ite_eq_right hb, ite_eq_right hb]
    by_cases h0 : t q = 0
    · rw [ite_eq_left h0, ite_eq_left h0, map_zero, map_zero, smul_zero]
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h5 : t q ≤ 5
      · rw [ite_eq_left h5, ite_eq_left h5, rem_gen h5]
        exact phi_vec hs h1 he (v := [t q - 1]) (by simp; omega) (List.nodup_singleton _) fun j _ =>
            by simp
      · have h6 : t q = 8 + (t q - 8) := by
          rcases h.slot q hq with h | h | h | h <;> omega
        rw [ite_eq_right h5, ite_eq_right h5,
            phi_opn Δ he.lt (by have := h.dig_lt q hq; rcases h.slot q hq with h | h | h | h <;>
            omega)]
        conv_lhs => rw [h6, rem_idx]
        rw [← h6]

end Data
end QED.FourLoop.LineTrace.PackedSound
