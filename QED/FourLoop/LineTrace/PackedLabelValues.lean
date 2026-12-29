/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabels
public import QED.FourLoop.LineTrace.PackedSoundness
public import QED.FourLoop.LineTrace.PackedValues
public import QED.FourLoop.LineTrace.AnyDim

/-! # The change from scalar products to labels: the values

* `Lf`: the value of a state, if each key is read as a number;
* `ok`, `val`: what a claim says about the keys, and how it reads them;
* `use_spec`: **a use takes from the claim of a register what the new terms have in the claim of the
  new register**. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace (Data Gram linOf dataAt)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest.Lab
theorem E_eq : PackedTest.E = 43 := rfl
theorem gp_eq : gpair = gp := rfl
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### Linear functions of a state -/

section Linear
variable {K : Type*} [CommRing K] (φ : ℤ[X] →+* K)

/-- The value of a state, if the key `k` has the value `α k`. -/
noncomputable def Lf (α : ℕ → K) : St →+ K :=
  Finsupp.liftAddHom fun k => (AddMonoidHom.mulRight (α k)).comp φ.toAddMonoidHom
theorem Lf_single (α : ℕ → K) (k : ℕ) (f : ℤ[X]) : Lf φ α (.single k f) = φ f * α k := by
  rw [Lf, Finsupp.liftAddHom_apply_single]; rfl
theorem Lf_sum (α : ℕ → K) (S : St) : Lf φ α S = S.sum fun k f => φ f * α k := rfl
theorem Lf_congr {α β : ℕ → K} {S : St} (h : ∀ k ∈ S.support, α k = β k) : Lf φ α S = Lf φ β S := by
  rw [Lf_sum, Lf_sum]
  exact Finsupp.sum_congr fun k hk => by rw [h k hk]
theorem Lf_add (α β : ℕ → K) (S : St) : Lf φ (fun k => α k + β k) S = Lf φ α S + Lf φ β S := by
  rw [Lf_sum, Lf_sum, Lf_sum, ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun k _ => mul_add _ _ _
theorem Lf_zero (S : St) : Lf φ (fun _ => 0) S = 0 := by
  rw [Lf_sum]; exact Finset.sum_eq_zero fun k _ => mul_zero _
theorem Lf_smul (α : ℕ → K) (f : ℤ[X]) (S : St) : Lf φ α (f • S) = φ f * Lf φ α S := by
  induction S using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add S T hS hT => rw [smul_add, map_add, map_add, hS, hT, mul_add]
  | single k x => rw [Finsupp.smul_single, Lf_single, Lf_single, smul_eq_mul, map_mul, mul_assoc]

/-- The term `t` takes the key `k`. -/
def Takes (t : MT) (k : ℕ) : Prop := k / 2 ^ PackedTest.E &&& t.mask = t.val
instance (t : MT) (k : ℕ) : Decidable (Takes t k) := inferInstanceAs (Decidable (_ = _))
/-- The new key. -/
def moveTo (t : MT) (k : ℕ) : ℕ := k - t.dn * 2 ^ PackedTest.E + t.up
/-- A term without its factor. -/
noncomputable def mT (t : MT) : St →ₗ[ℤ[X]] St :=
  Finsupp.linearCombination ℤ[X] fun k => if Takes t k then .single (moveTo t k) 1 else 0
theorem mT_single (t : MT) (k : ℕ) (f : ℤ[X]) :
    mT t (.single k f) = if Takes t k then .single (moveTo t k) f else 0 := by
  rw [mT, Finsupp.linearCombination_single]
  split_ifs
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  · exact smul_zero _
/-- The sum of a list of terms. -/
noncomputable def tsum (L : List St) (ts : List MT) : St :=
    (ts.map fun t => C t.c • mT t (L.getD t.j 0)).sum
theorem tsum_append (L : List St) (a b : List MT) : tsum L (a ++ b) = tsum L a + tsum L b := by
  rw [tsum, List.map_append, List.sum_append]; rfl

theorem fac_small {p : ℕ} (h : p < 2 ^ 31) : fac p = C (p : ℤ) := by
  rw [fac, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.div_eq_of_lt (h.trans (by norm_num))]
  simp
/-- The terms are the sum of the step. -/
theorem terms_spec {g : ℕ} {L : List St} {s : PackedTest.Sum} {ts : List MT} (h : terms s = some ts)
    : sval insS g L s = tsum L ts := by
  induction s generalizing ts with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons p r i j tl ih =>
    cases i with
    | mon mask val dn up =>
      rw [terms] at h
      split_ifs at h with hc
      obtain ⟨ts', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [sval, ih h1, tsum, tsum, List.map_cons, List.sum_cons, dif, fac_small hc.1,
          fac_small hc.2, ← C_sub]
      rfl
    | _ => cases h

theorem Lf_mT (α : ℕ → K) (t : MT) (S : St) :
    Lf φ α (C t.c • mT t S) = Lf φ (fun k => if Takes t k then (t.c : K) * α (moveTo t k) else 0)
        S := by
  have hc : φ (C t.c) = (t.c : K) := by rw [← map_intCast φ]; rfl
  rw [Lf_smul, hc]
  induction S using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, mul_zero]
  | add S T hS hT => rw [map_add, map_add, mul_add, hS, hT, map_add]
  | single k f =>
    rw [mT_single, Lf_single]
    split_ifs
    · rw [Lf_single]; ring
    · rw [map_zero, mul_zero, mul_zero]

/-- All keys of a state have a property. -/
def Keyed (P : ℕ → Prop) (S : St) : Prop := S ∈ Finsupp.supported ℤ[X] ℤ[X] {k | P k}
theorem Keyed.at {P : ℕ → Prop} {S : St} (h : Keyed P S) : ∀ k ∈ S.support, P k := fun _ hk =>
  (Finsupp.mem_supported _ _).mp h hk
theorem keyed_iff {P : ℕ → Prop} {S : St} : Keyed P S ↔ ∀ k ∈ S.support, P k :=
    Finsupp.mem_supported _ _

/-- What a list of terms does with a register, from what it does with the keys. -/
theorem group {P Pn : ℕ → Prop} {α α' αn : ℕ → K} {ts : List MT} (h : ∀ k, P k →
      α k = α' k + (ts.map fun t => if Takes t k then (t.c : K) * αn (moveTo t k) else 0).sum ∧
      ∀ t ∈ ts, Takes t k → Pn (moveTo t k)) {S : St} (hS : Keyed P S) :
    Keyed Pn (ts.map fun t => C t.c • mT t S).sum ∧
      Lf φ α S = Lf φ α' S + Lf φ αn (ts.map fun t => C t.c • mT t S).sum := by
  constructor
  · refine list_sum_mem fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    refine Submodule.smul_mem _ _ ?_
    rw [mT, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    split_ifs with hs
    · exact Finsupp.single_mem_supported _ _ ((h k (hS.at k hk)).2 t ht hs)
    · exact zero_mem _
  · rw [map_list_sum, List.map_map, Lf_congr φ fun k hk => (h k (hS.at k hk)).1, Lf_add]
    congr 1
    clear h
    induction ts with
    | nil => exact Lf_zero φ S
    | cons t ts ih => simp only [List.map_cons, List.sum_cons]; rw [Lf_add, ih, Function.comp_apply,
          Lf_mT]
end Linear

/-! ### Keys -/

variable {K : Type*} [CommRing K]

/-- The monomial of the labels. -/
def lowz (u : ℕ → Kˣ) (e : ℕ) : K := ∏ i ∈ range 14, (u (i + 1) : K) ^ (e / 8 ^ i % 8)
/-- The value of a variable of a linear form: the variable `0` is the constant. -/
def unit (u : ℕ → Kˣ) (z : ℕ) : K := if z = 0 then 1 else (u z : K)
theorem linOf_eq (u : ℕ → Kˣ) (l : List (ℕ × ℤ)) : linOf u l =
    (l.map fun x => (x.2 : K) * unit u x.1).sum := rfl

theorem un_add {u : ℕ → Kˣ} {z e : ℕ} (hz : z ≤ 14) (he : Expo e) :
    e + un z < 2 ^ 42 ∧ ds (e + un z) ≤ ds e + 1 ∧ lowz u (e + un z) = lowz u e * unit u z := by
  cases z with
  | zero => exact ⟨he.1, Nat.le_succ _, by rw [un, add_zero, unit, ite_eq_left rfl, mul_one]⟩
  | succ i =>
    have hi : i < 14 := hz
    have h4 := (digit_le hi).trans he.2
    refine ⟨?_, (ds_add hi h4).le, ?_⟩
    · have h5 := add_div_pow h4 hi
      have h6 : e / 8 ^ 14 = 0 := Nat.div_eq_of_lt (by have := he.1; norm_num; omega)
      rw [h6] at h5
      have := (Nat.div_eq_zero_iff_lt (by positivity)).mp h5
      norm_num at this ⊢; exact this
    · rw [un, lowz, lowz, prod_congr rfl fun p' _ => by
        rw [digit_add h4 p', pow_add], prod_mul_distrib, unit,
        ite_eq_right (Nat.succ_ne_zero i)]
      congr 1
      rw [prod_eq_single i (fun p' _ h => by rw [ite_eq_right h, pow_zero]) fun h =>
          absurd (mem_range.mpr hi) h,
        ite_eq_left rfl, pow_one]

theorem lt_E {e : ℕ} (h : e < 2 ^ 42) : e < 2 ^ PackedTest.E := by
  rw [← expo_lt]
  exact h.trans_le (Nat.le_add_right _ _)
/-- A key from its code and its exponents. -/
theorem key_parts (k : ℕ) : k / 2 ^ PackedTest.E * 2 ^ PackedTest.E + k % 2 ^ PackedTest.E = k :=
    Nat.div_add_mod' k _
theorem move_key {t : MT} {c e : ℕ} (hd : t.dn ≤ c) : moveTo t (c * 2 ^ PackedTest.E + e) =
    (c - t.dn) * 2 ^ PackedTest.E + (e + t.up) := by
  have := Nat.mul_le_mul_right (2 ^ PackedTest.E) hd
  rw [moveTo, Nat.sub_mul]; omega
theorem code_mod {c e : ℕ} (he : e < 2 ^ PackedTest.E) : (c * 2 ^ PackedTest.E + e) % 2 ^
    PackedTest.E = e := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]

/-! ### Claims -/

/-- The sum of the exponents in the code. -/
def fs : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (_, w) :: F, b => b % 2 ^ w + fs F (b / 2 ^ w)
/-- The code after its exponents. -/
def rest : List (ℕ × ℕ) → ℕ → ℕ
  | [], b => b
  | (_, w) :: F, b => rest F (b / 2 ^ w)
/-- What the tail of a key can be. -/
def tok : Tail → ℕ → Prop
  | .opn _, a => a < 8
  | _, a => a = 0
/-- The largest sum of the exponents: the open index still brings one. -/
def lim6 : Tail → ℕ
  | .opn (_ :: _) => 5
  | _ => 6
theorem lim6_le (t : Tail) : lim6 t ≤ 6 := by
  unfold lim6; split <;> norm_num
theorem lim6_mem {Q : List ℕ} {q : ℕ} (h : q ∈ Q) : lim6 (.opn Q) = 5 := by
  cases Q with
  | nil => cases h
  | cons a Q => rfl
/-- A part of the components. -/
theorem lim6_sub {Q Q' : List ℕ} (h : ∀ q ∈ Q', q ∈ Q) : lim6 (.opn Q) ≤ lim6 (.opn Q') := by
  cases Q' with
  | nil => exact lim6_le _
  | cons a Q' => rw [lim6_mem (h a List.mem_cons_self), lim6_mem List.mem_cons_self]
/-- The records that count. -/
def hd : List (ℕ × ℕ) → Option (List ℕ) → ℕ → Prop
  | (_, w) :: _, some J, b => b % 2 ^ w ∈ J
  | _, _, _ => True
instance : ∀ F J b, Decidable (hd F J b)
  | (_, w) :: _, some J, b => inferInstanceAs (Decidable (b % 2 ^ w ∈ J))
  | [], _, _ => .isTrue trivial
  | _ :: _, none, _ => .isTrue trivial
/-- A key of the last layout. -/
def enc5 (e : ℕ) : ℕ := ∑ i ∈ range 14, e / 8 ^ i % 8 * 2 ^ pos i
/-- What a claim says about a key. -/
def ok : Cl → ℕ → Prop
  | .start F t, k => k % 2 ^ PackedTest.E < 2 ^ 42 ∧ ds (k % 2 ^
        PackedTest.E) ≤ lim6 t ∧ 2 ^ 15 ∣ k / 2 ^ PackedTest.E ∧
        tok t (k / 2 ^ PackedTest.E / 2 ^ 15) ∧
      ∀ v < 14, k % 2 ^ PackedTest.E / 8 ^ v % 8 < 2 ^ wd F v
  | .fld p F _ t, k => k % 2 ^ PackedTest.E < 2 ^ 42 ∧ 2 ^ p ∣ k / 2 ^ PackedTest.E ∧ ds (k % 2 ^
        PackedTest.E) + fs F (k / 2 ^ PackedTest.E / 2 ^ p) ≤ lim6 t ∧
      tok t (rest F (k / 2 ^ PackedTest.E / 2 ^ p))
  | .cnt _, k => Expo (k % 2 ^ PackedTest.E) ∧ k / 2 ^ PackedTest.E = ds (k % 2 ^ PackedTest.E)
  | .lab _, k => Expo (k % 2 ^ PackedTest.E) ∧ k / 2 ^ PackedTest.E = 0
  | .five _, k => ∃ e, Expo e ∧ k = enc5 e
  | _, _ => True

section Values
variable (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par)

/-- The value of the scalar product with the number `v`. -/
def pv' (v : ℕ) : K := linOf u (P.poly v)
/-- The component `q` of the transfer, contracted with the inverse lines. -/
def cf (q : ℕ) : K := ((P.W q).map fun x => (2 * x.2 : K) * ((u (x.1 + 1))⁻¹ : Kˣ)).sum
/-- The value of the tail. -/
def tval : Tail → ℕ → K
  | .one, _ => 1
  | .vec q, _ => cf u P q
  | .opn Q, a => if 1 ≤ a ∧ a ≤ 5 then ∑ q ∈ range 5, if q ∈ Q then cf u P q * linOf u (P.G q
        (a - 1)) else 0 else 0
/-- The value of the exponents in the code and of the tail. -/
def fv (t : Tail) : List (ℕ × ℕ) → ℕ → K
  | [], b => tval u P t b
  | (v, w) :: F, b => pv' u P v ^ (b % 2 ^ w) * fv t F (b / 2 ^ w)
/-- The monomial of the labels in the last layout. -/
def lab5 (k : ℕ) : K := ∏ i ∈ range 14, (u (i + 1) : K) ^ (k / 2 ^ pos i % 32)
/-- The labels, twice the variables. -/
def dbl (i : ℕ) : Kˣ := two * u i
/-- **How a claim reads a key.** -/
def val : Cl → ℕ → K
  | .dead, _ => 0
  | .waste, k => cf u P 0 * mon (dataAt δ u P.G) (k % 2 ^ PackedTest.E)
  | .start _ t, k => mon (dataAt δ u P.G) (k % 2 ^ PackedTest.E) * tval u P t (k / 2 ^ PackedTest.E
        / 2 ^ 15)
  | .fld p F J t, k => if hd F J (k / 2 ^ PackedTest.E / 2 ^ p) then lowz u (k % 2 ^
        PackedTest.E) * fv u P t F (k / 2 ^ PackedTest.E / 2 ^ p) else 0
  | .cnt t, k => lowz u (k % 2 ^ PackedTest.E) * tval u P t 0
  | .lab t, k => lowz (dbl two u) (k % 2 ^ PackedTest.E) * tval u P t 0 * (two⁻¹ : Kˣ) ^ 6
  | .five t, k => lab5 (dbl two u) k * tval u P t 0 * (two⁻¹ : Kˣ) ^ 6
  | .fin, k => lab5 (dbl two u) k * ((P.ls.map fun l => dbl two u (l + 1)).prod⁻¹ : Kˣ) *
        (two⁻¹ : Kˣ) ^ 6

variable {u P} {δ} {two}

/-- The claim of a register whose records have the first exponent `d`. -/
theorem newF_spec {p v w : ℕ} {F : List (ℕ × ℕ)} {t : Tail} {d b e : ℕ} (hd' : d < 2 ^ w)
    (he : e < 2 ^ 42)
    (h : ds e + d + fs F b ≤ lim6 t) (ht : tok t (rest F b)) :
    ok (newF p v w F t d) (2 ^ p * (2 ^ w * b + d) * 2 ^ PackedTest.E + e) ∧
      val δ two u P (newF p v w F t d) (2 ^ p * (2 ^ w * b + d) * 2 ^ PackedTest.E + e) = lowz u e *
          (pv' u P v ^ d * fv u P t F b) := by
  have he' := lt_E he
  have hp : 0 < 2 ^ p := by positivity
  have hw : 0 < 2 ^ w := by positivity
  rw [newF]
  split_ifs with h0
  · subst h0
    have e1 : 2 ^ p * (2 ^ w * b + 0) = 2 ^ (p + w) * b := by rw [pow_add]; ring
    rw [e1]
    have h1 : (2 ^ (p + w) * b) / 2 ^ (p + w) = b := Nat.mul_div_cancel_left _ (by positivity)
    constructor
    · rw [ok, code_mod he', key_code he', h1]
      exact ⟨he, dvd_mul_right _ _, by omega, ht⟩
    · rw [val, code_mod he', key_code he', h1, pow_zero, one_mul,
          ite_eq_left (by cases F <;> trivial)]
  · have h1 : 2 ^ p * (2 ^ w * b + d) / 2 ^ p = 2 ^ w * b + d := Nat.mul_div_cancel_left _ hp
    have h2 : (2 ^ w * b + d) % 2 ^ w = d := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd']
    have h3 : (2 ^ w * b + d) / 2 ^ w = b := by
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hd', add_zero]
    constructor
    · rw [ok, code_mod he', key_code he', h1, fs, rest, h2, h3]
      exact ⟨he, dvd_mul_right _ _, by omega, ht⟩
    · rw [val, code_mod he', key_code he', h1, fv, h2, h3,
          ite_eq_left (by rw [hd, h2]; exact List.mem_singleton.mpr rfl)]

/-- What a use does with the keys of its register. -/
def Right (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par) (new c c' : Cl) (ts : List MT) : Prop := ∀ k,
    ok c k → ok c' k ∧
  val δ two u P c k = val δ two u P c' k + (ts.map fun t => if Takes t k then (t.c : K) *
      val δ two u P new (moveTo t k) else 0).sum ∧
  ∀ t ∈ ts, Takes t k → ok new (moveTo t k)

/-- A key with a code of the form `2 ^ p * (2 ^ w * b + d)`. -/
theorem fld_form {p v w : ℕ} {F : List (ℕ × ℕ)} {J : Option (List ℕ)} {t : Tail} {k : ℕ}
    (h : ok (.fld p ((v, w) :: F) J t) k) :
    ∃ b d e, d < 2 ^ w ∧ e < 2 ^ 42 ∧ k = 2 ^ p * (2 ^ w * b + d) * 2 ^ PackedTest.E + e ∧ ds e +
        d + fs F b ≤ lim6 t ∧ tok t (rest F b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨k / 2 ^ PackedTest.E / 2 ^ p / 2 ^ w, k / 2 ^ PackedTest.E / 2 ^ p % 2 ^ w,
      k % 2 ^ PackedTest.E, Nat.mod_lt _ (by positivity), h1, ?_, ?_, h4⟩
  · rw [Nat.div_add_mod, Nat.mul_div_cancel' h2, key_parts]
  · rw [fs] at h3; omega
theorem fld_val {p v w : ℕ} {F : List (ℕ × ℕ)} {J : Option (List ℕ)} {t : Tail} {b d e : ℕ}
    (hd' : d < 2 ^ w) (he : e < 2 ^ 42) :
    val δ two u P (.fld p ((v, w) :: F) J t) (2 ^ p * (2 ^ w * b + d) * 2 ^ PackedTest.E + e) =
      if d ∈ digsOf J w then lowz u e * (pv' u P v ^ d * fv u P t F b) else 0 := by
  have he' := lt_E he
  have h1 : 2 ^ p * (2 ^ w * b + d) / 2 ^ p = 2 ^ w * b + d := Nat.mul_div_cancel_left _
      (by positivity)
  have h2 : (2 ^ w * b + d) % 2 ^ w = d := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd']
  have h3 : (2 ^ w * b + d) / 2 ^ w = b := by
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hd', add_zero]
  rw [val, code_mod he', key_code he', h1, fv, h2, h3]
  refine if_congr ?_ rfl rfl
  cases J with
  | none => exact ⟨fun _ => List.mem_range.mpr hd', fun _ => trivial⟩
  | some J => rw [hd, h2]; rfl
theorem mem_less {J : List ℕ} {d x : ℕ} : x ∈ less J d ↔ x ∈ J ∧ x ≠ d := by
  rw [less, List.mem_filter, decide_eq_true_eq]
theorem digs_some (J : List ℕ) (w : ℕ) : digsOf (some J) w = J := rfl
theorem fld_takes {p w b d e x : ℕ} (hd' : d < 2 ^ w) (he : e < 2 ^ 42) {t : MT} (h1 : t.mask =
    (2 ^ w - 1) * 2 ^ p)
    (h2 : t.val = x * 2 ^ p) : Takes t (2 ^ p * (2 ^ w * b + d) * 2 ^ PackedTest.E + e) ↔ d = x :=
        by
  rw [Takes, key_code (lt_E he), h1, h2, and_shift, Nat.mul_div_cancel_left _ (by positivity),
      Nat.and_two_pow_sub_one_eq_mod,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hd']
  exact Nat.mul_left_inj (by positivity)

/-- The sum of terms that take the same keys. -/
theorem sum_takes {ι : Type*} (l : List ι) (f : ι → MT) (k : ℕ) (α : ℕ → K) (g : ι → K) (A : Prop)
    [Decidable A]
    (hT : ∀ x ∈ l, (Takes (f x) k ↔ A)) (hv : ∀ x ∈ l, A → ((f x).c : K) * α (moveTo (f x) k) = g x)
        :
    ((l.map f).map fun t => if Takes t k then (t.c : K) * α (moveTo t k) else 0).sum =
        if A then (l.map g).sum else 0 := by
  rw [List.map_map]
  by_cases h : A
  · rw [ite_eq_left h]
    refine congrArg _ (List.map_congr_left fun x hx => ?_)
    rw [Function.comp_apply, ite_eq_left ((hT x hx).mpr h), hv x hx h]
  · rw [ite_eq_right h]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ite_eq_right fun h' => h ((hT x hx).mp h')

/-- The terms with a scalar product. -/
def mulT (p w e j : ℕ) (x : ℕ × ℤ) : MT := ⟨x.2, (2 ^ w - 1) * 2 ^ p, e * 2 ^ p, 2 ^ p, un x.1, j⟩
theorem mulT_move {p v w j : ℕ} {F : List (ℕ × ℕ)} {t : Tail} {b d e0 : ℕ} (h1 : 1 ≤ d)
    (hd' : d < 2 ^ w) (he : e0 < 2 ^ 42)
    (hs : ds e0 + d + fs F b ≤ lim6 t) (ht : tok t (rest F b)) {x : ℕ × ℤ} (hz : x.1 ≤ 14) :
    ok (newF p v w F t (d - 1)) (moveTo (mulT p w d j x) (2 ^ p * (2 ^ w * b + d) *
        2 ^ PackedTest.E + e0)) ∧
      val δ two u P (newF p v w F t (d - 1)) (moveTo (mulT p w d j x) (2 ^ p * (2 ^ w * b + d) *
          2 ^ PackedTest.E + e0)) =
        lowz u e0 * unit u x.1 * (pv' u P v ^ (d - 1) * fv u P t F b) := by
  have h6 := lim6_le t
  obtain ⟨a1, a2, a3⟩ := un_add (u := u) hz ⟨he, by omega⟩
  have hle : 2 ^ p ≤ 2 ^ p * (2 ^ w * b + d) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : 2 ^ p * (2 ^ w * b + d) - 2 ^ p = 2 ^ p * (2 ^ w * b + (d - 1)) := by
    rw [← Nat.add_sub_assoc h1, Nat.mul_sub, mul_one]
  have e2 : moveTo (mulT p w d j x) (2 ^ p * (2 ^ w * b + d) * 2 ^ PackedTest.E + e0) =
      2 ^ p * (2 ^ w * b + (d - 1)) * 2 ^ PackedTest.E + (e0 + un x.1) := by
        rw [← e1]
        exact move_key hle
  rw [e2, ← a3]
  exact newF_spec (by omega) a1 (by omega) ht

theorem mul_spec {p v w j e : ℕ} {F : List (ℕ × ℕ)} {J : Option (List ℕ)} {t : Tail} (h1 : 1 ≤ e)
    (h3 : e ∈ digsOf J w) (h4 : small (P.poly v) = true) :
    Right δ two u P (newF p v w F t (e - 1)) (.fld p ((v, w) :: F) J t)
        (.fld p ((v, w) :: F) (some (less (digsOf J w) e)) t)
      ((P.poly v).map (mulT p w e j)) := by
  intro k hk
  refine ⟨hk, ?_⟩
  obtain ⟨b, d, e0, hd', he, rfl, hs, ht⟩ := fld_form hk
  have hT (x : ℕ × ℤ) : Takes (mulT p w e j x) (2 ^ p * (2 ^ w * b + d) * 2 ^ PackedTest.E + e0) ↔
      d = e := fld_takes hd' he rfl rfl
  have hz (x : ℕ × ℤ) (hx : x ∈ P.poly v) : x.1 ≤ 14 := of_decide_eq_true
      (List.all_eq_true.mp h4 x hx)
  constructor
  · rw [fld_val hd' he, fld_val hd' he, digs_some,
      sum_takes (P.poly v) (mulT p w e j) _ _ (fun x => lowz u e0 *
          (pv' u P v ^ (e - 1) * fv u P t F b) * ((x.2 : K) * unit u x.1))
        (d = e) (fun x _ => hT x) fun x hx hde => ?_]
    · by_cases hde : d = e
      · rw [ite_eq_left (hde ▸ h3), ite_eq_right (fun h => (mem_less.mp h).2 hde), zero_add,
            ite_eq_left hde,
          List.sum_map_mul_left, ← linOf_eq]
        have : pv' u P v ^ d = pv' u P v * pv' u P v ^ (e - 1) := by
          rw [← pow_succ', hde, Nat.sub_add_cancel h1]
        rw [this, pv']
        ring
      · rw [ite_eq_right hde, add_zero]
        exact if_congr ⟨fun h => mem_less.mpr ⟨h, hde⟩, fun h => (mem_less.mp h).1⟩ rfl rfl
    · subst hde
      rw [(mulT_move h1 hd' he hs ht (hz x hx)).2, show (mulT p w d j x).c = x.2 from rfl]
      ring
  · intro t' ht' hs'
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp ht'
    obtain rfl := (hT x).mp hs'
    exact (mulT_move (δ := δ) (two := two) (u := u) (P := P) h1 hd' he hs ht (hz x hx')).1

theorem cop_spec {p v w j e : ℕ} {F : List (ℕ × ℕ)} {J : Option (List ℕ)} {t : Tail}
    (h3 : e ∈ digsOf J w) :
    Right δ two u P (newF p v w F t e) (.fld p ((v, w) :: F) J t)
        (.fld p ((v, w) :: F) (some (less (digsOf J w) e)) t)
      [⟨1, (2 ^ w - 1) * 2 ^ p, e * 2 ^ p, 0, 0, j⟩] := by
  intro k hk
  refine ⟨hk, ?_⟩
  obtain ⟨b, d, e0, hd', he, rfl, hs, ht⟩ := fld_form hk
  have hT := fld_takes (b := b) hd' he (t := ⟨1, (2 ^ w - 1) * 2 ^ p, e * 2 ^ p, 0, 0, j⟩) rfl rfl
  have hm : moveTo ⟨1, (2 ^ w - 1) * 2 ^ p, e * 2 ^ p, 0, 0, j⟩ (2 ^ p * (2 ^ w * b + d) *
      2 ^ PackedTest.E + e0) =
      2 ^ p * (2 ^ w * b + d) * 2 ^ PackedTest.E + e0 := by
        rw [moveTo, Nat.zero_mul, Nat.sub_zero, Nat.add_zero]
  have hn := newF_spec (δ := δ) (two := two) (u := u) (P := P) (p := p) (v := v) hd' he hs ht
  constructor
  · rw [fld_val hd' he, fld_val hd' he, digs_some, List.map_singleton, List.sum_singleton, hm]
    by_cases hde : d = e
    · rw [ite_eq_left (hde ▸ h3), ite_eq_right (fun h => (mem_less.mp h).2 hde), zero_add,
          ite_eq_left (hT.mpr hde), ← hde, hn.2,
        Int.cast_one, one_mul]
    · rw [ite_eq_right fun h => hde (hT.mp h), add_zero]
      exact if_congr ⟨fun h => mem_less.mpr ⟨h, hde⟩, fun h => (mem_less.mp h).1⟩ rfl rfl
  · intro t' ht' hs'
    obtain rfl := List.mem_singleton.mp ht'
    rw [hm, ← hT.mp hs']
    exact hn.1
end Values

end QED.FourLoop.LineTrace.PackedSound
