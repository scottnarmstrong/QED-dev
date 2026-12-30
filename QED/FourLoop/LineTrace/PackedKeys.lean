/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedValues

/-! # The keys that occur

* `Occurs O s k`: the code of the key `k` has exactly the open indices `O`; twice the number of its
  scalar products and the number of generators in its code are together at most `s`, the number of
  vectors in the words;
* `insS_mem`: the instructions keep this; `insS_phi`: **they are the instructions of LineTrace**,
  for `s ≤ 13`. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace renaming Fits → LFits
open QED.FourLoop.LineTrace (Data enc testBit_enc testBit_add testBit_sub two_pow_le enc_add enc_sub
    enc_tag enc_update
  cutS lift lift_single vecT openT closeT)
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (NL)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### The number of generators -/

/-- A digit of a generator. -/
def gd (x : ℕ) : ℕ := if 1 ≤ x ∧ x ≤ 5 then 1 else 0
/-- The generators in the blade. -/
def gb (b : ℕ) : ℕ := ∑ i ∈ range 5, if b.testBit i = true then 1 else 0
/-- The generators in a code. -/
def gens (b : ℕ) (t : ℕ → ℕ) : ℕ := gb b + ∑ q ∈ range 6, gd (t q)

theorem gd_gen {i : ℕ} (hi : i < 5) : gd (i + 1) = 1 := ite_eq_left ⟨by omega, by omega⟩
theorem gd_idx (r : ℕ) : gd (8 + r) = 0 := ite_eq_right (by omega)
theorem gd_zero : gd 0 = 0 := rfl

theorem gd_update {t : ℕ → ℕ} {q x : ℕ} (hq : q < 6) :
    ∑ p ∈ range 6, gd (Function.update t q x p) + gd (t q) = ∑ p ∈ range 6, gd (t p) + gd x := by
  rw [← add_sum_erase _ _ (mem_range.mpr hq), ← add_sum_erase _ (fun p => gd (t p))
      (mem_range.mpr hq), Function.update_self,
    sum_congr rfl fun p hp => by rw [Function.update_of_ne (ne_of_mem_erase hp)]]
  omega
theorem gb_add {b i : ℕ} (hi : i < 5) (hb : b.testBit i = false) : gb (b + 2 ^ i) = gb b + 1 := by
  rw [gb, gb, ← add_sum_erase _ _ (mem_range.mpr hi), ← add_sum_erase _ (fun i => if b.testBit i =
      true then 1 else 0)
    (mem_range.mpr hi), testBit_add hb, ite_eq_left rfl, ite_eq_left rfl, hb,
        ite_eq_right Bool.false_ne_true,
    sum_congr rfl fun p hp => by rw [testBit_add hb, ite_eq_right (ne_of_mem_erase hp)]]
  omega
theorem gb_sub {b i : ℕ} (hi : i < 5) (hb : b.testBit i = true) : gb (b - 2 ^ i) + 1 = gb b := by
  rw [← gb_add hi (by rw [testBit_sub hb, ite_eq_left rfl]), Nat.sub_add_cancel (two_pow_le hb)]
theorem gb_add_idx {b i : ℕ} (hi : 5 ≤ i) (hb : b.testBit i = false) : gb (b + 2 ^ i) = gb b :=
  sum_congr rfl fun p hp => by
    rw [testBit_add hb, ite_eq_right (c := p = i) (by have := mem_range.mp hp; omega)]
theorem gb_sub_idx {b i : ℕ} (hi : 5 ≤ i) (hb : b.testBit i = true) : gb (b - 2 ^ i) = gb b :=
  sum_congr rfl fun p hp => by
    rw [testBit_sub hb, ite_eq_right (c := p = i) (by have := mem_range.mp hp; omega)]

/-! ### The keys -/

/-- A key whose code has the open indices `O`, with at most `s` generators in the code and in its
scalar products. -/
def Occurs (O : Finset ℕ) (s k : ℕ) : Prop :=
  ∃ b t e, LFits O b t ∧ e < 2 ^ 42 ∧ 2 * ds e + gens b t ≤ s ∧ k = enc b t * 2 ^ PackedTest.E + e
/-- The sums of such keys. -/
noncomputable def Sup (O : Finset ℕ) (s : ℕ) : Submodule ℤ[X] St := Finsupp.supported ℤ[X] ℤ[X]
    {k | Occurs O s k}

theorem sup_single {O : Finset ℕ} {s k : ℕ} (h : Occurs O s k) (f : ℤ[X]) : Finsupp.single k f ∈ Sup
    O s :=
  Finsupp.single_mem_supported ℤ[X] f h
theorem Occurs.mono {O : Finset ℕ} {s s' k : ℕ} (h : Occurs O s k) (hs : s ≤ s') : Occurs O s' k :=
    by
  obtain ⟨b, t, e, h1, h2, h3, h4⟩ := h; exact ⟨b, t, e, h1, h2, h3.trans hs, h4⟩
theorem sup_mono {O : Finset ℕ} {s s' : ℕ} (hs : s ≤ s') : Sup O s ≤ Sup O s' :=
  Finsupp.supported_mono fun _ h => h.mono hs

section Step
variable {O : Finset ℕ} {b : ℕ} {t : ℕ → ℕ} (h : LFits O b t) {e s g : ℕ}
include h

omit h in
theorem expo_of (he : e < 2 ^ 42) (hn : 2 * ds e + gens b t ≤ s) (hs : s ≤ 13) : Expo e :=
    ⟨he, by omega⟩

omit h in
/-- The key after a letter went and digits came. -/
theorem cut_key {c m y z : ℕ} (hb : c.testBit m = true) :
    c * 2 ^ PackedTest.E + e + (y * 2 ^ PackedTest.E + z) - 2 ^ (PackedTest.E + m) =
        (c + y - 2 ^ m) * 2 ^ PackedTest.E + (e + z) := by
  have h3 := Nat.mul_le_mul_right (2 ^ PackedTest.E) (Nat.ge_two_pow_of_testBit hb)
  rw [Nat.sub_mul, Nat.add_mul, pow_add, Nat.mul_comm (2 ^ PackedTest.E) (2 ^ m)]
  omega
omit h in
theorem new_key {c m : ℕ} : c * 2 ^ PackedTest.E + e + 2 ^ (PackedTest.E + m) = (c + 2 ^ m) *
    2 ^ PackedTest.E + e := by
  rw [Nat.add_mul, pow_add, Nat.mul_comm (2 ^ PackedTest.E) (2 ^ m), Nat.add_right_comm]

/-- **The product with a sum of generators.** -/
theorem vecK_mem (he : e < 2 ^ 42) (hn : 2 * ds e + gens b t ≤ s) (hs : s ≤ 13) {v : List ℕ}
    (hv : ∀ x ∈ v, x < 5) :
    vecK g v (enc b t * 2 ^ PackedTest.E + e) ∈ Sup O (s + 1) := by
  have hE := expo_of he hn hs
  refine sum_mem fun m hm => add_mem (list_sum_mem fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx := hv x hx
    rw [cutK, key_code hE.lt, testBit_enc h.lt (mem_range.mp hm)]
    split_ifs with h1
    · obtain ⟨h1, -⟩ := h1
      refine sup_single ?_ _
      have h1' := (testBit_enc (t := t) h.lt (mem_range.mp hm)).trans h1
      by_cases h5 : m < 5
      · obtain ⟨h6, h7⟩ := hE.add hx h5
        rw [kv_gen x hx m h5, cut_key h1', add_zero, ← enc_sub (two_pow_le h1)]
        refine ⟨_, _, _, h.sub_gen h5 h1, h6, ?_, rfl⟩
        have := gb_sub h5 h1
        rw [gens] at hn ⊢; omega
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h5)
        have hq : q < 6 := by have := mem_range.mp hm; omega
        have h0 := (h.of_bit hq h1).2
        rw [kv_idx x hx q hq, cut_key h1', add_zero, enc_tag hq (two_pow_le h1) h0]
        refine ⟨_, _, _, h.tag hq hx h1, he, ?_, rfl⟩
        have := gd_update (t := t) (x := x + 1) hq
        rw [h0, gd_zero, gd_gen hx] at this
        rw [gens, gb_sub_idx (Nat.le_add_right _ _) h1]; rw [gens] at hn; omega
    · exact zero_mem _
  · split_ifs with hm'
    · have hm' := hv m hm'
      rw [newK, key_code hE.lt, testBit_enc h.lt (mem_range.mp hm)]
      split_ifs with h1
      · rw [new_key, ← enc_add]
        refine sup_single ⟨_, _, _, h.add_gen hm' h1.1, he, ?_, rfl⟩ _
        rw [gens, gb_add hm' h1.1]; rw [gens] at hn; omega
      · exact zero_mem _
    · exact zero_mem _

/-- **The product with a new index.** -/
theorem opnK_mem (he : e < 2 ^ 42) (hn : 2 * ds e + gens b t ≤ s) (hs : s ≤ 13) {q : ℕ} (hq : q < 6)
    (h0 : q ∉ O) :
    opnK g q (enc b t * 2 ^ PackedTest.E + e) ∈ Sup (insert q O) s := by
  have hE := expo_of he hn hs
  obtain ⟨hb, ht⟩ := h.of_notMem hq h0
  refine sum_mem fun m hm => add_mem ?_ ?_
  · rw [cutK, key_code hE.lt, testBit_enc h.lt (mem_range.mp hm)]
    split_ifs with h1
    · obtain ⟨h1, -⟩ := h1
      refine sup_single ?_ _
      have h1' := (testBit_enc (t := t) h.lt (mem_range.mp hm)).trans h1
      by_cases h5 : m < 5
      · rw [ko_gen q hq m h5, cut_key h1', add_zero, enc_tag hq (two_pow_le h1) ht]
        refine ⟨_, _, _, h.open_gen hq h5 h0 h1, he, ?_, rfl⟩
        have h2 := gd_update (t := t) (x := m + 1) hq
        rw [ht, gd_zero, gd_gen h5] at h2
        have h3 := gb_sub h5 h1
        rw [gens] at hn ⊢; omega
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h5)
        have hr : r < 6 := by have := mem_range.mp hm; omega
        have hrq : r ≠ q := fun e => by rw [e, hb] at h1; exact Bool.false_ne_true h1
        have h6 : Function.update t q (8 + r) r = 0 := by
          rw [Function.update_of_ne hrq, (h.of_bit hr h1).2]
        rw [ko_idx q hq r hr, cut_key h1', add_zero, ← add_assoc, ← enc_update hq ht,
            enc_tag hr (two_pow_le h1) h6]
        refine ⟨_, _, _, h.open_pair hq hr h0 h1, he, ?_, rfl⟩
        have h2 := gd_update (t := t) (x := 8 + r) hq
        have h3 := gd_update (t := Function.update t q (8 + r)) (x := 8 + q) hr
        rw [h6, gd_zero, gd_idx] at h3
        rw [ht, gd_zero, gd_idx] at h2
        rw [gens, gb_sub_idx (Nat.le_add_right _ _) h1]; rw [gens] at hn; omega
    · exact zero_mem _
  · split_ifs with hm'
    · subst hm'
      rw [newK, key_code hE.lt, testBit_enc h.lt (by omega)]
      split_ifs with h1
      · rw [new_key, ← enc_add]
        refine sup_single ⟨_, _, _, h.open_bit hq h0, he, ?_, rfl⟩ _
        rw [gens, gb_add_idx (Nat.le_add_right _ _) h1.1]; exact hn
      · exact zero_mem _
    · exact zero_mem _

/-- **The product with an open index, summed.** -/
theorem clsK_mem (he : e < 2 ^ 42) (hn : 2 * ds e + gens b t ≤ s) (hs : s ≤ 13) {q : ℕ} (hq : q < 6)
    (h0 : q ∈ O) :
    clsK g q (enc b t * 2 ^ PackedTest.E + e) ∈ Sup (O.erase q) s := by
  have hE := expo_of he hn hs
  have hk : enc b t * 2 ^ PackedTest.E + e - PackedTest.rem q (t q) * 2 ^ PackedTest.E =
      (enc b t - PackedTest.rem q (t q)) * 2 ^ PackedTest.E + e := by
    have := Nat.mul_le_mul_right (2 ^ PackedTest.E) (rem_le h hq)
    rw [Nat.sub_mul]; omega
  rw [clsK, key_code hE.lt, digP_eq, QED.FourLoop.LineTrace.dig_enc h.lt h.dig_lt hq,
      testBit_enc h.lt (by omega), hk]
  rcases h.cases hq h0 with ⟨h1, h2⟩ | ⟨h1, ⟨i, hi, h2⟩ | ⟨r, hr, hrq, hrO, h2, h3⟩⟩
  · rw [ite_eq_left h1]
    split_ifs
    · have h1' := (testBit_enc (t := t) h.lt (by omega : 5 + q < 11)).trans h1
      have h3 := cut_key (e := e) (y := 0) (z := 0) h1'
      simp only [zero_mul, add_zero] at h3
      rw [h3, ← enc_sub (two_pow_le h1)]
      refine sup_single ⟨_, _, _, h.close_bit hq h1, he, ?_, rfl⟩ _
      rw [gens, gb_sub_idx (Nat.le_add_right _ _) h1]; exact hn
    · exact zero_mem _
  · have h5 : enc b t = enc b (Function.update t q 0) + (i + 1) * 2 ^ (11 + 4 * q) := by
      rw [← enc_update hq (Function.update_self q 0 t), Function.update_idem, ← h2,
        Function.update_eq_self]
    have h6 := gd_update (t := t) (x := 0) hq
    rw [h2, gd_zero, gd_gen hi] at h6
    have hn' : 2 * ds e + gens b (Function.update t q 0) ≤ s - 1 := by rw [gens] at hn ⊢; omega
    have h7 : 1 ≤ s := by rw [gens] at hn; omega
    rw [h1, ite_eq_right Bool.false_ne_true, h2, ite_eq_right (Nat.succ_ne_zero i),
      ite_eq_left (by omega : i + 1 ≤ 5), Nat.add_sub_cancel, rem_gen (by omega), h5,
          Nat.add_sub_cancel]
    have h8 := vecK_mem (h.close_gen hq hi h2) (g := g) he hn' (by omega) (v := [i])
        (by simpa using hi)
    rwa [Nat.sub_add_cancel h7] at h8
  · have h4 := h.close_pair hq hr h2
    have h9 : Function.update (Function.update t q 0) r 0 q = 0 := by
      rw [Function.update_of_ne hrq.symm, Function.update_self]
    have h10 : t = Function.update (Function.update (Function.update (Function.update t q 0) r 0) q
        (8 + r)) r (8 + q) := by
      funext p
      by_cases e1 : p = r
      · rw [e1, Function.update_self, h3]
      · by_cases e2 : p = q
        · rw [e2, Function.update_of_ne hrq.symm, Function.update_self, h2]
        · simp only [Function.update_of_ne e1, Function.update_of_ne e2]
    have h11 : Function.update (Function.update (Function.update t q 0) r 0) q (8 + r) r = 0 := by
      rw [Function.update_of_ne hrq, Function.update_self]
    have h5 : enc b t = enc b (Function.update (Function.update t q 0) r 0) +
        ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) := by
      conv_lhs => rw [h10]
      rw [enc_update hr h11, enc_update hq h9, add_assoc]
    have h12 := gd_update (t := t) (x := 0) hq
    have h13 := gd_update (t := Function.update t q 0) (x := 0) hr
    rw [Function.update_of_ne hrq, h3, gd_zero, gd_idx] at h13
    rw [h2, gd_zero, gd_idx] at h12
    have hn' : 2 * ds e + gens b (Function.update (Function.update t q 0) r 0) ≤ s := by
      rw [gens] at hn ⊢
      omega
    rw [h1, ite_eq_right Bool.false_ne_true, h2, ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel_left, rem_idx, h5, Nat.add_sub_cancel]
    have h6 := opnK_mem h4 (g := g) he hn' hs hr (notMem_erase r _)
    rwa [insert_erase (mem_erase.mpr ⟨hrq, hrO⟩)] at h6

end Step

/-! ### The instructions on sums of keys -/

/-- A linear map on a sum of keys. -/
theorem sup_ext {M : Type*} [AddCommGroup M] {O : Finset ℕ} {s : ℕ} {S : St} (hS : S ∈ Sup O s)
    {φ ψ : St →+ M}
    (h : ∀ k f, Occurs O s k → φ (.single k f) = ψ (.single k f)) : φ S = ψ S := by
  rw [← Finsupp.sum_single S, Finsupp.sum, map_sum, map_sum]
  exact sum_congr rfl fun k hk => h k _ (hS hk)

theorem lin_mem {O O' : Finset ℕ} {s s' : ℕ} {S : St} (hS : S ∈ Sup O s) {T : ℕ → St}
    (h : ∀ k, Occurs O s k → T k ∈ Sup O' s') :
    Finsupp.linearCombination ℤ[X] T S ∈ Sup O' s' := by
  rw [Finsupp.linearCombination_apply]
  exact sum_mem fun k hk => Submodule.smul_mem _ _ (h k (hS hk))

/-- The indices that are open after an instruction. -/
def outO (O : Finset ℕ) : PackedTest.Ins → Finset ℕ
  | .opn q _ => insert q O
  | .cls q _ _ => O.erase q
  | _ => O
/-- The number of vectors after an instruction. -/
def outS (s : ℕ) : PackedTest.Ins → ℕ
  | .vec _ _ => s + 1
  | _ => s
/-- An instruction fits to the open indices. -/
def InO (O : Finset ℕ) : PackedTest.Ins → Prop
  | .opn q _ => q ∉ O
  | .cls q _ _ => q ∈ O
  | .mon _ _ _ _ => False
  | _ => True

theorem insS_mem {O : Finset ℕ} {s g : ℕ} {S : St} (hS : S ∈ Sup O s) (hs : s ≤ 13)
    {i : PackedTest.Ins} (hi : InsOk i) (hO : InO O i) :
    insS g i S ∈ Sup (outO O i) (outS s i) := by
  refine lin_mem hS ?_
  rintro _ ⟨b, t, e, h, he, hn, rfl⟩
  have hk : Occurs O s (enc b t * 2 ^ PackedTest.E + e) := ⟨b, t, e, h, he, hn, rfl⟩
  have h1 : oneK g (enc b t * 2 ^ PackedTest.E + e) ∈ Sup O s := by
    rw [oneK]; split_ifs
    · exact sup_single hk _
    · exact zero_mem _
  cases i with
  | one => exact h1
  | vec v ls => exact add_mem (sup_mono (Nat.le_succ s) h1) (vecK_mem h he hn hs hi.1)
  | opn q ls => exact opnK_mem h he hn hs hi hO
  | cls q ts ls => exact clsK_mem h he hn hs hi.1 hO
  | mon mask val dn up => exact hO.elim

variable {C : Type*} [CommRing C] {Δ : Data C}

/-- The operation of an instruction on a code. -/
noncomputable def opT (Δ : Data C) : PackedTest.Ins → ℕ → State C
  | .vec v _, c => .single c 1 + vecT false ((nlist v).map fun i => (i, 1))
        (Δ.dots ((nlist v).map fun i => (i, 1))) c
  | .opn q _, c => openT false q c
  | .cls q _ _, c => closeT Δ.dim Δ.gram false q c
  | _, c => .single c 1

/-- **The instructions are those of LineTrace.** -/
theorem insS_phi (h1 : Δ.Symm) (h2 : Δ.gram 0 0 = 1) {O : Finset ℕ} {s g : ℕ} {S : St}
    (hS : S ∈ Sup O s) (hs : s ≤ 13)
    {i : PackedTest.Ins} (hi : InsOk i) (hO : InO O i) : Phi Δ (insS g i S) =
        cutS g (lift (opT Δ i) (Phi Δ S)) := by
  refine sup_ext hS (φ := (Phi Δ).comp (insS g i).toAddMonoidHom)
    (ψ := ((cutS g ∘ₗ lift (opT Δ i)).toAddMonoidHom).comp (Phi Δ)) ?_
  rintro _ f ⟨b, t, e, h, he, hn, rfl⟩
  have hE := expo_of he hn hs
  change Phi Δ (insS g i (.single _ f)) = cutS g (lift (opT Δ i) (Phi Δ (.single _ f)))
  rw [insS, Finsupp.linearCombination_single, Phi_smul, Phi_single, kval_key Δ hE.lt, map_smul,
      lift_single, map_smul, map_smul]
  congr 1
  cases i with
  | one => exact phi_one Δ hE.lt
  | vec v ls =>
    rw [insT, opT, map_add, map_add, smul_add, phi_one Δ hE.lt]
    exact congrArg _ (phi_vec h1 h2 hE hi.1 hi.2 fun j _ => by simp [Data.dots, Function.comp_def])
  | opn q ls => exact phi_opn Δ hE.lt hi
  | cls q ts ls => exact phi_cls h1 h2 hE hi.1 h
  | mon mask val dn up => exact hO.elim

end QED.FourLoop.LineTrace.PackedSound
