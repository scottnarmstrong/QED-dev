/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceModel
import Mathlib.Tactic.Ring

/-!
# The trace program: arithmetic, lists of cells, grades

The first part of the proof that the program of `TraceKernel` computes the steps of `TraceModel`.

* `arith_mod`: the arithmetic modulo `M` has the properties `Arith`;
* `merge_rel`, `smul_rel`, `sdim_rel`, `out_rel`, `mergeE_rel`: the operations on lists of cells
  are the sum and the products of the elements which the lists represent;
* `bit_eq`, `grade_eq`, `parT_eq`: the bits of a code, and the tables of the grades of the blades
  and of the parities.
-/

public section

open Finset
open QED.FourLoop.TraceKernel (Pol El Dot Vec)

namespace QED.FourLoop.TraceModel

/-! ### Tests that fail -/

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)

theorem ble_false {a b : ℕ} (h : ¬a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.2 fun e => h (Nat.le_of_ble_eq_true e)

theorem blt_false {a b : ℕ} (h : ¬a < b) : Nat.blt a b = false := ble_false h

/-! ### The arithmetic modulo `M` -/

section Mod

variable {M : ℕ}

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : TraceKernel.force n f = f n := rfl

theorem repMod_mod (hM : 0 < M) {x : ℕ} {a : ZMod M} (h : (x : ZMod M) = a) :
    RepMod M (x % M) a :=
  ⟨by rw [ZMod.natCast_mod, h], (Nat.mod_lt _ hM).le⟩

theorem repMod_neg {x : ℕ} {a : ZMod M} (h : RepMod M x a) : RepMod M (M - x) (-a) := by
  refine ⟨?_, Nat.sub_le _ _⟩
  rw [Nat.cast_sub h.2, ZMod.natCast_self, h.1, zero_sub]

/-- The product with a term without its sign. -/
theorem scM_eq (n c h : ℕ) : ∃ g : ℕ → ℕ, (∀ f, TraceKernel.scM M n c h f = f g) ∧
    ∀ {x : ℕ} {a : ZMod M}, 0 < M → n < 2 → RepMod M x a →
      RepMod M (g x) ((-1) ^ n * c * 2 ^ h * a) := by
  have key : ∀ g₀ : ℕ → ℕ, (∀ {x : ℕ} {a : ZMod M}, 0 < M → RepMod M x a →
      RepMod M (g₀ x) (c * 2 ^ h * a)) → ∃ g : ℕ → ℕ, (∀ f : (ℕ → ℕ) → Pol,
        Bool.rec (motive := fun _ => Pol) (f fun x => g₀ (Nat.sub M x)) (f g₀) (Nat.beq n 0) =
          f g) ∧ ∀ {x : ℕ} {a : ZMod M}, 0 < M → n < 2 → RepMod M x a →
            RepMod M (g x) ((-1) ^ n * c * 2 ^ h * a) := by
    intro g₀ hg
    rcases n with _ | n
    · exact ⟨g₀, fun f => rfl, fun hM _ hx => by simpa using hg hM hx⟩
    · refine ⟨fun x => g₀ (M - x), fun f => rfl, fun hM hn hx => ?_⟩
      obtain rfl : n = 0 := by omega
      have := hg hM (repMod_neg hx)
      convert this using 1
      ring
  by_cases hh : h = 0
  · subst hh
    by_cases hc : c = 1
    · subst hc
      rcases n with _ | n
      · exact ⟨fun x => x, fun f => rfl, fun _ _ hx => by simpa using hx⟩
      · refine ⟨fun x => (M - x) % M, fun f => rfl, fun hM hn hx => ?_⟩
        obtain rfl : n = 0 := by omega
        have := repMod_mod hM (repMod_neg hx).1
        convert this using 1
        simp
    · obtain ⟨g, h1, h2⟩ := key (fun x => x * c % M) fun hM hx =>
        repMod_mod hM (by rw [Nat.cast_mul, hx.1]; ring)
      refine ⟨g, fun f => ?_, h2⟩
      rw [← h1 f]
      have : Nat.beq c 1 = false := beq_false hc
      simp only [TraceKernel.scM, this]
      rfl
  · have hh' : Nat.beq h 0 = false := beq_false hh
    by_cases hc : c = 1
    · subst hc
      obtain ⟨g, h1, h2⟩ := key (fun x => (x <<< h) % M) fun hM hx =>
        repMod_mod hM (by rw [Nat.shiftLeft_eq]; push_cast; rw [hx.1]; ring)
      refine ⟨g, fun f => ?_, h2⟩
      rw [← h1 f]
      simp only [TraceKernel.scM, hh']
      rfl
    · obtain ⟨g, h1, h2⟩ := key (fun x => ((x * c) <<< h) % M) fun hM hx =>
        repMod_mod hM (by rw [Nat.shiftLeft_eq]; push_cast; rw [hx.1]; ring)
      refine ⟨g, fun f => ?_, h2⟩
      rw [← h1 f]
      have : Nat.beq c 1 = false := beq_false hc
      simp only [TraceKernel.scM, hh', this]
      rfl

theorem neg_one_pow_mod {R : Type*} [Ring R] (n : ℕ) : (-1 : R) ^ (n % 2) = (-1) ^ n :=
  (neg_one_pow_eq_pow_mod_two n).symm

/-- **The arithmetic modulo `M`** is that of the ring `ZMod M`, with the dimension `2 ^ h`. -/
theorem arith_mod {M : ℕ} (hM : 0 < M) (h : ℕ) :
    Arith (TraceKernel.adM M) (TraceKernel.scM M) (TraceKernel.dmM M h) (RepMod M) (TermMod M)
      ((2 : ZMod M) ^ h) where
  zero := ⟨Nat.cast_zero, Nat.zero_le _⟩
  eq_zero h := by rw [← h.1, Nat.cast_zero]
  add hx hy := repMod_mod hM (by rw [Nat.add_eq, Nat.cast_add, hx.1, hy.1])
  scal := by
    intro n c h
    obtain ⟨g, h1, h2⟩ := scM_eq (M := M) n c h
    exact ⟨g, h1, fun ht hx => ht.2 ▸ h2 hM ht.1 hx⟩
  unit ht hx := by
    rw [← ht.2]
    simpa using hx
  sign hn := ⟨hn, by simp⟩
  mul_sign ht := ⟨Nat.mod_lt _ two_pos, by rw [neg_one_pow_mod, pow_add, ← ht.2]; ring⟩
  pow n ht := ⟨two_pos, by rw [← ht.2]; ring⟩
  dims := by
    intro n m x a hn hx
    have key : ∀ {y : ℕ} {b : ZMod M}, RepMod M y b →
        RepMod M ((y <<< h + m * (M - y)) % M) ((2 ^ h - m) * b) := fun hy =>
      repMod_mod hM (by
        rw [Nat.cast_add, Nat.cast_mul, (repMod_neg hy).1, Nat.shiftLeft_eq, Nat.cast_mul, hy.1]
        push_cast
        ring)
    rcases n with _ | n
    · rw [pow_zero, one_mul]
      exact key hx
    · obtain rfl : n = 0 := by omega
      have e : (-1 : ZMod M) ^ (0 + 1) * (2 ^ h - m) * a = (2 ^ h - m) * -a := by ring
      rw [e]
      exact key (repMod_neg hx)

end Mod

/-! ### Lists of cells -/

section Cells

variable {A : Type*} [CommRing A] {ad : ℕ → ℕ → ℕ} {sc : ℕ → ℕ → ℕ → ((ℕ → ℕ) → Pol) → Pol}
  {dm : ℕ → ℕ → ℕ → ℕ} {R : ℕ → A → Prop} {T : ℕ → ℕ → ℕ → A → Prop} {dim : A}
  {p q : Pol} {P Q : AddMonoidAlgebra A ℕ} {a b : El} {S S' : State (AddMonoidAlgebra A ℕ)}

theorem merge_nil (q : Pol) : TraceKernel.merge ad .nil q = q := rfl

theorem merge_cons_nil (k c : ℕ) (t : Pol) :
    TraceKernel.merge ad (.cons k c t) .nil = .cons k c t := rfl

theorem merge_cons_cons (k c k' c' : ℕ) (t t' : Pol) :
    TraceKernel.merge ad (.cons k c t) (.cons k' c' t') =
      if k < k' then .cons k c (TraceKernel.merge ad t (.cons k' c' t')) else
        if k = k' then if ad c c' = 0 then TraceKernel.merge ad t t' else
          .cons k (ad c c') (TraceKernel.merge ad t t')
        else .cons k' c' (TraceKernel.merge ad (.cons k c t) t') := by
  have e : TraceKernel.merge ad (.cons k c t) (.cons k' c' t') =
      Bool.rec (motive := fun _ => Pol) (.cons k c (TraceKernel.merge ad t (.cons k' c' t')))
        (Bool.rec (motive := fun _ => Pol) (.cons k' c' (TraceKernel.merge ad (.cons k c t) t'))
          (TraceKernel.force (ad c c') fun s => Bool.rec (motive := fun _ => Pol)
            (.cons k s (TraceKernel.merge ad t t')) (TraceKernel.merge ad t t') (Nat.beq s 0))
          (Nat.beq k k')) (Nat.ble k' k) := rfl
  rw [e, force_eq]
  split_ifs with h1 h2 h3
  · rw [ble_false (Nat.not_le.2 h1)]
  · rw [show Nat.ble k' k = true by simpa using h1, show Nat.beq k k' = true by simpa using h2,
      show Nat.beq (ad c c') 0 = true by simpa using h3]
  · rw [show Nat.ble k' k = true by simpa using h1, show Nat.beq k k' = true by simpa using h2,
      beq_false h3]
  · rw [show Nat.ble k' k = true by simpa using h1, beq_false h2]

/-- **The sum of two polynomials.** -/
theorem merge_rel (h : Arith ad sc dm R T dim) (hp : PolRel R p P) (hq : PolRel R q Q) :
    PolRel R (TraceKernel.merge ad p q) (P + Q) := by
  induction hp generalizing q Q with
  | nil => rwa [merge_nil, zero_add]
  | @cons k c a t P hc hp ih =>
    induction hq with
    | nil => rw [merge_cons_nil, add_zero]; exact .cons hc hp
    | @cons k' c' a' t' Q hc' hq ih' =>
      rw [merge_cons_cons]
      split_ifs with h1 h2 h3
      · rw [add_assoc]
        exact .cons hc (ih (.cons hc' hq))
      · subst h2
        have h4 := h.eq_zero (h3 ▸ h.add hc hc')
        rw [add_add_add_comm, ← AddMonoidAlgebra.single_add, h4, AddMonoidAlgebra.single_zero,
          zero_add]
        exact ih hq
      · subst h2
        rw [add_add_add_comm, ← AddMonoidAlgebra.single_add]
        exact .cons (h.add hc hc') (ih hq)
      · rw [add_left_comm]
        exact .cons hc' ih'

/-- A list with changed keys and numbers. -/
theorem PolRel.map {f : ℕ → ℕ} {g : Pol → Pol} {s : ℕ} {t : A} (h0 : g .nil = .nil)
    (h1 : ∀ k x u, g (.cons k x u) = .cons (k + s) (f x) (g u))
    (hf : ∀ {x a}, R x a → R (f x) (t * a)) (hp : PolRel R p P) :
    PolRel R (g p) (.single s t * P) := by
  induction hp with
  | nil => rw [h0, mul_zero]; exact .nil
  | cons hc _ ih =>
    rw [h1, mul_add, AddMonoidAlgebra.single_mul_single, add_comm s]
    exact .cons (hf hc) ih

/-- **The product with a term.** -/
theorem smul_rel (h : Arith ad sc dm R T dim) {n s c k : ℕ} {t : A} (ht : T n c k t)
    (hp : PolRel R p P) : PolRel R (TraceKernel.smul sc n s c k p) (.single s t * P) := by
  obtain ⟨g, h1, h2⟩ := h.scal (n := n) (c := c) (h := k)
  have key : PolRel R (sc n c k fun f => Pol.rec (motive := fun _ => Pol) .nil
      (fun k x _ ih => TraceKernel.force (Nat.add k s) fun k => TraceKernel.force (f x) fun x =>
        .cons k x ih) p) (.single s t * P) := by
    rw [h1]
    exact PolRel.map (f := g) (g := fun p => Pol.rec (motive := fun _ => Pol) .nil
      (fun k x _ ih => TraceKernel.force (Nat.add k s) fun k => TraceKernel.force (g x) fun x =>
        .cons k x ih) p) rfl (fun _ _ _ => rfl) (h2 ht) hp
  by_cases hn : n = 0
  · by_cases hs : s = 0
    · by_cases hc : c = 1
      · by_cases hk : k = 0
        · subst hn hs hc hk
          exact PolRel.map (f := fun x => x) (g := fun p => p) rfl (fun _ _ _ => rfl)
            (h.unit ht) hp
        · rw [TraceKernel.smul, beq_false hk]
          subst hn hs hc
          exact key
      · rw [TraceKernel.smul, beq_false hc]
        subst hn hs
        exact key
    · rw [TraceKernel.smul, beq_false hs]
      subst hn
      exact key
  · rw [TraceKernel.smul, beq_false hn]
    exact key

/-- **The product with `(-1) ^ n * (dim - m)`.** -/
theorem sdim_rel (h : Arith ad sc dm R T dim) {n : ℕ} (hn : n < 2) (m : ℕ) (hp : PolRel R p P) :
    PolRel R (TraceKernel.sdim dm n m p)
      ((-1) ^ n * (.single 0 dim - (m : AddMonoidAlgebra A ℕ)) * P) := by
  have e : (-1) ^ n * (.single 0 dim - (m : AddMonoidAlgebra A ℕ)) =
      .single 0 ((-1) ^ n * (dim - m)) := by
    have h1 : (m : AddMonoidAlgebra A ℕ) = .single 0 (m : A) := rfl
    have h2 : (-1 : AddMonoidAlgebra A ℕ) = .single 0 (-1 : A) := by
      rw [AddMonoidAlgebra.single_neg]; rfl
    rw [h1, h2, AddMonoidAlgebra.single_pow, ← AddMonoidAlgebra.single_sub,
      AddMonoidAlgebra.single_mul_single, smul_zero, add_zero]
  rw [e]
  exact PolRel.map (f := dm n m) rfl (fun _ _ _ => rfl) (h.dims m hn) hp

/-- **The product with a sum of terms.** -/
theorem out_rel (h : Arith ad sc dm R T dim) {c : Dot} {W : AddMonoidAlgebra A ℕ}
    (hc : DotRel T c W) (hp : PolRel R p P) : PolRel R (TraceKernel.out ad sc c p) (W * P) := by
  induction hc with
  | nil => rw [zero_mul]; exact .nil
  | cons ht _ ih => rw [add_mul]; exact merge_rel h (smul_rel h ht hp) ih

theorem mergeE_cons_cons (s s' : ℕ) (p p' : Pol) (t t' : El) :
    TraceKernel.mergeE ad (.cons s p t) (.cons s' p' t') =
      if s ≤ s' then if s = s' then .cons s (TraceKernel.merge ad p p') (TraceKernel.mergeE ad t t')
        else .cons s p (TraceKernel.mergeE ad t (.cons s' p' t'))
      else .cons s' p' (TraceKernel.mergeE ad (.cons s p t) t') := by
  have e : TraceKernel.mergeE ad (.cons s p t) (.cons s' p' t') =
      Bool.rec (motive := fun _ => El) (.cons s' p' (TraceKernel.mergeE ad (.cons s p t) t'))
        (Bool.rec (motive := fun _ => El) (.cons s p (TraceKernel.mergeE ad t (.cons s' p' t')))
          (.cons s (TraceKernel.merge ad p p') (TraceKernel.mergeE ad t t')) (Nat.beq s s'))
        (Nat.ble s s') := rfl
  rw [e]
  split_ifs with h1 h2
  · rw [show Nat.ble s s' = true by simpa using h1, show Nat.beq s s' = true by simpa using h2]
  · rw [show Nat.ble s s' = true by simpa using h1, beq_false h2]
  · rw [ble_false h1]

/-- **The sum of two states.** -/
theorem mergeE_rel (h : Arith ad sc dm R T dim) (ha : ElRel R a S) (hb : ElRel R b S') :
    ElRel R (TraceKernel.mergeE ad a b) (S + S') := by
  induction ha generalizing b S' with
  | nil => rw [zero_add]; exact hb
  | @cons s p P t S hp ht ih =>
    induction hb with
    | nil => rw [add_zero]; exact .cons hp ht
    | @cons s' p' P' t' S' hp' ht' ih' =>
      rw [mergeE_cons_cons]
      split_ifs with h1 h2
      · subst h2
        rw [add_add_add_comm, ← Finsupp.single_add]
        exact .cons (merge_rel h hp hp') (ih ht')
      · rw [add_assoc]
        exact .cons hp (ih (.cons hp' ht'))
      · rw [add_left_comm]
        exact .cons hp' ih'

end Cells

/-! ### The tables of bits -/

theorem bit_eq (c i : ℕ) : TraceKernel.bit c i = if c.testBit i then 1 else 0 := by
  have h : TraceKernel.bit c i = (c >>> i) &&& 1 := rfl
  rw [h, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ i) with e | e <;> simp [e]

theorem bl_eq (c : ℕ) : TraceKernel.bl c = c % 128 := Nat.and_two_pow_sub_one_eq_mod c 7

theorem testBit_blade (c : ℕ) {j : ℕ} (hj : j < 7) : (c % 128).testBit j = c.testBit j := by
  rw [show 128 = 2 ^ 7 by norm_num, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]

theorem grade_mod (c : ℕ) : grade (c % 128) = grade c := by
  rw [grade, grade]
  congr 1
  exact filter_congr fun j hj => by rw [testBit_blade c (mem_range.1 hj)]

theorem above_mod (c i : ℕ) : above (c % 128) i = above c i := by
  rw [above, above]
  congr 1
  exact filter_congr fun j hj => by rw [testBit_blade c (mem_range.1 hj)]

/-- **The table of the grades.** -/
theorem grade_eq (c : ℕ) : TraceKernel.grade c = grade c := by
  have h : ∀ b < 128, (TraceKernel.grT >>> (3 * b)) &&& 7 = grade b := by decide +kernel
  rw [← grade_mod, ← h _ (Nat.mod_lt _ (by norm_num)), ← bl_eq]
  rfl

/-- **The table of the parities.** -/
theorem parT_eq (c : ℕ) {i : ℕ} (hi : i < 7) :
    ((TraceKernel.parT >>> (128 * (i + 1))) >>> (TraceKernel.bl c)) % 2 = above c i % 2 := by
  have h : ∀ i < 7, ∀ b < 128,
      ((TraceKernel.parT >>> (128 * (i + 1))) >>> b) % 2 = above b i % 2 := by decide +kernel
  rw [← above_mod, bl_eq]
  exact h i hi _ (Nat.mod_lt _ (by norm_num))

end QED.FourLoop.TraceModel

end
