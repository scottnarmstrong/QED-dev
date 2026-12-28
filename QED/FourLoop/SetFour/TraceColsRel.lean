/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceStates
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The trace program: families of states and lists of steps

The last part of the proof that the program computes the model.

* `digit_dg`, `pass_eq`: the letters that are still to come;
* `mergeC_rel`, `mapC_rel`, `each_rel`: the sum of two families, a map on all states, and a step
  that reads the letter at a site;
* `letter_rel`, `comp_rel`, `prop_rel`, `times_rel`: the steps of a line; `lineC_rel`: a line with
  all insertions;
* `runC_rel`: **a list of steps**. The coefficient which the program compares at the end is the
  only one of the last family of the model.
-/

public section

open Finset
open QED.FourLoop.TraceKernel (Pol El Dot Vec Col Steps)

namespace QED.FourLoop.TraceModel

/-! ### Letters -/

theorem pow_four_mul (s : ℕ) : 2 ^ (4 * s) = 16 ^ s := by rw [pow_mul]; norm_num

theorem digit_dg (r s : ℕ) : TraceKernel.digit r s = dg r s := by
  have h : TraceKernel.digit r s = (r >>> (4 * s)) &&& 15 := rfl
  rw [h, Nat.shiftRight_eq_div_pow, pow_four_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

theorem seek_rec (z r n : ℕ) : Nat.rec (motive := fun _ => ℕ) r (fun t ih =>
    Bool.rec (motive := fun _ => ℕ) ih (r - 2 <<< (4 * t))
      (Nat.beq (TraceKernel.digit r t) z)) n = seek z r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seek]
    simp only [digit_dg, Nat.shiftLeft_eq, pow_four_mul] at ih ⊢
    rw [ih]
    by_cases h : dg r n = z
    · rw [beq_true h, ite_eq_left h]
    · rw [beq_false h, ite_eq_right h]

theorem pass_eq (r s : ℕ) : TraceKernel.pass r s (dg r s) = pass r s := by
  have e (z : ℕ) : TraceKernel.pass r s z = Bool.rec (motive := fun _ => ℕ)
      (r - z <<< (4 * s)) (Nat.rec (motive := fun _ => ℕ) (r - z <<< (4 * s)) (fun t ih =>
        Bool.rec (motive := fun _ => ℕ) ih (r - z <<< (4 * s) - 2 <<< (4 * t))
          (Nat.beq (TraceKernel.digit (r - z <<< (4 * s)) t) z)) 5) (Nat.ble 8 z) := rfl
  rw [e, seek_rec, pass, Nat.shiftLeft_eq, pow_four_mul]
  by_cases h : 8 ≤ dg r s
  · rw [Nat.ble_eq_true_of_le h, ite_eq_left h]
  · rw [ble_false h, ite_eq_right h]

/-! ### Families of states -/

theorem forceC_eq {α : Type} (c : Col) (f : Col → α) : TraceKernel.forceC c f = f c := by
  induction c generalizing f with
  | nil => rfl
  | cons r a t ih =>
    exact (forceE_eq a fun a => TraceKernel.forceC t fun t => f (.cons r a t)).trans
      (ih fun t => f (.cons r a t))

variable {A : Type*} [CommRing A] {ad : ℕ → ℕ → ℕ} {sc : ℕ → ℕ → ℕ → ((ℕ → ℕ) → Pol) → Pol}
  {dm : ℕ → ℕ → ℕ → ℕ} {R : ℕ → A → Prop} {T : ℕ → ℕ → ℕ → A → Prop} {dim : A}
  {a : El} {S : State (AddMonoidAlgebra A ℕ)}

theorem mergeC_cons_cons (s s' : ℕ) (p p' : El) (t t' : Col) :
    TraceKernel.mergeC ad (.cons s p t) (.cons s' p' t') =
      if s ≤ s' then if s = s' then
          .cons s (TraceKernel.mergeE ad p p') (TraceKernel.mergeC ad t t')
        else .cons s p (TraceKernel.mergeC ad t (.cons s' p' t'))
      else .cons s' p' (TraceKernel.mergeC ad (.cons s p t) t') := by
  have e : TraceKernel.mergeC ad (.cons s p t) (.cons s' p' t') =
      Bool.rec (motive := fun _ => Col) (.cons s' p' (TraceKernel.mergeC ad (.cons s p t) t'))
        (Bool.rec (motive := fun _ => Col) (.cons s p (TraceKernel.mergeC ad t (.cons s' p' t')))
          (.cons s (TraceKernel.mergeE ad p p') (TraceKernel.mergeC ad t t')) (Nat.beq s s'))
        (Nat.ble s s') := rfl
  rw [e]
  split_ifs with h1 h2
  · rw [Nat.ble_eq_true_of_le h1, beq_true h2]
  · rw [Nat.ble_eq_true_of_le h1, beq_false h2]
  · rw [ble_false h1]

theorem ColRel.cast {a : Col} {X Y : Cols (AddMonoidAlgebra A ℕ)} (h : ColRel R a X)
    (e : Y = X) : ColRel R a Y := e ▸ h

/-- **The sum of two families.** -/
theorem mergeC_rel (h : Arith ad sc dm R T dim) {a b : Col} {X Y : Cols (AddMonoidAlgebra A ℕ)}
    (ha : ColRel R a X) (hb : ColRel R b Y) : ColRel R (TraceKernel.mergeC ad a b) (X + Y) := by
  induction ha generalizing b Y with
  | nil => rw [zero_add]; exact hb
  | @cons s p t S X hs hp ht ih =>
    induction hb with
    | nil => rw [add_zero]; exact .cons hs hp ht
    | @cons s' p' t' S' Y hs' hp' ht' ih' =>
      rw [mergeC_cons_cons]
      split_ifs with h1 h2
      · subst h2
        rw [add_add_add_comm, ← Finsupp.single_add]
        exact .cons hs (mergeE_rel h hp hp') (ih ht')
      · rw [add_assoc]
        exact .cons hs hp (ih (.cons hs' hp' ht'))
      · rw [add_left_comm]
        exact .cons hs' hp' ih'

theorem all_one (φ : State (AddMonoidAlgebra A ℕ) →ₗ[AddMonoidAlgebra A ℕ]
    State (AddMonoidAlgebra A ℕ)) (r : ℕ) (S : State (AddMonoidAlgebra A ℕ)) :
    all φ (.single r S) = .single r (φ S) := by
  rw [all, Finsupp.lsum_single]
  rfl

theorem each_one (s : ℕ) (φ : ℕ → State (AddMonoidAlgebra A ℕ) →ₗ[AddMonoidAlgebra A ℕ]
    State (AddMonoidAlgebra A ℕ)) (r : ℕ) (S : State (AddMonoidAlgebra A ℕ)) :
    each s φ (.single r S) = .single (pass r s) (φ (dg r s) S) := by
  rw [each, Finsupp.lsum_single]
  rfl

/-- **A map on all states.** Empty states are left out. -/
theorem mapC_rel {f : El → El} {φ : State (AddMonoidAlgebra A ℕ) →ₗ[AddMonoidAlgebra A ℕ]
    State (AddMonoidAlgebra A ℕ)} (hf : ∀ a S, ElRel R a S → ElRel R (f a) (φ S)) {a : Col}
    {X : Cols (AddMonoidAlgebra A ℕ)} (ha : ColRel R a X) :
    ColRel R (TraceKernel.mapC f a) (all φ X) := by
  induction ha with
  | nil => rw [map_zero]; exact .nil
  | @cons r a t S X hr ha _ ih =>
    have e : TraceKernel.mapC f (.cons r a t) = TraceKernel.forceE (f a) fun b =>
      El.rec (motive := fun _ => Col) (TraceKernel.mapC f t)
        (fun _ _ _ _ => .cons r b (TraceKernel.mapC f t)) b := rfl
    have hb := hf a S ha
    rw [e, forceE_eq, map_add, all_one]
    generalize f a = b at hb
    cases b with
    | nil =>
      rw [elRel_nil hb, Finsupp.single_zero, zero_add]
      exact ih
    | cons => exact .cons hr hb ih

/-- One more pair in a list. -/
theorem insertC_rel (h : Arith ad sc dm R T dim) {r : ℕ} (hr : Fine r) (ha : ElRel R a S) {t : Col}
    {X : Cols (AddMonoidAlgebra A ℕ)} (ht : ColRel R t X) :
    ∃ t', (∀ f : Col → Col, TraceKernel.insertC ad r a t f = f t') ∧
      ColRel R t' (.single r S + X) := by
  induction ht with
  | nil => exact ⟨.cons r a .nil, fun _ => rfl, .cons hr ha .nil⟩
  | @cons s p t S' X hs hp ht ih =>
    have e (f : Col → Col) : TraceKernel.insertC ad r a (.cons s p t) f =
        Bool.rec (motive := fun _ => Col) (TraceKernel.insertC ad r a t fun t => f (.cons s p t))
          (Bool.rec (motive := fun _ => Col) (f (.cons r a (.cons s p t)))
            (TraceKernel.forceE (TraceKernel.mergeE ad a p) fun p => f (.cons r p t))
            (Nat.beq r s)) (Nat.ble r s) := rfl
    by_cases h1 : r ≤ s
    · by_cases h2 : r = s
      · refine ⟨.cons r (TraceKernel.mergeE ad a p) t, fun f => ?_, ?_⟩
        · rw [e, Nat.ble_eq_true_of_le h1, beq_true h2]
          exact forceE_eq _ _
        · subst h2
          rw [← add_assoc, ← Finsupp.single_add]
          exact .cons hr (mergeE_rel h ha hp) ht
      · refine ⟨.cons r a (.cons s p t), fun f => ?_, .cons hr ha (.cons hs hp ht)⟩
        rw [e, Nat.ble_eq_true_of_le h1, beq_false h2]
    · obtain ⟨t', h3, h4⟩ := ih
      refine ⟨.cons s p t', fun f => ?_, ?_⟩
      · rw [e, ble_false h1]
        exact h3 fun t => f (.cons s p t)
      · rw [add_left_comm]
        exact .cons hs hp h4

/-- **A step that reads the letter at the site `s`.** -/
theorem each_rel (h : Arith ad sc dm R T dim) {s : ℕ} (hs : s < 5) {f : ℕ → El → El}
    {φ : ℕ → State (AddMonoidAlgebra A ℕ) →ₗ[AddMonoidAlgebra A ℕ] State (AddMonoidAlgebra A ℕ)}
    (hf : ∀ z ≤ 9, ∀ a S, ElRel R a S → ElRel R (f z a) (φ z S)) {a : Col}
    {X : Cols (AddMonoidAlgebra A ℕ)} (ha : ColRel R a X) :
    ColRel R (TraceKernel.each ad s f a) (each s φ X) := by
  let G (a : Col) : Col → Col := Col.rec (motive := fun _ => Col → Col) (fun t => t)
    (fun r a _ ih t => TraceKernel.force (TraceKernel.digit r s) fun z =>
      TraceKernel.force (TraceKernel.pass r s z) fun r => TraceKernel.forceE (f z a) fun b =>
        El.rec (motive := fun _ => Col) (TraceKernel.step (ih t)) (fun _ _ _ _ =>
          TraceKernel.insertC ad r b t fun t => TraceKernel.step (ih t)) b) a
  have key : ∀ t Y, ColRel R t Y → ColRel R (G a t) (each s φ X + Y) := by
    induction ha with
    | nil => intro t Y ht; rw [map_zero, zero_add]; exact ht
    | @cons r a u S X hr ha _ ih =>
      intro t Y ht
      have e : G (.cons r a u) t = TraceKernel.forceE (f (TraceKernel.digit r s) a) fun b =>
        El.rec (motive := fun _ => Col) (G u t) (fun _ _ _ _ => TraceKernel.insertC ad
          (TraceKernel.pass r s (TraceKernel.digit r s)) b t fun t => G u t) b := rfl
      have hb := hf (dg r s) (hr.le s hs) a S ha
      rw [e, forceE_eq, digit_dg, pass_eq, map_add, each_one]
      generalize f (dg r s) a = b at hb
      cases b with
      | nil =>
        rw [elRel_nil hb, Finsupp.single_zero, zero_add]
        exact ih t Y ht
      | cons c p v =>
        obtain ⟨t', h1, h2⟩ := insertC_rel h (fine_pass hr hs) hb ht
        have h3 := ih t' _ h2
        rw [← add_assoc, add_comm (each s φ X)] at h3
        exact (h1 (G u)).symm ▸ h3
  have h0 := key .nil 0 .nil
  rwa [add_zero] at h0

/-! ### Products with a term -/

theorem single_two_pow (p k : ℕ) (t : A) :
    (AddMonoidAlgebra.single k (2 ^ p * t) : AddMonoidAlgebra A ℕ) = 2 ^ p * .single k t := by
  induction p with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ p ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ← ih, two_mul, two_mul,
      AddMonoidAlgebra.single_add]

/-- The product of a state with a term. -/
theorem smulE_rel (h : Arith ad sc dm R T dim) {n s c k : ℕ} {t : A} (ht : T n c k t)
    (ha : ElRel R a S) : ElRel R (El.rec (motive := fun _ => El) .nil
      (fun b p _ ih => .cons b (TraceKernel.smul sc n s c k p) ih) a)
        ((AddMonoidAlgebra.single s t : AddMonoidAlgebra A ℕ) • S) := by
  induction ha with
  | nil => rw [smul_zero]; exact .nil
  | cons hp _ ih =>
    rw [smul_add, Finsupp.smul_single, smul_eq_mul]
    exact .cons (smul_rel h ht hp) ih

theorem all_smul (c : AddMonoidAlgebra A ℕ) (X : Cols (AddMonoidAlgebra A ℕ)) :
    all (c • LinearMap.id) X = c • X := by
  have e : all (c • LinearMap.id) = c • (LinearMap.id : Cols (AddMonoidAlgebra A ℕ)
      →ₗ[AddMonoidAlgebra A ℕ] Cols (AddMonoidAlgebra A ℕ)) := by
    refine Finsupp.lhom_ext fun r S => ?_
    simp only [all_one, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_single]
  rw [e]
  rfl

/-- The heights of the terms may be added. -/
def HasTwo (T : ℕ → ℕ → ℕ → A → Prop) : Prop :=
  ∀ {n c h t} (k : ℕ), T n c h t → T n c (h + k) (2 ^ k * t)

theorem hasTwo_mod (M : ℕ) : HasTwo (TermMod M) := fun k ht =>
  ⟨ht.1, by rw [← ht.2, pow_add]; ring⟩

/-- **The product with a power of the factor of a line**, a sign and a power of two. -/
theorem times_rel (h : Arith ad sc dm R T dim) (h2 : HasTwo T) {kx sx : ℕ → ℕ} {n p e' i : ℕ}
    (hn : n < 2) {t : A} (ht : T 0 1 (sx i) t) {a : Col} {X : Cols (AddMonoidAlgebra A ℕ)}
    (ha : ColRel R a X) : ColRel R (TraceKernel.times sc kx sx n p e' i a)
      (((-1) ^ n * 2 ^ p * (.single (kx i) t) ^ e' : AddMonoidAlgebra A ℕ) • X) := by
  have h1 := h.mul_sign (m := n) (h2 p (h.pow e' ht))
  rw [add_zero, Nat.mod_eq_of_lt hn] at h1
  have e : ((-1) ^ n * 2 ^ p * (.single (kx i) t) ^ e' : AddMonoidAlgebra A ℕ) =
      .single (e' * kx i) ((-1) ^ n * (2 ^ p * t ^ e')) := by
    rw [single_sign, single_two_pow, AddMonoidAlgebra.single_pow, smul_eq_mul, mul_assoc]
  rw [e, ← all_smul]
  exact mapC_rel (fun a S ha => smulE_rel h h1 ha) ha

/-! ### The steps of a line -/

section Data

variable {basis : ℕ → Vec} {k1 k3 pv : Vec} {mk mh : ℕ} {lineV : ℕ → Vec} {lineD : ℕ → ℕ → Dot}
  {kx sx : ℕ → ℕ} {D : Data (AddMonoidAlgebra A ℕ)} {e : ℕ → ℕ → AddMonoidAlgebra A ℕ}
  {a : Col} {X : Cols (AddMonoidAlgebra A ℕ)}

/-- **The matrix of the letter at a site.** -/
theorem letter_rel (h : Arith ad sc dm R T dim)
    (hD : ShareRel T dim basis k1 k3 pv mk mh lineV lineD kx sx D e) (g : ℕ) {s : ℕ} (hs : s < 5)
    (ha : ColRel R a X) :
    ColRel R (TraceKernel.letter ad sc dm basis k1 k3 pv g s a) (D.letterC g s X) := by
  refine each_rel h hs (fun z hz a S ha => ?_) ha
  have h1 := rmv_rel h hD.k1 g 0 ha
  have h3 := rmv_rel h hD.k3 g 0 ha
  have h5 := rmv_rel h hD.pv g 0 ha
  have hc : ∀ q < 2, ElRel R _ _ := fun q hq => rclose_rel h hD.basis g hq ha
  have hg : ∀ q < 2, ElRel R _ _ := fun q hq => rgam_rel h g hq ha
  rw [← hD.dim] at hc
  interval_cases z
  · exact h1
  · exact h1
  · exact h3
  · exact h3
  · exact h5
  · exact h5
  · exact hc 0 (by norm_num)
  · exact hc 1 (by norm_num)
  · exact hg 0 (by norm_num)
  · exact hg 1 (by norm_num)

/-- **The component of a vector in place of the letter at a site.** -/
theorem comp_rel (h : Arith ad sc dm R T dim)
    (hD : ShareRel T dim basis k1 k3 pv mk mh lineV lineD kx sx D e) {i s : ℕ} (hi : i < 6)
    (hs : s < 5) (ha : ColRel R a X) :
    ColRel R (TraceKernel.comp ad sc (lineV i) (lineD i) s a) (compC (D.line i) (e i) s X) := by
  refine each_rel h hs (fun z hz a S ha => ?_) ha
  have hv := hD.line i hi
  have h1 : ∀ z ≤ 5, ElRel R (TraceKernel.timesE ad sc (lineD i z) a) (e i z • S) :=
    fun z hz => timesE_rel h (hD.dots i hi z hz) ha
  have h2 : ∀ q < 2, ElRel R _ _ := fun q hq => subst_rel h hv hq ha
  obtain ⟨w, d, hw, hw', -⟩ := hv.wt
  have h3 : ∀ o, ElRel R _ _ := fun o => mark_rel h hw' 0 o ha
  rw [hw] at h2 ⊢
  interval_cases z
  · exact h1 0 (by norm_num)
  · exact h1 1 (by norm_num)
  · exact h1 2 (by norm_num)
  · exact h1 3 (by norm_num)
  · exact h1 4 (by norm_num)
  · exact h1 5 (by norm_num)
  · exact h2 0 (by norm_num)
  · exact h2 1 (by norm_num)
  · exact h3 7
  · exact h3 10

/-- **The numerator of a line.** -/
theorem prop_rel (h : Arith ad sc dm R T dim)
    (hD : ShareRel T dim basis k1 k3 pv mk mh lineV lineD kx sx D e) (g : ℕ) {i : ℕ} (hi : i < 6)
    (ha : ColRel R a X) : ColRel R (TraceKernel.prop ad sc mk mh lineV g i a) (D.propC g i X) := by
  obtain ⟨t, ht, hm⟩ := hD.mass
  refine mapC_rel (fun a S ha => ?_) ha
  have h1 := mergeE_rel h (smulE_rel h (s := mk) ht (cutG_rel g ha))
    (rmv_rel h (hD.line i hi) g 1 ha)
  rw [← hm] at h1
  exact h1

theorem cutC_rel (g : ℕ) (ha : ColRel R a X) :
    ColRel R (TraceKernel.mapC (TraceKernel.cutG g) a) (cutC g X) :=
  mapC_rel (fun _ _ ha => cutG_rel g ha) ha

/-- The five products with factors of a line. -/
theorem factors_rel (h : Arith ad sc dm R T dim) (h2 : HasTwo T)
    (hD : ShareRel T dim basis k1 k3 pv mk mh lineV lineD kx sx D e) {i : ℕ} (hi : i < 6)
    {a : Col} {X : Cols (AddMonoidAlgebra A ℕ)} (ha : ColRel R a X) :
    ColRel R (TraceKernel.times sc kx sx 0 1 1 i a) (D.x i • X) ∧
    ColRel R (TraceKernel.times sc kx sx 1 0 0 i a) (-X) ∧
    ColRel R (TraceKernel.times sc kx sx 0 1 0 i a) ((2 : AddMonoidAlgebra A ℕ) • X) ∧
    ColRel R (TraceKernel.times sc kx sx 1 1 0 i a) (-((2 : AddMonoidAlgebra A ℕ) • X)) ∧
    ColRel R (TraceKernel.times sc kx sx 0 2 2 i a) (D.x i ^ 2 • X) := by
  obtain ⟨t, ht, hx⟩ := hD.x i hi
  have key {n p e' : ℕ} (hn : n < 2) := times_rel h h2 (kx := kx) (p := p) (e' := e') hn ht ha
  have hx' : D.x i = 2 * .single (kx i) t := by
    have h3 := single_two_pow 1 (kx i) t
    rwa [pow_one, pow_one, ← hx] at h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert key (n := 0) (p := 1) (e' := 1) two_pos using 2
    rw [hx']; ring
  · convert key (n := 1) (p := 0) (e' := 0) one_lt_two using 1
    rw [pow_zero, pow_zero, mul_one, mul_one, pow_one]
    module
  · convert key (n := 0) (p := 1) (e' := 0) two_pos using 2
    ring
  · convert key (n := 1) (p := 1) (e' := 0) one_lt_two using 1
    rw [pow_zero, pow_one, pow_one, mul_one, neg_one_mul]
    module
  · convert key (n := 0) (p := 2) (e' := 2) two_pos using 2
    rw [hx']; ring

variable {q : TraceKernel.Quad} {Q : Quad (AddMonoidAlgebra A ℕ)}

theorem line_sum {C M : Type*} [CommRing C] [AddCommGroup M] [Module C M] (x : C) (φ : M →ₗ[C] M)
    (a b c u v p q r s : M) : x • (a + b - c) + φ (u - v) + (2 : C) • (p - q + r - s) =
      x • (a + (b + -c)) + (φ (u + -v) + ((2 : C) • p + -((2 : C) • q) +
        ((2 : C) • r + -((2 : C) • s)))) := by
  rw [← sub_eq_add_neg u]
  module

/-- **A line with all insertions.** -/
theorem lineC_rel (h : Arith ad sc dm R T dim) (h2 : HasTwo T)
    (hD : ShareRel T dim basis k1 k3 pv mk mh lineV lineD kx sx D e) {i : ℕ} (hi : i < 6) (g : ℕ)
    (hq : QuadRel R q Q) {f : TraceKernel.Quad → Bool}
    (hf : TraceKernel.lineC ad sc dm basis k1 k3 pv mk mh lineV lineD kx sx i g q f = true) :
    ∃ q', QuadRel R q' (D.lineC e i g Q) ∧ f q' = true := by
  obtain ⟨s0, s1, s2, s3, rfl, h0, h1, h2', h3⟩ := hq
  have pr {a X} (g) (ha : ColRel R a X) := prop_rel h hD g hi ha
  have l3 {a X} (g) (ha : ColRel R a X) := letter_rel h hD g (s := 3) (by norm_num) ha
  have l4 {a X} (g) (ha : ColRel R a X) := letter_rel h hD g (s := 4) (by norm_num) ha
  have c3 {a X} (ha : ColRel R a X) := comp_rel h hD hi (s := 3) (by norm_num) ha
  have c4 {a X} (ha : ColRel R a X) := comp_rel h hD hi (s := 4) (by norm_num) ha
  have tX {a X} (ha : ColRel R a X) := (factors_rel h h2 hD hi ha).1
  have tN {a X} (ha : ColRel R a X) := (factors_rel h h2 hD hi ha).2.1
  have t2 {a X} (ha : ColRel R a X) := (factors_rel h h2 hD hi ha).2.2.1
  have tM {a X} (ha : ColRel R a X) := (factors_rel h h2 hD hi ha).2.2.2.1
  have mg {a b X Y} (ha : ColRel R a X) (hb : ColRel R b Y) := mergeC_rel h ha hb
  have b1 := pr (g + 1) h1
  have b2 := pr (g + 1) h2'
  have g1 := l3 (g + 3) h0
  have g2 := l4 (g + 3) h0
  have d := mg (l4 (g + 1) g1) (tN (l3 (g + 1) g2))
  have hh := mg (pr g h3) (mg (l4 g h1) (tN (l3 g h2')))
  have he := mg (mg (t2 (c4 (cutC_rel g b1))) (tM (c3 (cutC_rel g b2))))
    (mg (t2 (c3 (cutC_rel g g2))) (tM (c4 (cutC_rel g g1))))
  have r3 := mg (tX hh) (mg (pr g d) he)
  have a0 := pr (g + 2) h0
  have ha := cutC_rel (g + 1) a0
  have r1 := mg (tX (mg b1 (cutC_rel (g + 1) g1))) (t2 (c3 ha))
  have r2 := mg (tX (mg b2 (cutC_rel (g + 1) g2))) (t2 (c4 ha))
  have r0 := tX a0
  have r3' := r3.cast (Y := (D.lineC e i g Q).s3) (by
    simp only [Data.lineC, apply_ite Quad.s3, ite_self]
    exact line_sum (C := AddMonoidAlgebra A ℕ) (M := Cols (AddMonoidAlgebra A ℕ)) (D.x i)
      (D.propC g i) _ _ _ _ _ _ _ _ _)
  simp only [TraceKernel.lineC, forceC_eq] at hf
  by_cases hg : g = 0
  · refine ⟨_, ?_, (by rw [beq_true hg] at hf; exact hf)⟩
    refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, r3'⟩ <;> rw [Data.lineC, ite_eq_left hg] <;> exact .nil
  · refine ⟨_, ?_, (by rw [beq_false hg] at hf; exact hf)⟩
    refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, r3'⟩ <;> rw [Data.lineC, ite_eq_right hg]
    · exact r0
    · exact r1
    · exact r2

/-! ### Lists of steps -/

theorem factors_eq (l : Steps) : l.factors = match l with
  | .done => 0
  | .line _ t => t.factors + 1 | .prop _ t => t.factors + 1 | .site _ t => t.factors + 1
  | .photon t => t.factors | .flip t => t.factors | .square _ t => t.factors := by
  cases l <;> rfl

/-- A map on all four families. -/
theorem mapQ_rel {H : ℕ → Col → Col} {Φ : ℕ → Cols (AddMonoidAlgebra A ℕ) →ₗ[AddMonoidAlgebra A ℕ]
    Cols (AddMonoidAlgebra A ℕ)} (hH : ∀ n a X, ColRel R a X → ColRel R (H n a) (Φ n X))
    (hq : QuadRel R q Q) {f : TraceKernel.Quad → Bool} (hf : TraceKernel.mapQ H q f = true) :
    ∃ q', QuadRel R q' (Q.map Φ) ∧ f q' = true := by
  obtain ⟨s0, s1, s2, s3, rfl, h0, h1, h2, h3⟩ := hq
  simp only [TraceKernel.mapQ, forceC_eq] at hf
  exact ⟨_, ⟨_, _, _, _, rfl, hH 2 _ _ h0, hH 1 _ _ h1, hH 1 _ _ h2, hH 0 _ _ h3⟩, hf⟩

/-- The coefficient at the end. -/
theorem lastC_rel (hq : QuadRel R q Q) {f : Pol → Bool} (hf : TraceKernel.lastC q f = true) :
    ∃ p P, PolRel R p P ∧ f p = true ∧ Q.s3 = .single 0 (.single 0 P) := by
  obtain ⟨s0, s1, s2, s3, rfl, -, -, -, h3⟩ := hq
  generalize Q.s3 = X at h3
  cases h3 with
  | nil => exact ⟨.nil, 0, .nil, hf, by simp⟩
  | @cons r a t S X _ ha ht =>
    have e : TraceKernel.lastC (.mk s0 s1 s2 (.cons r a t)) f = Bool.rec (motive := fun _ => Bool)
      false (Col.rec (motive := fun _ => Bool) (TraceKernel.last a f) (fun _ _ _ _ => false) t)
        (Nat.beq r 0) := rfl
    rw [e] at hf
    by_cases hr : r = 0
    · subst hr
      cases ht with
      | cons => exact absurd hf Bool.false_ne_true
      | nil =>
        cases ha with
        | nil => exact ⟨.nil, 0, .nil, hf, by simp⟩
        | @cons c p P t S hp ht =>
          have e : TraceKernel.last (.cons c p t) f = Bool.rec (motive := fun _ => Bool) false
            (El.rec (motive := fun _ => Bool) (f p) (fun _ _ _ _ => false) t) (Nat.beq c 0) := rfl
          change TraceKernel.last (.cons c p t) f = true at hf
          rw [e] at hf
          by_cases hc : c = 0
          · subst hc
            cases ht with
            | cons => exact absurd hf Bool.false_ne_true
            | nil => exact ⟨p, P, hp, hf, by rw [add_zero, add_zero]⟩
          · rw [beq_false hc] at hf
            exact absurd hf Bool.false_ne_true
    · rw [beq_false hr] at hf
      exact absurd hf Bool.false_ne_true

/-- **The program computes the model.** -/
theorem runC_rel (h : Arith ad sc dm R T dim) (h2 : HasTwo T)
    (hD : ShareRel T dim basis k1 k3 pv mk mh lineV lineD kx sx D e) {l : Steps} (hl : StepsOk l)
    (hq : QuadRel R q Q) {f : Pol → Bool}
    (hf : TraceKernel.run ad sc dm basis k1 k3 pv mk mh lineV lineD kx sx l q f = true) :
    ∃ p P, PolRel R p P ∧ f p = true ∧ (D.runC e l Q).s3 = .single 0 (.single 0 P) := by
  let G (l : Steps) (q : TraceKernel.Quad) : Bool :=
    TraceKernel.run ad sc dm basis k1 k3 pv mk mh lineV lineD kx sx l q f
  induction l generalizing q Q with
  | done => exact lastC_rel hq hf
  | line i t ih =>
    obtain ⟨q', h3, h4⟩ := lineC_rel h h2 hD hl.1 t.factors hq (f := G t) hf
    exact ih hl.2 h3 h4
  | prop i t ih =>
    obtain ⟨q', h3, h4⟩ := mapQ_rel (f := G t)
      (fun n a X ha => prop_rel h hD (t.factors + n) hl.1 ha) hq hf
    exact ih hl.2 h3 h4
  | site s t ih =>
    obtain ⟨q', h3, h4⟩ := mapQ_rel (f := G t)
      (fun n a X ha => letter_rel h hD (t.factors + n) hl.1 ha) hq hf
    exact ih hl.2 h3 h4
  | photon t ih =>
    obtain ⟨q', h3, h4⟩ := mapQ_rel (f := G t) (H := fun _ => TraceKernel.mapC (TraceKernel.sig dm))
      (Φ := fun _ => all (around D.dim)) (fun n a X ha => by
      rw [hD.dim]
      exact mapC_rel (fun _ _ ha => sig_rel h ha) ha) hq hf
    exact ih hl h3 h4
  | flip t ih =>
    obtain ⟨q', h3, h4⟩ := mapQ_rel (f := G t) (H := fun n a =>
      Bool.rec (motive := fun _ => Col) a (TraceKernel.times sc kx sx 1 0 0 0 a) (Nat.beq n 1))
      (Φ := fun n =>
      (if n = 1 then (-1 : AddMonoidAlgebra A ℕ) else 1) • LinearMap.id) (fun n a X ha => by
        by_cases hn : n = 1
        · rw [ite_eq_left hn, beq_true hn]
          exact (factors_rel h h2 hD (i := 0) (by norm_num) ha).2.1.cast
            (neg_one_smul (AddMonoidAlgebra A ℕ) X)
        · rw [ite_eq_right hn, beq_false hn, one_smul]
          exact ha) hq hf
    exact ih hl h3 h4
  | square i t ih =>
    obtain ⟨q', h3, h4⟩ := mapQ_rel (f := G t)
      (H := fun _ => TraceKernel.times sc kx sx 0 2 2 i) (Φ := fun _ => D.x i ^ 2 • LinearMap.id)
      (fun n a X ha => (factors_rel h h2 hD hl.1 ha).2.2.2.2) hq hf
    exact ih hl.2 h3 h4

end Data

end QED.FourLoop.TraceModel

end
