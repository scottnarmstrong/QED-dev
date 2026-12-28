/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceArith
public import QED.FourLoop.SetFour.TraceShare
public import QED.FourLoop.SetFour.TraceShareModel
import Mathlib.Tactic.Ring

/-!
# The trace program: single operations on the blades

The second part of the proof that the program computes the steps of the model.

* `forceP_eq`, `forceE_eq`: the evaluation in a given order does not change the value;
* `sum5_rel`, `tagA_rel`, `timesE_rel`: sums of five states, the codes with a given digit, the
  product with a polynomial;
* `opE_rel`: one operation on the blades; `wedgeA_rel`, `dotA_rel`, `openA_rel`: the antisymmetric
  product, the contraction with a vector, the contraction with an open index;
* `mark_rel`, `subst_rel`: the product with a component of a vector.
-/

public section

open Finset
open QED.FourLoop.TraceKernel (Pol El Dot Vec)

namespace QED.FourLoop.TraceModel

/-! ### Evaluation in a given order -/

theorem forceP_eq {α : Type} (p : Pol) (f : Pol → α) : TraceKernel.forceP p f = f p := by
  induction p generalizing f with
  | nil => rfl
  | cons k c t ih => exact ih fun t => f (.cons k c t)

theorem forceE_eq {α : Type} (a : El) (f : El → α) : TraceKernel.forceE a f = f a := by
  induction a generalizing f with
  | nil => rfl
  | cons s p t ih =>
    refine Eq.trans ?_ (ih fun t => f (.cons s p t))
    exact forceP_eq p fun p => TraceKernel.forceE t fun t => f (.cons s p t)

theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem two_eq (i : ℕ) : TraceKernel.two i = 2 ^ i := Nat.one_shiftLeft i

theorem lift_single {C : Type*} [CommRing C] (f : ℕ → State C) (c : ℕ) (x : C) :
    lift f (.single c x) = x • f c := Finsupp.linearCombination_single C x c

/-- The sign of an operation. -/
theorem op_add {C : Type*} [CommRing C] (i : ℕ) (v : Bool) (g n k x y : ℕ) (d : C) :
    op i v g (n + k) x y d = (-1) ^ k • op i v g n x y d := by
  refine Finsupp.lhom_ext fun c z => ?_
  rw [LinearMap.smul_apply, op, op, lift_single, lift_single]
  split_ifs
  · rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single]
    congr 1
    simp only [smul_eq_mul]
    ring
  · simp

section Rel

variable {A : Type*} [CommRing A] {ad : ℕ → ℕ → ℕ} {sc : ℕ → ℕ → ℕ → ((ℕ → ℕ) → Pol) → Pol}
  {dm : ℕ → ℕ → ℕ → ℕ} {R : ℕ → A → Prop} {T : ℕ → ℕ → ℕ → A → Prop} {dim : A}
  {p q : Pol} {P Q : AddMonoidAlgebra A ℕ} {a b : El} {S S' : State (AddMonoidAlgebra A ℕ)}

theorem single_sign (n : ℕ) (k : ℕ) (t : A) :
    (AddMonoidAlgebra.single k ((-1) ^ n * t) : AddMonoidAlgebra A ℕ) =
      (-1) ^ n * .single k t := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ← ih, neg_one_mul, neg_one_mul,
      AddMonoidAlgebra.single_neg]

/-- **The product with a sign.** -/
theorem one_rel (h : Arith ad sc dm R T dim) {m : ℕ} (hm : m < 2) (hp : PolRel R p P) :
    PolRel R (TraceKernel.one sc m p) ((-1) ^ m * P) := by
  have h1 := smul_rel h (s := 0) (h.sign hm) hp
  have h2 := single_sign (A := A) m 0 1
  rw [mul_one] at h2
  rw [h2] at h1
  rwa [show (AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra A ℕ) = 1 from rfl, mul_one] at h1

/-- The sum of five states. -/
theorem sum5_rel (h : Arith ad sc dm R T dim) {f : ℕ → El}
    {F : ℕ → State (AddMonoidAlgebra A ℕ)} (hf : ∀ i < 5, ElRel R (f i) (F i)) :
    ElRel R (TraceKernel.sum5 ad f) (∑ i ∈ range 5, F i) := by
  have e : ∑ i ∈ range 5, F i = F 0 + F 1 + (F 2 + F 3) + F 4 := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, add_assoc]
  rw [e]
  exact mergeE_rel h (mergeE_rel h (mergeE_rel h (hf 0 (by omega)) (hf 1 (by omega)))
    (mergeE_rel h (hf 2 (by omega)) (hf 3 (by omega)))) (hf 4 (by omega))

/-! ### One operation -/

theorem opE_cons (i v g n x y : ℕ) (f : ℕ → Pol → Pol) (c : ℕ) (p : Pol) (t : El) :
    TraceKernel.opE i v g n x y f (.cons c p t) =
      if TraceKernel.bit c i = v ∧ TraceKernel.grade c ≤ g then
        .cons (c + x - y) (f ((n + (TraceKernel.parT >>> (128 * (i + 1))) >>> TraceKernel.bl c) % 2)
          p) (TraceKernel.opE i v g n x y f t)
      else TraceKernel.opE i v g n x y f t := by
  have e : TraceKernel.opE i v g n x y f (.cons c p t) =
      Bool.rec (motive := fun _ => El) (TraceKernel.opE i v g n x y f t)
        (Bool.rec (motive := fun _ => El) (TraceKernel.opE i v g n x y f t)
          (.cons (c + x - y) (f ((n + (TraceKernel.parT >>> (128 * (i + 1))) >>>
            TraceKernel.bl c) &&& 1) p) (TraceKernel.opE i v g n x y f t))
          (Nat.ble (TraceKernel.grade c) g)) (Nat.beq (TraceKernel.bit c i) v) := rfl
  rw [e, Nat.and_one_is_mod]
  by_cases h1 : TraceKernel.bit c i = v
  · by_cases h2 : TraceKernel.grade c ≤ g
    · rw [ite_eq_left ⟨h1, h2⟩, beq_true h1, Nat.ble_eq_true_of_le h2]
    · rw [ite_eq_right fun h => h2 h.2, beq_true h1, ble_false h2]
  · rw [ite_eq_right fun h => h1 h.1, beq_false h1]

/-- **One operation on the blades.** The map `f m` of the coefficients is the product with
`(-1) ^ m * d`. -/
theorem opE_rel {i : ℕ} (hi : i < 7) {v : Bool} (g n x y : ℕ) {f : ℕ → Pol → Pol}
    {d : AddMonoidAlgebra A ℕ}
    (hf : ∀ m < 2, ∀ {p P}, PolRel R p P → PolRel R (f m p) ((-1) ^ m * d * P))
    (ha : ElRel R a S) :
    ElRel R (TraceKernel.opE i (if v then 1 else 0) g n x y f a) (op i v g n x y d S) := by
  induction ha with
  | nil => rw [map_zero]; exact .nil
  | @cons c p P t S hp _ ih =>
    have h1 : (TraceKernel.bit c i = if v then 1 else 0) ↔ c.testBit i = v := by
      rw [bit_eq]
      cases c.testBit i <;> cases v <;> simp
    rw [opE_cons, map_add, op, lift_single, ← op]
    simp only [h1, grade_eq]
    by_cases h2 : c.testBit i = v ∧ grade c ≤ g
    · rw [ite_eq_left h2, ite_eq_left h2, Finsupp.smul_single, smul_eq_mul, mul_comm P]
      refine .cons ?_ ih
      have h3 := hf _ (Nat.mod_lt (n + (TraceKernel.parT >>> (128 * (i + 1))) >>>
        TraceKernel.bl c) two_pos) hp
      rwa [neg_one_pow_mod, pow_add, ← neg_one_pow_mod (_ >>> _), parT_eq c hi, neg_one_pow_mod,
        ← pow_add] at h3
    · rwa [ite_eq_right h2, ite_eq_right h2, smul_zero, zero_add]

/-- The antisymmetric product with a generator. -/
theorem wedgeA_rel (h : Arith ad sc dm R T dim) (g n : ℕ) {i : ℕ} (hi : i < 7)
    (ha : ElRel R a S) : ElRel R (TraceKernel.wedgeA sc g n i a) (wedge g n i S) := by
  rcases g with _ | g
  · rw [wedge, ite_eq_left rfl]
    exact .nil
  · rw [wedge, ite_eq_right (Nat.succ_ne_zero g), ← two_eq]
    exact opE_rel hi (v := false) g n _ 0 (fun m hm _ _ hp => by
      rw [mul_one]; exact one_rel h hm hp) ha

/-- The contraction of a factor with an open index. -/
theorem openA_rel (h : Arith ad sc dm R T dim) (g n : ℕ) {j : ℕ} (hj : j < 7) (i o : ℕ)
    (ha : ElRel R a S) : ElRel R (TraceKernel.openA sc g n j i o a) (tagged g n j i o S) := by
  rw [tagged, ← two_eq j, ← Nat.shiftLeft_eq]
  exact opE_rel hj (v := true) (g + 1) (n + 1) _ _ (fun m hm _ _ hp => by
    rw [mul_one]; exact one_rel h hm hp) ha

/-- The contraction with a vector. -/
theorem dotA_rel (h : Arith ad sc dm R T dim) (g n : ℕ) {j : ℕ} (hj : j < 7) {d : Dot}
    {W : AddMonoidAlgebra A ℕ} (hd : DotRel T d W) (ha : ElRel R a S) :
    ElRel R (TraceKernel.dotA ad sc g n j d a) (dot g n j W S) := by
  have key : ∀ m < 2, ∀ {p P}, PolRel R p P → PolRel R (Dot.rec (motive := fun _ => Pol) .nil
      (fun n' k x h _ ih => TraceKernel.merge ad (TraceKernel.smul sc (Nat.land (Nat.add m n') 1)
        k x h p) ih) d) ((-1) ^ m * W * P) := by
    intro m _ p P hp
    induction hd with
    | nil => rw [mul_zero, zero_mul]; exact .nil
    | @cons n' k c l t d W ht _ ih =>
      rw [mul_add, add_mul, ← single_sign]
      refine merge_rel h ?_ ih
      have h1 := smul_rel h (s := k) (h.mul_sign (m := m) ht) hp
      rwa [← Nat.and_one_is_mod] at h1
  rw [dot, ← two_eq]
  cases hd with
  | nil =>
    have h0 : op j true (g + 1) (n + 1) 0 (TraceKernel.two j) (0 : AddMonoidAlgebra A ℕ) = 0 := by
      refine Finsupp.lhom_ext fun c z => ?_
      rw [op, lift_single]
      simp
    rw [h0]
    exact .nil
  | cons ht hd => exact opE_rel hj (v := true) (g + 1) (n + 1) _ _ key ha

/-! ### Digits and products -/

theorem digit_eq (c o : ℕ) : (c >>> o) &&& 7 = c / 2 ^ o % 8 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

/-- The codes with the digit `i` at `o`, without this digit. -/
theorem tagA_rel (o i : ℕ) (ha : ElRel R a S) : ElRel R (TraceKernel.tagA o i a) (tag o i S) := by
  induction ha with
  | nil => rw [map_zero]; exact .nil
  | @cons c p P t S hp _ ih =>
    have e : TraceKernel.tagA o i (.cons c p t) = Bool.rec (motive := fun _ => El)
        (TraceKernel.tagA o i t) (.cons (c - i <<< o) p (TraceKernel.tagA o i t))
        (Nat.beq ((c >>> o) &&& 7) i) := rfl
    rw [e, digit_eq, map_add, tag, lift_single, ← tag, Nat.shiftLeft_eq]
    split_ifs with h1
    · rw [beq_true h1, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact .cons hp ih
    · rw [beq_false h1, smul_zero, zero_add]
      exact ih

/-- The product with a polynomial. -/
theorem timesE_rel (h : Arith ad sc dm R T dim) {d : Dot} {W : AddMonoidAlgebra A ℕ}
    (hd : DotRel T d W) (ha : ElRel R a S) : ElRel R (TraceKernel.timesE ad sc d a) (W • S) := by
  induction ha with
  | nil => rw [smul_zero]; exact .nil
  | cons hp _ ih =>
    rw [smul_add, Finsupp.smul_single, smul_eq_mul]
    exact .cons (out_rel h hd hp) ih

/-- The codes with the factor `δ`, without this factor. -/
theorem deltaE_rel (ha : ElRel R a S) : ElRel R (El.rec (motive := fun _ => El) .nil
    (fun c p _ ih => Bool.rec (motive := fun _ => El) (TraceKernel.step ih)
      (.cons (Nat.sub c 8192) p ih) (Nat.beq (TraceKernel.bit c 13) 1)) a) (delta S) := by
  induction ha with
  | nil => rw [map_zero]; exact .nil
  | @cons c p P t S hp _ ih =>
    rw [map_add, delta, lift_single, ← delta]
    have e := bit_eq c 13
    split_ifs with h1
    · rw [ite_eq_left h1] at e
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      simp only [e]
      exact .cons hp ih
    · rw [ite_eq_right h1] at e
      rw [smul_zero, zero_add]
      simp only [e]
      exact ih

/-! ### Components of a vector -/

/-- The bits of the program for the components `0`, `1`, `-1` of a vector. -/
def WtRel (w : ℕ) (u : ℕ → ℤ) : Prop := ∀ i < 5,
  TraceKernel.wt w i = 0 ∧ u i = 0 ∨ TraceKernel.wt w i = 1 ∧ u i = 1 ∨
    TraceKernel.wt w i = 2 ∧ u i = -1

theorem VecRel.wt {v : Vec} {u : Vect (AddMonoidAlgebra A ℕ)} (hv : VecRel T v u) :
    ∃ w d, v = .mk w d ∧ WtRel w u.w ∧ ∀ i < 5, DotRel T (d i) (u.d i) := by
  obtain ⟨w, d, h1, h2⟩ := hv
  exact ⟨w, d, h1, fun i hi => (h2 i hi).2, fun i hi => (h2 i hi).1⟩

/-- A sum over the generators with the components of a vector. The program leaves out the
components that are zero and adds the sign to the parity `n`. -/
theorem comps_rel (h : Arith ad sc dm R T dim) {w : ℕ} {u : ℕ → ℤ} (hw : WtRel w u) (n : ℕ)
    {f : ℕ → ℕ → El} {F : ℕ → ℕ → State (AddMonoidAlgebra A ℕ)}
    (hF : ∀ i, F i (n + 1) = -F i n) (hf : ∀ i < 5, ∀ m, ElRel R (f i m) (F i m)) :
    ElRel R (TraceKernel.sum5 ad fun i => TraceKernel.force (TraceKernel.wt w i) fun x =>
      Bool.rec (motive := fun _ => El) (f i (n + x >>> 1)) .nil (Nat.beq x 0))
      (∑ i ∈ range 5, (u i : AddMonoidAlgebra A ℕ) • F i n) := by
  refine sum5_rel h fun i hi => ?_
  rw [force_eq]
  rcases hw i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [Int.cast_zero, zero_smul]
    exact .nil
  · rw [Int.cast_one, one_smul]
    exact hf i hi n
  · rw [Int.cast_neg, Int.cast_one, neg_one_smul, ← hF]
    exact hf i hi (n + 1)

/-- **The product with a component of a vector for a new index.** -/
theorem mark_rel (h : Arith ad sc dm R T dim) {w : ℕ} {u : ℕ → ℤ} (hw : WtRel w u) (n o : ℕ)
    (ha : ElRel R a S) : ElRel R (TraceKernel.mark ad sc w n o a) (mark n o u S) := by
  have key (i m : ℕ) : ElRel R (El.rec (motive := fun _ => El) .nil (fun c p _ ih =>
      .cons (c + (i + 1) <<< o) (TraceKernel.one sc (Nat.land m 1) p) ih) a)
      (((-1) ^ m : AddMonoidAlgebra A ℕ) •
        lift (fun c => .single (c + (i + 1) * 2 ^ o) 1) S) := by
    induction ha with
    | nil => rw [map_zero, smul_zero]; exact .nil
    | cons hp _ ih =>
      rw [map_add, smul_add, lift_single, Finsupp.smul_single, Finsupp.smul_single]
      simp only [smul_eq_mul, mul_one]
      rw [← Nat.shiftLeft_eq (i + 1) o] at ih ⊢
      refine .cons ?_ ih
      have h1 := one_rel h (Nat.mod_lt m two_pos) hp
      rwa [neg_one_pow_mod, ← Nat.and_one_is_mod] at h1
  have e : mark n o u S = ∑ i ∈ range 5, (u i : AddMonoidAlgebra A ℕ) •
      (((-1) ^ n : AddMonoidAlgebra A ℕ) •
        lift (fun c => .single (c + (i + 1) * 2 ^ o) 1) S) := by
    rw [mark, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, smul_smul, mul_comm]
  rw [e]
  exact comps_rel h hw n (F := fun i m => ((-1) ^ m : AddMonoidAlgebra A ℕ) •
    lift (fun c => .single (c + (i + 1) * 2 ^ o) 1) S)
    (fun i => by rw [pow_succ, mul_neg_one, neg_smul]) fun i _ m => key i m

/-- **The product with a component of a vector, summed over an open index.** -/
theorem subst_rel (h : Arith ad sc dm R T dim) {v : Vec} {u : Vect (AddMonoidAlgebra A ℕ)}
    (hv : VecRel T v u) {q : ℕ} (hq : q < 2) (ha : ElRel R a S) :
    ElRel R (TraceKernel.subst ad sc q v a) (subst q u S) := by
  obtain ⟨w, d, rfl, hw, hd⟩ := hv.wt
  have hb := tagA_rel (7 + 3 * q) 0 ha
  have h1 : ElRel R (TraceKernel.sum5 ad fun i => TraceKernel.timesE ad sc (d i)
      (TraceKernel.tagA (7 + 3 * q) (i + 1) a))
      (∑ i ∈ range 5, u.d i • tag (7 + 3 * q) (i + 1) S) :=
    sum5_rel h fun i hi => timesE_rel h (hd i hi) (tagA_rel _ _ ha)
  have h2 := mark_rel h hw 0 (17 - (7 + 3 * q)) (deltaE_rel hb)
  have h3 := opE_rel (R := R) (i := 5 + q) (by omega) (v := true) 7 0 0 (2 ^ (5 + q))
    (f := TraceKernel.one sc) (d := 1) (fun m hm _ _ hp => by
      rw [mul_one]; exact one_rel h hm hp) hb
  have h4 := comps_rel h hw 0 (f := fun i m => TraceKernel.opE i 0 7 m (TraceKernel.two i) 0
      (TraceKernel.one sc) (TraceKernel.opE (5 + q) 1 7 0 0 (2 ^ (5 + q)) (TraceKernel.one sc)
        (TraceKernel.tagA (7 + 3 * q) 0 a)))
    (F := fun i m => op i false 7 m (2 ^ i) 0 1 (op (5 + q) true 7 0 0 (2 ^ (5 + q)) 1
      (tag (7 + 3 * q) 0 S)))
    (fun i => by rw [op_add, pow_one, LinearMap.smul_apply, neg_one_smul]) fun i hi m => by
      rw [two_eq]
      exact opE_rel (by omega) (v := false) 7 m _ 0 (fun m hm _ _ hp => by
        rw [mul_one]; exact one_rel h hm hp) h3
  have key := mergeE_rel h h1 (mergeE_rel h h2 h4)
  have e1 : TraceKernel.subst ad sc q (.mk w d) a = TraceKernel.mergeE ad
      (TraceKernel.sum5 ad fun i => TraceKernel.timesE ad sc (d i)
        (TraceKernel.tagA (7 + 3 * q) (i + 1) a)) (TraceKernel.mergeE ad
      (TraceKernel.mark ad sc w 0 (17 - (7 + 3 * q)) (El.rec (motive := fun _ => El) .nil
        (fun c p _ ih => Bool.rec (motive := fun _ => El) (TraceKernel.step ih)
          (.cons (Nat.sub c 8192) p ih) (Nat.beq (TraceKernel.bit c 13) 1))
            (TraceKernel.tagA (7 + 3 * q) 0 a)))
      (TraceKernel.sum5 ad fun i => TraceKernel.force (TraceKernel.wt w i) fun x =>
        Bool.rec (motive := fun _ => El) (TraceKernel.opE i 0 7 (0 + x >>> 1) (TraceKernel.two i) 0
          (TraceKernel.one sc) (TraceKernel.opE (5 + q) 1 7 0 0 (2 ^ (5 + q)) (TraceKernel.one sc)
            (TraceKernel.tagA (7 + 3 * q) 0 a))) .nil (Nat.beq x 0))) := by
    refine (forceE_eq _ _).trans ?_
    refine congrArg₂ _ rfl (congrArg₂ _ rfl ((forceE_eq _ _).trans ?_))
    simp only [zero_add, ← two_eq]
    rfl
  have e2 : 17 - (7 + 3 * q) = 7 + 3 * (1 - q) := by omega
  rw [e1]
  rw [e2] at key ⊢
  convert key using 1
  simp only [subst, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]

end Rel

end QED.FourLoop.TraceModel

end
