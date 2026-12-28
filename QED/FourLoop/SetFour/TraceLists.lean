/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Packed
public import QED.FourLoop.LoopB.TableFamily
public import QED.FourLoop.SetFour.TraceOps

/-!
# Packed lists of labels

* `entries`, `tabs`, `poly`, `labels`: the entries of a packed list, all lists, the coefficient as
  a polynomial, and the list of labels with their coefficients;
* `evalTab_rel`: **the program that reads a list** gives the value of its coefficients at a point,
  modulo `M`, with changed keys and factors;
* `sumTabs_rel`: the sum over several lists; `eq_of_same`: the comparison of two polynomials;
* `sideOf`, `labelsOf_sideOf`: the packed list in the form of the certificate of the reduction;
* `packTarget`, `sideVal_packTarget`: **the target** from packed lists, and its value.
-/

@[expose] public section

noncomputable section

open Finset
open QED.FourLoop.TraceKernel (Pol El Dot Vec Tab Tabs)

namespace QED.FourLoop.TraceModel

/-! ### The entries -/

/-- The entries of one packed number: the label, and the coefficients of the powers of the
variable. -/
def block (n kb s w x : ℕ) : List (ℕ × List ℤ) := (List.range n).map fun i =>
  let y := x / 2 ^ (i * (kb + s * w))
  (y % 2 ^ kb, (List.range s).map fun j => ((y / 2 ^ (kb + j * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1))

/-- The entries of a list. -/
def entries (t : Tab) : List (ℕ × List ℤ) :=
  Tab.rec [] (fun n kb s w x _ ih => block n kb s w x ++ ih) t

/-- All lists. -/
def tabs (l : Tabs) : List Tab := Tabs.rec [] (fun t _ ih => t :: ih) l

/-- The coefficient as a polynomial. -/
def poly (c : List ℤ) : Polynomial ℤ :=
  ((c.zipIdx).map fun a => Polynomial.monomial a.2 a.1).sum

/-- The labels of a list, with their coefficients. -/
def labels (t : Tab) : ℕ →₀ Polynomial ℤ :=
  ((entries t).map fun e => Finsupp.single e.1 (poly e.2)).sum

theorem entries_nil : entries .nil = [] := rfl

theorem entries_cons (n kb s w x : ℕ) (t : Tab) :
    entries (.cons n kb s w x t) = block n kb s w x ++ entries t := rfl

theorem block_zero (kb s w x : ℕ) : block 0 kb s w x = [] := rfl

theorem block_succ (n kb s w x : ℕ) : block (n + 1) kb s w x =
    (x % 2 ^ kb, (List.range s).map fun j =>
      ((x / 2 ^ (kb + j * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1)) ::
      block n kb s w (x / 2 ^ (kb + s * w)) := by
  rw [block, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [zero_mul, pow_zero, Nat.div_one]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, Nat.div_div_eq_div_mul, ← pow_add,
    show kb + s * w + i * (kb + s * w) = (i + 1) * (kb + s * w) by ring, Nat.succ_eq_add_one]

theorem poly_range (s : ℕ) (f : ℕ → ℤ) :
    poly ((List.range s).map f) = ∑ j ∈ range s, Polynomial.monomial j (f j) := by
  induction s with
  | zero => simp [poly]
  | succ s ih =>
    rw [sum_range_succ, ← ih, poly, poly, List.range_succ, List.map_append, List.zipIdx_append,
      List.map_append, List.sum_append]
    simp

/-! ### The value of a list -/

section Value

variable {M : ℕ}

theorem horner_eq (b w s y : ℕ) : TraceKernel.horner b w s y =
    ∑ j ∈ range s, y / 2 ^ (j * w) % 2 ^ w * b ^ j := by
  have key : ∀ (s y p a : ℕ), Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ a => a)
      (fun _ ih y p a => TraceKernel.force (Nat.add a (Nat.mul (TraceKernel.low w y) p)) fun a =>
        TraceKernel.force (Nat.shiftRight y w) fun y => TraceKernel.force (Nat.mul p b) fun p =>
          ih y p a) s y p a = a + p * ∑ j ∈ range s, y / 2 ^ (j * w) % 2 ^ w * b ^ j := by
    intro s
    induction s with
    | zero => intro y p a; simp
    | succ s ih =>
      intro y p a
      refine (ih (y >>> w) (p * b) (a + y % 2 ^ w * p)).trans ?_
      rw [sum_range_succ', Nat.shiftRight_eq_div_pow, mul_add, mul_sum, mul_sum]
      simp only [Nat.div_div_eq_div_mul, ← pow_add, zero_mul, pow_zero, Nat.div_one, mul_one]
      rw [add_assoc, add_comm (_ % _ * p), mul_comm p (y % 2 ^ w)]
      refine congrArg (a + ·) (congrArg (· + _) (sum_congr rfl fun j _ => ?_))
      rw [show w + j * w = (j + 1) * w by ring]
      ring
  exact (key s y 1 0).trans (by rw [zero_add, one_mul])

theorem offset_cast (b w s : ℕ) (hM : 0 < M) : ((TraceKernel.offset M b w s : ℕ) : ZMod M) =
    -(2 ^ (w - 1) * ∑ j ∈ range s, (b : ZMod M) ^ j) := by
  have key : ∀ (s p a : ℕ), Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
      (fun _ ih p a => TraceKernel.force (Nat.add a p) fun a => TraceKernel.force (Nat.mul p b)
        fun p => ih p a) s p a = a + p * ∑ j ∈ range s, b ^ j := by
    intro s
    induction s with
    | zero => intro p a; simp
    | succ s ih =>
      intro p a
      refine (ih (p * b) (a + p)).trans ?_
      rw [sum_range_succ', mul_add, mul_sum, mul_sum]
      simp only [pow_zero, mul_one]
      rw [add_assoc, add_comm p]
      refine congrArg (a + ·) (congrArg (· + _) (sum_congr rfl fun j _ => ?_))
      ring
  have e : TraceKernel.offset M b w s =
      M - (2 ^ (w - 1) * (0 + 1 * ∑ j ∈ range s, b ^ j)) % M := by
    rw [← key]; rfl
  rw [e, zero_add, one_mul, Nat.cast_sub (Nat.mod_lt _ hM).le, ZMod.natCast_self, ZMod.natCast_mod]
  push_cast
  ring

/-- The number that the program computes for the coefficients of an entry. -/
theorem coeff_cast (hM : 0 < M) (b kb s w x : ℕ) :
    ((TraceKernel.horner b w s (x >>> kb) + TraceKernel.offset M b w s : ℕ) : ZMod M) =
      (((poly ((List.range s).map fun j =>
        ((x / 2 ^ (kb + j * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1))).eval (b : ℤ) : ℤ) : ZMod M) := by
  rw [Nat.cast_add, offset_cast b w s hM, horner_eq, poly_range, Polynomial.eval_finsetSum,
    ← sub_eq_add_neg, mul_sum]
  simp only [Polynomial.eval_monomial, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem flush_rel {k v : ℕ} {a : ZMod M} {p : Pol} {P : AddMonoidAlgebra (ZMod M) ℕ}
    (hv : RepMod M v a) (hp : PolRel (RepMod M) p P) :
    PolRel (RepMod M) (TraceKernel.flush k v p) (.single k a + P) := by
  by_cases h : v = 0
  · have e : TraceKernel.flush k v p = p := by subst h; rfl
    have h1 : a = 0 := by rw [← hv.1, h, Nat.cast_zero]
    rw [e, h1, AddMonoidAlgebra.single_zero, zero_add]
    exact hp
  · have e : TraceKernel.flush k v p = .cons k v p := by
      rw [TraceKernel.flush, beq_false h]
    rw [e]
    exact .cons hv hp

/-- The reader of a list with the entry that waits. -/
def readAcc (M b : ℕ) (key : ℕ → ℕ) (val : ℕ → ℕ → ℕ) (t : Tab) : ℕ → ℕ → Pol :=
  Tab.rec (motive := fun _ => ℕ → ℕ → Pol) (fun k0 v0 => TraceKernel.flush k0 v0 .nil)
    (fun n kb s w x _ next k0 v0 => TraceKernel.force (TraceKernel.offset M b w s) fun o =>
      TraceKernel.force (Nat.add kb (Nat.mul s w)) fun e =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Pol) (fun _ k0 v0 => TraceKernel.step (next k0 v0))
        (fun _ ih x k0 v0 => TraceKernel.force (TraceKernel.low kb x) fun k =>
          TraceKernel.force (key k) fun k1 =>
          TraceKernel.force (Nat.mod (val k (Nat.add
            (TraceKernel.horner b w s (Nat.shiftRight x kb)) o)) M) fun v =>
          TraceKernel.force (Nat.shiftRight x e) fun x =>
          Bool.rec (motive := fun _ => Pol) (TraceKernel.flush k0 v0 (ih x k1 v))
            (TraceKernel.force (Nat.mod (Nat.add v0 v) M) fun v => TraceKernel.step (ih x k0 v))
            (Nat.beq k0 k1)) n x k0 v0) t

variable {b : ℕ} {key : ℕ → ℕ} {val : ℕ → ℕ → ℕ} {v : ℕ → ZMod M}

/-- The element that a list of entries represents. -/
def value (b : ℕ) (key : ℕ → ℕ) (v : ℕ → ZMod M) (l : List (ℕ × List ℤ)) :
    AddMonoidAlgebra (ZMod M) ℕ :=
  (l.map fun e => .single (key e.1) (v e.1 * ((poly e.2).eval (b : ℤ) : ℤ))).sum

theorem readAcc_rel (hM : 0 < M) (hv : ∀ k c, (val k c : ZMod M) = v k * c) (t : Tab) :
    ∀ {k0 v0 : ℕ} {a : ZMod M}, RepMod M v0 a →
      PolRel (RepMod M) (readAcc M b key val t k0 v0)
        (.single k0 a + value b key v (entries t)) := by
  induction t with
  | nil => intro k0 v0 a h; exact flush_rel h .nil
  | cons n kb s w x t iht =>
    rw [entries_cons]
    suffices H : ∀ (n x : ℕ) {k0 v0 : ℕ} {a : ZMod M}, RepMod M v0 a → PolRel (RepMod M)
        (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Pol)
          (fun _ k0 v0 => TraceKernel.step (readAcc M b key val t k0 v0))
          (fun _ ih x k0 v0 => TraceKernel.force (TraceKernel.low kb x) fun k =>
            TraceKernel.force (key k) fun k1 =>
            TraceKernel.force (Nat.mod (val k (Nat.add
              (TraceKernel.horner b w s (Nat.shiftRight x kb)) (TraceKernel.offset M b w s))) M)
              fun v => TraceKernel.force (Nat.shiftRight x (Nat.add kb (Nat.mul s w))) fun x =>
            Bool.rec (motive := fun _ => Pol) (TraceKernel.flush k0 v0 (ih x k1 v))
              (TraceKernel.force (Nat.mod (Nat.add v0 v) M) fun v => TraceKernel.step (ih x k0 v))
              (Nat.beq k0 k1)) n x k0 v0)
        (.single k0 a + value b key v (block n kb s w x ++ entries t)) from
      fun {_ _ _} h => H n x h
    clear x n
    intro n
    induction n with
    | zero => intro x k0 v0 a h; rw [block_zero, List.nil_append]; exact iht h
    | succ n ih =>
      intro x k0 v0 a h
      set c : ZMod M := v (x % 2 ^ kb) * ((poly ((List.range s).map fun j =>
        ((x / 2 ^ (kb + j * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1))).eval (b : ℤ) : ℤ) with hc
      set y : ℕ := val (x % 2 ^ kb) (TraceKernel.horner b w s (x >>> kb) +
        TraceKernel.offset M b w s) % M with hy
      have h1 : RepMod M y c := repMod_mod hM (by rw [hv, coeff_cast hM])
      have h2 : value b key v (block (n + 1) kb s w x ++ entries t) =
          .single (key (x % 2 ^ kb)) c +
            value b key v (block n kb s w (x >>> (kb + s * w)) ++ entries t) := by
        rw [block_succ, List.cons_append, value, List.map_cons, List.sum_cons, value,
          Nat.shiftRight_eq_div_pow]
      rw [h2]
      by_cases hk : k0 = key (x % 2 ^ kb)
      · have e : Nat.beq k0 (key (TraceKernel.low kb x)) = true := by
          rw [hk]; exact Nat.beq_refl _
        have h3 := ih (x >>> (kb + s * w)) (k0 := k0)
          (repMod_mod hM (x := v0 + y) (a := a + c) (by rw [Nat.cast_add, h.1, h1.1]))
        rw [← hk, ← add_assoc, ← AddMonoidAlgebra.single_add]
        change PolRel (RepMod M) (Bool.rec (motive := fun _ => Pol) _ _
          (Nat.beq k0 (key (TraceKernel.low kb x)))) _
        rw [e]
        exact h3
      · have e : Nat.beq k0 (key (TraceKernel.low kb x)) = false := beq_false hk
        have h3 := flush_rel (k := k0) h (ih (x >>> (kb + s * w)) (k0 := key (x % 2 ^ kb)) h1)
        change PolRel (RepMod M) (Bool.rec (motive := fun _ => Pol) _ _
          (Nat.beq k0 (key (TraceKernel.low kb x)))) _
        rw [e]
        exact h3

/-- **The value of a list of labels.** -/
theorem evalTab_rel (hM : 0 < M) (hv : ∀ k c, (val k c : ZMod M) = v k * c) (t : Tab) :
    PolRel (RepMod M) (TraceKernel.evalTab M b key val t) (value b key v (entries t)) := by
  have h := readAcc_rel (b := b) (key := key) hM hv t (k0 := 0) (v0 := 0) (a := 0)
    ⟨Nat.cast_zero, Nat.zero_le _⟩
  rw [AddMonoidAlgebra.single_zero, zero_add] at h
  exact h

end Value

/-! ### Sums and comparison -/

theorem tabs_cons (t : Tab) (l : Tabs) : tabs (.cons t l) = t :: tabs l := rfl

theorem none_iff {l : Tabs} : l.none = true ↔ tabs l = [] := by
  cases l with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons t l => exact ⟨fun h => absurd h (by simp [Tabs.none]), fun h => by simp [tabs_cons] at h⟩

/-- **The sum over several lists.** The program takes some of the lists and hands over the rest. -/
theorem sumTabs_take {M : ℕ} (hM : 0 < M) {g : Tab → Pol} {W : Tab → AddMonoidAlgebra (ZMod M) ℕ}
    (hg : ∀ t, PolRel (RepMod M) (g t) (W t)) (n : ℕ) :
    ∀ {l : Tabs} {f : Pol → Tabs → Bool}, TraceKernel.sumTabs g (TraceKernel.adM M) n l f = true →
      ∃ p l' a, f p l' = true ∧ tabs l = a ++ tabs l' ∧ PolRel (RepMod M) p (a.map W).sum := by
  induction n with
  | zero =>
    intro l f h
    cases l with
    | nil => exact ⟨.nil, .nil, [], h, rfl, .nil⟩
    | cons t l =>
      have h1 : TraceKernel.forceP (g t) (fun p => f p l) = true := h
      rw [forceP_eq] at h1
      exact ⟨g t, l, [t], h1, rfl, by simpa using hg t⟩
  | succ n ih =>
    intro l f h
    obtain ⟨p, l1, a, h1, h2, h3⟩ := ih h
    obtain ⟨q, l2, c, h4, h5, h6⟩ := ih h1
    rw [forceP_eq] at h4
    refine ⟨_, l2, a ++ c, h4, by rw [h2, h5, List.append_assoc], ?_⟩
    rw [List.map_append, List.sum_append]
    exact merge_rel (arith_mod hM 0) h3 h6

/-- The same if no list is left. -/
theorem sumTabs_rel {M : ℕ} (hM : 0 < M) {g : Tab → Pol} {W : Tab → AddMonoidAlgebra (ZMod M) ℕ}
    (hg : ∀ t, PolRel (RepMod M) (g t) (W t)) {n : ℕ} {l : Tabs} {f : Pol → Bool}
    (h : TraceKernel.sumTabs g (TraceKernel.adM M) n l
      (fun p l => Bool.rec (motive := fun _ => Bool) false (f p) l.none) = true) :
    ∃ p, f p = true ∧ PolRel (RepMod M) p ((tabs l).map W).sum := by
  obtain ⟨p, l', a, h1, h2, h3⟩ := sumTabs_take hM hg n h
  cases h4 : l'.none with
  | false => rw [h4] at h1; exact absurd h1 (by simp)
  | true =>
    rw [h4] at h1
    rw [none_iff.1 h4, List.append_nil] at h2
    exact ⟨p, h1, h2 ▸ h3⟩

/-- Two polynomials that pass the comparison are equal. -/
theorem eq_of_same : ∀ {p q : Pol}, TraceKernel.same p q = true → p = q := by
  intro p
  induction p with
  | nil => intro q h; cases q with
    | nil => rfl
    | cons => exact absurd h (by simp [TraceKernel.same])
  | cons k c t ih =>
    intro q h
    cases q with
    | nil => exact absurd h (by simp [TraceKernel.same])
    | cons k' c' t' =>
      have e : TraceKernel.same (.cons k c t) (.cons k' c' t') =
          Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
            (TraceKernel.same t t') (Nat.beq c c')) (Nat.beq k k') := rfl
      rw [e] at h
      by_cases hk : k = k'
      · by_cases hc : c = c'
        · subst hk hc
          rw [show Nat.beq k k = true from Nat.beq_refl k,
            show Nat.beq c c = true from Nat.beq_refl c] at h
          rw [ih h]
        · rw [beq_false hc] at h
          cases h1 : Nat.beq k k' <;> rw [h1] at h <;> exact absurd h (by simp)
      · rw [beq_false hk] at h
        exact absurd h (by simp)

/-- A program polynomial represents one element. -/
theorem polRel_unique {M : ℕ} {p : Pol} {P Q : AddMonoidAlgebra (ZMod M) ℕ}
    (h : PolRel (RepMod M) p P) (h' : PolRel (RepMod M) p Q) : P = Q := by
  induction h generalizing Q with
  | nil => cases h'; rfl
  | cons hc _ ih =>
    cases h' with
    | cons hc' ht => rw [ih ht, ← hc.1, hc'.1]

/-! ### The form of the certificate -/

open QED.Algebra.RowCert (Side Poly unpack unpack_eq)
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Table

/-- **The packed list in the form of the certificate**, with the number `U` added to each label. -/
def sideOf (U : ℕ) (t : Tab) : Side :=
  Tab.rec [] (fun n kb s w x _ ih => unpack U kb s w n x ih) t

theorem polyOf_range (s : ℕ) (f : ℕ → ℤ) :
    polyOf ((List.range s).map fun j => (0, j, f j)) = poly ((List.range s).map f) := by
  rw [poly_range]
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [sum_range_succ, ← ih, polyOf, polyOf, List.range_succ, List.map_append, List.map_append,
      List.sum_append]
    simp [← Polynomial.C_mul_X_pow_eq_monomial]

/-- The labels of the packed list, in the form of the certificate, are those of `labels`. -/
theorem labelsOf_sideOf (t : Tab) : labelsOf (sideOf 0 t) = labels t := by
  induction t with
  | nil => rfl
  | cons n kb s w x t ih =>
    rw [labels, entries_cons, List.map_append, List.sum_append, ← labels, ← ih]
    change labelsOf (unpack 0 kb s w n x (sideOf 0 t)) = _
    rw [unpack_eq, labelsOf, List.map_append, List.sum_append, ← labelsOf]
    refine congrArg (· + _) (congrArg List.sum ?_)
    rw [block, List.map_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, add_zero, polyOf_range, pow_add, Nat.div_div_eq_div_mul]

/-- The number `k * 16 ^ 14` gives the labels of the family `k`. -/
theorem sideOf_shift (k : ℕ) (t : Tab) : sideOf (k * 16 ^ 14) t = shift k (sideOf 0 t) := by
  induction t with
  | nil => rfl
  | cons n kb s w x t ih =>
    change unpack (k * 16 ^ 14) kb s w n x (sideOf (k * 16 ^ 14) t) =
      shift k (unpack 0 kb s w n x (sideOf 0 t))
    rw [unpack_eq, unpack_eq, ih, shift, shift, List.map_append, List.map_map]
    simp only [Function.comp_def, add_zero]

/-- **The target from packed lists.** Each group has a family and a list. -/
def packTarget (l : List (ℕ × Tab)) : Side := (l.map fun g => sideOf (g.1 * 16 ^ 14) g.2).flatten

/-- The targets of `m` pieces one after the other are the target of all their groups. -/
theorem packTarget_flatMap (L : ℕ → List (ℕ × Tab)) (m : ℕ) :
    ((List.range m).flatMap fun i => packTarget (L i)) =
      packTarget ((List.range m).flatMap L) := by
  simp only [packTarget, ← List.flatMap_def, List.flatMap_assoc]

/-- **The value of the target.** -/
theorem sideVal_packTarget (d : ℝ) (z : ℂ) (l : List (ℕ × Tab)) :
    QED.Algebra.RowCert.sideVal (Families.prob.packVal 14 d 1) 1 z (packTarget l) =
      ∑ g : Fin l.length, total (labVal d (l.get g).1) z (labels (l.get g).2) := by
  have h : packTarget l = target (l.map fun g => (g.1, sideOf 0 g.2)) := by
    rw [packTarget, target, List.map_map]
    exact congrArg _ (List.map_congr_left fun g _ => sideOf_shift _ _)
  rw [h, target, sideVal_flatten, List.map_map, List.map_map, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← labelsOf_sideOf]
  exact sideVal_shift d _ _ _

end QED.FourLoop.TraceModel

end

end
