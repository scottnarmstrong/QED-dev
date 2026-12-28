/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import QED.FourLoop.LoopB.TableFamily
public import QED.FourLoop.SetFour.TraceKernel

/-!
# Lists of labels as polynomials, and their packed values

The trace program computes with packed numbers. Some variables of a polynomial are powers of two,
the others are digits of a key.

* `packHom`: **the ring map** from polynomials to packed values;
* `readPoly`: the polynomial of a list of labels, with integer coefficients, for any set of
  variables; the digit of a variable in a label is at the place `pl`;
* `land_mask`, `digSum_eq`: the digits of a label from the operations on bits;
* `packHom_readPoly`: **the packed value of the polynomial is what the program reads from the
  list**;
* `realHom_readPoly`: at a real dimension, with the halves of the lines, it is `listPoly`.
-/

@[expose] public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.TraceModel

/-! ### The ring map -/

section Hom

variable {σ : Type*} (M : ℕ) (κ w : σ → ℕ)

/-- **The packed value of a polynomial** modulo `M`. The variable `i` has the key `κ i` and the
number `2 ^ w i`. A key variable has `w i = 0`, a packed variable has `κ i = 0`. -/
noncomputable def packHom : MvPolynomial σ ℤ →+* AddMonoidAlgebra (ZMod M) ℕ :=
  eval₂Hom (Int.castRingHom _) fun i => AddMonoidAlgebra.single (κ i) (2 ^ w i)

@[simp] theorem packHom_X (i : σ) :
    packHom M κ w (X i) = AddMonoidAlgebra.single (κ i) (2 ^ w i) := eval₂Hom_X' _ _ _

theorem intCast_eq_single (c : ℤ) : ((c : ℤ) : AddMonoidAlgebra (ZMod M) ℕ) =
    AddMonoidAlgebra.single 0 (c : ZMod M) := by
  rw [← zsmul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, zsmul_one]

/-- The packed value of a monomial. -/
theorem packHom_monomial (m : σ →₀ ℕ) (c : ℤ) : packHom M κ w (monomial m c) =
    AddMonoidAlgebra.single (m.sum fun i e => e * κ i)
      ((c : ZMod M) * 2 ^ m.sum fun i e => e * w i) := by
  have h (s : Finset σ) : ∏ i ∈ s, (AddMonoidAlgebra.single (κ i) (2 ^ w i) :
      AddMonoidAlgebra (ZMod M) ℕ) ^ m i =
        AddMonoidAlgebra.single (∑ i ∈ s, m i * κ i) (2 ^ ∑ i ∈ s, m i * w i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert i s hi ih =>
      rw [prod_insert hi, ih, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
        sum_insert hi, sum_insert hi, pow_add, ← pow_mul, smul_eq_mul, mul_comm (w i)]
  rw [packHom, coe_eval₂Hom, eval₂_monomial, Finsupp.prod, h, eq_intCast, intCast_eq_single,
    AddMonoidAlgebra.single_mul_single, zero_add]
  rfl

end Hom

/-! ### The polynomial of a list of labels -/

section Poly

variable {τ : Type*} [Fintype τ] (pl : τ → ℕ)

/-- The sum of the eleven lowest digits of a label: the lines. -/
def lineSum (κ : ℕ) : ℕ := ∑ a ∈ range 11, dgt κ a

/-- The exponents of a label: `C t` minus the digit at the place `pl t`; the dimension is
separate. -/
noncomputable def readExp (C : τ → ℕ) (κ : ℕ) : Option τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => i.elim 0 fun t => C t - dgt κ (pl t)

/-- One label with a polynomial `P` in the dimension, the variable `none`. -/
noncomputable def readTerm (A : ℕ) (C : τ → ℕ) (κ : ℕ) (P : Polynomial ℤ) :
    MvPolynomial (Option τ) ℤ :=
  P.aeval (X none) * monomial (readExp pl C κ) (2 ^ (A - lineSum κ))

/-- **The polynomial of a list of labels** for the largest exponents `C`. The variables of the lines
are the halves of the lines, so each label has a power of two. -/
noncomputable def readPoly (A : ℕ) (C : τ → ℕ) (L : ℕ →₀ Polynomial ℤ) :
    MvPolynomial (Option τ) ℤ := L.sum (readTerm pl A C)

/-- The key of a variable: `0` for the dimension and for the variables at the places `a₁`, `a₂`. -/
def readKey (a₁ a₂ : ℕ) : Option τ → ℕ
  | none => 0
  | some t => if pl t = a₁ ∨ pl t = a₂ then 0 else 16 ^ pl t

/-- The width of a variable: `0` for the variables in the key. -/
def readWidth (B a₁ w₁ a₂ w₂ : ℕ) : Option τ → ℕ
  | none => B
  | some t => if pl t = a₁ then w₁ else if pl t = a₂ then w₂ else 0

end Poly

/-! ### Digits -/

/-- The digits of a label at the places in `S`. -/
theorem land_mask (S : Finset ℕ) (κ : ℕ) :
    κ &&& ∑ a ∈ S, 15 * 16 ^ a = ∑ a ∈ S, dgt κ a * 16 ^ a := by
  classical
  have key : ∀ (n : ℕ) (S : Finset ℕ) (κ : ℕ),
      κ &&& (∑ a ∈ range n, if a ∈ S then 15 * 16 ^ a else 0) =
        ∑ a ∈ range n, if a ∈ S then dgt κ a * 16 ^ a else 0 := by
    intro n
    induction n with
    | zero => intro S κ; simp
    | succ n ih =>
      intro S κ
      have h1 (c : ℕ → ℕ) : (∑ a ∈ range (n + 1), if a ∈ S then c a * 16 ^ a else 0) =
          16 * (∑ a ∈ range n, if a ∈ (range n).filter (fun a => a + 1 ∈ S) then
            c (a + 1) * 16 ^ a else 0) + if 0 ∈ S then c 0 else 0 := by
        rw [sum_range_succ', mul_sum]
        refine congrArg₂ _ (sum_congr rfl fun a ha => ?_) (by simp)
        have ha' := mem_range.1 ha
        by_cases h : a + 1 ∈ S
        · simp [h, ha', pow_succ]; ring
        · simp [h]
      rw [h1 fun _ => 15, h1 (dgt κ)]
      set m := ∑ a ∈ range n, if a ∈ (range n).filter (fun a => a + 1 ∈ S) then
        15 * 16 ^ a else 0 with hm
      have h2 := ih ((range n).filter fun a => a + 1 ∈ S) (κ / 16)
      rw [← hm] at h2
      simp only [QED.Algebra.CompactCert.dgt_succ] at h1 ⊢
      rw [← h2]
      set z := if 0 ∈ S then 15 else 0 with hz
      have hz1 : z < 16 := by rw [hz]; split_ifs <;> omega
      have h3 := Nat.and_div_two_pow (a := κ) (b := 16 * m + z) (n := 4)
      have h4 := Nat.and_mod_two_pow (a := κ) (b := 16 * m + z) (n := 4)
      norm_num at h3 h4
      rw [show (16 * m + z) / 16 = m by omega] at h3
      rw [Nat.mod_eq_of_lt hz1] at h4
      have h5 : κ % 16 &&& z = if 0 ∈ S then dgt κ 0 else 0 := by
        rw [hz, QED.Algebra.CompactCert.dgt_zero]
        split_ifs
        · have := Nat.and_two_pow_sub_one_eq_mod (κ % 16) 4
          norm_num at this
          exact this
        · simp
      rw [← h5, ← h4, ← h3]
      omega
  obtain ⟨n, hn⟩ : ∃ n, S ⊆ range n := S.exists_nat_subset_range
  have h1 (c : ℕ → ℕ) : ∑ a ∈ S, c a * 16 ^ a =
      ∑ a ∈ range n, if a ∈ S then c a * 16 ^ a else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 hn]
  rw [h1 fun _ => 15, h1, key]

theorem dig_eq_dgt (κ a : ℕ) : TraceKernel.dig κ a = dgt κ a := by
  change (κ >>> (4 * a)) &&& 15 = _
  have := Nat.and_two_pow_sub_one_eq_mod (κ >>> (4 * a)) 4
  norm_num at this
  rw [this, Nat.shiftRight_eq_div_pow, dgt, pow_mul]
  norm_num

/-- **The sum of the eleven lowest digits.** -/
theorem digSum_eq (κ : ℕ) : TraceKernel.digSum κ = lineSum κ := by
  change (((κ &&& 17592186044415) &&& 1085102592571150095) +
    ((κ &&& 17592186044415) >>> 4 &&& 1085102592571150095)) % 255 = _
  have h1 : κ &&& 17592186044415 = κ % 16 ^ 11 := by
    have := Nat.and_two_pow_sub_one_eq_mod κ 44
    norm_num at this ⊢
    exact this
  have h2 : 1085102592571150095 = ∑ a ∈ (range 8).image (2 * ·), 15 * 16 ^ a := by decide +kernel
  have h3 (a : ℕ) (h : a < 11) : dgt (κ % 16 ^ 11) a = dgt κ a := by
    unfold dgt
    interval_cases a <;> norm_num <;> omega
  have h4 (a : ℕ) (h : 11 ≤ a) : dgt (κ % 16 ^ 11) a = 0 := by
    rw [dgt, Nat.div_eq_of_lt, Nat.zero_mod]
    exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) h)
  have hi : Set.InjOn (2 * ·) (range 8 : Set ℕ) := fun a _ b _ h => by simpa using h
  rw [h1, h2, land_mask, land_mask, sum_image hi, sum_image hi,
    show (κ % 16 ^ 11) >>> 4 = κ % 16 ^ 11 / 16 by rw [Nat.shiftRight_eq_div_pow],
    lineSum]
  simp only [← QED.Algebra.CompactCert.dgt_succ, sum_range_succ, sum_range_zero, zero_add,
    Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd]
  rw [h3 0 (by norm_num), h3 1 (by norm_num), h3 2 (by norm_num), h3 3 (by norm_num),
    h3 4 (by norm_num), h3 5 (by norm_num), h3 6 (by norm_num), h3 7 (by norm_num),
    h3 8 (by norm_num), h3 9 (by norm_num), h3 10 (by norm_num), h4 11 (by norm_num),
    h4 12 (by norm_num), h4 13 (by norm_num), h4 14 (by norm_num), h4 15 (by norm_num)]
  have h5 := QED.Algebra.CompactCert.dgt_lt κ
  have e0 := h5 0
  have e1 := h5 1
  have e2 := h5 2
  have e3 := h5 3
  have e4 := h5 4
  have e5 := h5 5
  have e6 := h5 6
  have e7 := h5 7
  have e8 := h5 8
  have e9 := h5 9
  have e10 := h5 10
  omega

/-! ### The packed value of a list of labels -/

section Value

theorem packHom_dim {τ : Type*} [Fintype τ] (pl : τ → ℕ) (M B a₁ w₁ a₂ w₂ : ℕ)
    (P : Polynomial ℤ) :
    packHom M (readKey pl a₁ a₂) (readWidth pl B a₁ w₁ a₂ w₂) (P.aeval (X none)) =
      AddMonoidAlgebra.single 0 ((P.eval (2 ^ B : ℤ) : ℤ) : ZMod M) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.eval_add, Int.cast_add, AddMonoidAlgebra.single_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, packHom_X, eq_intCast, map_intCast,
      intCast_eq_single, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
      Polynomial.eval_monomial]
    simp [readKey, readWidth]

variable {τ : Type*} [Fintype τ] {pl : τ → ℕ} {M B A a₁ a₂ c₁ c₂ w₁ w₂ K mask : ℕ} {C : τ → ℕ}
  {t₁ t₂ : τ}

/-- **The packed value of one label.** -/
theorem packHom_readTerm (hpl : Function.Injective pl) (h12 : a₁ ≠ a₂) (h₁ : pl t₁ = a₁)
    (h₂ : pl t₂ = a₂) (hc₁ : C t₁ = c₁) (hc₂ : C t₂ = c₂)
    (hK : K = ∑ t, if pl t = a₁ ∨ pl t = a₂ then 0 else C t * 16 ^ pl t)
    (hm : mask = ∑ t, if pl t = a₁ ∨ pl t = a₂ then 0 else 15 * 16 ^ pl t) {κ : ℕ}
    (hκ : ∀ t, dgt κ (pl t) ≤ C t) (P : Polynomial ℤ) :
    packHom M (readKey pl a₁ a₂) (readWidth pl B a₁ w₁ a₂ w₂) (readTerm pl A C κ P) =
      AddMonoidAlgebra.single ((TraceKernel.Read.mk K mask a₁ c₁ w₁ a₂ c₂ w₂ A).key κ)
        (2 ^ (TraceKernel.Read.mk K mask a₁ c₁ w₁ a₂ c₂ w₂ A).pos κ *
          ((P.eval (2 ^ B : ℤ) : ℤ) : ZMod M)) := by
  classical
  have hkey : (TraceKernel.Read.mk K mask a₁ c₁ w₁ a₂ c₂ w₂ A).key κ =
      ∑ t, (C t - dgt κ (pl t)) * readKey pl a₁ a₂ (some t) := by
    change K - (κ &&& mask) = _
    let S : Finset τ := univ.filter fun t => ¬(pl t = a₁ ∨ pl t = a₂)
    have h (c : τ → ℕ) : (∑ t, if pl t = a₁ ∨ pl t = a₂ then 0 else c t * 16 ^ pl t) =
        ∑ t ∈ S, c t * 16 ^ pl t := by
      rw [sum_filter]
      exact sum_congr rfl fun t _ => by split_ifs <;> simp_all
    have h2 : mask = ∑ a ∈ S.image pl, 15 * 16 ^ a := by
      rw [hm, h fun _ => 15, sum_image hpl.injOn]
    rw [h2, land_mask, sum_image hpl.injOn, hK, h, ← sum_tsub_distrib _ fun t _ =>
      Nat.mul_le_mul_right _ (hκ t), sum_filter]
    refine sum_congr rfl fun t _ => ?_
    simp only [readKey]
    split_ifs
    · simp_all
    · exact (Nat.sub_mul _ _ _).symm
  have hpos : (TraceKernel.Read.mk K mask a₁ c₁ w₁ a₂ c₂ w₂ A).pos κ =
      A - lineSum κ + ∑ t, (C t - dgt κ (pl t)) * readWidth pl B a₁ w₁ a₂ w₂ (some t) := by
    change A - TraceKernel.digSum κ + (w₁ * (c₁ - TraceKernel.dig κ a₁) +
      w₂ * (c₂ - TraceKernel.dig κ a₂)) = _
    have ht : t₁ ≠ t₂ := fun h => h12 (by rw [← h₁, ← h₂, h])
    rw [digSum_eq, dig_eq_dgt, dig_eq_dgt, Fintype.sum_eq_add t₁ t₂ ht fun t h => ?_]
    · simp only [readWidth, h₁, h₂, hc₁, hc₂, ite_true, ite_eq_right h12.symm]
      ring
    · have e1 : pl t ≠ a₁ := fun e => h.1 (hpl (e.trans h₁.symm))
      have e2 : pl t ≠ a₂ := fun e => h.2 (hpl (e.trans h₂.symm))
      simp [readWidth, e1, e2]
  rw [readTerm, map_mul, packHom_dim, packHom_monomial, AddMonoidAlgebra.single_mul_single,
    zero_add, Finsupp.sum_fintype _ _ fun _ => by simp, Finsupp.sum_fintype _ _ fun _ => by simp,
    Fintype.sum_option, Fintype.sum_option, hkey, hpos]
  have h1 : readExp pl C κ none = 0 := rfl
  have h2 (t : τ) : readExp pl C κ (some t) = C t - dgt κ (pl t) := rfl
  simp only [h1, h2, zero_mul, zero_add]
  congr 1
  push_cast
  ring

theorem readTerm_zero (A : ℕ) (C : τ → ℕ) (κ : ℕ) : readTerm pl A C κ 0 = 0 := by
  rw [readTerm, map_zero, zero_mul]

theorem readTerm_add (A : ℕ) (C : τ → ℕ) (κ : ℕ) (P Q : Polynomial ℤ) :
    readTerm pl A C κ (P + Q) = readTerm pl A C κ P + readTerm pl A C κ Q := by
  rw [readTerm, map_add, add_mul]; rfl

variable (pl) in
/-- The polynomial of a list of labels, as an additive map. -/
noncomputable def readHom (A : ℕ) (C : τ → ℕ) :
    (ℕ →₀ Polynomial ℤ) →+ MvPolynomial (Option τ) ℤ where
  toFun := readPoly pl A C
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (readTerm_zero A C) (readTerm_add A C)

theorem readPoly_single (A : ℕ) (C : τ → ℕ) (κ : ℕ) (P : Polynomial ℤ) :
    readPoly pl A C (.single κ P) = readTerm pl A C κ P :=
  Finsupp.sum_single_index (readTerm_zero A C κ)

/-- **The packed value of a list of labels** is what the program reads from it. The digits of each
label are at most the largest exponents `C`. -/
theorem packHom_readPoly (hpl : Function.Injective pl) (h12 : a₁ ≠ a₂) (h₁ : pl t₁ = a₁)
    (h₂ : pl t₂ = a₂) (hc₁ : C t₁ = c₁) (hc₂ : C t₂ = c₂)
    (hK : K = ∑ t, if pl t = a₁ ∨ pl t = a₂ then 0 else C t * 16 ^ pl t)
    (hm : mask = ∑ t, if pl t = a₁ ∨ pl t = a₂ then 0 else 15 * 16 ^ pl t)
    (l : List (ℕ × Polynomial ℤ)) (hl : ∀ e ∈ l, ∀ t, dgt e.1 (pl t) ≤ C t) :
    packHom M (readKey pl a₁ a₂) (readWidth pl B a₁ w₁ a₂ w₂)
        (readPoly pl A C (l.map fun e => Finsupp.single e.1 e.2).sum) =
      (l.map fun e => AddMonoidAlgebra.single
        ((TraceKernel.Read.mk K mask a₁ c₁ w₁ a₂ c₂ w₂ A).key e.1)
        (2 ^ (TraceKernel.Read.mk K mask a₁ c₁ w₁ a₂ c₂ w₂ A).pos e.1 *
          ((e.2.eval (2 ^ B : ℤ) : ℤ) : ZMod M))).sum := by
  change packHom M _ _ (readHom pl A C _) = _
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun e he => ?_)
  change packHom M _ _ (readPoly pl A C _) = _
  rw [readPoly_single, packHom_readTerm hpl h12 h₁ h₂ hc₁ hc₂ hK hm (hl e he)]

end Value

/-! ### The value at a real dimension -/

/-- The polynomials at the dimension `d`, with the halves of the lines `X h`, `h < 11`. -/
noncomputable def realHom (d : ℝ) :
    MvPolynomial (Option (Fin 14)) ℤ →+* MvPolynomial (Fin 14) ℝ :=
  eval₂Hom (Int.castRingHom _) fun i => i.elim (C d) fun h =>
    if h.val < 11 then C (1 / 2) * X h else X h

theorem realHom_readTerm (d : ℝ) (A : ℕ) (T : Fin 14 → ℕ) {κ : ℕ}
    (hκ : ∀ h : Fin 14, dgt κ h ≤ T h + 6) (hA : lineSum κ ≤ A) (P : Polynomial ℤ) :
    C (2 ^ ∑ h : Fin 14, if h.val < 11 then T h + 6 else 0) *
        realHom d (readTerm (fun h : Fin 14 => h.val) A (fun h => T h + 6) κ P) =
      C (2 ^ A) * (C (P.aeval d) * LoopB.Table.mono T κ) := by
  have hP : realHom d (P.aeval (X none)) = C (P.aeval d) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      have h : realHom d (X none) = C d := eval₂Hom_X' _ _ _
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow, h, eq_intCast,
        map_intCast, eq_intCast, C_mul, map_intCast, C_pow]
  have hm : realHom d (monomial (readExp (fun h : Fin 14 => h.val) (fun h => T h + 6) κ)
      (2 ^ (A - lineSum κ))) = C (2 ^ (A - lineSum κ) *
        (1 / 2) ^ ∑ h : Fin 14, if h.val < 11 then T h + 6 - dgt κ h else 0) *
          LoopB.Table.mono T κ := by
    rw [realHom, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
      Fintype.prod_option, LoopB.Table.mono, C_mul, mul_assoc]
    refine congrArg₂ _ (by simp only [map_pow, map_ofNat]) ?_
    rw [← prod_pow_eq_pow_sum, map_prod, ← prod_mul_distrib]
    refine (one_mul _).trans (prod_congr rfl fun h _ => ?_)
    change (if h.val < 11 then _ else _) ^ (T h + 6 - dgt κ h) = _
    split_ifs
    · rw [mul_pow, map_pow]
    · rw [pow_zero, C_1, one_mul]
  have hs : ∑ h : Fin 14, (if h.val < 11 then T h + 6 else 0) =
      (∑ h : Fin 14, if h.val < 11 then T h + 6 - dgt κ h else 0) + lineSum κ := by
    have h1 : lineSum κ = ∑ h : Fin 14, if h.val < 11 then dgt κ h else 0 := by
      simp [lineSum, Fin.sum_univ_succ, sum_range_succ, add_assoc]
    rw [h1, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    have := hκ h
    split_ifs <;> omega
  rw [readTerm, map_mul, hP, hm, hs]
  have h2 (n : ℕ) : (2 : ℝ) ^ (n + lineSum κ) * (2 ^ (A - lineSum κ) * (1 / 2) ^ n) = 2 ^ A := by
    rw [pow_add, one_div, inv_pow]
    have := pow_add (2 : ℝ) (lineSum κ) (A - lineSum κ)
    rw [Nat.add_sub_cancel' hA] at this
    rw [this]
    field_simp
  rw [← h2 (∑ h : Fin 14, if h.val < 11 then T h + 6 - dgt κ h else 0),
    C_mul (a := 2 ^ (_ + lineSum κ))]
  generalize (∑ h : Fin 14, if h.val < 11 then T h + 6 - dgt κ h else 0) = n
  ring

/-- **The polynomial of a list at a real dimension** is `listPoly`, up to a power of two. -/
theorem realHom_readPoly (d : ℝ) (A : ℕ) (T : Fin 14 → ℕ) {L : ℕ →₀ Polynomial ℤ}
    (hL : ∀ κ ∈ L.support, (∀ h : Fin 14, dgt κ h ≤ T h + 6) ∧ lineSum κ ≤ A) :
    C (2 ^ ∑ h : Fin 14, if h.val < 11 then T h + 6 else 0) *
        realHom d (readPoly (fun h : Fin 14 => h.val) A (fun h => T h + 6) L) =
      C (2 ^ A) * LoopB.Table.listPoly d T L := by
  rw [readPoly, Finsupp.sum, map_sum, mul_sum, LoopB.Table.listPoly, Finsupp.sum, mul_sum]
  exact sum_congr rfl fun κ hκ => realHom_readTerm d A T (hL κ hκ).1 (hL κ hκ).2 _

end QED.FourLoop.TraceModel

end
