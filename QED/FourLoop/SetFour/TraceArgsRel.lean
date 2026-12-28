/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceArith
public import QED.FourLoop.SetFour.TraceRead
public import QED.FourLoop.SetFour.TraceShareData
public import QED.FourLoop.SetFour.TraceShareVec

/-!
# The numbers of a run represent the data of a trace

The program gets the scalar products of the momenta as lists of terms. A finite check compares them
with integer coefficients in columns: the variables, the number one, and for one of the traces the
square of the mass. Each column has a key and a power of two.

* `sameTerms`, `argsOk`: the check;
* `shareRel_of_check`: **the numbers represent the data** if the check succeeds;
* `packHom_form15`: the packed values of the polynomials have this form.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open QED.FourLoop.TraceKernel (Dot Vec)
open QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-! ### Lists of terms -/

/-- The sum of the integers with the key `k`. -/
def coefAt (k : ℕ) (l : List (ℕ × ℤ)) : ℤ := (l.map fun t => if t.1 = k then t.2 else 0).sum

/-- The two lists have the same sum for each key, modulo `M`. -/
def sameTerms (M : ℕ) (l l' : List (ℕ × ℤ)) : Bool :=
  (l ++ l').all fun t => decide ((coefAt t.1 l - coefAt t.1 l') % (M : ℤ) = 0)

/-- The element that a list represents. -/
def termVal (M : ℕ) (l : List (ℕ × ℤ)) : AddMonoidAlgebra (ZMod M) ℕ :=
  (l.map fun t => .single t.1 (t.2 : ZMod M)).sum

theorem coeff_termVal (M k : ℕ) (l : List (ℕ × ℤ)) :
    (termVal M l).coeff k = (coefAt k l : ZMod M) := by
  induction l with
  | nil => simp [termVal, coefAt]
  | cons t l ih =>
    rw [termVal, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ← termVal, ih, coefAt, coefAt, List.map_cons, List.sum_cons, Int.cast_add,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

theorem coefAt_eq_zero {k : ℕ} {l : List (ℕ × ℤ)} (h : ∀ t ∈ l, t.1 ≠ k) : coefAt k l = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact ite_eq_right (h t ht)

theorem termVal_eq {M : ℕ} {l l' : List (ℕ × ℤ)} (h : sameTerms M l l' = true) :
    termVal M l = termVal M l' := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  rw [coeff_termVal, coeff_termVal]
  by_cases hk : ∃ t ∈ l ++ l', t.1 = k
  · obtain ⟨t, ht, rfl⟩ := hk
    have h1 := of_decide_eq_true (List.all_eq_true.1 h t ht)
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (Int.dvd_of_emod_eq_zero h1)
    rwa [Int.cast_sub, sub_eq_zero] at h2
  · push Not at hk
    rw [coefAt_eq_zero fun t ht => hk t (List.mem_append_left _ ht),
      coefAt_eq_zero fun t ht => hk t (List.mem_append_right _ ht)]

/-! ### The terms of the program -/

/-- The terms of a scalar product. -/
def dotTerms (d : Dot) : List (ℕ × ℤ) :=
  Dot.rec [] (fun n k c h _ ih => (k, (-1) ^ n * ((c * 2 ^ h : ℕ) : ℤ)) :: ih) d

/-- All signs of a scalar product are `0` or `1`. -/
def dotSigns (d : Dot) : Bool := Dot.rec true (fun n _ _ _ _ ih => decide (n < 2) && ih) d

theorem dotRel_terms {M : ℕ} {d : Dot} (h : dotSigns d = true) :
    DotRel (TermMod M) d (termVal M (dotTerms d)) := by
  induction d with
  | nil => exact .nil
  | cons n k c e d ih =>
    have h0 : (decide (n < 2) && dotSigns d) = true := h
    rw [Bool.and_eq_true] at h0
    have e1 : termVal M (dotTerms (.cons n k c e d)) =
        .single k ((((-1) ^ n * ((c * 2 ^ e : ℕ) : ℤ) : ℤ)) : ZMod M) + termVal M (dotTerms d) :=
      List.sum_cons
    rw [e1]
    refine .cons ⟨of_decide_eq_true h0.1, ?_⟩ (ih h0.2)
    push_cast
    ring

/-! ### The columns -/

section Columns

variable {n : ℕ} (M : ℕ) (κ w : Fin n → ℕ) (g : Fin 5 → Fin 5 → Fin n → ℤ)

/-- The packed value of the linear form with the coefficients `c`. -/
def colForm : (Fin n → ℤ) →ₗ[ℤ] AddMonoidAlgebra (ZMod M) ℕ :=
  Fintype.linearCombination ℤ fun i => .single (κ i) (2 ^ w i)

/-- The terms of the linear form. -/
def colTerms (c : Fin n → ℤ) : List (ℕ × ℤ) :=
  (List.finRange n).map fun i => (κ i, c i * ((2 ^ w i : ℕ) : ℤ))

theorem termVal_col (c : Fin n → ℤ) : termVal M (colTerms κ w c) = colForm M κ w c := by
  rw [termVal, colTerms, List.map_map, colForm, Fintype.linearCombination_apply,
    ← List.sum_ofFn, List.ofFn_eq_map]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [Function.comp, AddMonoidAlgebra.smul_single, zsmul_eq_mul]
  push_cast
  rfl

/-- The coefficients of the scalar product of two momenta. -/
def dotG (v v' : Mom) : Fin n → ℤ := ∑ a, ∑ b, (v a * v' b) • g a b

/-- The packed scalar products of the momenta. -/
def packG (a b : Fin 5) : AddMonoidAlgebra (ZMod M) ℕ := colForm M κ w (g a b)

theorem dotMom_col (v v' : Mom) :
    dotMom (packG M κ w g) v v' = colForm M κ w (dotG g v v') := by
  simp only [dotG, map_sum, map_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [zsmul_eq_mul, Int.cast_mul, packG]

/-- The check of a scalar product. -/
def dotOk (d : Dot) (c : Fin n → ℤ) : Bool :=
  dotSigns d && sameTerms M (dotTerms d) (colTerms κ w c)

variable {M κ w g} in
theorem dotRel_of_check {d : Dot} {c : Fin n → ℤ} (h : dotOk M κ w d c = true) :
    DotRel (TermMod M) d (colForm M κ w c) := by
  rw [dotOk, Bool.and_eq_true] at h
  rw [← termVal_col, ← termVal_eq h.2]
  exact dotRel_terms h.1

/-- The check of a component. -/
def signOk (x : ℕ) (c : ℤ) : Bool :=
  decide (x = 0 ∧ c = 0 ∨ x = 1 ∧ c = 1 ∨ x = 2 ∧ c = -1)

/-- The generator number `j`. -/
def genAt (E : Fin 3) (j : ℕ) : Mom := if h : j < 5 then genS E ⟨j, h⟩ else 0

/-- The check of a vector with the components `c`. -/
def vecOk (E : Fin 3) (v : Vec) (c : List ℤ) (q : Mom) : Bool :=
  Vec.rec (fun W d => (List.range 5).all fun j =>
    signOk (TraceKernel.wt W j) (c.getD j 0) && dotOk M κ w (d j) (dotG g q (genAt E j))) v

variable {M κ w g} in
theorem vecRel_of_check {E : Fin 3} {v : Vec} {c : List ℤ} {q : Mom}
    (h : vecOk M κ w g E v c q = true) :
    VecRel (TermMod M) v (vectS E (packG M κ w g) c q) := by
  cases v with
  | mk W d =>
    refine ⟨W, d, rfl, fun j hj => ?_⟩
    have h1 : (signOk (TraceKernel.wt W j) (c.getD j 0) &&
        dotOk M κ w (d j) (dotG g q (genAt E j))) = true :=
      List.all_eq_true.1 h j (List.mem_range.2 hj)
    rw [Bool.and_eq_true] at h1
    refine ⟨?_, of_decide_eq_true h1.1⟩
    have e : (vectS E (packG M κ w g) c q).d j =
        dotMom (packG M κ w g) q (genAt E j) := by
      simp only [vectS, genAt, hj, dite_true]
    rw [e, dotMom_col]
    exact dotRel_of_check h1.2

/-- **The check of the numbers of a run.** -/
def argsOk (E : Fin 3) (basis : ℕ → Vec) (k1 k3 pv : Vec) (lineV : ℕ → Vec)
    (lineD : ℕ → ℕ → Dot) : Bool :=
  ((List.range 5).all fun i => vecOk M κ w g E (basis i)
    ((List.range 5).map fun j => if j = i then 1 else 0) (genAt E i)) &&
  (vecOk M κ w g E k1 (letterS' E 1) (letterMom E 1) &&
  (vecOk M κ w g E k3 (letterS' E 3) (letterMom E 3) &&
  (vecOk M κ w g E pv (letterS' E 5) (letterMom E 5) &&
  (((List.range 6).all fun i => vecOk M κ w g E (lineV i) (lineS E i) (momS E i)) &&
  (List.range 6).all fun i => (List.range 6).all fun z =>
    dotOk M κ w (lineD i z) (dotG g (momS E i) (letterMom E z))))))

variable {M κ w g} in
/-- **The numbers of a run represent the data of the trace.** -/
theorem shareRel_of_check {E : Fin 3} {basis : ℕ → Vec} {k1 k3 pv : Vec} {lineV : ℕ → Vec}
    {lineD : ℕ → ℕ → Dot} (h : argsOk M κ w g E basis k1 k3 pv lineV lineD = true) {mk mh : ℕ}
    {kx sx : ℕ → ℕ} {dim : ZMod M} {x : ℕ → AddMonoidAlgebra (ZMod M) ℕ}
    (hx : ∀ i < 6, x i = .single (kx i) (2 * 2 ^ sx i)) :
    ShareRel (TermMod M) dim basis k1 k3 pv mk mh lineV lineD kx sx
      (shareData E (.single 0 dim) (.single mk (2 ^ mh)) (packG M κ w g) x)
      (shareDot E (packG M κ w g)) := by
  simp only [argsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have ht (n : ℕ) : TermMod M 0 1 n ((2 : ZMod M) ^ n) :=
    ⟨two_pos, by rw [pow_zero, Nat.cast_one, one_mul, one_mul]⟩
  refine
    { dim := rfl
      mass := ⟨_, ht mh, rfl⟩
      basis := fun i hi => ?_
      k1 := vecRel_of_check h2
      k3 := vecRel_of_check h3
      pv := vecRel_of_check h4
      line := fun i hi => vecRel_of_check (h5 i hi)
      dots := fun i hi z hz => ?_
      x := fun i hi => ⟨_, ht (sx i), hx i hi⟩ }
  · have e : (shareData E (.single 0 dim) (.single mk (2 ^ mh))
        (packG M κ w g) x).basis i =
        vectS E (packG M κ w g)
          ((List.range 5).map fun j => if j = i then 1 else 0) (genAt E i) := by
      simp only [shareData, genAt, hi, dite_true]
    rw [e]
    exact vecRel_of_check (h1 i hi)
  · rw [shareDot, dotMom_col]
    exact dotRel_of_check (h6 i hi z (by omega))

end Columns

/-! ### The packed values of the polynomials -/

/-- The key or the width of a column: that of the variable, and `0` for the number one. -/
def colOf (f : Option (Fin 14) → ℕ) (i : Fin 15) : ℕ :=
  if h : i.val < 14 then f (some ⟨i, h⟩) else 0

theorem packHom_form15 (M : ℕ) (κ w : Option (Fin 14) → ℕ) (c : Fin 15 → ℤ) :
    packHom M κ w (form15 c) = colForm M (colOf κ) (colOf w) c := by
  rw [form15_apply, map_sum, colForm, Fintype.linearCombination_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, mono15, colOf, colOf]
  split_ifs
  · rw [packHom_X]
  · rw [map_one, pow_zero, AddMonoidAlgebra.one_def]

/-- The packed scalar products of the momenta. -/
theorem packHom_gramZ (M : ℕ) (κ w : Option (Fin 14) → ℕ) (E : Fin 3) (a b : Fin 5) :
    packHom M κ w (gramZ E a b) = packG M (colOf κ) (colOf w) (gramC E) a b :=
  packHom_form15 M κ w _

end QED.FourLoop.TraceModel

end

end
