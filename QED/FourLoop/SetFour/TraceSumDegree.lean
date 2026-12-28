/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TracePack
public import QED.FourLoop.SetFour.TraceSumBound

/-!
# The degrees of the traces of group IV(b), and the bounds for the computed polynomial

* `degree_traceSum`, `degree_none_traceSum`: the degrees of the sum of the traces in the fourteen
  variables and in the dimension;
* `power_two_mul`: with `2 x_a` in place of `x_a` the factors of the lines get the factor `2 ^ 11`;
* `coeff_eq_of_mul`: the coefficients of a polynomial `T` if a multiple of `T` times the product of
  the five loop lines is a multiple of the sum;
* `computed_bounds`: the bounds for the sum divided by the factors of the five loop lines: all
  coefficients are below `2 ^ 56`, and the degrees are at most `degT` and `3`;
* `steps_bounds`: **the bounds for the polynomial `T` of the list of steps**, which leaves out one
  more factor of the first line;
* `eq_of_packed`: hence a packed check in fields of at least `57` bits proves that `T` is equal to
  a given polynomial; no other bound for `T` is needed.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-! ### The weights for the degrees -/

/-- Twice the weights of the momenta for the degree in the variable `j`. -/
def degW (E : Fin 3) (j : Fin 14) : Fin 8 → ℕ :=
  (![![![1, 1, 1, 1, 0, 1, 1, 1], ![0, 0, 1, 1, 1, 1, 1, 0], ![0, 0, 0, 0, 2, 0, 2, 0],
      ![1, 1, 1, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 2],
      ![1, 1, 1, 1, 1, 1, 1, 0], ![0, 2, 2, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 1, 0, 0],
      ![1, 0, 1, 1, 1, 1, 0, 0], ![0, 0, 0, 0, 2, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 2],
      ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 1, 1, 0, 1, 0, 1, 0]],
    ![![1, 1, 0, 0, 1, 1, 1, 1], ![1, 1, 1, 1, 0, 1, 1, 0], ![0, 0, 1, 1, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 2],
      ![0, 0, 0, 0, 2, 2, 2, 0], ![1, 1, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 0, 1, 0, 1, 0],
      ![0, 1, 1, 1, 0, 0, 1, 0], ![1, 0, 1, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 2],
      ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 1, 1, 0, 1, 1, 1, 0]],
    ![![1, 1, 1, 1, 0, 1, 1, 1], ![1, 1, 0, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 2],
      ![1, 1, 1, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 0, 1, 0], ![1, 1, 1, 0, 0, 0, 1, 0],
      ![1, 1, 0, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 2, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2],
      ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 1, 1, 0, 1, 1, 0, 0]]] :
    Fin 3 → Fin 14 → Fin 8 → ℕ) E j

/-- The bounds of the degrees of the computed polynomial. -/
def degT (E : Fin 3) (j : Fin 14) : ℕ :=
  (![![4, 3, 4, 3, 2, 2, 8, 5, 5, 5, 3, 2, 2, 3], ![4, 4, 4, 3, 2, 2, 4, 8, 4, 4, 4, 2, 2, 3],
    ![4, 4, 4, 3, 2, 2, 5, 5, 4, 7, 4, 2, 2, 3]] : Fin 3 → Fin 14 → ℕ) E j

/-- `1` for the variables of the five loop lines, `0` for the others. -/
def oneLoop (j : Fin 14) : ℕ := if 6 ≤ j.val ∧ j.val < 11 then 1 else 0

/-- Twice the weight of any momentum. -/
def degV (E : Fin 3) (j : Fin 14) (v : Mom) : ℕ := look E (degW E j) 2 v

theorem degC_le (E : Fin 3) (j : Fin 14) (v w : Mom) :
    2 * degC j (dotC E v w) ≤ degV E j v + degV E j w := by
  have h1 : ∀ E j a b, 2 * degC j (dotC E (momList E a) (momList E b)) ≤
      degW E j a + degW E j b := by decide +kernel
  have h2 : degC j (dotC E v w) ≤ 1 := by
    rw [degC]
    split_ifs <;> simp
  unfold degV
  rcases look_cases E v with ⟨a, ha, hv⟩ | hv
  · rcases look_cases E w with ⟨b, hb, hw⟩ | hw
    · rw [hv, hw, ← ha, ← hb]
      exact h1 E j a b
    · rw [hw]
      omega
  · rw [hv]
    omega

/-- The degree of the coefficient of a word. -/
def degCoef (E : Fin 3) (j : Fin 14) (w : Fin 27) : ℕ :=
  let k := photonMom E
  ((electronWords.getD w ([], [])).2).foldr (fun c n => max
    (c.2.getD 0 0 * degC j (dotC E k.1 k.1) + c.2.getD 1 0 * degC j (dotC E k.1 k.2) +
      c.2.getD 2 0 * degC j (dotC E k.2 k.2) + c.2.getD 3 0 * degC j (dotC E k.1 ext) +
        c.2.getD 4 0 * degC j (dotC E k.2 ext)) n) 0

/-- A degree that respects sums and products, on the coefficient of a word. -/
theorem degree_wordCoef {i : Option (Fin 14)} {e : (Fin 15 → ℤ) → ℕ}
    (h : ∀ c, degreeOf i (form15 c) ≤ e c) (E : Fin 3) (w : Fin 27) :
    degreeOf i (wordCoef E w (gramZ E)) ≤ ((electronWords.getD w ([], [])).2).foldr
      (fun c n => max (c.2.getD 0 0 * e (dotC E (photonMom E).1 (photonMom E).1) +
        c.2.getD 1 0 * e (dotC E (photonMom E).1 (photonMom E).2) +
        c.2.getD 2 0 * e (dotC E (photonMom E).2 (photonMom E).2) +
        c.2.getD 3 0 * e (dotC E (photonMom E).1 ext) +
        c.2.getD 4 0 * e (dotC E (photonMom E).2 ext)) n) 0 := by
  have hd (v u : Mom) (n : ℕ) :
      degreeOf i (dotOf (gramZ E) v u ^ n) ≤ n * e (dotC E v u) := by
    rw [dotOf_gramZ]
    exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (h _))
  have hm {P Q : PolyZ} {a b : ℕ} (hP : degreeOf i P ≤ a) (hQ : degreeOf i Q ≤ b) :
      degreeOf i (P * Q) ≤ a + b := (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hP hQ)
  unfold wordCoef
  induction (electronWords.getD w ([], [])).2 with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons] at ih ⊢
    refine (degreeOf_add_le _ _ _).trans (max_le_max ?_ ih)
    refine (hm (degreeOf_intCast i c.1).le (hm (hm (hm (hm (hd _ _ _) (hd _ _ _)) (hd _ _ _))
      (hd _ _ _)) (hd _ _ _))).trans_eq (zero_add _)

/-! ### The factors of the lines -/

/-- `1` for a propagator with the momentum of the line `i`. -/
def isLine (E : Fin 3) (i : Fin 5) : Factor Mom → ℕ
  | .prop v => if v = line E i then 1 else 0
  | _ => 0

theorem propCount_bareWord (E : Fin 3) (w : Fin 27) (p : Place) (i : Fin 5) :
    propCount (fun v => decide (v = line E i)) (bareWord E w p) = propSum E (isLine E i) p := by
  have h (l : List (Factor Mom)) :
      propCount (fun v => decide (v = line E i)) l = (l.map (isLine E i)).sum := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rcases z with z | v
      · rw [propCount, ih, List.map_cons, List.sum_cons, isLine, zero_add]
        exact fun _ h => nomatch h
      · rw [propCount, ih, List.map_cons, List.sum_cons, isLine]
        simp only [decide_eq_true_eq]
  rw [h, sum_bareWord, siteSum]
  simp [isLine]

/-- The exponent of the line `i`. -/
def expo (E : Fin 3) (p : Place) (i : Fin 5) : ℕ :=
  (if i = 0 then 6 else 3) - propSum E (isLine E i) p

theorem power_eq {C : Type*} [CommRing C] (E : Fin 3) (w : Fin 27) (p : Place) (x : ℕ → C) :
    power E x (bareWord E w p) = ∏ i : Fin 5, x (i + 1) ^ expo E p i := by
  unfold power expo
  exact prod_congr rfl fun i _ => by rw [propCount_bareWord]

/-- **The factors of the lines with `2 x_a` in place of `x_a`.** -/
theorem power_two_mul {C : Type*} [CommRing C] (E : Fin 3) (w : Fin 27) {p : Place}
    (hp : p ∈ places) (x : ℕ → C) : power E (fun k => 2 * x k) (bareWord E w p) =
      2 ^ 11 * power E x (bareWord E w p) := by
  have h : ∀ E, ∀ p ∈ places, ∑ i, expo E p i = 11 := by decide +kernel
  rw [power_eq, power_eq]
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, h E p hp]

theorem degree_power (E : Fin 3) (w : Fin 27) (p : Place) (j : Fin 14) :
    degreeOf (some j) (power E (lineX E) (bareWord E w p)) ≤
      ∑ i, if lineVar E i = j then expo E p i else 0 := by
  rw [power_eq]
  refine (degreeOf_prod_le _ _ _).trans (sum_le_sum fun i _ => ?_)
  have h : ∀ i : Fin 5, Fin.ofNat 5 (i.val + 1 + 4) = i := by decide
  rw [lineX, h i]
  split_ifs with h1
  · rw [h1, degreeOf_X_self_pow]
  · rw [degreeOf_X_pow_of_ne _ fun h2 => h1 (Option.some.inj h2).symm]

/-! ### The degrees of the sum -/

theorem degree_sign (i : Option (Fin 14)) (p : Place) : degreeOf i (p.sign : PolyZ) = 0 :=
  degreeOf_intCast i _

/-- The degree of the sum, from bounds for its three factors. -/
theorem degree_traceSum_le {i : Option (Fin 14)} {E : Fin 3} {n : ℕ} (a : Fin 27 → ℕ)
    (b : Place → ℕ) (c : Fin 27 → Place → ℕ)
    (h1 : ∀ w, degreeOf i (wordCoef E w (gramZ E)) ≤ a w)
    (h2 : ∀ w p, degreeOf i (power E (lineX E) (bareWord E w p)) ≤ b p)
    (h3 : ∀ w p, degreeOf i (wordTrace (X none) (dotMom (gramZ E)) 1 (bareWord E w p)) ≤ c w p)
    (h : ∀ w, ∀ p ∈ places, a w + (b p + c w p) ≤ n) (S : Finset (Fin 27)) {Q : Finset Place}
    (hQ : Q ⊆ places) : degreeOf i (traceSum E S Q) ≤ n := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun w _ => ?_)
  rw [mul_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun p hp => ?_)
  refine le_trans ?_ (h w p (hQ hp))
  refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (h1 w) ?_)
  refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ?_ (h3 w p))
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degree_sign, zero_add]
  exact h2 w p

/-- **The degree of the sum in each of the fourteen variables.** -/
theorem degree_traceSum (E : Fin 3) (S : Finset (Fin 27)) {Q : Finset Place} (hQ : Q ⊆ places)
    (j : Fin 14) : degreeOf (some j) (traceSum E S Q) ≤ degT E j + oneLoop j := by
  let A (E : Fin 3) (j : Fin 14) : ℕ := univ.sup fun w : Fin 27 =>
    2 * degCoef E j w + siteSum E (degF 0 (degV E j) (degV E j)) w
  let B (E : Fin 3) (j : Fin 14) : ℕ := places.sup fun p =>
    2 * (∑ i, if lineVar E i = j then expo E p i else 0) +
      propSum E (degF 0 (degV E j) (degV E j)) p
  have key : ∀ E j, A E j + B E j ≤ 2 * (degT E j + oneLoop j) + 1 := by decide +kernel
  have hA (w : Fin 27) : 2 * degCoef E j w + siteSum E (degF 0 (degV E j) (degV E j)) w ≤ A E j :=
    le_sup (f := fun w => 2 * degCoef E j w + siteSum E (degF 0 (degV E j) (degV E j)) w)
      (mem_univ w)
  have hB (p : Place) (hp : p ∈ places) :
      2 * (∑ i, if lineVar E i = j then expo E p i else 0) +
        propSum E (degF 0 (degV E j) (degV E j)) p ≤ B E j :=
    le_sup (f := fun p => 2 * (∑ i, if lineVar E i = j then expo E p i else 0) +
      propSum E (degF 0 (degV E j) (degV E j)) p) hp
  refine degree_traceSum_le (degCoef E j) (fun p => ∑ i, if lineVar E i = j then expo E p i else 0)
    (fun w p => (propSum E (degF 0 (degV E j) (degV E j)) p +
      siteSum E (degF 0 (degV E j) (degV E j)) w) / 2)
    (fun w => degree_wordCoef (degreeOf_form15_le j) E w) (fun w p => degree_power E w p j)
    (fun w p => ?_) (fun w p hp => ?_) S hQ
  · have h := degree_wordTrace (isDegree_degreeOf (some j)) (D := (X none : PolyZ)) (M := 1)
      (B := dotMom (gramZ E)) (s := 0) (e := degV E j) (f := degV E j)
      (degreeOf_X_of_ne (by simp)).le (fun v u => by
        rw [dotMom_gramZ]
        exact (Nat.mul_le_mul_left 2 (degreeOf_form15_le j _)).trans (degC_le E j v u))
      (fun v => by rw [(isDegree_degreeOf (some j)).one]; exact Nat.zero_le _) (fun v => le_rfl)
      _ (countF_bareWord E w p)
    rw [sum_bareWord] at h
    omega
  · have h1 := hA w
    have h2 := hB p hp
    have h3 := key E j
    omega

/-- **The degree of the sum in the dimension.** -/
theorem degree_none_traceSum (E : Fin 3) (S : Finset (Fin 27)) {Q : Finset Place}
    (hQ : Q ⊆ places) : degreeOf none (traceSum E S Q) ≤ 3 := by
  have key : ∀ E w, siteSum E (degF 1 (fun _ => 0) fun _ => 0) w ≤ 6 := by decide +kernel
  refine degree_traceSum_le (fun _ => 0) (fun _ => 0) (fun _ _ => 3) (fun w => ?_) (fun w p => ?_)
    (fun w p => ?_) (fun w p _ => le_rfl) S hQ
  · refine (degree_wordCoef (e := fun _ => 0) (fun c => (degreeOf_none_form15 c).le) E w).trans ?_
    simp only [mul_zero, add_zero]
    induction (electronWords.getD w ([], [])).2 with
    | nil => exact le_rfl
    | cons c l ih => exact max_le le_rfl ih
  · rw [power_eq]
    refine (degreeOf_prod_le _ _ _).trans (sum_eq_zero fun i _ => ?_).le
    exact degreeOf_X_pow_of_ne _ (by simp)
  · have h := degree_wordTrace (isDegree_degreeOf none) (D := (X none : PolyZ)) (M := 1)
      (B := dotMom (gramZ E)) (s := 1) (e := fun _ => 0) (f := fun _ => 0)
      (degreeOf_X_self _).le (fun v u => by rw [dotMom_gramZ, degreeOf_none_form15])
      (fun v => by rw [(isDegree_degreeOf none).one]) (fun v => le_rfl) _ (countF_bareWord E w p)
    have h1 : propSum E (degF 1 (fun _ => 0) fun _ => 0) p = 0 :=
      sum_eq_zero fun i _ => mul_zero _
    have h2 := key E w
    rw [sum_bareWord, h1] at h
    omega

/-! ### The computed polynomial -/

/-- The exponents of the product of the five loop lines. -/
noncomputable def loopExp (E : Fin 3) : Option (Fin 14) →₀ ℕ :=
  ∑ i, Finsupp.single (some (lineVar E i)) 1

theorem prod_lineVar (E : Fin 3) :
    ∏ i, (X (some (lineVar E i)) : PolyZ) = monomial (loopExp E) 1 := by
  simp only [loopExp, X, monomial_sum_one]

theorem loopExp_some (E : Fin 3) (j : Fin 14) : loopExp E (some j) = oneLoop j := by
  have h : ∀ E j, (∑ i, if lineVar E i = j then 1 else 0) = oneLoop j := by decide +kernel
  rw [← h E j, loopExp, Finsupp.finsetSum_apply]
  exact sum_congr rfl fun i _ => by simp [Finsupp.single_apply]

/-- The coefficients of `T`, if `a T` times the five loop lines is `b` times the sum. -/
theorem coeff_eq_of_mul {E : Fin 3} {S : Finset (Fin 27)} {Q : Finset Place} {T : PolyZ}
    {a b : ℤ}
    (h : C a * (T * ∏ i, X (some (lineVar E i))) = C b * traceSum E S Q)
    (m : Option (Fin 14) →₀ ℕ) : a * T.coeff m = b * (traceSum E S Q).coeff (m + loopExp E) := by
  have h1 := congrArg (fun P : PolyZ => P.coeff (m + loopExp E)) h
  simp only [coeff_C_mul] at h1
  rw [prod_lineVar, coeff_mul_monomial, mul_one] at h1
  exact h1

/-- The bounds for a polynomial that is the sum with `X_a = 2 x_a` in place of `x_a` for the lines,
divided by the product of the `X_a` of the five loop lines.
All coefficients are below `2 ^ 56`, and the degrees are at most `degT` and `3`. -/
theorem computed_bounds {E : Fin 3} {S : Finset (Fin 27)} {Q : Finset Place} (hQ : Q ⊆ places)
    {T : PolyZ} (h : T * ∏ i, (2 * X (some (lineVar E i))) = 2 ^ 11 * traceSum E S Q) :
    (∀ m, |T.coeff m| < 2 ^ 56) ∧ (∀ m, T.coeff m ≠ 0 → ∀ j, m (some j) ≤ degT E j) ∧
      ∀ m, T.coeff m ≠ 0 → m none ≤ 3 := by
  have h0 : C (32 : ℤ) * (T * ∏ i, X (some (lineVar E i))) = C (2048 : ℤ) * traceSum E S Q := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h
    rw [show (C (32 : ℤ) : PolyZ) = 2 ^ 5 by rw [map_ofNat]; norm_num,
      show (C (2048 : ℤ) : PolyZ) = 2 ^ 11 by rw [map_ofNat]; norm_num, ← h]
    ring
  have h1 (m) : T.coeff m = 64 * (traceSum E S Q).coeff (m + loopExp E) := by
    have := coeff_eq_of_mul h0 m
    omega
  have h2 (m) (hm : T.coeff m ≠ 0) : m + loopExp E ∈ (traceSum E S Q).support :=
    mem_support_iff.mpr fun h3 => hm (by rw [h1, h3, mul_zero])
  refine ⟨fun m => ?_, fun m hm j => ?_, fun m hm => ?_⟩
  · have := abs_coeff_traceSum_lt E S hQ (m + loopExp E)
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 64)]
    linarith
  · have h3 := degreeOf_le_iff.mp (degree_traceSum E S hQ j) _ (h2 m hm)
    rw [Finsupp.add_apply, loopExp_some] at h3
    omega
  · have h3 := degreeOf_le_iff.mp (degree_none_traceSum E S hQ) _ (h2 m hm)
    rw [Finsupp.add_apply] at h3
    omega

/-- **The bounds for the polynomial of the list of steps.** The steps leave out one factor `X_a`
for each of the five loop lines and one more for the first line. So the coefficients are below
`2 ^ 55`, and the degree in the variable of the first line is smaller by one than `degT`. -/
theorem steps_bounds {E : Fin 3} {S : Finset (Fin 27)} {Q : Finset Place} (hQ : Q ⊆ places)
    {T : PolyZ} (h : T * (2 * X (some (lineVar E 0))) * ∏ i, (2 * X (some (lineVar E i))) =
      2 ^ 11 * traceSum E S Q) :
    (∀ m, |T.coeff m| < 2 ^ 55) ∧ (∀ m, T.coeff m ≠ 0 → ∀ j,
      m (some j) + (if j = lineVar E 0 then 1 else 0) ≤ degT E j) ∧
        ∀ m, T.coeff m ≠ 0 → m none ≤ 3 := by
  obtain ⟨h1, h2, h3⟩ := computed_bounds hQ h
  let u : Option (Fin 14) →₀ ℕ := Finsupp.single (some (lineVar E 0)) 1
  have h4 (m) : (T * (2 * X (some (lineVar E 0)))).coeff (m + u) = 2 * T.coeff m := by
    rw [show T * (2 * X (some (lineVar E 0))) = C 2 * (T * X (some (lineVar E 0))) by
      rw [map_ofNat]; ring, coeff_C_mul, X, coeff_mul_monomial, mul_one]
  have h5 (m) (hm : T.coeff m ≠ 0) : (T * (2 * X (some (lineVar E 0)))).coeff (m + u) ≠ 0 := by
    rw [h4]
    omega
  refine ⟨fun m => ?_, fun m hm j => ?_, fun m hm => ?_⟩
  · have := h1 (m + u)
    rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at this
    linarith
  · have := h2 _ (h5 m hm) j
    rw [Finsupp.add_apply, Finsupp.single_apply] at this
    simpa only [Option.some_inj, eq_comm (a := lineVar E 0)] using this
  · have := h3 _ (h5 m hm)
    rw [Finsupp.add_apply] at this
    omega

/-- The bounds of the degrees in all variables. -/
def degAll (E : Fin 3) (i : Option (Fin 14)) : ℕ := i.elim 3 (degT E)

/-- **A packed check proves that the computed polynomial `T` is `L`.** The variables are divided by
`g` into keys and packed variables. The degrees are inside the box if `box` is at least `degAll`
and bounds the degrees of `L`; the fields have at least `57` bits, and the coefficients of `L` are
at most `2 ^ 56`. -/
theorem eq_of_packed {E : Fin 3} {S : Finset (Fin 27)} {Q : Finset Place} (hQ : Q ⊆ places)
    {T L : PolyZ} (hT : T * (2 * X (some (lineVar E 0))) * ∏ i, (2 * X (some (lineVar E i))) =
      2 ^ 11 * traceSum E S Q)
    {a b : ℕ} (g : Fin a ⊕ Fin b ≃ Option (Fin 14)) (box : Option (Fin 14) → ℕ)
    (hbox : ∀ i, degAll E i ≤ box i) (hL : ∀ m, L.coeff m ≠ 0 → ∀ i, m i ≤ box i)
    (hc : ∀ m, |L.coeff m| ≤ 2 ^ 56) {B N e : ℕ} (hB : 57 ≤ B)
    (hN : B * ∏ i, (box (g (.inr i)) + 1) < N) (ho : Odd N)
    (h : ∀ k, (2 : ℤ) ^ N - 1 ∣ 3 ^ e * ∑ m ∈ (rename g.symm (T - L)).support with
      TracePack.place (fun i => box (g (.inl i)) + 1) (fun i => m (.inl i)) = k,
        (rename g.symm (T - L)).coeff m * 2 ^ (B * TracePack.place
          (fun i => box (g (.inr i)) + 1) fun i => m (.inr i))) : T = L := by
  obtain ⟨h1', h2', h3⟩ := steps_bounds hQ hT
  have h1 (m) : |T.coeff m| < 2 ^ 56 := (h1' m).trans (by norm_num)
  have h2 (m) (hm : T.coeff m ≠ 0) (j) : m (some j) ≤ degT E j :=
    (Nat.le_add_right _ _).trans (h2' m hm j)
  have h4 (m : Fin a ⊕ Fin b →₀ ℕ) :
      (rename g.symm (T - L)).coeff m = (T - L).coeff (m.mapDomain g) := by
    have h5 := coeff_rename_mapDomain g.symm g.symm.injective (T - L) (m.mapDomain g)
    rwa [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id] at h5
  have h6 (m : Fin a ⊕ Fin b →₀ ℕ) (hm : (rename g.symm (T - L)).coeff m ≠ 0) (i) :
      m i < box (g i) + 1 := by
    rw [h4, coeff_sub] at hm
    have h7 : (m.mapDomain g) (g i) = m i := Finsupp.mapDomain_apply_of_injective g.injective m i
    rw [← h7, Nat.lt_succ_iff]
    by_cases h8 : T.coeff (m.mapDomain g) = 0
    · exact hL _ (fun h9 => hm (by rw [h8, h9, sub_zero])) _
    · refine le_trans ?_ (hbox (g i))
      rcases g i with _ | j
      · exact h3 _ h8
      · exact h2 _ h8 j
  have h9 : rename g.symm (T - L) = 0 := by
    refine TracePack.eq_zero_of_packed (B := B) _ _ _ (fun m hm i => h6 m hm _)
      (fun m hm i => h6 m hm _) (fun m => ?_) hN ho h
    rw [h4, coeff_sub]
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hB)
    have h10 := abs_sub (T.coeff (m.mapDomain g)) (L.coeff (m.mapDomain g))
    have h11 := h1 (m.mapDomain g)
    have h12 := hc (m.mapDomain g)
    norm_num at h11 h12 ⊢
    linarith
  exact sub_eq_zero.mp (rename_injective _ g.symm.injective (h9.trans (map_zero _).symm))

end QED.FourLoop.TraceModel

end
