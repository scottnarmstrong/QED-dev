/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceStepsLoop

/-!
# The coefficients of the traces without inner photon

`oneSum S Q` is the sum over the words in `S` and over the places in `Q` of the two insertions in
the loop with three lines, with the signs and the factors of the lines.

* `prod_loopWord`: a product over the factors of the loop;
* `abs_coeff_oneSum_lt`: all coefficients are below `2 ^ 36`;
* `degree_oneSum`, `degree_none_oneSum`: the degrees;
* `one_bounds`: the bounds for the polynomial of the list of steps, which leaves out one factor for
  each of the three lines and has `2 x_a` in place of `x_a`.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-- The numbers of the three lines in the order of reading. -/
def orderOne : Fin 3 → Fin 5 := ![0, 3, 4]

/-- The number of propagators at a line. -/
def repsOne (p : MassPlace) (i : Fin 3) : ℕ :=
  1 + (if i = p.fst then 1 else 0) + if i = p.snd then 1 else 0

/-- **The product over the factors of the loop without inner photon.** -/
theorem prod_loopWord (w : Fin 27) (p : MassPlace) (g : Factor Mom → ℕ) :
    ((loopWord w p).map g).prod = (∏ i, g (.prop (line 0 (orderOne i))) ^ repsOne p i) *
      ∏ i : Fin 5, g (.site (wordLetter 0 w i)) := by
  have h0 : outerLetter 0 w 0 = wordLetter 0 w 0 := rfl
  have h1 : outerLetter 0 w 1 = wordLetter 0 w 1 := rfl
  have h2 : outerLetter 0 w 2 = wordLetter 0 w 2 := rfl
  rw [TraceBlade.loopWord_eq, TraceBlade.plain, h0, h1, h2]
  rcases p with ⟨f, s, c, t⟩
  fin_cases f <;> fin_cases s <;> cases t <;>
    simp [TraceBlade.put, TraceBlade.seg, TraceBlade.at', repsOne, orderOne, Fin.prod_univ_five,
      Fin.prod_univ_three] <;> ring

/-- The same for a sum. -/
theorem sum_loopWord (w : Fin 27) (p : MassPlace) (g : Factor Mom → ℕ) :
    ((loopWord w p).map g).sum = ∑ i, repsOne p i * g (.prop (line 0 (orderOne i))) +
      ∑ i : Fin 5, g (.site (wordLetter 0 w i)) := by
  have h (l : List (Factor Mom)) : (l.map fun z => 2 ^ g z).prod = 2 ^ (l.map g).sum := by
    induction l with
    | nil => rfl
    | cons z l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add]
  have h1 := prod_loopWord w p fun z => 2 ^ g z
  rw [h] at h1
  refine Nat.pow_right_injective le_rfl (h1.trans ?_)
  simp only [pow_add, ← prod_pow_eq_pow_sum, ← pow_mul, mul_comm]

theorem length_loopWord (w : Fin 27) (p : MassPlace) : (loopWord w p).length = 10 := by
  rcases p with ⟨f, s, c, t⟩
  fin_cases f <;> fin_cases s <;> rfl

theorem countF_loopWord (w : Fin 27) {p : MassPlace} (q : ℕ) :
    countF q (loopWord w p) = 0 ∨ countF q (loopWord w p) = 2 := by
  have hj : p.fst.val < TraceBlade.lines (TraceBlade.plain w) := p.fst.isLt
  have hk : p.snd.val < TraceBlade.lines (TraceBlade.plain w) := p.snd.isLt
  have h := TraceBlade.countF_plain w q
  have h1 : countF q (loopWord w p) = if q ∈ TraceBlade.nameSet w then 2 else 0 := by
    rw [TraceBlade.loopWord_eq, TraceBlade.countF_swap q _ _ hj hk, ← h]
    split_ifs
    · rw [TraceBlade.countF_site q (wordLetter 0 w 4) (_ :: _),
        TraceBlade.countF_site q (wordLetter 0 w 3) (TraceBlade.plain w),
        TraceBlade.countF_site q (wordLetter 0 w 3) (_ :: _),
        TraceBlade.countF_site q (wordLetter 0 w 4) (TraceBlade.plain w)]
      ring
    · rfl
  rw [h1]
  split_ifs <;> simp

/-- The exponent of a line. -/
theorem powerOne_eq {C : Type*} [CommRing C] (w : Fin 27) (p : MassPlace) (x : ℕ → C) :
    powerOne x (loopWord w p) = ∏ i, x (orderOne i + 1) ^ (3 - repsOne p i) := by
  have h0 (l : List (Factor Mom)) (f : Mom → Bool) :
      propCount f l = (l.map fun z => match z with
        | .prop v => (if f v then 1 else 0) | _ => 0).sum := by
    induction l with
    | nil => rfl
    | cons c l ih => rcases c with z | v <;> simp [propCount, ih]
  have h (i : Fin 5) : propCount (fun v => decide (v = line 0 i)) (loopWord w p) =
      ∑ j, repsOne p j * if line 0 (orderOne j) = line 0 i then 1 else 0 := by
    rw [h0, sum_loopWord]
    simp
  have h1 : ∀ i j : Fin 3, line 0 (orderOne j) = line 0 (orderOne i) ↔ j = i := by decide
  have h2 (i : Fin 3) : propCount (fun v => decide (v = line 0 (orderOne i))) (loopWord w p) =
      repsOne p i := by
    rw [h]
    simp only [h1]
    simp
  rw [powerOne, prod_insert (by decide), prod_insert (by decide), prod_singleton,
    Fin.prod_univ_three, ← h2, ← h2, ← h2, ← mul_assoc]
  rfl

/-- **The sum of the traces without inner photon** over the words in `S` and the places in `Q`,
with the coefficients of the words. -/
noncomputable def oneSum (S : Finset (Fin 27)) (Q : Finset MassPlace) : PolyZ :=
  ∑ w ∈ S, wordCoef 0 w (gramZ 0) * ∑ p ∈ Q, (p.sign : PolyZ) *
    powerOne (lineX 0) (loopWord w p) * wordTrace (X none) (dotMom (gramZ 0)) 1 (loopWord w p)

theorem coefSum_powerOne (s : List (Factor Mom)) : coefSum (powerOne (lineX 0) s) ≤ 1 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  unfold powerOne
  refine prod_induction _ (fun P => coefSum P ≤ 1) (fun a b ha hb => ?_) hs.one fun i _ => ?_
  · exact (hs.mul_le ha hb).trans_eq (one_mul 1)
  · exact (hs.pow_le (coefSum_X _).le _).trans_eq (one_pow _)

theorem coefSum_traceOne (w : Fin 27) (p : MassPlace) :
    coefSum (wordTrace (X none) (dotMom (gramZ 0)) 1 (loopWord w p)) ≤
      3780 * (((∏ i, sizeN 0 (.prop (line 0 (orderOne i))) ^ repsOne p i) *
        ∏ i : Fin 5, sizeN 0 (.site (wordLetter 0 w i)) : ℕ) : ℝ) / 1000 ^ 10 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  have h := size_wordTrace hs (ρ := 1) (r := fun v => (weightN 0 v : ℝ) / 1000)
    (p := fun v => 1 + (weightN 0 v : ℝ) / 1000) (D := X none) (m := 1) (B := dotMom (gramZ 0))
    le_rfl (by rw [coefSum_X, one_pow]) (fun v u => by
      rw [dotMom_gramZ]
      refine (coefSum_form15_le _).trans ?_
      have h1 : (1000000 * sizeC (dotC 0 v u) : ℝ) ≤ weightN 0 v * weightN 0 u := by
        exact_mod_cast sizeC_le_weight 0 v u
      rw [div_mul_div_comm, le_div_iff₀ (by norm_num)]
      linarith) (fun v => by positivity) (fun v => add_le_add_left hs.one _) _
    (countF_loopWord w (p := p))
  have h2 (l : List (Factor Mom)) : (l.map (sizeP 1 (fun v => (weightN 0 v : ℝ) / 1000)
      fun v => 1 + (weightN 0 v : ℝ) / 1000)).prod =
        (((l.map (sizeN 0)).prod : ℕ) : ℝ) / 1000 ^ l.length := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have h3 : sizeP 1 (fun v => (weightN 0 v : ℝ) / 1000)
          (fun v => 1 + (weightN 0 v : ℝ) / 1000) z = (sizeN 0 z : ℝ) / 1000 := by
        rcases z with (v | q) | v
        · rfl
        · simp [sizeP, sizeL, sizeN]
        · simp only [sizeP, sizeN]
          push_cast
          ring
      rw [List.map_cons, List.prod_cons, ih, h3, List.map_cons, List.prod_cons, List.length_cons,
        pow_succ', div_mul_div_comm, Nat.cast_mul]
  rw [h2, length_loopWord, prod_loopWord, show Nat.doubleFactorial (10 - 1) = 945 by
    decide +kernel] at h
  refine h.trans_eq ?_
  push_cast
  ring

/-- **All coefficients of the sum without inner photon are below `2 ^ 36`.** -/
theorem abs_coeff_oneSum_lt (S : Finset (Fin 27)) {Q : Finset MassPlace} (hQ : Q ⊆ onePlaces)
    (m : Option (Fin 14) →₀ ℕ) : |(oneSum S Q).coeff m| < 2 ^ 36 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  let a (p : MassPlace) : ℕ := ∏ i, sizeN 0 (.prop (line 0 (orderOne i))) ^ repsOne p i
  let b (w : Fin 27) : ℕ := ∏ i : Fin 5, sizeN 0 (.site (wordLetter 0 w i))
  have key : 3780 * ((∑ w, coefN 0 w * b w) * ∑ p ∈ onePlaces, a p) < 2 ^ 36 * 1000 ^ 10 := by
    decide +kernel
  have h1 : coefSum (oneSum S Q) ≤ ∑ w ∈ S, (coefN 0 w : ℝ) * ∑ p ∈ onePlaces,
      3780 * ((a p * b w : ℕ) : ℝ) / 1000 ^ 10 := by
    refine (hs.sum _ _).trans (sum_le_sum fun w _ => hs.mul_le (coefSum_wordCoef 0 w) ?_)
    refine (hs.sum _ _).trans ((sum_le_sum fun p _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hQ fun p _ _ => by positivity))
    refine (hs.mul_le (hs.mul_le (a := 1) ?_ (coefSum_powerOne _)) (coefSum_traceOne w p)).trans_eq
      (by ring)
    rw [coefSum_intCast, MassPlace.sign]
    split_ifs <;> simp
  have h2 : (∑ w ∈ S, (coefN 0 w : ℝ) * ∑ p ∈ onePlaces,
      3780 * ((a p * b w : ℕ) : ℝ) / 1000 ^ 10) ≤
      ((3780 * ((∑ w, coefN 0 w * b w) * ∑ p ∈ onePlaces, a p) : ℕ) : ℝ) / 1000 ^ 10 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun w _ _ => by positivity).trans_eq ?_
    push_cast
    rw [sum_mul, mul_sum, sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum, mul_sum, mul_sum, sum_div]
    exact sum_congr rfl fun p _ => by ring
  have h3 : (((3780 * ((∑ w, coefN 0 w * b w) * ∑ p ∈ onePlaces, a p) : ℕ) : ℝ) / 1000 ^ 10) <
      2 ^ 36 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast key
  have h4 := (abs_coeff_le (oneSum S Q) m).trans_lt ((h1.trans h2).trans_lt h3)
  exact_mod_cast h4

/-! ### The degrees -/

/-- The bounds of the degrees of the polynomial of the list of steps. -/
def degOne : Fin 14 → ℕ := ![3, 3, 4, 2, 2, 2, 4, 0, 2, 4, 3, 2, 2, 2]

/-- `1` for the variables of the three lines, `0` for the others. -/
def threeLoop (j : Fin 14) : ℕ := ∑ i, if lineVar 0 (orderOne i) = j then 1 else 0

theorem degree_oneSum_le {i : Option (Fin 14)} {n : ℕ} (a : Fin 27 → ℕ)
    (b : MassPlace → ℕ) (c : Fin 27 → MassPlace → ℕ)
    (h1 : ∀ w, degreeOf i (wordCoef 0 w (gramZ 0)) ≤ a w)
    (h2 : ∀ w p, degreeOf i (powerOne (lineX 0) (loopWord w p)) ≤ b p)
    (h3 : ∀ w p, degreeOf i (wordTrace (X none) (dotMom (gramZ 0)) 1 (loopWord w p)) ≤ c w p)
    (h : ∀ w, ∀ p ∈ onePlaces, a w + (b p + c w p) ≤ n) (S : Finset (Fin 27))
    {Q : Finset MassPlace} (hQ : Q ⊆ onePlaces) : degreeOf i (oneSum S Q) ≤ n := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun w _ => ?_)
  rw [mul_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun p hp => ?_)
  refine le_trans ?_ (h w p (hQ hp))
  refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (h1 w) ?_)
  refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ?_ (h3 w p))
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_intCast, zero_add]
  exact h2 w p

theorem lineX_order (i : Fin 3) :
    lineX 0 (orderOne i + 1) = X (some (lineVar 0 (orderOne i))) := by
  have h : ∀ i : Fin 5, Fin.ofNat 5 (i.val + 1 + 4) = i := by decide
  rw [lineX, h]

/-- **The degree in each of the fourteen variables.** -/
theorem degree_oneSum (S : Finset (Fin 27)) {Q : Finset MassPlace} (hQ : Q ⊆ onePlaces)
    (j : Fin 14) : degreeOf (some j) (oneSum S Q) ≤ degOne j + threeLoop j := by
  let s (j : Fin 14) (w : Fin 27) : ℕ :=
    ∑ i : Fin 5, degF 0 (degV 0 j) (degV 0 j) (.site (wordLetter 0 w i))
  let l (j : Fin 14) (p : MassPlace) : ℕ :=
    ∑ i, repsOne p i * degF 0 (degV 0 j) (degV 0 j) (.prop (line 0 (orderOne i)))
  let e (j : Fin 14) (p : MassPlace) : ℕ :=
    ∑ i, if lineVar 0 (orderOne i) = j then 3 - repsOne p i else 0
  let A (j : Fin 14) : ℕ := univ.sup fun w : Fin 27 => 2 * degCoef 0 j w + s j w
  let B (j : Fin 14) : ℕ := onePlaces.sup fun p => 2 * e j p + l j p
  have key : ∀ j, A j + B j ≤ 2 * (degOne j + threeLoop j) + 1 := by decide +kernel
  have hA (w : Fin 27) : 2 * degCoef 0 j w + s j w ≤ A j :=
    le_sup (f := fun w => 2 * degCoef 0 j w + s j w) (mem_univ w)
  have hB (p : MassPlace) (hp : p ∈ onePlaces) : 2 * e j p + l j p ≤ B j :=
    le_sup (f := fun p => 2 * e j p + l j p) hp
  refine degree_oneSum_le (degCoef 0 j) (e j) (fun w p => (l j p + s j w) / 2)
    (fun w => degree_wordCoef (degreeOf_form15_le j) 0 w) (fun w p => ?_)
    (fun w p => ?_) (fun w p hp => ?_) S hQ
  · rw [powerOne_eq]
    refine (degreeOf_prod_le _ _ _).trans (sum_le_sum fun i _ => ?_)
    rw [lineX_order]
    split_ifs with h1
    · rw [h1, degreeOf_X_self_pow]
    · rw [degreeOf_X_pow_of_ne _ fun h2 => h1 (Option.some.inj h2).symm]
  · have h := degree_wordTrace (isDegree_degreeOf (some j)) (D := (X none : PolyZ)) (M := 1)
      (B := dotMom (gramZ 0)) (s := 0) (e := degV 0 j) (f := degV 0 j)
      (degreeOf_X_of_ne (by simp)).le (fun v u => by
        rw [dotMom_gramZ]
        exact (Nat.mul_le_mul_left 2 (degreeOf_form15_le j _)).trans (degC_le 0 j v u))
      (fun v => by rw [(isDegree_degreeOf (some j)).one]; exact Nat.zero_le _) (fun v => le_rfl)
      _ (countF_loopWord w (p := p))
    rw [sum_loopWord] at h
    change _ ≤ l j p + s j w at h
    omega
  · have h1 := hA w
    have h2 := hB p hp
    have h3 := key j
    omega

/-- **The degree in the dimension.** -/
theorem degree_none_oneSum (S : Finset (Fin 27)) {Q : Finset MassPlace} (hQ : Q ⊆ onePlaces) :
    degreeOf none (oneSum S Q) ≤ 2 := by
  have key : ∀ w, ∑ i : Fin 5,
      degF 1 (fun _ => 0) (fun _ => 0) (.site (wordLetter 0 w i)) ≤ 4 := by decide +kernel
  refine degree_oneSum_le (fun _ => 0) (fun _ => 0) (fun _ _ => 2) (fun w => ?_) (fun w p => ?_)
    (fun w p => ?_) (fun w p _ => le_rfl) S hQ
  · refine (degree_wordCoef (e := fun _ => 0) (fun c => (degreeOf_none_form15 c).le) 0 w).trans ?_
    simp only [mul_zero, add_zero]
    induction (electronWords.getD w ([], [])).2 with
    | nil => exact le_rfl
    | cons c l ih => exact max_le le_rfl ih
  · rw [powerOne_eq]
    refine (degreeOf_prod_le _ _ _).trans (sum_eq_zero fun i _ => ?_).le
    exact degreeOf_X_pow_of_ne _ (by simp)
  · have h := degree_wordTrace (isDegree_degreeOf none) (D := (X none : PolyZ)) (M := 1)
      (B := dotMom (gramZ 0)) (s := 1) (e := fun _ => 0) (f := fun _ => 0)
      (degreeOf_X_self _).le (fun v u => by rw [dotMom_gramZ, degreeOf_none_form15])
      (fun v => by rw [(isDegree_degreeOf none).one]) (fun v => le_rfl) _
      (countF_loopWord w (p := p))
    have h1 : ∑ i, repsOne p i * degF 1 (fun _ => 0) (fun _ => 0)
        (.prop (line 0 (orderOne i))) = 0 := sum_eq_zero fun i _ => mul_zero _
    have h2 := key w
    rw [sum_loopWord, h1] at h
    omega

/-! ### The computed polynomial -/

/-- The factors of the lines with `2 x_a` in place of `x_a`. -/
theorem powerOne_two_mul {C : Type*} [CommRing C] (w : Fin 27) {p : MassPlace}
    (hp : p ∈ onePlaces) (x : ℕ → C) : powerOne (fun k => 2 * x k) (loopWord w p) =
      2 ^ 4 * powerOne x (loopWord w p) := by
  have h : ∀ p ∈ onePlaces, ∑ i, (3 - repsOne p i) = 4 := by decide +kernel
  rw [powerOne_eq, powerOne_eq]
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, h p hp]

/-- **The bounds for the polynomial of the list of steps without inner photon.** The steps multiply
with `X_a = 2 x_a` for the lines, and they leave out one factor `X_a` for each of the three lines.
All coefficients are below `2 ^ 37`, and the degrees are at most `degOne` and `2`. -/
theorem one_bounds {S : Finset (Fin 27)} {Q : Finset MassPlace} (hQ : Q ⊆ onePlaces) {T : PolyZ}
    (h : T * ∏ i, (2 * X (some (lineVar 0 (orderOne i)))) = 2 ^ 4 * oneSum S Q) :
    (∀ m, |T.coeff m| < 2 ^ 37) ∧ (∀ m, T.coeff m ≠ 0 → ∀ j, m (some j) ≤ degOne j) ∧
      ∀ m, T.coeff m ≠ 0 → m none ≤ 2 := by
  let u : Option (Fin 14) →₀ ℕ := ∑ i, Finsupp.single (some (lineVar 0 (orderOne i))) 1
  have hu : ∏ i, (X (some (lineVar 0 (orderOne i))) : PolyZ) = monomial u 1 := by
    simp only [u, X, monomial_sum_one]
  have hj (j : Fin 14) : u (some j) = threeLoop j := by
    rw [threeLoop, Finsupp.finsetSum_apply]
    exact sum_congr rfl fun i _ => by simp [Finsupp.single_apply]
  have h1 (m) : T.coeff m = 2 * (oneSum S Q).coeff (m + u) := by
    have h0 : C (8 : ℤ) * (T * monomial u 1) = C (16 : ℤ) * oneSum S Q := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hu] at h
      rw [show (C (8 : ℤ) : PolyZ) = 2 ^ 3 by rw [map_ofNat]; norm_num,
        show (C (16 : ℤ) : PolyZ) = 2 ^ 4 by rw [map_ofNat]; norm_num, ← h]
      ring
    have h3 := congrArg (fun P : PolyZ => P.coeff (m + u)) h0
    simp only [coeff_C_mul] at h3
    rw [coeff_mul_monomial, mul_one] at h3
    omega
  have h2 (m) (hm : T.coeff m ≠ 0) : m + u ∈ (oneSum S Q).support :=
    mem_support_iff.mpr fun h3 => hm (by rw [h1, h3, mul_zero])
  refine ⟨fun m => ?_, fun m hm j => ?_, fun m hm => ?_⟩
  · have := abs_coeff_oneSum_lt S hQ (m + u)
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    linarith
  · have h3 := degreeOf_le_iff.mp (degree_oneSum S hQ j) _ (h2 m hm)
    rw [Finsupp.add_apply, hj] at h3
    omega
  · have h3 := degreeOf_le_iff.mp (degree_none_oneSum S hQ) _ (h2 m hm)
    rw [Finsupp.add_apply] at h3
    omega

end QED.FourLoop.TraceModel

end
