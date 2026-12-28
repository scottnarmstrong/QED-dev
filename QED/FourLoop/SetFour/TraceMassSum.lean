/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceMassForms

/-!
# The coefficients of the traces without inner photon for every mass of the loop

`massSum` is the sum over all words and over all places of the two insertions in the loop with
three lines, with the signs and the factors of the lines. The loop mass is a variable.

* `abs_coeff_massSum_lt`: all coefficients are below `2 ^ 36`;
* `degree_massSum`, `degree_none_massSum`: the degrees;
* `mass_bounds`: the bounds for the polynomial of the list of steps, which leaves out one factor
  for each of the three lines and has `2 x_a` in place of `x_a`.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-- The variables of the lines in the polynomials with the mass. -/
noncomputable def lineM (k : ℕ) : PolyM := X (some (some (lineVar 0 (Fin.ofNat 5 (k + 4)))))

/-- **The sum of the traces without inner photon** over all words and all places of the two
insertions, with the coefficients of the words, for every mass of the loop. -/
noncomputable def massSum : PolyM :=
  ∑ w : Fin 27, wordCoef 0 w gramM * ∑ p ∈ onePlaces, (p.sign : PolyM) *
    powerOne lineM (loopWord w p) * wordTrace (X none) (dotMom gramM) massM (loopWord w p)

/-! ### Sizes -/

/-- The size of the coefficient of a word. -/
def coefNM (w : Fin 27) : ℕ :=
  let k := photonMom 0
  (((electronWords.getD w ([], [])).2).map fun c => c.1.natAbs *
    (sizeM (dotMC k.1 k.1) ^ c.2.getD 0 0 * sizeM (dotMC k.1 k.2) ^ c.2.getD 1 0 *
      sizeM (dotMC k.2 k.2) ^ c.2.getD 2 0 * sizeM (dotMC k.1 ext) ^ c.2.getD 3 0 *
        sizeM (dotMC k.2 ext) ^ c.2.getD 4 0)).sum

theorem coefSum_wordCoefM (w : Fin 27) : coefSum (wordCoef 0 w gramM) ≤ coefNM w := by
  have hs := isSize_coefSum (σ := Option (Option (Fin 14)))
  have hd (v u : Mom) : coefSum (dotOf gramM v u) ≤ sizeM (dotMC v u) := by
    rw [dotOf_gramM]
    exact coefSum_formM_le _
  unfold wordCoef coefNM
  induction (electronWords.getD w ([], [])).2 with
  | nil => simp [hs.zero]
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    refine (hs.add _ _).trans (add_le_add ?_ ih)
    push_cast
    refine hs.mul_le ?_ (hs.mul_le (hs.mul_le (hs.mul_le (hs.mul_le (hs.pow_le (hd _ _) _)
      (hs.pow_le (hd _ _) _)) (hs.pow_le (hd _ _) _)) (hs.pow_le (hd _ _) _))
        (hs.pow_le (hd _ _) _))
    rw [coefSum_intCast, Nat.cast_natAbs, Int.cast_abs]

theorem coefSum_powerM (s : List (Factor Mom)) : coefSum (powerOne lineM s) ≤ 1 := by
  have hs := isSize_coefSum (σ := Option (Option (Fin 14)))
  unfold powerOne
  refine prod_induction _ (fun P => coefSum P ≤ 1) (fun a b ha hb => ?_) hs.one fun i _ => ?_
  · exact (hs.mul_le ha hb).trans_eq (one_mul 1)
  · exact (hs.pow_le (coefSum_X _).le _).trans_eq (one_pow _)

theorem coefSum_traceM (w : Fin 27) (p : MassPlace) :
    coefSum (wordTrace (X none) (dotMom gramM) massM (loopWord w p)) ≤
      3780 * (((∏ i, sizeN 0 (.prop (line 0 (orderOne i))) ^ repsOne p i) *
        ∏ i : Fin 5, sizeN 0 (.site (wordLetter 0 w i)) : ℕ) : ℝ) / 1000 ^ 10 := by
  have hs := isSize_coefSum (σ := Option (Option (Fin 14)))
  have h := size_wordTrace hs (ρ := 1) (r := fun v => (weightN 0 v : ℝ) / 1000)
    (p := fun v => 1 + (weightN 0 v : ℝ) / 1000) (D := X none) (m := massM) (B := dotMom gramM)
    le_rfl (by rw [coefSum_X, one_pow]) (fun v u => by
      rw [dotMom_gramM]
      refine (coefSum_formM_le _).trans ?_
      have h1 : (1000000 * sizeM (dotMC v u) : ℝ) ≤ weightN 0 v * weightN 0 u := by
        exact_mod_cast sizeM_le_weight v u
      rw [div_mul_div_comm, le_div_iff₀ (by norm_num)]
      linarith) (fun v => by positivity) (fun v => add_le_add_left (coefSum_X _).le _) _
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
theorem abs_coeff_massSum_lt (m : Option (Option (Fin 14)) →₀ ℕ) :
    |massSum.coeff m| < 2 ^ 36 := by
  have hs := isSize_coefSum (σ := Option (Option (Fin 14)))
  let a (p : MassPlace) : ℕ := ∏ i, sizeN 0 (.prop (line 0 (orderOne i))) ^ repsOne p i
  let b (w : Fin 27) : ℕ := ∏ i : Fin 5, sizeN 0 (.site (wordLetter 0 w i))
  have key : 3780 * ((∑ w, coefNM w * b w) * ∑ p ∈ onePlaces, a p) < 2 ^ 36 * 1000 ^ 10 := by
    decide +kernel
  have h1 : coefSum massSum ≤ ∑ w : Fin 27, (coefNM w : ℝ) * ∑ p ∈ onePlaces,
      3780 * ((a p * b w : ℕ) : ℝ) / 1000 ^ 10 := by
    refine (hs.sum _ _).trans (sum_le_sum fun w _ => hs.mul_le (coefSum_wordCoefM w) ?_)
    refine (hs.sum _ _).trans (sum_le_sum fun p _ => ?_)
    refine (hs.mul_le (hs.mul_le (a := 1) ?_ (coefSum_powerM _)) (coefSum_traceM w p)).trans_eq
      (by ring)
    rw [coefSum_intCast, MassPlace.sign]
    split_ifs <;> simp
  have h2 : (∑ w : Fin 27, (coefNM w : ℝ) * ∑ p ∈ onePlaces,
      3780 * ((a p * b w : ℕ) : ℝ) / 1000 ^ 10) =
      ((3780 * ((∑ w, coefNM w * b w) * ∑ p ∈ onePlaces, a p) : ℕ) : ℝ) / 1000 ^ 10 := by
    push_cast
    rw [sum_mul, mul_sum, sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum, mul_sum, mul_sum, sum_div]
    exact sum_congr rfl fun p _ => by ring
  have h3 : (((3780 * ((∑ w, coefNM w * b w) * ∑ p ∈ onePlaces, a p) : ℕ) : ℝ) / 1000 ^ 10) <
      2 ^ 36 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast key
  have h4 := (abs_coeff_le massSum m).trans_lt ((h1.trans_eq h2).trans_lt h3)
  exact_mod_cast h4

/-! ### Degrees -/

/-- The degree of the coefficient of a word. -/
def degCoefM (e : (Fin 16 → ℤ) → ℕ) (w : Fin 27) : ℕ :=
  let k := photonMom 0
  ((electronWords.getD w ([], [])).2).foldr (fun c n => max
    (c.2.getD 0 0 * e (dotMC k.1 k.1) + c.2.getD 1 0 * e (dotMC k.1 k.2) +
      c.2.getD 2 0 * e (dotMC k.2 k.2) + c.2.getD 3 0 * e (dotMC k.1 ext) +
        c.2.getD 4 0 * e (dotMC k.2 ext)) n) 0

theorem degree_wordCoefM {i : Option (Option (Fin 14))} {e : (Fin 16 → ℤ) → ℕ}
    (h : ∀ c, degreeOf i (formM c) ≤ e c) (w : Fin 27) :
    degreeOf i (wordCoef 0 w gramM) ≤ degCoefM e w := by
  have hd (v u : Mom) (n : ℕ) :
      degreeOf i (dotOf gramM v u ^ n) ≤ n * e (dotMC v u) := by
    rw [dotOf_gramM]
    exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (h _))
  have hm {P Q : PolyM} {a b : ℕ} (hP : degreeOf i P ≤ a) (hQ : degreeOf i Q ≤ b) :
      degreeOf i (P * Q) ≤ a + b := (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hP hQ)
  unfold wordCoef degCoefM
  induction (electronWords.getD w ([], [])).2 with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons] at ih ⊢
    refine (degreeOf_add_le _ _ _).trans (max_le_max ?_ ih)
    refine (hm (degreeOf_intCast i c.1).le (hm (hm (hm (hm (hd _ _ _) (hd _ _ _)) (hd _ _ _))
      (hd _ _ _)) (hd _ _ _))).trans_eq (zero_add _)

theorem degree_massSum_le {i : Option (Option (Fin 14))} {n : ℕ} (a : Fin 27 → ℕ)
    (b : MassPlace → ℕ) (c : Fin 27 → MassPlace → ℕ)
    (h1 : ∀ w, degreeOf i (wordCoef 0 w gramM) ≤ a w)
    (h2 : ∀ w p, degreeOf i (powerOne lineM (loopWord w p)) ≤ b p)
    (h3 : ∀ w p, degreeOf i (wordTrace (X none) (dotMom gramM) massM (loopWord w p)) ≤ c w p)
    (h : ∀ w, ∀ p ∈ onePlaces, a w + (b p + c w p) ≤ n) : degreeOf i massSum ≤ n := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun w _ => ?_)
  rw [mul_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun p hp => ?_)
  refine le_trans ?_ (h w p hp)
  refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (h1 w) ?_)
  refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ?_ (h3 w p))
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_intCast, zero_add]
  exact h2 w p

theorem lineM_order (i : Fin 3) :
    lineM (orderOne i + 1) = X (some (some (lineVar 0 (orderOne i)))) := by
  have h : ∀ i : Fin 5, Fin.ofNat 5 (i.val + 1 + 4) = i := by decide
  rw [lineM, h]

/-- Twice the weight of any momentum. The square of the first momentum of the loop contains the
square of the mass. -/
def degVM (j : Option (Fin 14)) (v : Mom) : ℕ :=
  look 0 (j.elim (fun i => if momList 0 i 3 = 0 then 0 else 2) (degW 0)) 4 v

theorem degM_le (j : Option (Fin 14)) (v w : Mom) :
    2 * degM j (dotMC v w) ≤ degVM j v + degVM j w := by
  have h1 : ∀ j a b, 2 * degM j (dotMC (momList 0 a) (momList 0 b)) ≤
      j.elim (fun i => if momList 0 i 3 = 0 then 0 else 2) (degW 0) a +
        j.elim (fun i => if momList 0 i 3 = 0 then 0 else 2) (degW 0) b := by decide +kernel
  have h2 : degM j (dotMC v w) ≤ 2 := by
    rcases j with _ | j <;> simp only [degM, Option.elim_none, Option.elim_some] <;> split_ifs <;>
      omega
  unfold degVM
  rcases look_cases 0 v with ⟨a, ha, hv⟩ | hv <;> rcases look_cases 0 w with ⟨b, hb, hw⟩ | hw <;>
    rw [hv, hw]
  · rw [← ha, ← hb]
    exact h1 j a b
  all_goals omega

/-- Twice the weight of a propagator. -/
def degPM (j : Option (Fin 14)) (v : Mom) : ℕ := max (degVM j v) (j.elim 2 fun _ => 0)

/-- The bounds of the degrees of the polynomial of the list of steps, in the mass and in the
fourteen variables. -/
def degMass (j : Option (Fin 14)) : ℕ := j.elim 7 degOne

/-- `1` for the variables of the three lines, `0` for the others. -/
def threeM (j : Option (Fin 14)) : ℕ := ∑ i, if some (lineVar 0 (orderOne i)) = j then 1 else 0

/-- **The degree in the mass and in each of the fourteen variables.** -/
theorem degree_massSum (j : Option (Fin 14)) :
    degreeOf (some j) massSum ≤ degMass j + threeM j := by
  let s (j : Option (Fin 14)) (w : Fin 27) : ℕ :=
    ∑ i : Fin 5, degF 0 (degVM j) (degPM j) (.site (wordLetter 0 w i))
  let l (j : Option (Fin 14)) (p : MassPlace) : ℕ :=
    ∑ i, repsOne p i * degF 0 (degVM j) (degPM j) (.prop (line 0 (orderOne i)))
  let e (j : Option (Fin 14)) (p : MassPlace) : ℕ :=
    ∑ i, if some (lineVar 0 (orderOne i)) = j then 3 - repsOne p i else 0
  let A (j : Option (Fin 14)) : ℕ := univ.sup fun w : Fin 27 => 2 * degCoefM (degM j) w + s j w
  let B (j : Option (Fin 14)) : ℕ := onePlaces.sup fun p => 2 * e j p + l j p
  have key : ∀ j, A j + B j ≤ 2 * (degMass j + threeM j) + 1 := by decide +kernel
  have hA (w : Fin 27) : 2 * degCoefM (degM j) w + s j w ≤ A j :=
    le_sup (f := fun w => 2 * degCoefM (degM j) w + s j w) (mem_univ w)
  have hB (p : MassPlace) (hp : p ∈ onePlaces) : 2 * e j p + l j p ≤ B j :=
    le_sup (f := fun p => 2 * e j p + l j p) hp
  refine degree_massSum_le (degCoefM (degM j)) (e j) (fun w p => (l j p + s j w) / 2)
    (fun w => degree_wordCoefM (degreeOf_formM_le j) w) (fun w p => ?_)
    (fun w p => ?_) (fun w p hp => ?_)
  · rw [powerOne_eq]
    refine (degreeOf_prod_le _ _ _).trans (sum_le_sum fun i _ => ?_)
    rw [lineM_order]
    split_ifs with h1
    · rw [h1, degreeOf_X_self_pow]
    · rw [degreeOf_X_pow_of_ne _ fun h2 => h1 (Option.some.inj h2).symm]
  · have h := degree_wordTrace (isDegree_degreeOf (some j)) (D := (X none : PolyM)) (M := massM)
      (B := dotMom gramM) (s := 0) (e := degVM j) (f := degPM j)
      (degreeOf_X_of_ne (by simp)).le (fun v u => by
        rw [dotMom_gramM]
        exact (Nat.mul_le_mul_left 2 (degreeOf_formM_le j _)).trans (degM_le j v u))
      (fun v => by
        refine le_trans ?_ (le_max_right _ _)
        rcases j with _ | j
        · rw [massM, degreeOf_X_self]
          exact le_rfl
        · rw [massM, degreeOf_X_of_ne (by simp)]
          exact le_rfl) (fun v => le_max_left _ _)
      _ (countF_loopWord w (p := p))
    rw [sum_loopWord] at h
    change _ ≤ l j p + s j w at h
    omega
  · have h1 := hA w
    have h2 := hB p hp
    have h3 := key j
    omega

/-- **The degree in the dimension.** -/
theorem degree_none_massSum : degreeOf none massSum ≤ 2 := by
  have key : ∀ w, ∑ i : Fin 5,
      degF 1 (fun _ => 0) (fun _ => 0) (.site (wordLetter 0 w i)) ≤ 4 := by decide +kernel
  refine degree_massSum_le (fun _ => 0) (fun _ => 0) (fun _ _ => 2) (fun w => ?_) (fun w p => ?_)
    (fun w p => ?_) (fun w p _ => le_rfl)
  · refine (degree_wordCoefM (e := fun _ => 0) (fun c => (degreeOf_none_formM c).le) w).trans ?_
    simp only [degCoefM, mul_zero, add_zero]
    induction (electronWords.getD w ([], [])).2 with
    | nil => exact le_rfl
    | cons c l ih => exact max_le le_rfl ih
  · rw [powerOne_eq]
    refine (degreeOf_prod_le _ _ _).trans (sum_eq_zero fun i _ => ?_).le
    exact degreeOf_X_pow_of_ne _ (by simp)
  · have h := degree_wordTrace (isDegree_degreeOf none) (D := (X none : PolyM)) (M := massM)
      (B := dotMom gramM) (s := 1) (e := fun _ => 0) (f := fun _ => 0)
      (degreeOf_X_self _).le (fun v u => by rw [dotMom_gramM, degreeOf_none_formM])
      (fun v => by rw [massM, degreeOf_X_of_ne (by simp)]) (fun v => le_rfl) _
      (countF_loopWord w (p := p))
    have h1 : ∑ i, repsOne p i * degF 1 (fun _ => 0) (fun _ => 0)
        (.prop (line 0 (orderOne i))) = 0 := sum_eq_zero fun i _ => mul_zero _
    have h2 := key w
    rw [sum_loopWord, h1] at h
    omega

/-! ### The computed polynomial -/

/-- **The bounds for the polynomial of the list of steps without inner photon.** The steps multiply
with `X_a = 2 x_a` for the lines, and they leave out one factor `X_a` for each of the three lines.
All coefficients are below `2 ^ 37`, and the degrees are at most `degMass` and `2`. -/
theorem mass_bounds {T : PolyM}
    (h : T * ∏ i, (2 * X (some (some (lineVar 0 (orderOne i))))) = 2 ^ 4 * massSum) :
    (∀ m, |T.coeff m| < 2 ^ 37) ∧ (∀ m, T.coeff m ≠ 0 → ∀ j, m (some j) ≤ degMass j) ∧
      ∀ m, T.coeff m ≠ 0 → m none ≤ 2 := by
  let u : Option (Option (Fin 14)) →₀ ℕ :=
    ∑ i, Finsupp.single (some (some (lineVar 0 (orderOne i)))) 1
  have hu : ∏ i, (X (some (some (lineVar 0 (orderOne i)))) : PolyM) = monomial u 1 := by
    simp only [u, X, monomial_sum_one]
  have hj (j : Option (Fin 14)) : u (some j) = threeM j := by
    rw [threeM, Finsupp.finsetSum_apply]
    exact sum_congr rfl fun i _ => by simp [Finsupp.single_apply]
  have h1 (m) : T.coeff m = 2 * massSum.coeff (m + u) := by
    have h0 : C (8 : ℤ) * (T * monomial u 1) = C (16 : ℤ) * massSum := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hu] at h
      rw [show (C (8 : ℤ) : PolyM) = 2 ^ 3 by rw [map_ofNat]; norm_num,
        show (C (16 : ℤ) : PolyM) = 2 ^ 4 by rw [map_ofNat]; norm_num, ← h]
      ring
    have h3 := congrArg (fun P : PolyM => P.coeff (m + u)) h0
    simp only [coeff_C_mul] at h3
    rw [coeff_mul_monomial, mul_one] at h3
    omega
  have h2 (m) (hm : T.coeff m ≠ 0) : m + u ∈ massSum.support :=
    mem_support_iff.mpr fun h3 => hm (by rw [h1, h3, mul_zero])
  refine ⟨fun m => ?_, fun m hm j => ?_, fun m hm => ?_⟩
  · have := abs_coeff_massSum_lt (m + u)
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    linarith
  · have h3 := degreeOf_le_iff.mp (degree_massSum j) _ (h2 m hm)
    rw [Finsupp.add_apply, hj] at h3
    omega
  · have h3 := degreeOf_le_iff.mp degree_none_massSum _ (h2 m hm)
    rw [Finsupp.add_apply] at h3
    omega

end QED.FourLoop.TraceModel

end
