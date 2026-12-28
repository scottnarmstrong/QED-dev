/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceForms

/-!
# The coefficients of the traces of group IV(b)

`traceSum E S Q` is the sum over the words `w` in `S` of the coefficient of `w` times the sum over
the places in `Q` of the inner photon and of the two insertions, with the signs and the
factors of the lines.

* `prod_bareWord`: a product over the factors of a closed loop splits into a part that depends on
  the place and a part that depends on the word;
* `abs_coeff_traceSum_lt`: **all coefficients of the sum are below `2 ^ 50`**.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-! ### The factors of a word -/

/-- The numbers of the momenta of the five lines in the order of reading. -/
def order (vert : Bool) : Fin 5 → Fin 5 := if vert then ![0, 1, 2, 3, 4] else ![0, 1, 0, 3, 4]

/-- The number of propagators at the line `i`. -/
def reps (p : Place) (i : Fin 5) : ℕ := 1 + (decide (i = p.fst)).toNat + (decide (i = p.snd)).toNat

/-- The product over the propagators. -/
def propProd (E : Fin 3) (g : Factor Mom → ℕ) (p : Place) : ℕ :=
  ∏ i, g (.prop (line E (order p.vert i))) ^ reps p i

/-- The product over the letters. -/
def siteProd (E : Fin 3) (g : Factor Mom → ℕ) (w : Fin 27) : ℕ :=
  g (.site (.idx 3)) ^ 2 * ∏ i : Fin 5, g (.site (wordLetter E w i.val))

theorem prod_segment (g : Factor Mom → ℕ) (v : Mom) (x y : Letter Mom) (b c : Bool) :
    ((LoopB.Link.segment v x y b c).map g).prod =
      g (.prop v) ^ (1 + b.toNat + c.toNat) * g (.site x) ^ b.toNat * g (.site y) ^ c.toNat := by
  cases b <;> cases c <;> simp [LoopB.Link.segment] <;> ring

theorem sum_toNat : ∀ j : Fin 5,
    (decide ((0 : Fin 5) = j)).toNat + (decide ((1 : Fin 5) = j)).toNat
      + (decide ((2 : Fin 5) = j)).toNat + (decide ((3 : Fin 5) = j)).toNat
      + (decide ((4 : Fin 5) = j)).toNat = 1 := by decide

/-- **The product over the factors of a closed loop.** -/
theorem prod_bareWord (E : Fin 3) (w : Fin 27) (p : Place) (g : Factor Mom → ℕ) :
    ((bareWord E w p).map g).prod = propProd E g p * siteProd E g w := by
  have ho : g (.site (outerLetter E w 0)) * g (.site (outerLetter E w 1)) *
      g (.site (outerLetter E w 2)) = g (.site (wordLetter E w 0)) *
        g (.site (wordLetter E w 1)) * g (.site (wordLetter E w 2)) := by
    fin_cases E <;> simp only [outerLetter] <;> simp <;> ring
  have hp : g (.site (p.pair E w).1) * g (.site (p.pair E w).2) =
      g (.site (wordLetter E w 3)) * g (.site (wordLetter E w 4)) := by
    rw [Place.pair]
    split_ifs
    · exact mul_comm _ _
    · rfl
  have h1 := sum_toNat p.fst
  have h2 := sum_toNat p.snd
  have key : ((bareWord E w p).map g).prod = propProd E g p * g (.site (.idx 3)) ^ 2 *
      (g (.site (outerLetter E w 0)) * g (.site (outerLetter E w 1)) *
        g (.site (outerLetter E w 2))) *
      (g (.site (p.pair E w).1) ^ ((decide ((0 : Fin 5) = p.fst)).toNat +
        (decide ((1 : Fin 5) = p.fst)).toNat + (decide ((2 : Fin 5) = p.fst)).toNat +
          (decide ((3 : Fin 5) = p.fst)).toNat + (decide ((4 : Fin 5) = p.fst)).toNat) *
        g (.site (p.pair E w).2) ^ ((decide ((0 : Fin 5) = p.snd)).toNat +
        (decide ((1 : Fin 5) = p.snd)).toNat + (decide ((2 : Fin 5) = p.snd)).toNat +
          (decide ((3 : Fin 5) = p.snd)).toNat + (decide ((4 : Fin 5) = p.snd)).toNat)) := by
    rcases hv : p.vert with _ | _
    · simp only [bareWord, Place.around, Place.inside, Place.after, Place.seg, hv, propProd, order,
        Bool.false_eq_true, ite_false, List.map_append, List.map_cons, List.prod_append,
        List.prod_cons, List.map_nil, List.prod_nil, prod_segment, Fin.prod_univ_five, reps,
        Matrix.cons_val]
      ring
    · simp only [bareWord, Place.around, Place.inside, Place.after, Place.seg, hv, propProd, order,
        ite_true, List.map_append, List.map_cons, List.prod_append,
        List.prod_cons, List.map_nil, List.prod_nil, prod_segment, Fin.prod_univ_five, reps,
        Matrix.cons_val]
      ring
  rw [key, h1, h2, pow_one, pow_one, ho, hp, siteProd, Fin.prod_univ_five]
  change _ = _ * (_ * (g (.site (wordLetter E w 0)) * g (.site (wordLetter E w 1)) *
    g (.site (wordLetter E w 2)) * g (.site (wordLetter E w 3)) * g (.site (wordLetter E w 4))))
  ring

/-- The same for a sum. -/
def propSum (E : Fin 3) (g : Factor Mom → ℕ) (p : Place) : ℕ :=
  ∑ i, reps p i * g (.prop (line E (order p.vert i)))

/-- The sum over the letters. -/
def siteSum (E : Fin 3) (g : Factor Mom → ℕ) (w : Fin 27) : ℕ :=
  2 * g (.site (.idx 3)) + ∑ i : Fin 5, g (.site (wordLetter E w i.val))

/-- **The sum over the factors of a closed loop.** -/
theorem sum_bareWord (E : Fin 3) (w : Fin 27) (p : Place) (g : Factor Mom → ℕ) :
    ((bareWord E w p).map g).sum = propSum E g p + siteSum E g w := by
  have h (l : List (Factor Mom)) : (l.map fun z => 2 ^ g z).prod = 2 ^ (l.map g).sum := by
    induction l with
    | nil => rfl
    | cons z l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add]
  have h1 := prod_bareWord E w p fun z => 2 ^ g z
  rw [h] at h1
  refine Nat.pow_right_injective le_rfl (h1.trans ?_)
  simp only [propProd, siteProd, propSum, siteSum, pow_add, ← prod_pow_eq_pow_sum, ← pow_mul,
    mul_comm]

theorem length_bareWord (E : Fin 3) (w : Fin 27) (p : Place) : (bareWord E w p).length = 14 := by
  have h := sum_bareWord E w p fun _ => 1
  have h1 := sum_toNat p.fst
  have h2 := sum_toNat p.snd
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h
  rw [h]
  simp only [propSum, siteSum, reps, Fin.sum_univ_five]
  omega

/-- Every index occurs twice or not at all. -/
theorem countF_bareWord (E : Fin 3) (w : Fin 27) (p : Place) (q : ℕ) :
    countF q (bareWord E w p) = 0 ∨ countF q (bareWord E w p) = 2 := by
  let g (q : ℕ) (z : Factor Mom) : ℕ := match z with
    | .site (.idx r) => if r = q then 1 else 0
    | _ => 0
  have h (l : List (Factor Mom)) : countF q l = (l.map (g q)).sum := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.map_cons, List.sum_cons, ← ih, countF, List.countP_cons, ← countF, add_comm]
      rcases z with (v | r) | v
      · rfl
      · simp [g]
      · rfl
  have hp : propSum E (g q) p = 0 := sum_eq_zero fun i _ => mul_zero _
  rw [h, sum_bareWord, hp, zero_add]
  by_cases hq : q < 4
  · have : ∀ q < 4, ∀ E w, siteSum E (g q) w = 0 ∨ siteSum E (g q) w = 2 := by decide +kernel
    exact this q hq E w
  · left
    have h4 : ∀ (E : Fin 3) (w : Fin 27) (i : Fin 5), (match wordLetter E w i.val with
      | .idx r => decide (r < 4) | .vec _ => true) = true := by decide +kernel
    rw [siteSum, sum_eq_zero fun i _ => ?_]
    · simp only [g]
      rw [ite_eq_right (by omega), mul_zero, zero_add]
    · have h5 := h4 E w i
      rcases h6 : wordLetter E w i.val with v | r
      · rfl
      · rw [h6] at h5
        simp only [decide_eq_true_eq] at h5
        simp only [g]
        rw [ite_eq_right (by omega)]

/-! ### The sum -/

/-- The variables of the lines `1` to `5` of the closed loop. -/
def lineVar (E : Fin 3) : Fin 5 → Fin 14 :=
  ![![6, 7, 8, 9, 10], ![7, 8, 9, 10, 6], ![9, 8, 7, 6, 10]] E

theorem lineVar_val : ∀ E i, (lineVar E i).val = lineNo E i := by decide

/-- The factors of the lines: the line number `i + 1` has the variable of the line `i`. -/
noncomputable def lineX (E : Fin 3) (k : ℕ) : PolyZ := X (some (lineVar E (Fin.ofNat 5 (k + 4))))

/-- **The sum of the traces** over the words in `S` and the places in `Q`, with the coefficients of
the words. -/
noncomputable def traceSum (E : Fin 3) (S : Finset (Fin 27)) (Q : Finset Place) : PolyZ :=
  ∑ w ∈ S, wordCoef E w (gramZ E) * ∑ p ∈ Q, (p.sign : PolyZ) *
    power E (lineX E) (bareWord E w p) * wordTrace (X none) (dotMom (gramZ E)) 1 (bareWord E w p)

/-! ### Weights of the momenta -/

/-- The momenta that occur: the five lines, the two photons and the external momentum. -/
def momList (E : Fin 3) : Fin 8 → Mom := ![line E 0, line E 1, line E 2, line E 3, line E 4,
  (photonMom E).1, (photonMom E).2, ext]

/-- The entry of a table for a momentum of the list, and `d` for all others. -/
def look (E : Fin 3) (t : Fin 8 → ℕ) (d : ℕ) (v : Mom) : ℕ :=
  ((List.finRange 8).find? fun i => decide (momList E i = v)).elim d t

theorem look_cases (E : Fin 3) (v : Mom) :
    (∃ i, momList E i = v ∧ ∀ t d, look E t d v = t i) ∨ ∀ t d, look E t d v = d := by
  rcases h : (List.finRange 8).find? fun i => decide (momList E i = v) with _ | i
  · exact .inr fun t d => by rw [look, h]; rfl
  · exact .inl ⟨i, by simpa using List.find?_some h, fun t d => by rw [look, h]; rfl⟩

/-- A thousand times the weights of the momenta. -/
def weightT (E : Fin 3) : Fin 8 → ℕ :=
  ![![1733, 2310, 3080, 2310, 2599, 1733, 1733, 1300],
    ![1838, 2450, 3266, 2179, 2451, 1838, 2860, 1634],
    ![2241, 2987, 2241, 1787, 2680, 1787, 1681, 1340]] E

/-- A thousand times the weight of any momentum. -/
def weightN (E : Fin 3) (v : Mom) : ℕ := look E (weightT E) (27000 * ∑ a, (v a).natAbs) v

/-- **The size of a scalar product is at most the product of the weights.** -/
theorem sizeC_le_weight (E : Fin 3) (v w : Mom) :
    1000000 * sizeC (dotC E v w) ≤ weightN E v * weightN E w := by
  have h1 : ∀ E i j, 1000000 * sizeC (dotC E (momList E i) (momList E j)) ≤
      weightT E i * weightT E j := by decide +kernel
  have h2 : ∀ E i, 300 * ∑ a, (momList E i a).natAbs ≤ weightT E i := by decide +kernel
  have h3 := sizeC_dotC_le E v w
  have key (a b t : ℕ) (h : 300 * b ≤ t) : 1000000 * (8 * (a * b)) ≤ 27000 * a * t := by
    nlinarith [Nat.mul_le_mul_left (27000 * a) h, Nat.zero_le (a * b)]
  unfold weightN
  rcases look_cases E v with ⟨i, hi, hv⟩ | hv <;> rcases look_cases E w with ⟨j, hj, hw⟩ | hw <;>
    rw [hv, hw]
  · rw [← hi, ← hj]
    exact h1 E i j
  · refine (Nat.mul_le_mul_left _ h3).trans ?_
    rw [mul_comm (∑ a, (v a).natAbs), mul_comm (weightT E i)]
    exact key _ _ _ (hi ▸ h2 E i)
  · refine (Nat.mul_le_mul_left _ h3).trans ?_
    exact key _ _ _ (hj ▸ h2 E j)
  · refine (Nat.mul_le_mul_left _ h3).trans (key _ _ _ ?_)
    exact Nat.mul_le_mul_right _ (by norm_num)

/-- A thousand times the size of a factor. -/
def sizeN (E : Fin 3) : Factor Mom → ℕ
  | .site (.vec v) => weightN E v
  | .site (.idx _) => 1000
  | .prop v => 1000 + weightN E v

/-- The size of the coefficient of a word. -/
def coefN (E : Fin 3) (w : Fin 27) : ℕ :=
  let k := photonMom E
  (((electronWords.getD w ([], [])).2).map fun c => c.1.natAbs *
    (sizeC (dotC E k.1 k.1) ^ c.2.getD 0 0 * sizeC (dotC E k.1 k.2) ^ c.2.getD 1 0 *
      sizeC (dotC E k.2 k.2) ^ c.2.getD 2 0 * sizeC (dotC E k.1 ext) ^ c.2.getD 3 0 *
        sizeC (dotC E k.2 ext) ^ c.2.getD 4 0)).sum

theorem _root_.QED.DimReg.FormalTrace.IsSize.pow_le {R : Type*} [CommRing R] {N : R → ℝ}
    (h : IsSize N) {x : R} {a : ℝ} (hx : N x ≤ a) (n : ℕ) : N (x ^ n) ≤ a ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (h.mul _ _).trans (mul_le_mul ih hx (h.nonneg _) ((h.nonneg _).trans ih))

theorem _root_.QED.DimReg.FormalTrace.IsSize.mul_le {R : Type*} [CommRing R] {N : R → ℝ}
    (h : IsSize N) {x y : R} {a b : ℝ} (hx : N x ≤ a) (hy : N y ≤ b) : N (x * y) ≤ a * b :=
  (h.mul _ _).trans (mul_le_mul hx hy (h.nonneg _) ((h.nonneg _).trans hx))

theorem coefSum_wordCoef (E : Fin 3) (w : Fin 27) :
    coefSum (wordCoef E w (gramZ E)) ≤ coefN E w := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  have hd (v u : Mom) : coefSum (dotOf (gramZ E) v u) ≤ sizeC (dotC E v u) := by
    rw [dotOf_gramZ]
    exact coefSum_form15_le _
  unfold wordCoef coefN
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

theorem coefSum_power (E : Fin 3) (s : List (Factor Mom)) : coefSum (power E (lineX E) s) ≤ 1 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  unfold power
  refine prod_induction _ (fun P => coefSum P ≤ 1) (fun a b ha hb => ?_) hs.one fun i _ => ?_
  · exact (hs.mul_le ha hb).trans_eq (one_mul 1)
  · exact (hs.pow_le (coefSum_X _).le _).trans_eq (one_pow _)

theorem coefSum_trace (E : Fin 3) (w : Fin 27) (p : Place) :
    coefSum (wordTrace (X none) (dotMom (gramZ E)) 1 (bareWord E w p)) ≤
      540540 * ((propProd E (sizeN E) p * siteProd E (sizeN E) w : ℕ) : ℝ) / 1000 ^ 14 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  have h := size_wordTrace hs (ρ := 1) (r := fun v => (weightN E v : ℝ) / 1000)
    (p := fun v => 1 + (weightN E v : ℝ) / 1000) (D := X none) (m := 1) (B := dotMom (gramZ E))
    le_rfl (by rw [coefSum_X, one_pow]) (fun v u => by
      rw [dotMom_gramZ]
      refine (coefSum_form15_le _).trans ?_
      have h1 : (1000000 * sizeC (dotC E v u) : ℝ) ≤ weightN E v * weightN E u := by
        exact_mod_cast sizeC_le_weight E v u
      rw [div_mul_div_comm, le_div_iff₀ (by norm_num)]
      linarith) (fun v => by positivity) (fun v => add_le_add_left hs.one _) _
    (countF_bareWord E w p)
  have h2 (l : List (Factor Mom)) : (l.map (sizeP 1 (fun v => (weightN E v : ℝ) / 1000)
      fun v => 1 + (weightN E v : ℝ) / 1000)).prod =
        (((l.map (sizeN E)).prod : ℕ) : ℝ) / 1000 ^ l.length := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have h3 : sizeP 1 (fun v => (weightN E v : ℝ) / 1000)
          (fun v => 1 + (weightN E v : ℝ) / 1000) z = (sizeN E z : ℝ) / 1000 := by
        rcases z with (v | q) | v
        · rfl
        · simp [sizeP, sizeL, sizeN]
        · simp only [sizeP, sizeN]
          push_cast
          ring
      rw [List.map_cons, List.prod_cons, ih, h3, List.map_cons, List.prod_cons, List.length_cons,
        pow_succ', div_mul_div_comm, Nat.cast_mul]
  rw [h2, length_bareWord, prod_bareWord, show Nat.doubleFactorial (14 - 1) = 135135 by
    decide +kernel] at h
  refine h.trans_eq ?_
  push_cast
  ring

/-- **All coefficients of the sum of the traces are below `2 ^ 50`.** -/
theorem abs_coeff_traceSum_lt (E : Fin 3) (S : Finset (Fin 27)) {Q : Finset Place}
    (hQ : Q ⊆ places) (m : Option (Fin 14) →₀ ℕ) : |(traceSum E S Q).coeff m| < 2 ^ 50 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  have key : ∀ E : Fin 3, 540540 * ((∑ w, coefN E w * siteProd E (sizeN E) w) *
      ∑ p ∈ places, propProd E (sizeN E) p) < 2 ^ 50 * 1000 ^ 14 := by decide +kernel
  have h1 : coefSum (traceSum E S Q) ≤ ∑ w ∈ S, (coefN E w : ℝ) * ∑ p ∈ places,
      540540 * ((propProd E (sizeN E) p * siteProd E (sizeN E) w : ℕ) : ℝ) / 1000 ^ 14 := by
    refine (hs.sum _ _).trans (sum_le_sum fun w _ => hs.mul_le (coefSum_wordCoef E w) ?_)
    refine (hs.sum _ _).trans ((sum_le_sum fun p _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hQ fun p _ _ => by positivity))
    refine (hs.mul_le (hs.mul_le (a := 1) ?_ (coefSum_power E _)) (coefSum_trace E w p)).trans_eq
      (by ring)
    rw [coefSum_intCast, Place.sign]
    split_ifs <;> simp
  have h2 : (∑ w ∈ S, (coefN E w : ℝ) * ∑ p ∈ places,
      540540 * ((propProd E (sizeN E) p * siteProd E (sizeN E) w : ℕ) : ℝ) / 1000 ^ 14) ≤
      ((540540 * ((∑ w, coefN E w * siteProd E (sizeN E) w) *
        ∑ p ∈ places, propProd E (sizeN E) p) : ℕ) : ℝ) / 1000 ^ 14 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun w _ _ => by positivity).trans_eq ?_
    push_cast
    rw [sum_mul, mul_sum, sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum, mul_sum, mul_sum, sum_div]
    exact sum_congr rfl fun p _ => by ring
  have h3 : (((540540 * ((∑ w, coefN E w * siteProd E (sizeN E) w) *
      ∑ p ∈ places, propProd E (sizeN E) p) : ℕ) : ℝ) / 1000 ^ 14) < 2 ^ 50 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast key E
  have h4 := (abs_coeff_le (traceSum E S Q) m).trans_lt ((h1.trans h2).trans_lt h3)
  exact_mod_cast h4

end QED.FourLoop.TraceModel

end
