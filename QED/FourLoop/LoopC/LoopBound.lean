/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopSum
public import QED.FourLoop.SetFour.TraceSumBound

/-!
# Group IV(c): the bounds for the eight traces

* `mom9`, `lineN`: the nine momenta of the closed loop and of the open lines, and the lines as
  words in their numbers;
* `abs_coeff_placeSum_lt`: **all coefficients of the sum over the words are below `2 ^ 45`**;
* `degree_placeSum`: **the degrees of the sum** in the dimension and in the fourteen variables;
* `computed_bounds`: hence the bounds for the polynomial `T` of the computation: coefficients below
  `2 ^ 46`, degrees at most `5` in the line `8`, `3` in the line `10`, `3` in the dimension and `15`
  in the other variables.

The coefficients and the degrees are those that hold without any cancellation.
-/

@[expose] public section

open Finset MvPolynomial
open scoped Nat
open QED.DimReg QED.DimReg.FormalTrace
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Table QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopC

/-! ### The words in the numbers of the momenta -/

/-- The momenta that occur in the traces. -/
def mom9 : Fin 9 → Mom := ![ext, ext + k₁, ext + k₃, ext + rF, ext + (k₁ + rF), ext + (k₃ + rF),
  lF, lF + k₁, lF + k₃]

/-- The open lines, with the numbers of the momenta. -/
def lineN (k : Fin 8) : List (Factor (Fin 9)) :=
  let i (q : ℕ) : Factor (Fin 9) := .site (.idx q)
  let p (v : Fin 9) : Factor (Fin 9) := .prop v
  (![
    [i 5, p 3, i 0, p 4, i 1, p 5, i 5, p 2, i 2, p 0, i 4, i 3, p 0],
    [i 5, p 3, i 0, p 4, i 5, p 1, i 1, p 2, i 2, p 0, i 4, i 3, p 0],
    [i 5, p 4, i 1, p 5, i 5, p 2, i 2, p 0, i 4, i 3, p 0, i 0, p 1],
    [i 5, p 0, i 4, i 3, p 0, i 5, p 3, i 0, p 4, i 1, p 5, i 2, p 3],
    [i 5, p 4, i 5, p 1, i 1, p 2, i 2, p 0, i 4, i 3, p 0, i 0, p 1],
    [i 4, i 3, p 0, i 0, p 1, i 1, p 2, i 2, p 0],
    [i 4, i 3, p 0, i 0, p 1, p 1, i 1, p 2, i 2, p 0],
    [i 4, i 3, p 0, i 0, p 1, i 1, p 2, p 2, i 2, p 0]] : Fin 8 → List (Factor (Fin 9))) k

/-- The numbers of the momenta of the closed loop. -/
def loop9 (c : ℕ) : Fin 9 := if c = 1 then 6 else if c = 3 then 7 else 8

/-- The open line with the letters of a word, in the numbers of the momenta. -/
def lineW (k : Fin 8) (w : List ℕ) : List (Factor (Fin 9)) :=
  (lineN k).map (Factor.sub (siteLetter loop9 w))

theorem lineN_eq : ∀ k, placeWord k = (lineN k).map (Factor.on mom9) := by decide +kernel

theorem mom9_loop9 (c : ℕ) : mom9 (loop9 c) = loopVec lF c := by
  unfold loop9 loopVec
  split_ifs <;> rfl

theorem lineW_eq (k : Fin 8) (w : List ℕ) : (placeWord k).map (Factor.sub
    (siteLetter (loopVec lF) w)) = (lineW k w).map (Factor.on mom9) := by
  rw [lineN_eq, lineW, List.map_map, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  rcases z with (v | q) | v
  · rfl
  · simp only [Function.comp_apply, Factor.on, Letter.on, Factor.sub, Letter.sub, siteLetter]
    rcases w[q]? with _ | c
    · rfl
    · by_cases hc : c < 8
      · simp only [hc, ite_true, mom9_loop9]
      · simp only [hc, ite_false]
  · rfl

/-- The scalar products of the nine momenta. -/
noncomputable def dot9 (F : Fin 3) (v w : Fin 9) : PolyZ := dotOf (gramP F) (mom9 v) (mom9 w)

/-- The trace of a word in the numbers of the momenta. -/
theorem wordTrace_line (k : Fin 8) (w : List ℕ) :
    wordTrace (X none) (dotOf (gramP (placeFam k))) 1
      ((placeWord k).map (Factor.sub (siteLetter (loopVec lF) w))) =
    wordTrace (X none) (dot9 (placeFam k)) 1 (lineW k w) := by
  rw [lineW_eq]
  exact (wordTrace_on _ _ mom9 (fun _ _ => rfl) _).symm

theorem countF_on (q : ℕ) (l : List (Factor (Fin 9))) :
    countF q (l.map (Factor.on mom9)) = countF q l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.map_cons, countF, countF, List.countP_cons, List.countP_cons, ← countF, ← countF, ih]
    rcases z with (v | r) | v <;> rfl

/-- Every index occurs twice or not at all. -/
theorem countF_lineW (k : Fin 8) {w : List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))}
    (hw : w ∈ loopWords) (q : ℕ) :
    countF q (lineW k w.1) = 0 ∨ countF q (lineW k w.1) = 2 := by
  rw [← countF_on, ← lineW_eq, countF_sub]
  by_cases hq : q ∈ namesOf w.1 (placeWord k)
  · exact .inr (names_twice k w hw q hq)
  · exact .inl (List.count_eq_zero.2 hq)

theorem dot9_eq (F : Fin 3) (v w : Fin 9) :
    dot9 F v w = form15 (dotI F (mom9 v) (mom9 w)) := dotOf_gramP F _ _

theorem dotOf_loop (F : Fin 3) (a b : ℕ) :
    dotOf (gramP F) (loopVec lF a) (loopVec lF b) = dot9 F (loop9 a) (loop9 b) := by
  rw [dot9, mom9_loop9, mom9_loop9]

/-! ### The coefficients -/

/-- A thousand times the weights of the momenta. -/
def weight9 (F : Fin 3) : Fin 9 → ℕ :=
  ![![1386, 99000, 2599, 2167, 3032, 3608, 1735, 2312, 2312],
    ![1442, 2403, 2450, 2450, 3468, 99000, 1924, 2082, 2082],
    ![1303, 2311, 2311, 99000, 3465, 3465, 1737, 2312, 2312]] F

/-- **The size of a scalar product is at most the product of the weights.** -/
theorem sizeC_dot9 : ∀ F v w, 1000000 * sizeC (dotI F (mom9 v) (mom9 w)) ≤
    weight9 F v * weight9 F w := by decide +kernel

theorem sizeC_loop : ∀ F, ∀ a b : Fin 9, 6 ≤ a → 6 ≤ b →
    sizeC (dotI F (mom9 a) (mom9 b)) ≤ if a = b then 3 else 4 := by decide +kernel

theorem loop9_ge (c : ℕ) : 6 ≤ loop9 c := by
  unfold loop9
  split_ifs <;> decide

/-- The size of the coefficient of a word. -/
def coefN (s : List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) : ℕ := (s.map fun t => t.2.1.natAbs *
  (t.2.2.2.map fun p => if loop9 p.1 = loop9 p.2 then 3 else 4).prod).sum

/-- A thousand times the size of a factor. -/
def size9 (F : Fin 3) : Factor (Fin 9) → ℕ
  | .site (.vec v) => weight9 F v
  | .site (.idx _) => 1000
  | .prop v => 1000 + weight9 F v

theorem size_list_sum {R ι : Type*} [CommRing R] {N : R → ℝ} (h : IsSize N) (l : List ι)
    (f : ι → R) (g : ι → ℝ) (hg : ∀ i ∈ l, N (f i) ≤ g i) :
    N (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp [h.zero]
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (h.add _ _).trans (add_le_add (hg i (by simp)) (ih fun j hj => hg j (by simp [hj])))

theorem size_list_prod {R ι : Type*} [CommRing R] {N : R → ℝ} (h : IsSize N) (l : List ι)
    (f : ι → R) (g : ι → ℝ) (hg : ∀ i ∈ l, N (f i) ≤ g i) :
    N (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simpa using h.one
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact h.mul_le (hg i (by simp)) (ih fun j hj => hg j (by simp [hj]))

theorem coefSum_xz (i : ℕ) : coefSum (xz i) ≤ 1 := by
  rw [xz]
  split_ifs
  · exact (coefSum_X _).le
  · exact isSize_coefSum.one

theorem coefSum_coefP (F : Fin 3) (s : List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) :
    coefSum (coefP F s) ≤ coefN s := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  rw [coefP, coefN, Nat.cast_list_sum, List.map_map]
  refine size_list_sum hs _ _ _ fun t _ => ?_
  have h1 : coefSum ((missingZ t.1).map xz).prod ≤ 1 := by
    refine (size_list_prod hs _ _ (fun _ => 1) fun i _ => coefSum_xz i).trans_eq ?_
    rw [List.map_const', List.prod_replicate, one_pow]
  have h2 : coefSum (dotsVal (dotOf (gramP F)) (loopVec lF) t.2.2.2) ≤
      (t.2.2.2.map fun p => ((if loop9 p.1 = loop9 p.2 then 3 else 4 : ℕ) : ℝ)).prod := by
    refine size_list_prod hs _ _ _ fun p _ => ?_
    rw [dotOf_loop, dot9_eq]
    exact (coefSum_form15_le _).trans
      (Nat.cast_le.2 (sizeC_loop F _ _ (loop9_ge _) (loop9_ge _)))
  refine (hs.mul_le h1 (hs.mul_le (coefSum_intCast t.2.1).le h2)).trans_eq ?_
  rw [one_mul, Function.comp_apply, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs,
    Nat.cast_list_prod, List.map_map]
  rfl

theorem coefSum_line (k : Fin 8) {w : List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))}
    (hw : w ∈ loopWords) : coefSum (wordTrace (X none) (dot9 (placeFam k)) 1 (lineW k w.1)) ≤
      ((4 * ((lineN k).length - 1)‼ * ((lineW k w.1).map (size9 (placeFam k))).prod : ℕ) : ℝ) /
        1000 ^ (lineN k).length := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  set F := placeFam k
  have h := size_wordTrace hs (ρ := 1) (r := fun v => (weight9 F v : ℝ) / 1000)
    (p := fun v => 1 + (weight9 F v : ℝ) / 1000) (D := X none) (m := 1) (B := dot9 F)
    le_rfl (by rw [coefSum_X, one_pow]) (fun v u => by
      rw [dot9_eq]
      refine (coefSum_form15_le _).trans ?_
      have h1 : (1000000 * sizeC (dotI F (mom9 v) (mom9 u)) : ℝ) ≤ weight9 F v * weight9 F u := by
        exact_mod_cast sizeC_dot9 F v u
      rw [div_mul_div_comm, le_div_iff₀ (by norm_num)]
      linarith) (fun v => by positivity) (fun v => add_le_add_left hs.one _) _ (countF_lineW k hw)
  have h2 (l : List (Factor (Fin 9))) : (l.map (sizeP 1 (fun v => (weight9 F v : ℝ) / 1000)
      fun v => 1 + (weight9 F v : ℝ) / 1000)).prod =
        (((l.map (size9 F)).prod : ℕ) : ℝ) / 1000 ^ l.length := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have h3 : sizeP 1 (fun v => (weight9 F v : ℝ) / 1000)
          (fun v => 1 + (weight9 F v : ℝ) / 1000) z = (size9 F z : ℝ) / 1000 := by
        rcases z with (v | q) | v
        · rfl
        · simp [sizeP, sizeL, size9]
        · simp only [sizeP, size9]
          push_cast
          ring
      rw [List.map_cons, List.prod_cons, ih, h3, List.map_cons, List.prod_cons, List.length_cons,
        pow_succ', div_mul_div_comm, Nat.cast_mul]
  rw [h2, show (lineW k w.1).length = (lineN k).length from List.length_map _] at h
  refine h.trans_eq ?_
  push_cast
  ring

/-- The bound for the trace `k`, times `1000` to the number of the factors. -/
def boundN (k : Fin 8) : ℕ := (loopWords.map fun w => coefN w.2 *
  (4 * ((lineN k).length - 1)‼ * ((lineW k w.1).map (size9 (placeFam k))).prod)).sum

theorem boundN_lt : ∀ k, boundN k < 2 ^ 45 * 1000 ^ (lineN k).length := by decide +kernel

theorem coefSum_placeSum (k : Fin 8) : coefSum (placeSum k) < 2 ^ 45 := by
  have hs := isSize_coefSum (σ := Option (Fin 14))
  have h1 : coefSum (placeSum k) ≤ (boundN k : ℝ) / 1000 ^ (lineN k).length := by
    rw [placeSum]
    refine (size_list_sum hs _ _ (fun w => ((coefN w.2 * (4 * ((lineN k).length - 1)‼ *
      ((lineW k w.1).map (size9 (placeFam k))).prod) : ℕ) : ℝ) / 1000 ^ (lineN k).length)
      fun w hw => ?_).trans_eq ?_
    · rw [wordTrace_line, Nat.cast_mul, mul_div_assoc]
      exact hs.mul_le (coefSum_coefP _ _) (coefSum_line k hw)
    · simp only [div_eq_mul_inv]
      rw [List.sum_map_mul_right, boundN, Nat.cast_list_sum, List.map_map]
      rfl
  refine h1.trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  exact_mod_cast boundN_lt k

/-- **All coefficients of the sum over the words are below `2 ^ 45`.** -/
theorem abs_coeff_placeSum_lt (k : Fin 8) (m : Option (Fin 14) →₀ ℕ) :
    |(placeSum k).coeff m| < 2 ^ 45 := by
  exact_mod_cast (abs_coeff_le (placeSum k) m).trans_lt (coefSum_placeSum k)

/-! ### The degrees -/

/-- The four kinds of variables: the line `8`, the line `10`, the other ones and the dimension. -/
def kind (i : Option (Fin 14)) : Fin 4 :=
  i.elim 3 fun j => if j = 8 then 0 else if j = 10 then 1 else 2

/-- Twice the weights of the momenta for the degrees. -/
def deg9 (c : Fin 4) : Fin 9 → ℕ :=
  ![![0, 1, 1, 0, 1, 1, 1, 1, 1], ![0, 0, 1, 0, 0, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0]] c

/-- The degree of a scalar product of the closed loop. -/
def dotD (c : Fin 4) (a b : Fin 9) : ℕ :=
  ![if a = 6 ∨ b = 6 then 1 else 0, if a = 8 ∨ b = 8 then 1 else 0, 1, 0] c

/-- The degree of the lines that are missing. -/
def missD (c : Fin 4) (q : ℕ) : ℕ := ![(missingZ q).count 8, (missingZ q).count 10, 4, 0] c

/-- The bounds of the degrees of the computed polynomial. -/
def boxT (c : Fin 4) : ℕ := ![5, 3, 15, 3] c

/-- The degree in the variable `i` of a scalar product. -/
def degI (i : Option (Fin 14)) (c : Fin 15 → ℤ) : ℕ := i.elim 0 fun j => degC j c

theorem degreeOf_form15 (i : Option (Fin 14)) (c : Fin 15 → ℤ) :
    degreeOf i (form15 c) ≤ degI i c := by
  rcases i with _ | j
  · exact (degreeOf_none_form15 c).le
  · exact degreeOf_form15_le j c

theorem degI_dot9 : ∀ F i v w, 2 * degI i (dotI F (mom9 v) (mom9 w)) ≤
    deg9 (kind i) v + deg9 (kind i) w := by decide +kernel

theorem degI_loop : ∀ F i, ∀ a b : Fin 9, 6 ≤ a → 6 ≤ b →
    degI i (dotI F (mom9 a) (mom9 b)) ≤ dotD (kind i) a b := by decide +kernel

/-- The degree of a factor. -/
def degL (c : Fin 4) : Factor (Fin 9) → ℕ := degF (if c = 3 then 1 else 0) (deg9 c) (deg9 c)

/-- The degree of the coefficient of a word. -/
def coefD (c : Fin 4) (s : List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) : ℕ :=
  s.foldr (fun t n => max (missD c t.1 +
    (t.2.2.2.map fun p => dotD c (loop9 p.1) (loop9 p.2)).sum) n) 0

theorem degree_list_sum {R ι : Type*} [CommRing R] {δ : R → ℕ} (h : IsDegree δ) (l : List ι)
    (f : ι → R) {n : ℕ} (hn : ∀ i ∈ l, δ (f i) ≤ n) : δ (l.map f).sum ≤ n := by
  induction l with
  | nil => simp [h.zero]
  | cons i l ih =>
    have h1 := ih fun j hj => hn j (by simp [hj])
    have h2 : δ (-(l.map f).sum) ≤ n := by
      have := h.sub 0 (l.map f).sum
      rw [zero_sub, h.zero] at this
      omega
    have h3 := h.sub (f i) (-(l.map f).sum)
    rw [List.map_cons, List.sum_cons, ← sub_neg_eq_add]
    exact h3.trans (max_le (hn i (by simp)) h2)

theorem degree_list_prod {R ι : Type*} [CommRing R] {δ : R → ℕ} (h : IsDegree δ) (l : List ι)
    (f : ι → R) (g : ι → ℕ) (hg : ∀ i ∈ l, δ (f i) ≤ g i) : δ (l.map f).prod ≤ (l.map g).sum := by
  induction l with
  | nil => simp [h.one]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (h.mul _ _).trans (Nat.add_le_add (hg i (by simp)) (ih fun j hj => hg j (by simp [hj])))

/-- The degree of a variable. -/
def degX (i : Option (Fin 14)) (n : ℕ) : ℕ := i.elim 0 fun j => if j.val = n then 1 else 0

theorem degree_xz (i : Option (Fin 14)) (n : ℕ) : degreeOf i (xz n) ≤ degX i n := by
  rw [xz]
  split_ifs with h
  · rcases i with _ | j
    · rw [degreeOf_X_of_ne (by simp)]
      exact Nat.zero_le _
    · by_cases hj : j = ⟨n, h⟩
      · rw [hj, degreeOf_X_self]
        simp [degX]
      · rw [degreeOf_X_of_ne fun h1 => hj (Option.some.inj h1)]
        exact Nat.zero_le _
  · rw [(isDegree_degreeOf i).one]
    exact Nat.zero_le _

theorem degX_missing : ∀ i, ∀ q < 4, ((missingZ q).map (degX i)).sum ≤ missD (kind i) q := by
  decide +kernel

theorem num_lt : ∀ w ∈ loopWords, ∀ t ∈ w.2, t.1 < 4 := by decide +kernel

theorem degree_coefP (i : Option (Fin 14)) (F : Fin 3)
    {s : List (ℕ × ℤ × ℕ × List (ℕ × ℕ))} (h4 : ∀ t ∈ s, t.1 < 4) :
    degreeOf i (coefP F s) ≤ coefD (kind i) s := by
  have hs := isDegree_degreeOf i
  rw [coefP]
  refine degree_list_sum hs _ _ fun t ht => ?_
  have h1 := degree_list_prod hs (missingZ t.1) xz (degX i) fun n _ => degree_xz i n
  have h2 : degreeOf i (dotsVal (dotOf (gramP F)) (loopVec lF) t.2.2.2) ≤
      (t.2.2.2.map fun p => dotD (kind i) (loop9 p.1) (loop9 p.2)).sum := by
    refine degree_list_prod hs _ _ _ fun p _ => ?_
    rw [dotOf_loop, dot9_eq]
    exact (degreeOf_form15 i _).trans (degI_loop F i _ _ (loop9_ge _) (loop9_ge _))
  have h3 := hs.mul (t.2.1 : PolyZ) (dotsVal (dotOf (gramP F)) (loopVec lF) t.2.2.2)
  rw [degreeOf_intCast, zero_add] at h3
  have h5 : missD (kind i) t.1 +
      (t.2.2.2.map fun p => dotD (kind i) (loop9 p.1) (loop9 p.2)).sum ≤ coefD (kind i) s := by
    clear h1 h2 h3 h4
    induction s with
    | nil => simp at ht
    | cons u s ih =>
      rw [coefD, List.foldr_cons, ← coefD]
      rcases List.mem_cons.1 ht with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  exact (hs.mul _ _).trans ((Nat.add_le_add (h1.trans (degX_missing i _ (h4 t ht)))
    (h3.trans h2)).trans h5)

/-- `1` for the three lines of the closed loop. -/
def oneL (i : Option (Fin 14)) : ℕ := i.elim 0 fun j => if j = 8 ∨ j = 9 ∨ j = 10 then 1 else 0

/-- **The degrees of the sum over the words**, in the dimension and in the fourteen variables. -/
theorem degree_placeSum (k : Fin 8) (i : Option (Fin 14)) :
    degreeOf i (placeSum k) ≤ boxT (kind i) + oneL i := by
  have key : ∀ c : Fin 4, ∀ k, ∀ w ∈ loopWords, 2 * coefD c w.2 + ((lineW k w.1).map (degL c)).sum ≤
      2 * (boxT c + if c < 2 then 1 else 0) + 1 := by decide +kernel
  have hone : ∀ i, (if kind i < 2 then 1 else 0) ≤ oneL i := by decide +kernel
  have hD (F : Fin 3) (v : Fin 9) : (0 : ℕ) ≤ deg9 (kind i) v := Nat.zero_le _
  rw [placeSum]
  refine degree_list_sum (isDegree_degreeOf i) _ _ fun w hw => ?_
  have h := degree_wordTrace (isDegree_degreeOf i) (D := (X none : PolyZ)) (M := 1)
    (B := dot9 (placeFam k)) (s := if kind i = 3 then 1 else 0) (e := deg9 (kind i))
    (f := deg9 (kind i)) (by
      rcases i with _ | j
      · exact (degreeOf_X_self _).le
      · rw [degreeOf_X_of_ne (by simp)]
        exact Nat.zero_le _) (fun v u => by
      rw [dot9_eq]
      exact (Nat.mul_le_mul_left 2 (degreeOf_form15 i _)).trans (degI_dot9 _ i v u))
    (fun v => by rw [(isDegree_degreeOf i).one]; exact Nat.zero_le _) (fun v => le_rfl)
    _ (countF_lineW k hw)
  have h1 := degree_coefP i (placeFam k) (num_lt w hw)
  have h2 := degreeOf_mul_le i (coefP (placeFam k) w.2)
    (wordTrace (X none) (dot9 (placeFam k)) 1 (lineW k w.1))
  have h3 := key (kind i) k w hw
  have h4 := hone i
  rw [degL] at h3
  rw [wordTrace_line]
  omega

/-! ### The computed polynomial -/

/-- The exponents of the product of the three lines of the closed loop. -/
noncomputable def loopExp : Option (Fin 14) →₀ ℕ :=
  .single (some 8) 1 + .single (some 9) 1 + .single (some 10) 1

theorem prod_loopLines : xz 8 * xz 9 * xz 10 = monomial loopExp 1 := by
  change X (some 8) * X (some 9) * X (some 10) = _
  rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul, loopExp]

theorem loopExp_apply (i : Option (Fin 14)) : loopExp i = oneL i := by
  rcases i with _ | j
  · simp [loopExp, oneL]
  · fin_cases j <;> simp [loopExp, oneL]

/-- **The bounds for the polynomial `T` of the computation.** All coefficients are below `2 ^ 46`,
and the degrees are at most `boxT`: `5` in the line `8`, `3` in the line `10` and in the dimension,
`15` in the other variables. -/
theorem computed_bounds {k : Fin 8} {T : PolyZ}
    (hT : T * (xz 8 * xz 9 * xz 10) = 2 * placeSum k) :
    (∀ m, |T.coeff m| < 2 ^ 46) ∧ ∀ m, T.coeff m ≠ 0 → ∀ i, m i ≤ boxT (kind i) := by
  have h1 (m) : T.coeff m = 2 * (placeSum k).coeff (m + loopExp) := by
    have h := congrArg (fun P : PolyZ => P.coeff (m + loopExp)) hT
    rwa [prod_loopLines, coeff_mul_monomial, mul_one, ← map_ofNat C 2, coeff_C_mul] at h
  refine ⟨fun m => ?_, fun m hm i => ?_⟩
  · have := abs_coeff_placeSum_lt k (m + loopExp)
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    linarith
  · have h2 : m + loopExp ∈ (placeSum k).support :=
      mem_support_iff.mpr fun h3 => hm (by rw [h1, h3, mul_zero])
    have h3 := degreeOf_le_iff.mp (degree_placeSum k i) _ h2
    rw [Finsupp.add_apply, loopExp_apply] at h3
    omega

end QED.FourLoop.LoopC

end
