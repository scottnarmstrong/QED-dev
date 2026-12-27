/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkWords
public import QED.DimReg.FormalTraceMatrix
public import QED.TotalProof.LblWordDirac
public import QED.FourLoop.SetFour.OuterLimitB

/-!
# Group IV(b): the electron line as a sum of words

* `wordTensor k₁ k₃ p`: the sum of the 27 words `electronWords` as a tensor with the indices of the
  three outer photons, of the external photon and of the derivative;
* `line_words`: at three vectors that are orthogonal to the momenta of their photons, twice the
  trace of the electron line is the difference of the words and of the words with the external
  photon and the derivative exchanged;
* `sum_transverse_eq_zero`: a multilinear function that vanishes at orthogonal vectors gives zero
  in the contraction with a transverse tensor;
* `sum_lineForm`: **the electron line contracted with a transverse tensor** that is antisymmetric
  in the external photon and the derivative is the contraction with `wordTensor`. The symmetry of
  the tensor under the exchange of photons is not used.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace QED.TotalProof.Lbl Matrix

namespace QED.FourLoop.LoopB.Link

/-! ### Sums over contracted indices -/

/-- The values of the indices `Q`; the other indices have the value `0`. -/
def idxExt {Q : Finset ℕ} (i : Q → Fin 4) (q : ℕ) : Fin 4 := if h : q ∈ Q then i ⟨q, h⟩ else 0

theorem sum_idx_insert {Q : Finset ℕ} {q : ℕ} (hq : q ∉ Q) (F : (ℕ → Fin 4) → ℂ) :
    ∑ i : ↥(insert q Q) → Fin 4, F (idxExt i) =
      ∑ i : Q → Fin 4, ∑ ν, F (Function.update (idxExt i) q ν) := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun i _ => (fun r => i ⟨r, Finset.mem_insert_of_mem r.2⟩,
      i ⟨q, Finset.mem_insert_self _ _⟩))
    (fun j _ r => if h : r.1 ∈ Q then j.1 ⟨r, h⟩ else j.2) (by simp) (by simp) ?_ ?_ ?_
  · intro i _
    funext r
    by_cases h : r.1 ∈ Q
    · simp [h]
    · obtain h3 | h3 := Finset.mem_insert.1 r.2
      · obtain rfl : r = ⟨q, Finset.mem_insert_self _ _⟩ := Subtype.ext h3
        simp [hq]
      · exact absurd h3 h
  · intro j _
    exact Prod.ext (funext fun r => by simp) (by simp [hq])
  · intro i _
    congr 1
    funext r
    by_cases e : r = q
    · subst e
      simp [idxExt]
    · simp [idxExt, e]

theorem sum_idx_empty (F : (ℕ → Fin 4) → ℂ) :
    ∑ i : ↥(∅ : Finset ℕ) → Fin 4, F (idxExt i) = F fun _ => 0 := by
  rw [Fintype.sum_unique]
  congr 1

/-! ### The words of the electron line -/

/-- The letters of the word `w`, as numbers. -/
def wordNo (w : Fin 27) (z : Fin 5) : ℕ := ((electronWords.getD w ([], [])).1).getD z 0

/-- The contracted indices of the word `w`. -/
def wordIdx (w : Fin 27) : Finset ℕ := if ∃ z, wordNo w z = 12 then {2, 1} else {1}

/-- The vector of a letter for the momenta `k₁`, `k₃`, `p` and the values `i` of the indices. -/
def letterVec (k₁ k₃ p : Fin 4 → ℂ) (i : ℕ → Fin 4) (c : ℕ) : Fin 4 → ℂ :=
  if c = 1 then k₁ else if c = 3 then k₃ else if c = 5 then p else Pi.single (i (c - 10)) 1

/-- The coefficient of the word `w`. -/
def wordNumber (k₁ k₃ p : Fin 4 → ℂ) (w : Fin 27) : ℂ :=
  (((electronWords.getD w ([], [])).2).map fun c => (c.1 : ℂ) *
    ((k₁ ⬝ᵥ k₁) ^ c.2.getD 0 0 * (k₁ ⬝ᵥ k₃) ^ c.2.getD 1 0 * (k₃ ⬝ᵥ k₃) ^ c.2.getD 2 0 *
      (k₁ ⬝ᵥ p) ^ c.2.getD 3 0 * (k₃ ⬝ᵥ p) ^ c.2.getD 4 0)).sum

/-- The sum of the words at the vectors `v`. -/
noncomputable def wordsAt (k₁ k₃ p : Fin 4 → ℂ) (v : Fin 5 → Fin 4 → ℂ) : ℂ :=
  ∑ w, wordNumber k₁ k₃ p w * ∑ i : wordIdx w → Fin 4,
    ∏ z, letterVec k₁ k₃ p (idxExt i) (wordNo w z) ⬝ᵥ v z

/-- The words with the contracted indices summed. -/
def wordDots (k₁ k₃ p : Fin 4 → ℂ) (v : Fin 5 → Fin 4 → ℂ) : Fin 27 → ℂ :=
    ![(k₃ ⬝ᵥ v 0) * (p ⬝ᵥ v 1) * (v 2 ⬝ᵥ v 4) * (k₁ ⬝ᵥ v 3),
      (k₃ ⬝ᵥ v 0) * (v 1 ⬝ᵥ v 4) * (p ⬝ᵥ v 2) * (k₁ ⬝ᵥ v 3),
      (k₃ ⬝ᵥ v 0) * (v 1 ⬝ᵥ v 3) * (v 2 ⬝ᵥ v 4),
      (p ⬝ᵥ v 0) * (k₁ ⬝ᵥ v 1) * (v 2 ⬝ᵥ v 4) * (k₁ ⬝ᵥ v 3),
      (p ⬝ᵥ v 0) * (k₁ ⬝ᵥ v 1) * (v 2 ⬝ᵥ v 4) * (k₃ ⬝ᵥ v 3),
      (p ⬝ᵥ v 0) * (p ⬝ᵥ v 1) * (v 2 ⬝ᵥ v 4) * (k₃ ⬝ᵥ v 3),
      (p ⬝ᵥ v 0) * (v 1 ⬝ᵥ v 4) * (k₁ ⬝ᵥ v 2) * (k₃ ⬝ᵥ v 3),
      (p ⬝ᵥ v 0) * (v 1 ⬝ᵥ v 4) * (p ⬝ᵥ v 2) * (k₁ ⬝ᵥ v 3),
      (p ⬝ᵥ v 0) * (v 1 ⬝ᵥ v 4) * (p ⬝ᵥ v 2) * (k₃ ⬝ᵥ v 3),
      (p ⬝ᵥ v 0) * (v 1 ⬝ᵥ v 2) * (k₁ ⬝ᵥ v 3) * (k₃ ⬝ᵥ v 4),
      (p ⬝ᵥ v 0) * (v 1 ⬝ᵥ v 3) * (v 2 ⬝ᵥ v 4),
      (v 0 ⬝ᵥ v 4) * (k₁ ⬝ᵥ v 1) * (p ⬝ᵥ v 2) * (k₁ ⬝ᵥ v 3),
      (v 0 ⬝ᵥ v 4) * (k₁ ⬝ᵥ v 1) * (p ⬝ᵥ v 2) * (k₃ ⬝ᵥ v 3),
      (v 0 ⬝ᵥ v 3) * (k₁ ⬝ᵥ v 1) * (v 2 ⬝ᵥ v 4),
      (v 0 ⬝ᵥ v 4) * (p ⬝ᵥ v 1) * (k₁ ⬝ᵥ v 2) * (k₃ ⬝ᵥ v 3),
      (v 0 ⬝ᵥ v 4) * (p ⬝ᵥ v 1) * (p ⬝ᵥ v 2) * (k₁ ⬝ᵥ v 3),
      (v 0 ⬝ᵥ v 2) * (p ⬝ᵥ v 1) * (k₁ ⬝ᵥ v 3) * (k₃ ⬝ᵥ v 4),
      (v 0 ⬝ᵥ v 3) * (p ⬝ᵥ v 1) * (v 2 ⬝ᵥ v 4),
      (v 0 ⬝ᵥ v 1) * (p ⬝ᵥ v 2) * (k₁ ⬝ᵥ v 3) * (k₃ ⬝ᵥ v 4),
      (v 0 ⬝ᵥ v 1) * (v 2 ⬝ᵥ v 4) * (k₁ ⬝ᵥ v 3), (v 0 ⬝ᵥ v 1) * (v 2 ⬝ᵥ v 4) * (k₃ ⬝ᵥ v 3),
      (v 0 ⬝ᵥ v 3) * (v 1 ⬝ᵥ v 4) * (k₁ ⬝ᵥ v 2), (v 0 ⬝ᵥ v 3) * (v 1 ⬝ᵥ v 4) * (p ⬝ᵥ v 2),
      (v 0 ⬝ᵥ v 2) * (v 1 ⬝ᵥ v 4) * (k₁ ⬝ᵥ v 3), (v 0 ⬝ᵥ v 2) * (v 1 ⬝ᵥ v 4) * (k₃ ⬝ᵥ v 3),
      (v 0 ⬝ᵥ v 4) * (v 1 ⬝ᵥ v 2) * (k₁ ⬝ᵥ v 3), (v 0 ⬝ᵥ v 4) * (v 1 ⬝ᵥ v 2) * (k₃ ⬝ᵥ v 3)]

/-- The sum over the contracted indices of a word. -/
theorem sum_wordIdx (w : Fin 27) (F : (ℕ → Fin 4) → ℂ) :
    ∑ i : wordIdx w → Fin 4, F (idxExt i) = if ∃ z, wordNo w z = 12 then
      ∑ μ, ∑ ν, F (Function.update (Function.update (fun _ => 0) 1 μ) 2 ν) else
        ∑ ν, F (Function.update (fun _ => 0) 1 ν) := by
  have h1 (F : (ℕ → Fin 4) → ℂ) : ∑ i : ↥({1} : Finset ℕ) → Fin 4, F (idxExt i) =
      ∑ ν, F (Function.update (fun _ => 0) 1 ν) := by
    refine (sum_idx_insert (Finset.notMem_empty 1) F).trans ?_
    exact sum_idx_empty fun i => ∑ ν, F (Function.update i 1 ν)
  have h2 (F : (ℕ → Fin 4) → ℂ) : ∑ i : ↥(insert 2 ({1} : Finset ℕ)) → Fin 4, F (idxExt i) =
      ∑ μ, ∑ ν, F (Function.update (Function.update (fun _ => 0) 1 μ) 2 ν) :=
    (sum_idx_insert (by decide) F).trans (h1 fun i => ∑ ν, F (Function.update i 2 ν))
  have e {Q Q' : Finset ℕ} (h : Q = Q') :
      ∑ i : Q → Fin 4, F (idxExt i) = ∑ i : Q' → Fin 4, F (idxExt i) := by
    subst h
    rfl
  by_cases h : ∃ z, wordNo w z = 12
  · rw [ite_eq_left h]
    exact (e (ite_eq_left h)).trans (h2 F)
  · rw [ite_eq_right h]
    exact (e (ite_eq_right h)).trans (h1 F)

theorem word_dots (k₁ k₃ p : Fin 4 → ℂ) (v : Fin 5 → Fin 4 → ℂ) (w : Fin 27) :
    ∑ i : wordIdx w → Fin 4, ∏ z, letterVec k₁ k₃ p (idxExt i) (wordNo w z) ⬝ᵥ v z =
      wordDots k₁ k₃ p v w := by
  have d (a b : Fin 5) : v a ⬝ᵥ v b = ∑ ν, v a ν * v b ν := rfl
  rw [sum_wordIdx w fun i => ∏ z, letterVec k₁ k₃ p i (wordNo w z) ⬝ᵥ v z]
  fin_cases w
  all_goals first
    | rw [ite_eq_right (by decide +kernel)]
    | rw [ite_eq_left (by decide +kernel)]
  all_goals
    simp only [Fin.prod_univ_five, wordNo, electronWords, letterVec, wordDots]
    simp [d, Fin.sum_univ_four]
  all_goals first | done | ring

/-! ### Traces of slashes -/

theorem gammaE_add (μ ν : Fin 4) :
    gammaE μ * gammaE ν + gammaE ν * gammaE μ = if μ = ν then -2 else 0 := by
  rw [Word.gammaE_anticomm]
  split_ifs
  · rw [neg_smul, ofNat_smul_eq_nsmul]
    simp
  · simp

/-- The formal trace of a list of vectors. -/
private noncomputable def tr (l : List (Fin 4 → ℂ)) : ℂ :=
  letterTrace 4 (fun v w => v ⬝ᵥ w) (l.map fun v => FormalTrace.Letter.vec v)

private theorem trace_eq_tr (l : List (Fin 4 → ℂ)) : ((l.map slashE).prod).trace = tr l := by
  have h0 (q : ℕ) : count q (l.map fun v => FormalTrace.Letter.vec v) = 0 := by simp [count]
  have h := trace_eq_letterTrace gammaE_add id (l := l.map fun v => .vec v) (Q := ∅) (by
    simpa using h0)
  rw [Fintype.sum_unique, List.map_map] at h
  exact h

private theorem letterTrace_odd {V : Type*} (B : V → V → ℂ) (n : ℕ) :
    ∀ l : List (FormalTrace.Letter V), l.length = 2 * n + 1 → letterTrace 4 B l = 0 := by
  induction n with
  | zero =>
    intro l hl
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    simp [letterTrace]
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons a l =>
      rw [letterTrace]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ih, mul_zero]
      rw [length_joined, List.length_eraseIdx_of_lt j.2]
      simp only [List.length_cons] at hl
      omega

private theorem tr_odd (n : ℕ) (l : List (Fin 4 → ℂ)) (h : l.length = 2 * n + 1) : tr l = 0 :=
  letterTrace_odd _ n _ (by rw [List.length_map, h])

section Traces

variable (a b c d e f g h : Fin 4 → ℂ)

private theorem tr_two : tr [a, b] = -4 * (a ⬝ᵥ b) := by
  simp [tr, letterTrace, pairing, joined]
  ring

private theorem tr_four : tr [a, b, c, d] =
    4 * ((a ⬝ᵥ b) * (c ⬝ᵥ d) - (a ⬝ᵥ c) * (b ⬝ᵥ d) + (a ⬝ᵥ d) * (b ⬝ᵥ c)) := by
  simp [tr, letterTrace, pairing, joined, Fin.sum_univ_succ]
  ring

private theorem tr_six : tr [a, b, c, d, e, f] =
    -((a ⬝ᵥ b) * tr [c, d, e, f] - (a ⬝ᵥ c) * tr [b, d, e, f] + (a ⬝ᵥ d) * tr [b, c, e, f] -
      (a ⬝ᵥ e) * tr [b, c, d, f] + (a ⬝ᵥ f) * tr [b, c, d, e]) := by
  rw [tr, List.map_cons, letterTrace]
  refine (Fin.sum_univ_five _).trans ?_
  simp [tr, pairing, joined]
  ring

private theorem tr_eight : tr [a, b, c, d, e, f, g, h] =
    -((a ⬝ᵥ b) * tr [c, d, e, f, g, h] - (a ⬝ᵥ c) * tr [b, d, e, f, g, h] +
      (a ⬝ᵥ d) * tr [b, c, e, f, g, h] - (a ⬝ᵥ e) * tr [b, c, d, f, g, h] +
        (a ⬝ᵥ f) * tr [b, c, d, e, g, h] - (a ⬝ᵥ g) * tr [b, c, d, e, f, h] +
          (a ⬝ᵥ h) * tr [b, c, d, e, f, g]) := by
  rw [tr, List.map_cons, letterTrace]
  refine (Fin.sum_univ_seven _).trans ?_
  simp [tr, pairing, joined]
  ring

end Traces

/-! ### The electron line -/

theorem slashE_add_swap (a b : Fin 4 → ℂ) :
    slashE a * slashE b + slashE b * slashE a = (-2 * (a ⬝ᵥ b)) • (1 : Matrix _ _ ℂ) := by
  have h : slashE a = ∑ μ, a μ • gammaE μ := rfl
  rw [h, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Word.gammaE_slashE, smul_smul,
    ← Finset.sum_smul, dotProduct, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem wordNumber_eq (k₁ k₃ p : Fin 4 → ℂ) (w : Fin 27) : wordNumber k₁ k₃ p w =
    ![32, -32, -32 * (k₁ ⬝ᵥ p), -32, -32, 64, 32, 64, -64, 32, -64 * (k₃ ⬝ᵥ p) + 32 * (k₁ ⬝ᵥ k₃),
      32, 32, 32 * (k₃ ⬝ᵥ p) + 32 * (k₁ ⬝ᵥ p), -32, -64, -32, -32 * (k₁ ⬝ᵥ k₃), 32,
      -32 * (k₃ ⬝ᵥ p), 32 * (k₁ ⬝ᵥ p), -32 * (k₃ ⬝ᵥ p), -64 * (k₁ ⬝ᵥ p) + 32 * (k₁ ⬝ᵥ k₃),
      32 * (k₃ ⬝ᵥ p), -32 * (k₁ ⬝ᵥ p), -32 * (k₃ ⬝ᵥ p), 32 * (k₁ ⬝ᵥ p)] w := by
  fin_cases w <;> simp [wordNumber, electronWords]

private theorem sum_words (f : Fin 27 → ℂ) : ∑ w, f w =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 +
      f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

section Line

variable {k₁ k₃ p : Fin 4 → ℂ}

private theorem rest_mul (hp : p ⬝ᵥ p = -1) : (1 - slashE p) * slashE p = -(1 - slashE p) := by
  have h : slashE p * slashE p = 1 := by
    have h1 := slashE_add_swap p p
    rw [hp, ← two_smul ℂ, neg_mul_neg, mul_one] at h1
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) h1
  rw [Matrix.sub_mul, h, Matrix.one_mul, neg_sub]

private theorem slash_rest (a : Fin 4 → ℂ) : slashE a * (1 - slashE p) =
    (1 + slashE p) * slashE a + (2 * (p ⬝ᵥ a)) • (1 : Matrix _ _ ℂ) := by
  have h := slashE_add_swap p a
  rw [neg_mul, neg_smul] at h
  rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← sub_eq_zero]
  rw [← add_eq_zero_iff_eq_neg] at h
  rw [← neg_eq_zero, ← h]
  abel

private theorem rest_one_add (hp : p ⬝ᵥ p = -1) (a : Fin 4 → ℂ) :
    (1 - slashE p) * slashE a * (1 + slashE p) =
      (2 : ℂ) • ((1 - slashE p) * slashE a) - (2 * (p ⬝ᵥ a)) • (1 - slashE p) := by
  have h : slashE a * slashE p = -(slashE p * slashE a) - (2 * (p ⬝ᵥ a)) • 1 := by
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← sub_eq_zero]
    have h := slashE_add_swap p a
    rw [neg_mul, neg_smul, ← add_eq_zero_iff_eq_neg] at h
    rw [← h]
    abel
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, h, Matrix.mul_sub, Matrix.mul_neg,
    ← Matrix.mul_assoc, rest_mul hp, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.mul_one,
    two_smul]
  abel

/-- One vector between the two projections. -/
private theorem rest_one (hp : p ⬝ᵥ p = -1) (a : Fin 4 → ℂ) :
    (1 - slashE p) * slashE a * (1 - slashE p) = (2 * (p ⬝ᵥ a)) • (1 - slashE p) := by
  have h (A B : Matrix (Fin 4) (Fin 4) ℂ) : A * (1 - B) = (2 : ℂ) • A - A * (1 + B) := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, two_smul]
    abel
  rw [h, rest_one_add hp, sub_sub_cancel]

/-- Two vectors between the two projections. -/
private theorem rest_two (hp : p ⬝ᵥ p = -1) (a b : Fin 4 → ℂ) :
    (1 - slashE p) * (slashE a * slashE b) * (1 - slashE p) =
      (1 - slashE p) * ((2 : ℂ) • (slashE a * slashE b) - (2 * (p ⬝ᵥ a)) • slashE b +
        (2 * (p ⬝ᵥ b)) • slashE a) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, slash_rest, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc (slashE a), ← Matrix.mul_assoc (1 - slashE p),
    ← Matrix.mul_assoc _ _ (_ + _), rest_one_add hp]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_assoc]

/-- The projections between the outer photons are removed. -/
private theorem trace_line (hp : p ⬝ᵥ p = -1) (a b c d e : Fin 4 → ℂ) :
    trace (slashE a * (1 - (slashE p - slashE k₁)) * slashE b *
      (1 - (slashE p - slashE k₃)) * slashE c * ((1 - slashE p) *
        (slashE e * slashE d - slashE d * slashE e) * (1 - slashE p))) =
    trace (((2 * (p ⬝ᵥ a)) • 1 + slashE a * slashE k₁) * slashE b *
      ((2 * (p ⬝ᵥ c)) • 1 + slashE k₃ * slashE c) * ((1 - slashE p) *
        ((2 : ℂ) • (slashE e * slashE d - slashE d * slashE e) - (4 * (p ⬝ᵥ e)) • slashE d +
          (4 * (p ⬝ᵥ d)) • slashE e))) := by
  have hK (k : Fin 4 → ℂ) : 1 - (slashE p - slashE k) = (1 - slashE p) + slashE k := by abel
  have hX : (1 - slashE p) * (slashE e * slashE d - slashE d * slashE e) * (1 - slashE p) =
      (1 - slashE p) * ((2 : ℂ) • (slashE e * slashE d - slashE d * slashE e) -
        (4 * (p ⬝ᵥ e)) • slashE d + (4 * (p ⬝ᵥ d)) • slashE e) := by
    rw [mul_sub (1 - slashE p) (slashE e * slashE d), sub_mul _ _ (1 - slashE p), rest_two hp,
      rest_two hp, ← Matrix.mul_sub]
    congr 1
    module
  have h1 : (1 - slashE p) * slashE a * ((1 - slashE p) + slashE k₁) =
      (1 - slashE p) * ((2 * (p ⬝ᵥ a)) • 1 + slashE a * slashE k₁) := by
    rw [Matrix.mul_add, rest_one hp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_assoc]
  have h2 : ((1 - slashE p) + slashE k₃) * slashE c * (1 - slashE p) =
      ((2 * (p ⬝ᵥ c)) • 1 + slashE k₃ * slashE c) * (1 - slashE p) := by
    rw [Matrix.add_mul, Matrix.add_mul, rest_one hp, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul]
  rw [← hX, hK, hK]
  generalize 1 - slashE p = C at h1 h2 ⊢
  generalize slashE e * slashE d - slashE d * slashE e = X
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ C,
    ← Matrix.mul_assoc _ (C * X), ← Matrix.mul_assoc _ C X, Matrix.trace_mul_comm _ C]
  congr 1
  calc _ = C * slashE a * (C + slashE k₁) * slashE b * ((C + slashE k₃) * slashE c * C) * X := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h1, h2]
        simp only [Matrix.mul_assoc]

end Line

/-- **The electron line at five vectors.** If the vectors at the outer photons are orthogonal to
their momenta, the trace is the antisymmetric part of the words. -/
theorem line_words {k₁ k₃ p : Fin 4 → ℂ} {a b c d e : Fin 4 → ℂ} (hp : p ⬝ᵥ p = -1)
    (h0 : k₁ ⬝ᵥ a = 0) (h1 : k₃ ⬝ᵥ b = k₁ ⬝ᵥ b) (h2 : k₃ ⬝ᵥ c = 0) :
    2 * trace (slashE a * (1 - (slashE p - slashE k₁)) * slashE b *
      (1 - (slashE p - slashE k₃)) * slashE c * ((1 - slashE p) *
        (slashE e * slashE d - slashE d * slashE e) * (1 - slashE p))) =
      wordsAt k₁ k₃ p ![a, b, c, d, e] - wordsAt k₁ k₃ p ![a, b, c, e, d] := by
  have t2 (a b) : trace (slashE a * slashE b) = tr [a, b] := by simpa using trace_eq_tr [a, b]
  have t3 (a b c) : trace (slashE a * (slashE b * slashE c)) = 0 := by
    simpa [tr_odd 1] using trace_eq_tr [a, b, c]
  have t4 (a b c d) : trace (slashE a * (slashE b * (slashE c * slashE d))) = tr [a, b, c, d] := by
    simpa using trace_eq_tr [a, b, c, d]
  have t5 (a b c d e) : trace (slashE a * (slashE b * (slashE c * (slashE d * slashE e)))) =
      0 := by simpa [tr_odd 2] using trace_eq_tr [a, b, c, d, e]
  have t6 (a b c d e f) : trace (slashE a * (slashE b * (slashE c * (slashE d * (slashE e *
      slashE f))))) = tr [a, b, c, d, e, f] := by simpa using trace_eq_tr [a, b, c, d, e, f]
  have t7 (a b c d e f g) : trace (slashE a * (slashE b * (slashE c * (slashE d * (slashE e *
      (slashE f * slashE g)))))) = 0 := by
    simpa [tr_odd 3] using trace_eq_tr [a, b, c, d, e, f, g]
  have t8 (a b c d e f g h) : trace (slashE a * (slashE b * (slashE c * (slashE d * (slashE e *
      (slashE f * (slashE g * slashE h))))))) = tr [a, b, c, d, e, f, g, h] := by
    simpa using trace_eq_tr [a, b, c, d, e, f, g, h]
  rw [trace_line hp]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, trace_add, trace_sub,
    trace_smul, smul_add, smul_sub, smul_eq_mul, t2, t3, t4, t5, t6, t7, t8]
  have c1 (x y : Fin 4 → ℂ) : x ⬝ᵥ y = y ⬝ᵥ x := dotProduct_comm x y
  simp only [wordsAt, word_dots, sum_words, wordNumber_eq, wordDots, Matrix.cons_val,
    tr_eight, tr_six, tr_four, tr_two]
  simp only [c1 a k₁, c1 a k₃, c1 b k₃, c1 a p, c1 b p, c1 c p, c1 e d, h0, h1, h2]
  ring

/-! ### The contraction with a transverse tensor -/

theorem sum_update_eq_zero (i : Fin 3) (D : (Fin 3 → Fin 4) → ℂ)
    (h : ∀ a, ∑ μ, D (Function.update a i μ) = 0) : ∑ a, D a = 0 := by
  rw [← Equiv.sum_comp (Equiv.funSplitAt i (Fin 4)).symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← h ((Equiv.funSplitAt i (Fin 4)).symm (0, r))]
  refine Finset.sum_congr rfl fun μ _ => congrArg D ?_
  funext j
  by_cases e : j = i
  · subst e
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, e]

/-- **A transverse tensor sees only the orthogonal vectors.** A multilinear function that vanishes
at all vectors orthogonal to the three momenta `K` has the contraction zero. -/
theorem sum_transverse_eq_zero (f : MultilinearMap ℂ (fun _ : Fin 3 => Fin 4 → ℂ) ℂ)
    (K : Fin 3 → Fin 4 → ℂ) (hK : ∀ i, K i ⬝ᵥ K i ≠ 0) (r : (Fin 3 → Fin 4) → ℂ)
    (hr : ∀ i a, ∑ μ, K i μ * r (Function.update a i μ) = 0)
    (hf : ∀ v, (∀ i, K i ⬝ᵥ v i = 0) → f v = 0) :
    ∑ a, f (fun i => Pi.single (a i) 1) * r a = 0 := by
  let c (i : Fin 3) (μ : Fin 4) : ℂ := K i μ / (K i ⬝ᵥ K i)
  let v (T : Finset (Fin 3)) (a : Fin 3 → Fin 4) (i : Fin 3) : Fin 4 → ℂ :=
    if i ∈ T then Pi.single (a i) 1 - c i (a i) • K i else Pi.single (a i) 1
  have key (T : Finset (Fin 3)) : ∑ a, f (v T a) * r a = ∑ a, f (v ∅ a) * r a := by
    induction T using Finset.induction_on with
    | empty => rfl
    | insert i T hi ih =>
      rw [← ih, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine sum_update_eq_zero i _ fun a => ?_
      have e (μ : Fin 4) : f (v (insert i T) (Function.update a i μ)) =
          f (v T (Function.update a i μ)) - c i μ * f (Function.update (v T a) i (K i)) := by
        have h1 : v (insert i T) (Function.update a i μ) =
            Function.update (v T a) i (Pi.single μ 1 - c i μ • K i) := by
          funext j
          by_cases h : j = i
          · subst h
            simp [v]
          · simp [v, h]
        have h2 : v T (Function.update a i μ) = Function.update (v T a) i (Pi.single μ 1) := by
          funext j
          by_cases h : j = i
          · subst h
            simp [v, hi]
          · simp [v, h]
        rw [h1, h2, f.map_update_sub, f.map_update_smul, smul_eq_mul]
      have e2 (μ : Fin 4) : f (v (insert i T) (Function.update a i μ)) *
          r (Function.update a i μ) - f (v T (Function.update a i μ)) *
            r (Function.update a i μ) = -(f (Function.update (v T a) i (K i)) / (K i ⬝ᵥ K i)) *
              (K i μ * r (Function.update a i μ)) := by
        rw [e]
        simp only [c]
        ring
      simp only [e2]
      rw [← Finset.mul_sum, hr, mul_zero]
  have h0 (a : Fin 3 → Fin 4) : (fun i => Pi.single (a i) 1) = v ∅ a := by
    funext i
    simp [v]
  simp only [h0]
  rw [← key Finset.univ]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [hf, zero_mul]
  intro i
  simp only [v, Finset.mem_univ, ↓reduceIte, c, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_single_one]
  rw [div_mul_cancel₀ _ (hK i), sub_self]

/-- The components of the sum of the words of the electron line. -/
noncomputable def wordTensor (k₁ k₃ p : Fin 4 → ℂ) : SoftTensor := fun a u ρ =>
  wordsAt k₁ k₃ p fun z => Pi.single (![a 0, a 1, a 2, u, ρ] z) 1

/-- The words as a multilinear function of the vectors at the outer photons. -/
private noncomputable def wordsMulti (k₁ k₃ p d e : Fin 4 → ℂ) :
    MultilinearMap ℂ (fun _ : Fin 3 => Fin 4 → ℂ) ℂ :=
  ∑ w, ∑ i : wordIdx w → Fin 4, (wordNumber k₁ k₃ p w *
    (letterVec k₁ k₃ p (idxExt i) (wordNo w 3) ⬝ᵥ d) *
      (letterVec k₁ k₃ p (idxExt i) (wordNo w 4) ⬝ᵥ e)) •
    (MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap fun z =>
      dotProductBilin ℂ ℂ (letterVec k₁ k₃ p (idxExt i) (wordNo w (z.castLE (by norm_num))))

private theorem wordsMulti_apply (k₁ k₃ p d e : Fin 4 → ℂ) (v : Fin 3 → Fin 4 → ℂ) :
    wordsMulti k₁ k₃ p d e v = wordsAt k₁ k₃ p ![v 0, v 1, v 2, d, e] := by
  simp only [wordsMulti, wordsAt, _root_.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Fin.prod_univ_five, Fin.prod_univ_three]
  ring

/-- The electron line as a multilinear function of the vectors at the outer photons. -/
private noncomputable def lineMulti (A B X : Matrix (Fin 4) (Fin 4) ℂ) :
    MultilinearMap ℂ (fun _ : Fin 3 => Fin 4 → ℂ) ℂ :=
  (traceLinearMap (Fin 4) ℂ ℂ).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ 3 (Matrix (Fin 4) (Fin 4) ℂ)).compLinearMap fun z =>
      (LinearMap.mulRight ℂ (![A, B, X] z)).comp (Fintype.linearCombination ℂ gammaE))

private theorem lineMulti_apply (A B X : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 3 → Fin 4 → ℂ) :
    lineMulti A B X v = trace (slashE (v 0) * A * slashE (v 1) * B * slashE (v 2) * X) := by
  simp [lineMulti, Fintype.linearCombination_apply, slashE, Matrix.mul_assoc, Finset.sum_mul]

/-- **The electron line as a sum of words.** For a transverse tensor `R` that is antisymmetric in
the external photon and the derivative, the contraction with the electron line of mass `1` is the
contraction with the words. -/
theorem sum_lineForm (k₁ k₃ : E4) (h1 : sqE k₁ ≠ 0) (h2 : sqE (k₃ - k₁) ≠ 0) (h3 : sqE k₃ ≠ 0)
    {R : SoftTensor} (hT : IsTransverse k₁ k₃ R) (hA : ∀ a u ρ, R a ρ u = -R a u ρ) :
    ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, lineForm 1 k₁ k₃ a u ρ * R a u ρ =
      (electronDen 1 k₁ * electronDen 1 k₃)⁻¹ * ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
        wordTensor (castE k₁) (castE k₃) (restE 1) a u ρ * R a u ρ := by
  set p := restE 1 with hp
  have hpp : p ⬝ᵥ p = -1 := by simp [hp, restE, dotProduct, Fin.sum_univ_four]
  let e (μ : Fin 4) : Fin 4 → ℂ := Pi.single μ 1
  have he (μ : Fin 4) : gammaE μ = slashE (e μ) := by
    simp [e, slashE, Pi.single_apply]
  have hr : atRest = 1 - slashE p := by
    have h := numE_rest 1
    rwa [numE, Complex.ofReal_one, one_smul, one_smul, eq_comm] at h
  have hn (k : E4) : numE 1 (restE 1 - castE k) = 1 - (slashE p - slashE (castE k)) := by
    simp [numE, slashE, sub_smul, hp]
  let A (k : E4) := 1 - (slashE p - slashE (castE k))
  let X (u ρ : Fin 4) := (1 - slashE p) * (slashE (e ρ) * slashE (e u) -
    slashE (e u) * slashE (e ρ)) * (1 - slashE p)
  have hl (a : Fin 3 → Fin 4) (u ρ : Fin 4) : lineForm 1 k₁ k₃ a u ρ =
      (electronDen 1 k₁ * electronDen 1 k₃)⁻¹ *
        lineMulti (A k₁) (A k₃) (X u ρ) fun i => e (a i) := by
    rw [lineMulti_apply, lineForm, lineTrace, linePropagator, linePropagator, pauliRest, hr, hn, hn]
    simp only [he, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_inv, A, X]
    ring
  have hw (a : Fin 3 → Fin 4) (u ρ : Fin 4) : wordTensor (castE k₁) (castE k₃) p a u ρ =
      wordsMulti (castE k₁) (castE k₃) p (e u) (e ρ) fun i => e (a i) := by
    rw [wordsMulti_apply, wordTensor]
    congr 1
    funext z
    fin_cases z <;> rfl
  let K : Fin 3 → E4 := ![k₁, k₃ - k₁, k₃]
  have hc (k : Fin 4 → ℝ) : castE k ⬝ᵥ castE k = (sqE k : ℂ) := by
    simp [castE, sqE, dotProduct, sq]
  have key (u ρ : Fin 4) : ∑ a, ((2 : ℂ) • lineMulti (A k₁) (A k₃) (X u ρ) -
      (wordsMulti (castE k₁) (castE k₃) p (e u) (e ρ) -
        wordsMulti (castE k₁) (castE k₃) p (e ρ) (e u))) (fun i => e (a i)) * R a u ρ = 0 := by
    refine sum_transverse_eq_zero _ (fun i => castE (K i)) (fun i => ?_) (fun a => R a u ρ)
      (fun i a => ?_) fun v hv => ?_
    · rw [hc, Ne, Complex.ofReal_eq_zero]
      fin_cases i
      exacts [h1, h2, h3]
    · fin_cases i
      exacts [hT.first a u ρ, hT.middle a u ρ, hT.last a u ρ]
    · have h5 : castE (k₃ - k₁) = castE k₃ - castE k₁ := by
        funext μ
        simp [castE]
      have h6 := hv 1
      have h7 : castE k₃ ⬝ᵥ v 1 = castE k₁ ⬝ᵥ v 1 := by
        rw [← sub_eq_zero, ← sub_dotProduct, ← h5]
        exact h6
      have h := line_words (d := e u) (e := e ρ) hpp (hv 0) h7 (hv 2)
      simp only [_root_.sub_apply, _root_.smul_apply, wordsMulti_apply,
        lineMulti_apply, smul_eq_mul]
      exact sub_eq_zero.2 h
  have key2 : ∑ u : Fin 4, ∑ ρ : Fin 4, ∑ a : Fin 3 → Fin 4,
      (2 * lineMulti (A k₁) (A k₃) (X u ρ) (fun i => e (a i)) * R a u ρ -
        wordTensor (castE k₁) (castE k₃) p a u ρ * R a u ρ +
          wordTensor (castE k₁) (castE k₃) p a ρ u * R a u ρ) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun ρ _ => ?_
    rw [← key u ρ]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [_root_.sub_apply, _root_.smul_apply, hw, smul_eq_mul]
    ring
  have key3 : ∑ u : Fin 4, ∑ ρ : Fin 4, ∑ a : Fin 3 → Fin 4,
      wordTensor (castE k₁) (castE k₃) p a ρ u * R a u ρ =
        -∑ u : Fin 4, ∑ ρ : Fin 4, ∑ a : Fin 3 → Fin 4,
          wordTensor (castE k₁) (castE k₃) p a u ρ * R a u ρ := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [hA, mul_neg]
  have com (F : (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ) : ∑ a, ∑ u, ∑ ρ, F a u ρ =
      ∑ u, ∑ ρ, ∑ a, F a u ρ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, key3, mul_assoc,
    ← Finset.mul_sum] at key2
  simp only [hl, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [com, com]
  linear_combination key2 / 2

end QED.FourLoop.LoopB.Link

end
