/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceRing
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Traces of slashed vectors and matrices

If matrices `γ μ` anticommute and have the square `-1`, the trace of a product of slashed vectors
and of matrices `γ μ` with contracted indices is `letterTrace` in the integer dimension.

* `sum_eq_letterTrace`: for a cyclic linear function on any algebra, in any integer dimension, if
  an invertible element anticommutes with all `γ μ`;
* `trace_eq_letterTrace`: for matrices of size four in four dimensions;
* `trace_eq_wordTrace`: the same for words with numerators of propagators.

For words with propagators there are also `map_wordTrace`, the trace after a map of rings, and
`wordTrace_resolvent`, the difference of two neighbouring propagators.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V R S : Type*} [CommRing R] [CommRing S]

/-! ### Any algebra -/

section Algebra

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A] (γ : ι → A)

/-- The slashed vector. -/
def slash (x : ι → ℂ) : A := ∑ μ, x μ • γ μ

/-- The value of a letter for the vectors `x` and the values `i` of the indices. -/
def letterVal (x : V → ι → ℂ) (i : ℕ → ι) : Letter V → A
  | .vec v => slash γ (x v)
  | .idx q => γ (i q)

theorem slash_single (μ : ι) : slash γ (Pi.single μ 1) = γ μ := by
  simp [slash, Pi.single_apply]

variable {γ}

theorem slash_mul_slash (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then -2 else 0)
    (v w : ι → ℂ) : slash γ v * slash γ w + slash γ w * slash γ v = (-2 * dot v w) • (1 : A) := by
  have h1 : slash γ w * slash γ v = ∑ μ, ∑ ν, (v μ * w ν) • (γ ν * γ μ) := by
    simp only [slash, Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have h2 : (-2 : A) = (-2 : ℂ) • (1 : A) := by rw [neg_smul, ofNat_smul_eq_nsmul]; simp
  rw [h1, slash, slash, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, hγ, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h2, smul_smul, ← Finset.sum_smul, dot, Finset.mul_sum]
  exact congrArg (· • (1 : A)) (Finset.sum_congr rfl fun _ _ => by ring)

omit [DecidableEq ι] in
/-- The product of an odd number of slashed vectors has the value zero. -/
theorem odd_eq_zero {τ : A →ₗ[ℂ] ℂ} (hτ : ∀ a b, τ (a * b) = τ (b * a)) (g : Aˣ)
    (hg : ∀ μ, g * γ μ = -(γ μ * g)) (l : List (ι → ℂ)) (hl : Odd l.length) :
    τ (l.map (slash γ)).prod = 0 := by
  have h (l : List (ι → ℂ)) :
      g * (l.map (slash γ)).prod = (-1 : ℂ) ^ l.length • ((l.map (slash γ)).prod * g) := by
    induction l with
    | nil => simp
    | cons v l ih =>
      have h1 : g * slash γ v = -(slash γ v * g) := by
        simp only [slash, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hg,
          smul_neg, Finset.sum_neg_distrib]
      rw [List.map_cons, List.prod_cons, ← mul_assoc, h1, neg_mul, mul_assoc, ih, List.length_cons,
        pow_succ, mul_smul_comm, mul_neg_one, neg_smul, mul_assoc]
  have h1 : τ (l.map (slash γ)).prod = -τ (l.map (slash γ)).prod := by
    have h2 : (l.map (slash γ)).prod = ↑g⁻¹ * (g * (l.map (slash γ)).prod) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    conv_lhs => rw [h2, h, hl.neg_one_pow, neg_one_smul, mul_neg, map_neg, hτ, mul_assoc,
      Units.mul_inv, mul_one]
  linear_combination h1 / 2

variable {τ : A →ₗ[ℂ] ℂ} (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h1 : τ 1 = 4)
  (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then -2 else 0)
  (hodd : ∀ l : List (ι → ℂ), Odd l.length → τ (l.map (slash γ)).prod = 0)

include hτ h1 hγ hodd

theorem vec_eq_vecTrace (d : ℂ) (l : List (ι → ℂ)) :
    τ (l.map (slash γ)).prod = vecTrace d dot l := by
  refine eq_vecTrace (isUnit_iff_ne_zero.2 two_ne_zero) (by simpa using h1)
    (f := fun l => τ (l.map (slash γ)).prod) (fun v w a c => ?_) (fun v l => ?_) hodd l
  · have h2 := slash_mul_slash hγ v w
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ← map_add]
    rw [← mul_add, ← mul_assoc, ← mul_assoc (slash γ w), ← add_mul, h2, smul_mul_assoc, one_mul,
      mul_smul_comm, map_smul, smul_eq_mul]
  · simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    exact hτ _ _

/-- **The value summed over the contracted indices** `Q` is the formal trace in the dimension
`card ι`. The index `i₀` is never used. -/
theorem sum_eq_letterTrace (x : V → ι → ℂ) (i₀ : ι) (Q : Finset ℕ) (l : List (Letter V))
    (hQ : ∀ q, count q l = if q ∈ Q then 2 else 0) :
    ∑ i : Q → ι, τ (l.map (letterVal γ x fun q => if h : q ∈ Q then i ⟨q, h⟩ else i₀)).prod =
      letterTrace (Fintype.card ι : ℂ) (fun v w => dot (x v) (x w)) l := by
  have key : ∀ (Q : Finset ℕ) (l : List (Letter (ι → ℂ))),
      (∀ q, count q l = if q ∈ Q then 2 else 0) →
      ∑ i : Q → ι, τ (l.map (letterVal γ id fun q => if h : q ∈ Q then i ⟨q, h⟩ else i₀)).prod =
        letterTrace (Fintype.card ι : ℂ) dot l := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro l hQ
      obtain ⟨m, rfl⟩ := exists_vec l fun q => by simpa using hQ q
      rw [Fintype.sum_unique, List.map_map]
      exact vec_eq_vecTrace hτ h1 hγ hodd _ m
    | insert q Q hq ih =>
      intro l hQ
      have hl : Paired l := fun r => by rw [hQ r]; split_ifs <;> simp
      rw [(frame_dot (R := ℂ) ι).index hl (q := q) (by rw [hQ]; simp)]
      have h2 (μ : ι) := ih (l.map (Letter.put q (.vec (Pi.single μ 1)))) fun r => by
        rw [count_put_vec, hQ r]
        by_cases e : q = r
        · subst e; simp [hq]
        · simp [e, Ne.symm e]
      simp only [← h2]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij' (fun i _ => (i ⟨q, Finset.mem_insert_self _ _⟩,
          fun r => i ⟨r, Finset.mem_insert_of_mem r.2⟩))
        (fun j _ r => if h : r.1 ∈ Q then j.2 ⟨r, h⟩ else j.1) (by simp) (by simp) ?_ ?_ ?_
      · intro i _
        funext r
        by_cases h : r.1 ∈ Q
        · simp [h]
        · obtain h3 | h3 := Finset.mem_insert.1 r.2
          · obtain rfl : r = ⟨q, Finset.mem_insert_self _ _⟩ := Subtype.ext h3
            simp [hq]
          · exact absurd h3 h
      · intro j _
        refine Prod.ext (by simp [hq]) (funext fun r => by simp)
      · intro i _
        rw [List.map_map]
        refine congrArg (fun l => τ (List.prod l)) (List.map_congr_left fun z _ => ?_)
        rcases z with v | r
        · rfl
        · by_cases e : r = q
          · subst e
            simp [Letter.put, letterVal, slash_single]
          · simp [Letter.put, letterVal, e]
  have h3 := key Q (l.map (Letter.on x)) fun q => by rw [count_on, hQ]
  rw [letterTrace_on (B' := dot) _ x l fun _ _ _ _ => rfl, ← h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_map]
  refine congrArg (fun l => τ (List.prod l)) (List.map_congr_left fun z _ => ?_)
  rcases z with v | r <;> rfl

end Algebra

/-! ### Four dimensions -/

/-- The matrices of the letters for the vectors `x` and the values `i` of the indices. -/
noncomputable def letterMat {m : ℕ} (γ : Fin 4 → Matrix (Fin m) (Fin m) ℂ) (x : V → Fin 4 → ℂ)
    (i : ℕ → Fin 4) : Letter V → Matrix (Fin m) (Fin m) ℂ
  | .vec v => ∑ μ, x v μ • γ μ
  | .idx q => γ (i q)

theorem letterMat_eq {m : ℕ} (γ : Fin 4 → Matrix (Fin m) (Fin m) ℂ) (x : V → Fin 4 → ℂ)
    (i : ℕ → Fin 4) : letterMat γ x i = letterVal γ x i := by
  funext z
  rcases z with v | q <;> rfl

/-- The product of four elements that anticommute anticommutes with each of them. -/
theorem four_anti {A : Type*} [Ring A] {γ : Fin 4 → A}
    (h : ∀ μ ν, μ ≠ ν → γ μ * γ ν + γ ν * γ μ = 0) (μ : Fin 4) :
    γ 0 * γ 1 * γ 2 * γ 3 * γ μ = -(γ μ * (γ 0 * γ 1 * γ 2 * γ 3)) := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  fin_cases μ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (norm := noncomm_ring) γ 0 * γ 1 * γ 2 * h03 - γ 0 * γ 1 * h02 * γ 3 +
      γ 0 * h01 * γ 2 * γ 3
  · linear_combination (norm := noncomm_ring) γ 0 * γ 1 * γ 2 * h13 - γ 0 * γ 1 * h12 * γ 3 +
      h01 * γ 1 * γ 2 * γ 3
  · linear_combination (norm := noncomm_ring) γ 0 * γ 1 * γ 2 * h23 - γ 0 * h12 * γ 2 * γ 3 +
      h02 * γ 1 * γ 2 * γ 3
  · linear_combination (norm := noncomm_ring) γ 0 * γ 1 * h23 * γ 3 - γ 0 * h13 * γ 2 * γ 3 +
      h03 * γ 1 * γ 2 * γ 3

/-- **In four dimensions the formal trace is the trace of the matrices**, summed over the values of
the indices `Q` that occur. -/
theorem trace_eq_letterTrace {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then -2 else 0) (x : V → Fin 4 → ℂ)
    {l : List (Letter V)} {Q : Finset ℕ} (hQ : ∀ q, count q l = if q ∈ Q then 2 else 0) :
    ∑ i : Q → Fin 4, ((l.map (letterMat γ x fun q =>
      if h : q ∈ Q then i ⟨q, h⟩ else 0)).prod).trace =
        letterTrace 4 (fun v w => ∑ μ, x v μ * x w μ) l := by
  have hsq (μ : Fin 4) : γ μ * γ μ = -1 := by
    have h := hγ μ μ
    rw [ite_eq_left rfl, ← two_smul ℂ] at h
    have h2 : (-2 : Matrix (Fin 4) (Fin 4) ℂ) = (2 : ℂ) • (-1) := by
      rw [ofNat_smul_eq_nsmul]; simp
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) (h.trans h2)
  have hu (μ : Fin 4) : IsUnit (γ μ) :=
    ⟨⟨γ μ, -γ μ, by rw [mul_neg, hsq, neg_neg], by rw [neg_mul, hsq, neg_neg]⟩, rfl⟩
  obtain ⟨g, hg⟩ := (((hu 0).mul (hu 1)).mul (hu 2)).mul (hu 3)
  have hodd := odd_eq_zero (γ := γ) (τ := Matrix.traceLinearMap (Fin 4) ℂ ℂ)
    (fun a b => Matrix.trace_mul_comm a b) g fun μ => by
      rw [hg]; exact four_anti (fun μ ν e => by rw [hγ, ite_eq_right e]) μ
  have h := sum_eq_letterTrace (γ := γ) (τ := Matrix.traceLinearMap (Fin 4) ℂ ℂ)
    (fun a b => Matrix.trace_mul_comm a b) (by simp) hγ hodd x 0 Q l hQ
  simp only [letterMat_eq]
  simpa [dot] using h

/-! ### Words with propagators -/

/-- The sum of `f` over the terms of a word that is multiplied out. -/
def ev (f : List (Letter V) → R) (M : R) (w : List (Factor V)) : R :=
  ((expand M w).map fun t => t.1 * f t.2).sum

/-- The number of times that the index `q` occurs. -/
def countF (q : ℕ) (l : List (Factor V)) : ℕ :=
  l.countP fun | .site (.idx r) => decide (r = q) | _ => false

theorem wordTrace_eq_ev (d : R) (B : V → V → R) (M : R) (w : List (Factor V)) :
    wordTrace d B M w = ev (letterTrace d B) M w := rfl

section Ev

variable (f g : List (Letter V) → R) (M : R)

theorem ev_nil : ev f M [] = f [] := by simp [ev, expand]

theorem ev_site (z : Letter V) (w : List (Factor V)) :
    ev f M (.site z :: w) = ev (fun l => f (z :: l)) M w := by
  simp [ev, expand, List.map_map, Function.comp_def]

theorem ev_prop (v : V) (w : List (Factor V)) :
    ev f M (.prop v :: w) = ev (fun l => M * f l - f (.vec v :: l)) M w := by
  unfold ev
  rw [expand]
  induction expand M w with
  | nil => rfl
  | cons t s ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, ih]
    ring

theorem ev_mul (c : R) (w : List (Factor V)) : ev (fun l => c * f l) M w = c * ev f M w := by
  rw [ev, ev, ← List.sum_map_mul_left]
  exact congrArg _ (List.map_congr_left fun _ _ => by ring)

theorem ev_add (w : List (Factor V)) : ev (fun l => f l + g l) M w = ev f M w + ev g M w := by
  rw [ev, ev, ev, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun _ _ => by ring)

theorem ev_append (a c : List (Factor V)) :
    ev f M (a ++ c) = ev (fun l => ev (fun m => f (l ++ m)) M c) M a := by
  induction a generalizing f with
  | nil => rw [ev_nil]; rfl
  | cons z a ih =>
    rcases z with z | v
    · rw [List.cons_append, ev_site, ev_site, ih]; rfl
    · rw [List.cons_append, ev_prop, ev_prop, ih]
      congr 1
      funext l
      have h := ev_add (fun m => M * f (l ++ m)) (fun m => -1 * f (.vec v :: l ++ m)) M c
      rw [ev_mul, ev_mul] at h
      simp only [neg_one_mul, ← sub_eq_add_neg] at h
      exact h

variable {f g M}

theorem ev_congr {w : List (Factor V)} (h : ∀ l, (∀ q, count q l = countF q w) → f l = g l) :
    ev f M w = ev g M w := by
  induction w generalizing f g with
  | nil => rw [ev_nil, ev_nil, h [] fun _ => rfl]
  | cons z w ih =>
    rcases z with z | v
    · rw [ev_site, ev_site]
      refine ih fun l hl => h _ fun q => ?_
      rcases z with v | r
      · simpa [countF] using hl q
      · simp only [count_idx, hl q, countF, List.countP_cons, decide_eq_true_eq]
    · have hc (q : ℕ) : countF q (.prop v :: w) = countF q w := by simp [countF]
      rw [ev_prop, ev_prop]
      exact ih fun l hl => by
        rw [h l fun q => by rw [hl, hc], h (.vec v :: l) fun q => by rw [count_vec, hl, hc]]

theorem ev_zero (w : List (Factor V)) : ev (fun _ => (0 : R)) M w = 0 := by simp [ev]

theorem ev_sum {κ : Type*} (s : Finset κ) (F : κ → List (Letter V) → R) (w : List (Factor V)) :
    ev (fun l => ∑ i ∈ s, F i l) M w = ∑ i ∈ s, ev (F i) M w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ev_zero w
  | insert i s hi ih => simp only [Finset.sum_insert hi, ev_add, ih]

theorem map_ev (φ : R →+* S) (w : List (Factor V)) :
    φ (ev f M w) = ev (fun l => φ (f l)) (φ M) w := by
  induction w generalizing f with
  | nil => rw [ev_nil, ev_nil]
  | cons z w ih =>
    rcases z with z | v
    · rw [ev_site, ev_site, ih]
    · rw [ev_prop, ev_prop, ih]; simp only [map_sub, map_mul]

end Ev

/-- **The trace of a word with propagators after a map of rings.** -/
theorem map_wordTrace (f : R →+* S) (d m : R) (B : V → V → R) (l : List (Factor V)) :
    f (wordTrace d B m l) = wordTrace (f d) (fun v w => f (B v w)) (f m) l := by
  simp only [wordTrace_eq_ev, map_ev, map_letterTrace]

/-- The matrices of the factors. -/
noncomputable def factorMat {m : ℕ} (γ : Fin 4 → Matrix (Fin m) (Fin m) ℂ) (M : ℂ)
    (x : V → Fin 4 → ℂ) (i : ℕ → Fin 4) : Factor V → Matrix (Fin m) (Fin m) ℂ
  | .site z => letterMat γ x i z
  | .prop v => M • 1 - ∑ μ, x v μ • γ μ

theorem factorMat_prod {m : ℕ} (γ : Fin 4 → Matrix (Fin m) (Fin m) ℂ) (M : ℂ) (x : V → Fin 4 → ℂ)
    (i : ℕ → Fin 4) (φ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] ℂ) (w : List (Factor V)) :
    φ (w.map (factorMat γ M x i)).prod = ev (fun l => φ (l.map (letterMat γ x i)).prod) M w := by
  induction w generalizing φ with
  | nil => rw [ev_nil]; rfl
  | cons z w ih =>
    have h (a : Matrix (Fin m) (Fin m) ℂ) : φ (a * (w.map (factorMat γ M x i)).prod) =
        ev (fun l => φ (a * (l.map (letterMat γ x i)).prod)) M w :=
      ih (φ ∘ₗ LinearMap.mulLeft ℂ a)
    rw [List.map_cons, List.prod_cons]
    rcases z with z | v
    · rw [ev_site]; exact h _
    · rw [ev_prop, h]
      congr 1
      funext l
      rw [factorMat, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul,
        List.map_cons, List.prod_cons]
      rfl

/-- **In four dimensions the trace of a word with propagators is the trace of the matrices.** -/
theorem trace_eq_wordTrace {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then -2 else 0) (x : V → Fin 4 → ℂ) (M : ℂ)
    {l : List (Factor V)} {Q : Finset ℕ} (hQ : ∀ q, countF q l = if q ∈ Q then 2 else 0) :
    ∑ i : Q → Fin 4, ((l.map (factorMat γ M x fun q =>
      if h : q ∈ Q then i ⟨q, h⟩ else 0)).prod).trace =
        wordTrace 4 (fun v w => ∑ μ, x v μ * x w μ) M l := by
  refine (Finset.sum_congr rfl fun i _ =>
    factorMat_prod γ M x _ (Matrix.traceLinearMap (Fin 4) ℂ ℂ) l).trans ?_
  rw [wordTrace_eq_ev, ← ev_sum]
  refine ev_congr fun m hm => ?_
  exact trace_eq_letterTrace hγ x fun q => by rw [hm, hQ]

theorem paired_insert {l k : List (Letter V)} (h : Paired (l ++ k)) (v : V) :
    Paired (l ++ [.vec v] ++ k) := fun q => by simpa [count_append] using h q

theorem paired_insert' {l k : List (Letter V)} (h : Paired (l ++ k)) (v : V) :
    Paired (l ++ .vec v :: k) := fun q => by simpa [count_append] using h q

theorem paired_two {l k : List (Letter V)} (h : Paired (l ++ k)) (v w : V) :
    Paired (l ++ [.vec v] ++ .vec w :: k) := fun q => by simpa [count_append] using h q

/-- **The difference of two propagators**: `S(v) - S(w) = -S(v) slash(v - w) S(w)` for the
numerators, in any word; `z = v - w` is a vector with these scalar products. -/
theorem wordTrace_resolvent (d m : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) {v w z : V}
    (hz : ∀ y, B z y = B v y - B w y) (a c : List (Factor V))
    (hp : ∀ q, countF q (a ++ c) = 0 ∨ countF q (a ++ c) = 2) :
    (B w w + m ^ 2) * wordTrace d B m (a ++ .prop v :: c) -
        (B v v + m ^ 2) * wordTrace d B m (a ++ .prop w :: c) =
      -wordTrace d B m (a ++ .prop v :: .site (.vec z) :: .prop w :: c) := by
  simp only [wordTrace_eq_ev, ev_append, ev_prop, ev_site]
  rw [← sub_eq_zero, sub_neg_eq_add, sub_eq_add_neg, ← neg_mul, ← ev_mul, ← ev_mul, ← ev_add,
    ← ev_add, ← ev_zero (M := m) a]
  refine ev_congr fun l hl => ?_
  simp only [← ev_mul, ← ev_add]
  rw [← ev_zero (M := m) c]
  refine ev_congr fun k hk => ?_
  have h0 : Paired (l ++ k) := fun q => by
    have := hp q
    rw [count_append, hl, hk]
    rwa [countF, List.countP_append] at this
  have hz' : ∀ y, B z y = 1 * B v y + -1 * B w y := fun y => by rw [hz]; ring
  -- the letter `z` is the difference of `v` and `w`
  have e1 := letterTrace_add d hB l k hz' h0
  have e2 := letterTrace_add d hB (l ++ [.vec v]) k hz' (paired_insert h0 v)
  have e3 := letterTrace_add d hB l (.vec w :: k) hz' (paired_insert' h0 w)
  have e4 := letterTrace_add d hB (l ++ [.vec v]) (.vec w :: k) hz' (paired_two h0 v w)
  have f1 := letterTrace_vec_vec d hB l k v h0
  have f2 := letterTrace_vec_vec d hB l k w h0
  have f3 := letterTrace_vec_vec d hB l (.vec w :: k) v (paired_insert' h0 w)
  have f4 := letterTrace_vec_vec d hB (l ++ [.vec v]) k w (paired_insert h0 v)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e2 e4 f4
  linear_combination m ^ 2 * e1 - m * e2 - m * e3 + e4 - m * f1 + m * f2 + f3 - f4

end QED.DimReg.FormalTrace

end
