/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceDirections

/-!
# Two antisymmetric insertions in the lines of a loop

An insertion of a matrix `a` in a line with the numerator `N` replaces `N` by `N a N`. The sum over
all places of two insertions `a`, `b`, with a minus sign if `b` comes before `a`, is a component of
one product. For this the matrices are replaced by four matrices (`Four`): with nothing inserted,
with `a`, with `b` and with both. Their product is the product of `s + s₁ e₁ + s₂ e₂ + s₃ e₁ e₂`
for two symbols `e₁`, `e₂` with `e₁ e₂ = -e₂ e₁` and `e₁² = e₂² = 0`.

* `Four`: the four matrices, with their product; `Four.flip`: the sign of one insertion;
* `Four.trace_rotate`: a rotation of the trace gives this sign to the part that is moved;
* `put`: a word with two insertions at given propagators; `weight`: the factors of the lines;
* `sum_places`: the component with both insertions of the product of the lines is the sum over the
  places.
-/

@[expose] public section

open Finset QED.DimReg.FormalTrace

namespace QED.FourLoop.TraceBlade

/-! ### Four matrices -/

/-- Four matrices: with nothing inserted, with the first insertion, with the second, with both. -/
@[ext] structure Four (A : Type*) where
  /-- Nothing is inserted. -/
  none : A
  /-- The first insertion. -/
  fst : A
  /-- The second insertion. -/
  snd : A
  /-- Both insertions. -/
  both : A

namespace Four

variable {A : Type*} [Ring A]

/-- The product: the second insertion before the first has a minus sign. -/
instance : Mul (Four A) := ⟨fun s t => ⟨s.none * t.none, s.fst * t.none + s.none * t.fst,
  s.snd * t.none + s.none * t.snd,
  s.both * t.none + s.none * t.both + s.fst * t.snd - s.snd * t.fst⟩⟩

instance : One (Four A) := ⟨⟨1, 0, 0, 0⟩⟩

theorem none_mul (s t : Four A) : (s * t).none = s.none * t.none := rfl
theorem fst_mul (s t : Four A) : (s * t).fst = s.fst * t.none + s.none * t.fst := rfl
theorem snd_mul (s t : Four A) : (s * t).snd = s.snd * t.none + s.none * t.snd := rfl
theorem both_mul (s t : Four A) : (s * t).both =
  s.both * t.none + s.none * t.both + s.fst * t.snd - s.snd * t.fst := rfl
theorem none_one : (1 : Four A).none = 1 := rfl
theorem fst_one : (1 : Four A).fst = 0 := rfl
theorem snd_one : (1 : Four A).snd = 0 := rfl
theorem both_one : (1 : Four A).both = 0 := rfl

instance : Monoid (Four A) where
  mul_assoc s t u := by
    ext <;> simp only [none_mul, fst_mul, snd_mul, both_mul] <;> noncomm_ring
  one_mul s := by
    ext <;> simp only [none_mul, fst_mul, snd_mul, both_mul, none_one, fst_one, snd_one,
      both_one] <;> noncomm_ring
  mul_one s := by
    ext <;> simp only [none_mul, fst_mul, snd_mul, both_mul, none_one, fst_one, snd_one,
      both_one] <;> noncomm_ring

/-- A matrix without insertions. -/
def of (a : A) : Four A := ⟨a, 0, 0, 0⟩

theorem of_mul (a b : A) : of (a * b) = of a * of b := by
  ext <;> simp [of, none_mul, fst_mul, snd_mul, both_mul]

/-- The minus sign of one insertion. -/
def flip (s : Four A) : Four A := ⟨s.none, -s.fst, -s.snd, s.both⟩

/-- **A rotation of the trace**: if a part is moved from the end of the loop to the start, one
insertion in this part has passed the other one, which gives the minus sign. -/
theorem trace_rotate {R : Type*} [CommRing R] [Algebra R A] {τ : A →ₗ[R] R}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (s t : Four A) :
    τ (s.flip * t).both = τ (t * s).both := by
  simp only [flip, both_mul, map_add, map_sub, neg_mul, map_neg, hτ s.both, hτ s.none, hτ s.fst,
    hτ s.snd]
  ring

end Four

/-! ### Words with two insertions -/

section Words

variable {V : Type*}

/-- A line with the insertions that it carries. -/
def seg (v : V) (x y : Letter V) (f g : Bool) : List (Factor V) :=
  .prop v :: ((if f then [.site x, .prop v] else []) ++ if g then [.site y, .prop v] else [])

/-- The word with an insertion `x` in each propagator whose number satisfies `f`, and after it an
insertion `y` in each propagator whose number satisfies `g`. -/
def put (x y : Letter V) : (f g : ℕ → Bool) → List (Factor V) → List (Factor V)
  | _, _, [] => []
  | f, g, .site z :: w => .site z :: put x y f g w
  | f, g, .prop v :: w =>
      seg v x y (f 0) (g 0) ++ put x y (fun i => f (i + 1)) (fun i => g (i + 1)) w

/-- The product of the factors `X v` of the lines, with the power `3` minus the number of the
propagators of the line. -/
def weight {C : Type*} [CommRing C] (X : V → C) : (f g : ℕ → Bool) → List (Factor V) → C
  | _, _, [] => 1
  | f, g, .site _ :: w => weight X f g w
  | f, g, .prop v :: w => X v ^ (2 - (if f 0 then 1 else 0) - if g 0 then 1 else 0) *
      weight X (fun i => f (i + 1)) (fun i => g (i + 1)) w

/-- The product of the factors `X v` of all lines. -/
def total {C : Type*} [CommRing C] (X : V → C) : List (Factor V) → C
  | [] => 1
  | .site _ :: w => total X w
  | .prop v :: w => X v * total X w

/-- The number of the lines. -/
def lines (w : List (Factor V)) : ℕ := propCount (fun _ => true) w

/-- The line number `j`. -/
def at' (j : ℕ) : ℕ → Bool := fun i => decide (i = j)

/-- No line. -/
def off : ℕ → Bool := fun _ => false

theorem at_zero (j : ℕ) : at' (j + 1) 0 = false := by simp [at']
theorem at_succ (j : ℕ) : (fun i => at' (j + 1) (i + 1)) = at' j := by funext i; simp [at']
theorem at_self : at' 0 0 = true := rfl
theorem at_off : (fun i => at' 0 (i + 1)) = off := by funext i; simp [at', off]
theorem off_off : (fun i => off (i + 1)) = off := rfl
theorem off_zero : off 0 = false := rfl

/-- The insertions at one place each can be exchanged if one of them is missing. -/
theorem put_off (x y : Letter V) (w : List (Factor V)) (f : ℕ → Bool) :
    put y x off f w = put x y f off w := by
  induction w generalizing f with
  | nil => rfl
  | cons c w ih =>
    rcases c with z | v
    · simp only [put, ih]
    · simp only [put, off_off, ih, seg, off_zero, Bool.false_eq_true, ite_false, List.nil_append,
        List.append_nil]

theorem weight_off {C : Type*} [CommRing C] (X : V → C) (w : List (Factor V)) (f : ℕ → Bool) :
    weight X off f w = weight X f off w := by
  induction w generalizing f with
  | nil => rfl
  | cons c w ih =>
    rcases c with z | v
    · simp only [weight, ih]
    · simp only [weight, off_off, ih, off_zero, Bool.false_eq_true, ite_false, Nat.sub_zero]

/-- The sum over all places `j ≤ k < n`. -/
def sumLe {B : Type*} [AddCommMonoid B] (n : ℕ) (F : ℕ → ℕ → B) : B :=
  ∑ k ∈ range n, ∑ j ∈ range (k + 1), F j k

theorem sumLe_succ {B : Type*} [AddCommMonoid B] (n : ℕ) (F : ℕ → ℕ → B) :
    sumLe (n + 1) F =
      F 0 0 + ∑ k ∈ range n, F 0 (k + 1) + sumLe n fun j k => F (j + 1) (k + 1) := by
  rw [sumLe, sum_range_succ', sumLe, zero_add, sum_range_one, add_comm, add_assoc,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by rw [sum_range_succ', add_comm]

end Words

/-! ### The sum over the places -/

section Places

variable {V : Type*} {A : Type*} [Ring A] [Algebra ℂ A] {D : ℕ} (g : Gammas ℂ A D) (M : ℂ)
  (v : V → Fin D → ℂ) (i : ℕ → Fin D)

/-- The vector of a letter; an index is a direction. -/
noncomputable def letterVec : Letter V → Fin D → ℂ
  | .vec u => v u
  | .idx q => Pi.single (i q) 1

theorem slash_letterVec (z : Letter V) : g.slash (letterVec v i z) = letterEnd g v i z := by
  rcases z with u | q
  · rfl
  · exact g.slash_single _

/-- The square of a momentum plus the square of the mass. -/
noncomputable def norm (q : V) : ℂ := ∑ μ, v q μ * v q μ + M ^ 2

/-- **A line with all insertions** of the letters `x`, `y`, divided by the factor `X` of the line:
with `n` propagators it has the factor `X ^ (2 - n)`. -/
noncomputable def lineFour (x y : Letter V) (q : V) : Four A :=
  let N : A := M • 1 - g.slash (v q)
  let a := letterEnd g v i x
  let b := letterEnd g v i y
  let qa := ∑ μ, v q μ * letterVec v i x μ
  let qb := ∑ μ, v q μ * letterVec v i y μ
  ⟨norm M v q • N, norm M v q • a + (2 * qa) • N, norm M v q • b + (2 * qb) • N,
    (a * b - b * a) * N + (2 * qa) • b - (2 * qb) • a⟩

/-- **An insertion**: `N a N = X a + 2 (q · a) N`. -/
theorem insert_eq (u a : Fin D → ℂ) :
    (M • 1 - g.slash u) * g.slash a * (M • 1 - g.slash u) =
      (∑ μ, u μ * u μ + M ^ 2) • g.slash a +
        (2 * ∑ μ, u μ * a μ) • (M • 1 - g.slash u) := by
  have hγ (μ ν : Fin D) : g.g μ * g.g ν + g.g ν * g.g μ = if μ = ν then -2 else 0 := g.anti μ ν
  have h (s t : Fin D → ℂ) : g.slash s * g.slash t + g.slash t * g.slash s =
      (-2 * ∑ μ, s μ * t μ) • (1 : A) := slash_mul_slash hγ s t
  have h1 := eq_sub_of_add_eq (h u a)
  have h2 : g.slash u * g.slash u = (-∑ μ, u μ * u μ) • (1 : A) := by
    have h3 := h u u
    rw [← two_smul ℂ] at h3
    have h4 := congrArg ((1 / 2 : ℂ) • ·) h3
    simp only [smul_smul] at h4
    rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h4
    rw [h4]
    congr 1
    ring
  have h5 : g.slash u * g.slash a * g.slash u =
      (-2 * ∑ μ, u μ * a μ) • g.slash u + (∑ μ, u μ * u μ) • g.slash a := by
    rw [h1, sub_mul, mul_assoc, h2]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, neg_smul, mul_neg,
      sub_neg_eq_add]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h5]
  rw [h1]
  module

variable (x y : Letter V)

/-- The product of the matrices of a word. -/
noncomputable def prodEnd (w : List (Factor V)) : A := (w.map (factorEnd g M v i)).prod

theorem prodEnd_append (w u : List (Factor V)) :
    prodEnd g M v i (w ++ u) = prodEnd g M v i w * prodEnd g M v i u := by
  rw [prodEnd, List.map_append, List.prod_append]; rfl

/-- The factor of a word in the product of the lines. -/
noncomputable def fourEnd : Factor V → Four A
  | .site z => .of (letterEnd g v i z)
  | .prop q => lineFour g M v i x y q

/-- A word with insertions, with the factors of the lines. -/
noncomputable def term (f h : ℕ → Bool) (w : List (Factor V)) : A :=
  weight (norm M v) f h w • prodEnd g M v i (put x y f h w)

theorem term_site (f h : ℕ → Bool) (z : Letter V) (w : List (Factor V)) :
    term g M v i x y f h (.site z :: w) = letterEnd g v i z * term g M v i x y f h w := by
  rw [term, put, weight, prodEnd, List.map_cons, List.prod_cons, term, mul_smul_comm]; rfl

theorem term_prop (f h : ℕ → Bool) (q : V) (w : List (Factor V)) :
    term g M v i x y f h (.prop q :: w) =
      (norm M v q ^ (2 - (if f 0 then 1 else 0) - if h 0 then 1 else 0) •
        prodEnd g M v i (seg q x y (f 0) (h 0))) *
          term g M v i x y (fun i => f (i + 1)) (fun i => h (i + 1)) w := by
  rw [term, put, weight, prodEnd_append, term, smul_mul_smul_comm]

theorem term_off (f : ℕ → Bool) (w : List (Factor V)) :
    term g M v i y x off f w = term g M v i x y f off w := by
  rw [term, term, put_off, weight_off]

theorem line_none (q : V) : norm M v q • (lineFour g M v i x y q).none =
    norm M v q ^ 2 • prodEnd g M v i (seg q x y false false) := by
  simp [lineFour, prodEnd, seg, factorEnd, smul_smul, sq]

theorem line_fst (q : V) : (lineFour g M v i x y q).fst =
    prodEnd g M v i (seg q x y true false) := by
  have h := insert_eq g M (v q) (letterVec v i x)
  simp only [slash_letterVec] at h
  simp [lineFour, prodEnd, seg, factorEnd, norm, ← h, mul_assoc]

theorem line_snd (q : V) : (lineFour g M v i x y q).snd =
    prodEnd g M v i (seg q x y false true) := by
  have h := insert_eq g M (v q) (letterVec v i y)
  simp only [slash_letterVec] at h
  simp [lineFour, prodEnd, seg, factorEnd, norm, ← h, mul_assoc]

theorem line_both (q : V) : norm M v q • (lineFour g M v i x y q).both =
    prodEnd g M v i (seg q x y true true) - prodEnd g M v i (seg q y x true true) := by
  have h1 := insert_eq g M (v q) (letterVec v i x)
  have h2 := insert_eq g M (v q) (letterVec v i y)
  simp only [slash_letterVec] at h1 h2
  simp only [lineFour, prodEnd, seg, factorEnd, ite_true, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [norm]
  generalize M • (1 : A) - g.slash (v q) = N at *
  generalize letterEnd g v i x = a at *
  generalize letterEnd g v i y = b at *
  have e1 : N * (a * (N * (b * N))) = N * a * N * b * N := by noncomm_ring
  have e2 : N * (b * (N * (a * N))) = N * b * N * a * N := by noncomm_ring
  rw [e1, e2, h1, h2]
  simp only [add_mul, smul_mul_assoc, h1, h2]
  rw [sub_mul]
  module

/-- **The sum over the places** without insertion and with one insertion. -/
theorem sum_one (w : List (Factor V)) :
    let P := (w.map (fourEnd g M v i x y)).prod
    total (norm M v) w • P.none = term g M v i x y off off w ∧
    total (norm M v) w • P.fst = ∑ j ∈ range (lines w), term g M v i x y (at' j) off w ∧
    total (norm M v) w • P.snd = ∑ k ∈ range (lines w), term g M v i x y off (at' k) w := by
  induction w with
  | nil => simp [Four.none_one, Four.fst_one, Four.snd_one, total, lines, propCount, term, weight,
      put, prodEnd]
  | cons c w ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rcases c with z | q
    · simp only [List.map_cons, List.prod_cons, fourEnd, Four.none_mul, Four.fst_mul,
        Four.snd_mul, Four.of, zero_mul, zero_add, total, lines, propCount, term_site,
        ← mul_smul_comm, h0, h1, h2, mul_sum, and_self]
    · have hn : lines (.prop q :: w) = lines w + 1 := by simp [lines, propCount, add_comm]
      simp only [List.map_cons, List.prod_cons, fourEnd, Four.none_mul, Four.fst_mul,
        Four.snd_mul, total, hn, sum_range_succ', term_prop, at_zero, at_succ, at_self, at_off,
        off_zero, off_off, ← mul_sum, ← h0, ← h1, ← h2, ite_true, Bool.false_eq_true, ite_false,
        Nat.sub_zero, ← line_none, line_fst, line_snd]
      refine ⟨?_, ?_, ?_⟩
      · rw [smul_mul_smul_comm]
      · rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_add, add_comm]
        norm_num
      · rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_add, add_comm]
        norm_num

/-- **The sum over the places of two insertions**: the component with both insertions of the
product of the lines. -/
theorem sum_places (w : List (Factor V)) :
    total (norm M v) w • ((w.map (fourEnd g M v i x y)).prod).both =
      sumLe (lines w) fun j k =>
        term g M v i x y (at' j) (at' k) w - term g M v i y x (at' j) (at' k) w := by
  induction w with
  | nil => simp [Four.both_one, lines, propCount, sumLe]
  | cons c w ih =>
    obtain ⟨h0, h1, h2⟩ := sum_one g M v i x y w
    rcases c with z | q
    · simp only [List.map_cons, List.prod_cons, fourEnd, Four.both_mul, Four.of, zero_mul,
        zero_add, add_zero, sub_zero, total, lines, propCount, term_site, ← mul_smul_comm]
      rw [ih]
      simp only [sumLe, mul_sum, mul_sub, lines]
    · have hn : lines (.prop q :: w) = lines w + 1 := by simp [lines, propCount, add_comm]
      have h3 : ∑ k ∈ range (lines w), term g M v i y x off (at' k) w =
          total (norm M v) w • ((w.map (fourEnd g M v i x y)).prod).fst := by
        rw [h1]
        exact sum_congr rfl fun k _ => term_off g M v i x y _ w
      have h4 : term g M v i y x off off w =
          total (norm M v) w • ((w.map (fourEnd g M v i x y)).prod).none := by
        rw [h0, term_off]
      have h5 : seg q y x false false = seg q x y false false := rfl
      have h6 : seg q y x true false = seg q x y false true := rfl
      rw [hn, sumLe_succ]
      simp only [term_prop, at_zero, at_succ, at_self, at_off, ite_true, Bool.false_eq_true,
        ite_false, Nat.sub_zero, h5, ← mul_sub, sum_sub_distrib, ← mul_sum, ← h2, h3, ← h0, h4, h6]
      have h7 : (sumLe (lines w) fun j k => norm M v q ^ 2 •
          prodEnd g M v i (seg q x y false false) *
            (term g M v i x y (at' j) (at' k) w - term g M v i y x (at' j) (at' k) w)) =
          norm M v q ^ 2 • prodEnd g M v i (seg q x y false false) *
            total (norm M v) w • ((w.map (fourEnd g M v i x y)).prod).both := by
        rw [ih]
        simp only [sumLe, mul_sum]
      rw [h7, ← line_none, ← line_fst, ← line_snd]
      simp only [show 2 - 1 - 1 = 0 from rfl, show 2 - 1 = 1 from rfl, pow_zero, pow_one,
        one_smul]
      rw [← sub_mul, ← line_both]
      simp only [List.map_cons, List.prod_cons, fourEnd, Four.both_mul, total,
        smul_mul_smul_comm, smul_add, smul_sub]
      abel

end Places

end QED.FourLoop.TraceBlade

end
