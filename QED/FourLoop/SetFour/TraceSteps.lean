/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceInsert

/-!
# Lists of steps for the trace of a loop

A closed loop with an inner photon is computed as a list of steps on four matrices: nothing
inserted, the first insertion, the second insertion, both. The list starts with the part of the
loop outside the inner photon, and the inner photon goes around all factors so far.

* `Step`, `act`, `exec`: the steps and their meaning;
* `sum_exec`: for the lists `loopSteps B C A` the result is the sum over all places of the two
  insertions of the formal traces of the loop `B γ C γ A`, with the signs and the factors of the
  lines;
* `sum_exec_open`: the same for a loop without inner photon;
* `sum_exec_plain`, `sum_exec_word`: a list without insertions, with and without inner photon,
  gives one formal trace.

The words are arbitrary, so the arrangement of the photons and the place of the inner photon are
data.
-/

@[expose] public section

open Finset QED.DimReg.FormalTrace

namespace QED.FourLoop.TraceBlade

variable {V : Type*} {A : Type*} [Ring A] [Algebra ℂ A] {D : ℕ}

/-- A step: a line with all insertions; a factor without insertion; the inner photon around all
factors so far; the sign of one insertion; the square of the factor of a line. -/
inductive Step (V : Type*)
  | line (q : V)
  | factor (f : Factor V)
  | photon
  | flip
  | square (q : V)

section Exec

variable (g : Gammas ℂ A D) (M : ℂ) (v : V → Fin D → ℂ) (i : ℕ → Fin D) (x y : Letter V)

/-- The inner photon around four matrices. -/
noncomputable def photon (s : Four A) : Four A :=
  ⟨∑ μ, g.g μ * s.none * g.g μ, ∑ μ, g.g μ * s.fst * g.g μ, ∑ μ, g.g μ * s.snd * g.g μ,
    ∑ μ, g.g μ * s.both * g.g μ⟩

/-- The product of four matrices with a number. -/
noncomputable def scale (c : ℂ) (s : Four A) : Four A :=
  ⟨c • s.none, c • s.fst, c • s.snd, c • s.both⟩

/-- The meaning of a step. -/
noncomputable def act : Step V → Four A → Four A
  | .line q, s => s * lineFour g M v i x y q
  | .factor f, s => s * .of (factorEnd g M v i f)
  | .photon, s => photon g s
  | .flip, s => s.flip
  | .square q, s => scale (norm M v q ^ 2) s

/-- The meaning of a list of steps. -/
noncomputable def exec (l : List (Step V)) (s : Four A) : Four A :=
  l.foldl (fun s t => act g M v i x y t s) s

/-- The step of a factor, with all insertions if it is a line. -/
def withAll : Factor V → Step V
  | .site z => .factor (.site z)
  | .prop q => .line q

theorem exec_append (l m : List (Step V)) (s : Four A) :
    exec g M v i x y (l ++ m) s = exec g M v i x y m (exec g M v i x y l s) :=
  List.foldl_append

theorem exec_cons (t : Step V) (l : List (Step V)) (s : Four A) :
    exec g M v i x y (t :: l) s = exec g M v i x y l (act g M v i x y t s) := rfl

theorem exec_withAll (w : List (Factor V)) (s : Four A) :
    exec g M v i x y (w.map withAll) s = s * (w.map (fourEnd g M v i x y)).prod := by
  induction w generalizing s with
  | nil => exact (mul_one s).symm
  | cons c w ih =>
    rw [List.map_cons, exec_cons, ih, List.map_cons, List.prod_cons, ← mul_assoc]
    rcases c with z | q <;> rfl

theorem exec_factor (w : List (Factor V)) (s : Four A) :
    exec g M v i x y (w.map .factor) s = s * .of (prodEnd g M v i w) := by
  induction w generalizing s with
  | nil => exact (mul_one s).symm
  | cons c w ih =>
    have h : prodEnd g M v i (c :: w) = factorEnd g M v i c * prodEnd g M v i w := by
      rw [prodEnd, List.map_cons, List.prod_cons]; rfl
    rw [List.map_cons, exec_cons, ih, h, Four.of_mul, ← mul_assoc]
    rfl

omit [Algebra ℂ A] in
theorem of_mul_mul_of (a b : A) (s : Four A) : Four.of a * s * Four.of b =
    ⟨a * s.none * b, a * s.fst * b, a * s.snd * b, a * s.both * b⟩ := by
  ext <;> simp [Four.of, Four.none_mul, Four.fst_mul, Four.snd_mul, Four.both_mul]

theorem trace_photon (τ : A →ₗ[ℂ] ℂ) (s t : Four A) :
    τ (photon g s * t).both = ∑ μ, τ (.of (g.g μ) * s * .of (g.g μ) * t).both := by
  simp only [of_mul_mul_of, photon, Four.both_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib,
    map_sum]

omit [Algebra ℂ A] in
theorem flip_mul (s t : Four A) : (s * t).flip = s.flip * t.flip := by
  ext <;> simp only [Four.flip, Four.none_mul, Four.fst_mul, Four.snd_mul, Four.both_mul] <;>
    noncomm_ring

omit [Algebra ℂ A] in
theorem flip_of (a : A) : (Four.of a).flip = .of a := by simp [Four.flip, Four.of]

/-- **The steps for the loop `B γ C γ A`** with two insertions: the part `A` after the inner photon
first, then the sign of one insertion, then `B`, the inner photon, and the part `C` inside. -/
def loopSteps (B C A : List (Factor V)) : List (Step V) :=
  A.map withAll ++ .flip :: B.map withAll ++ .photon :: C.map withAll

/-- **The rotation of the trace** for the list of steps. -/
theorem trace_loopSteps {τ : A →ₗ[ℂ] ℂ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (b c a : List (Factor V)) :
    τ (exec g M v i x y (loopSteps b c a) 1).both =
      ∑ μ, τ ((b.map (fourEnd g M v i x y)).prod * .of (g.g μ) *
        (c.map (fourEnd g M v i x y)).prod * .of (g.g μ) *
          (a.map (fourEnd g M v i x y)).prod).both := by
  rw [loopSteps, exec_append, exec_append, exec_cons, exec_cons, exec_withAll, exec_withAll,
    exec_withAll, one_mul]
  simp only [act]
  rw [trace_photon]
  refine sum_congr rfl fun μ _ => ?_
  have h := Four.trace_rotate hτ (.of (g.g μ) * (a.map (fourEnd g M v i x y)).prod)
    ((b.map (fourEnd g M v i x y)).prod * .of (g.g μ) * (c.map (fourEnd g M v i x y)).prod)
  rw [flip_mul, flip_of] at h
  simpa only [mul_assoc] using h

end Exec

/-! ### Counting letters -/

section Count

theorem countF_append (q : ℕ) (l m : List (Factor V)) :
    countF q (l ++ m) = countF q l + countF q m := List.countP_append

theorem countF_prop (q : ℕ) (u : V) (l : List (Factor V)) :
    countF q (.prop u :: l) = countF q l := by simp [countF]

theorem countF_site (q : ℕ) (z : Letter V) (l : List (Factor V)) :
    countF q (.site z :: l) = countF q [.site z] + countF q l := by
  rw [← countF_append]; rfl

/-- The number of the lines with an insertion. -/
def hits (f : ℕ → Bool) (n : ℕ) : ℕ := ∑ j ∈ range n, if f j then 1 else 0

theorem hits_at {j n : ℕ} (h : j < n) : hits (at' j) n = 1 := by
  simp [hits, at', h]

theorem countF_put (q : ℕ) (x y : Letter V) (f h : ℕ → Bool) (w : List (Factor V)) :
    countF q (put x y f h w) = countF q w + hits f (lines w) * countF q [.site x] +
      hits h (lines w) * countF q [.site y] := by
  induction w generalizing f h with
  | nil => simp [put, lines, propCount, hits]
  | cons c w ih =>
    rcases c with z | u
    · rw [put, countF_site, ih, countF_site q z w]
      simp only [lines, propCount]
      ring
    · have hn : lines (.prop u :: w) = lines w + 1 := by simp [lines, propCount, add_comm]
      rw [put, countF_append, ih, countF_prop, hn]
      have h1 : countF q (seg u x y (f 0) (h 0)) = (if f 0 then 1 else 0) * countF q [.site x] +
          (if h 0 then 1 else 0) * countF q [.site y] := by
        rw [seg, countF_prop, countF_append]
        congr 1
        · split_ifs
          · rw [countF_site, one_mul]; simp [countF]
          · simp [countF]
        · split_ifs
          · rw [countF_site, one_mul]; simp [countF]
          · simp [countF]
      rw [h1]
      simp only [hits, sum_range_succ']
      ring

theorem countF_swap (q : ℕ) (x y : Letter V) {j k : ℕ} {w : List (Factor V)}
    (hj : j < lines w) (hk : k < lines w) : countF q (put x y (at' j) (at' k) w) =
      countF q (.site x :: .site y :: w) := by
  rw [countF_put, hits_at hj, hits_at hk, countF_site q x (.site y :: w),
    countF_site q y w]
  ring

end Count

/-! ### The sum over the indices -/

section Sum

variable (g : Gammas ℂ A D) (M : ℂ) (v : V → Fin D → ℂ)

/-- The directions of the indices: `i` for the names in `Q`. -/
def names (Q : Finset ℕ) (i₀ : Fin D) (i : Q → Fin D) : ℕ → Fin D := fun q =>
  if h : q ∈ Q then i ⟨q, h⟩ else i₀

/-- The sum over the directions of one more index. -/
theorem sum_names {B : Type*} [AddCommMonoid B] {Q : Finset ℕ} {r : ℕ} (hr : r ∉ Q) (i₀ : Fin D)
    (F : (ℕ → Fin D) → B) :
    ∑ i : ↥(insert r Q) → Fin D, F (names (insert r Q) i₀ i) =
      ∑ i : Q → Fin D, ∑ μ, F (Function.update (names Q i₀ i) r μ) := by
  rw [← Fintype.sum_prod_type']
  let e : (↥(insert r Q) → Fin D) ≃ (Q → Fin D) × Fin D :=
    { toFun := fun i => (fun q => i ⟨q, mem_insert_of_mem q.2⟩, i ⟨r, mem_insert_self r Q⟩)
      invFun := fun p q => if h : (q : ℕ) ∈ Q then p.1 ⟨q, h⟩ else p.2
      left_inv := fun i => by
        funext q
        obtain ⟨q, hq⟩ := q
        by_cases h : q ∈ Q
        · simp [h]
        · obtain rfl : q = r := (mem_insert.1 hq).resolve_right h
          simp [h]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · funext q
          simp
        · simp [hr] }
  refine Fintype.sum_equiv e _ _ fun i => ?_
  congr 1
  funext q
  by_cases h : q = r
  · subst h
    simp [names, e]
  · by_cases h' : q ∈ Q <;> simp [names, e, h, h']

theorem letter_update {z : Letter V} {r : ℕ} (hz : countF r [.site z] = 0) (i : ℕ → Fin D)
    (μ : Fin D) : letterEnd g v (Function.update i r μ) z = letterEnd g v i z ∧
      letterVec v (Function.update i r μ) z = letterVec v i z := by
  rcases z with u | q
  · exact ⟨rfl, rfl⟩
  · have h : q ≠ r := by
      rintro rfl
      simp [countF] at hz
    simp [letterEnd, letterVec, Function.update_of_ne h]

theorem prod_update {x y : Letter V} {r : ℕ} (hx : countF r [.site x] = 0)
    (hy : countF r [.site y] = 0) (i : ℕ → Fin D) (μ : Fin D) {w : List (Factor V)}
    (hw : countF r w = 0) : (w.map (fourEnd g M v (Function.update i r μ) x y)).prod =
      (w.map (fourEnd g M v i x y)).prod := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    rcases c with z | q
    · rw [countF_site] at hw
      rw [ih (by omega), fourEnd, fourEnd, (letter_update g v (by omega) i μ).1]
    · rw [countF_prop] at hw
      rw [ih hw]
      simp only [fourEnd, lineFour, letter_update g v hx i μ, letter_update g v hy i μ]

theorem prodEnd_update {r : ℕ} (i : ℕ → Fin D) (μ : Fin D) {w : List (Factor V)}
    (hw : countF r w = 0) :
    prodEnd g M v (Function.update i r μ) w = prodEnd g M v i w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [prodEnd, List.map_cons, List.prod_cons, prodEnd, List.map_cons, List.prod_cons]
    rcases c with z | q
    · rw [countF_site] at hw
      exact congrArg₂ _ (letter_update g v (by omega) i μ).1 (ih (by omega))
    · rw [countF_prop] at hw
      exact congrArg₂ _ rfl (ih hw)

theorem countF_idx (q r : ℕ) :
    countF q [Factor.site (.idx r : Letter V)] = if q = r then 1 else 0 := by
  by_cases h : q = r
  · subst h; simp [countF]
  · simp [countF, h, Ne.symm h]

/-- The loop with the part `B` before the inner photon, whose index has the name `r`, the part `C`
inside and the part `A` after it. -/
def loop (r : ℕ) (B C A : List (Factor V)) : List (Factor V) :=
  B ++ .site (.idx r) :: (C ++ .site (.idx r) :: A)

theorem countF_loop (q r : ℕ) (b c a : List (Factor V)) :
    countF q (loop r b c a) = countF q (b ++ c ++ a) + if q = r then 2 else 0 := by
  rw [loop, countF_append, countF_site q _ (c ++ _), countF_append, countF_site q _ a, countF_idx,
    countF_append, countF_append]
  split_ifs <;> ring

variable {τ : A →ₗ[ℂ] ℂ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) (h1 : τ 1 = 4) (hD : Even D)

/-- The scalar product of two momenta. -/
noncomputable def pair (a b : V) : ℂ := ∑ μ, v a μ * v b μ

/-- The two orders of the insertions at the lines `j` and `k` of the word `w`, as formal traces
with the factors of the lines. -/
noncomputable def placed (x y : Letter V) (w : List (Factor V)) (j k : ℕ) : ℂ :=
  weight (norm M v) (at' j) (at' k) w *
    (wordTrace (D : ℂ) (pair v) M (put x y (at' j) (at' k) w) -
      wordTrace (D : ℂ) (pair v) M (put y x (at' j) (at' k) w))

include hτ h1 hD

/-- The sum over the indices of the product of the lines. -/
theorem sum_prod (x y : Letter V) {Q : Finset ℕ} (i₀ : Fin D) {w : List (Factor V)}
    (hQ : ∀ q, countF q (.site x :: .site y :: w) = if q ∈ Q then 2 else 0) :
    total (norm M v) w * ∑ i : Q → Fin D,
      τ ((w.map (fourEnd g M v (names Q i₀ i) x y)).prod).both =
        sumLe (lines w) (placed M v x y w) := by
  have h (i : ℕ → Fin D) := congrArg τ (sum_places g M v i x y w)
  simp only [map_smul, smul_eq_mul] at h
  simp only [mul_sum, h, sumLe, map_sum, map_sub, term]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hk' : k < lines w := mem_range.1 hk
  have hj' : j < lines w := by have := mem_range.1 hj; omega
  simp only [map_smul, smul_eq_mul]
  rw [placed, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sub]
  have e1 := wordTrace_eq_trace g hD hτ h1 M v i₀ fun q => (countF_swap q x y hj' hk').trans (hQ q)
  have e2 := wordTrace_eq_trace g hD hτ h1 M v (l := put y x (at' j) (at' k) w) i₀ fun q =>
    (countF_swap q y x hj' hk').trans (Eq.trans (by
      rw [countF_site, countF_site q x w, countF_site q x (.site y :: w), countF_site q y w]
      ring) (hQ q))
  change _ = weight _ _ _ _ * (wordTrace _ (fun a b => ∑ μ, v a μ * v b μ) _ _ -
    wordTrace _ (fun a b => ∑ μ, v a μ * v b μ) _ _)
  rw [← e1, ← e2]
  rfl

/-- **A loop without inner photon**: its factors in the order of reading, with all insertions,
give the sum over the places. -/
theorem sum_exec_open (x y : Letter V) {Q : Finset ℕ} (i₀ : Fin D) {w : List (Factor V)}
    (hQ : ∀ q, countF q (.site x :: .site y :: w) = if q ∈ Q then 2 else 0) :
    total (norm M v) w * ∑ i : Q → Fin D,
      τ (exec g M v (names Q i₀ i) x y (w.map withAll) 1).both =
        sumLe (lines w) (placed M v x y w) := by
  simp only [exec_withAll, one_mul]
  exact sum_prod g M v hτ h1 hD x y i₀ hQ

/-- **A loop with inner photon**: the list of steps `loopSteps b c a` gives the sum over all places
of the two insertions in the loop `b γ c γ a`. The set `Q` contains the names of the indices of the
letters, without the index `r` of the inner photon. -/
theorem sum_exec (x y : Letter V) {Q : Finset ℕ} (i₀ : Fin D) {r : ℕ} (hr : r ∉ Q)
    {b c a : List (Factor V)}
    (hQ : ∀ q, countF q (.site x :: .site y :: (b ++ c ++ a)) = if q ∈ Q then 2 else 0) :
    total (norm M v) (loop r b c a) * ∑ i : Q → Fin D,
      τ (exec g M v (names Q i₀ i) x y (loopSteps b c a) 1).both =
        sumLe (lines (loop r b c a)) (placed M v x y (loop r b c a)) := by
  have h0 := hQ r
  rw [ite_eq_right hr, countF_site, countF_site r y, countF_append, countF_append] at h0
  rw [← sum_prod g M v hτ h1 hD x y (Q := insert r Q) i₀ (w := loop r b c a) fun q => ?_]
  · congr 1
    rw [sum_names hr i₀ fun i => τ (((loop r b c a).map (fourEnd g M v i x y)).prod).both]
    refine sum_congr rfl fun i _ => ?_
    rw [trace_loopSteps g M v _ x y hτ]
    refine sum_congr rfl fun μ _ => ?_
    have hx : countF r [.site x] = 0 := by omega
    have hy : countF r [.site y] = 0 := by omega
    simp only [loop, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      prod_update g M v hx hy _ μ (show countF r b = 0 by omega),
      prod_update g M v hx hy _ μ (show countF r c = 0 by omega),
      prod_update g M v hx hy _ μ (show countF r a = 0 by omega), fourEnd, letterEnd,
      Function.update_self, mul_assoc]
  · have h2 := hQ q
    rw [countF_site, countF_site q y] at h2
    rw [countF_site, countF_site q y, countF_loop]
    by_cases h : q = r
    · subst h
      simp only [hr, ite_true, ite_false, mem_insert_self] at h2 ⊢
      omega
    · simp only [h, ite_false, mem_insert, false_or] at h2 ⊢
      omega

/-- **A list without insertions**: the start has only the matrix with both insertions, since the
two letters are factors of the word. The result is the formal trace of the loop `b γ c γ a`. -/
theorem sum_exec_plain (x y : Letter V) {Q : Finset ℕ} (i₀ : Fin D) {r : ℕ} (hr : r ∉ Q)
    {b c a : List (Factor V)}
    (hQ : ∀ q, countF q (b ++ c ++ a) = if q ∈ Q then 2 else 0) :
    ∑ i : Q → Fin D, τ (exec g M v (names Q i₀ i) x y
      ((a ++ b).map .factor ++ .photon :: c.map .factor) ⟨0, 0, 0, 1⟩).both =
        wordTrace (D : ℂ) (pair v) M (loop r b c a) := by
  have h0 := hQ r
  rw [ite_eq_right hr, countF_append, countF_append] at h0
  have e1 := wordTrace_eq_trace g hD hτ h1 M v (l := loop r b c a) (Q := insert r Q) i₀ fun q => by
    have h2 := hQ q
    rw [countF_loop]
    by_cases h : q = r
    · subst h
      simp only [hr, ite_true, ite_false, mem_insert_self] at h2 ⊢
      omega
    · simp only [h, ite_false, mem_insert, false_or] at h2 ⊢
      omega
  refine Eq.trans ?_ e1
  change _ = ∑ i : ↥(insert r Q) → Fin D, τ (prodEnd g M v (names (insert r Q) i₀ i) _)
  rw [sum_names hr i₀ fun i => τ (prodEnd g M v i (loop r b c a))]
  refine sum_congr rfl fun i _ => ?_
  rw [exec_append, exec_cons, exec_factor, exec_factor]
  simp only [act]
  rw [trace_photon]
  refine sum_congr rfl fun μ _ => ?_
  have h3 (j : ℕ → Fin D) (w : List (Factor V)) :
      prodEnd g M v j (.site (.idx r) :: w) = g.g (j r) * prodEnd g M v j w := by
    rw [prodEnd, List.map_cons, List.prod_cons]; rfl
  rw [loop, prodEnd_append, prodEnd_append, h3, prodEnd_append, h3, Function.update_self,
    prodEnd_update g M v _ μ (show countF r b = 0 by omega),
    prodEnd_update g M v _ μ (show countF r c = 0 by omega),
    prodEnd_update g M v _ μ (show countF r a = 0 by omega), of_mul_mul_of]
  simp only [Four.both_mul, Four.of, mul_zero, add_zero, sub_zero, one_mul]
  generalize prodEnd g M v (names Q i₀ i) a = a
  rw [← mul_assoc (g.g μ) a, mul_assoc (g.g μ * a), mul_assoc (g.g μ * a), hτ]
  simp only [mul_assoc]

/-- **A list without insertions and without inner photon** gives the formal trace of its word. -/
theorem sum_exec_word (x y : Letter V) {Q : Finset ℕ} (i₀ : Fin D) {w : List (Factor V)}
    (hQ : ∀ q, countF q w = if q ∈ Q then 2 else 0) :
    ∑ i : Q → Fin D, τ (exec g M v (names Q i₀ i) x y (w.map .factor) ⟨0, 0, 0, 1⟩).both =
      wordTrace (D : ℂ) (pair v) M w := by
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (wordTrace_eq_trace g hD hτ h1 M v i₀ hQ)
  rw [exec_factor]
  simp only [Four.both_mul, Four.of, mul_zero, add_zero, sub_zero, one_mul]
  rfl

end Sum

end QED.FourLoop.TraceBlade

end
