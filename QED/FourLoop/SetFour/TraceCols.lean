/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceMark
public import QED.FourLoop.SetFour.TraceSteps

/-!
# The steps of the trace program on the states of all words

A family of states contains a state for each number `r` of letters that are still to come. What
follows in the loop is a linear function `F r β` of the matrix of the state. It depends on the
letters `r` and on the directions `β` of the indices that occur in them. `tot F` is the sum of
these values over all states and all directions. A step of the program changes `tot F` to
`tot F'`, where `F'` is `F` after the product with the matrix of the step. So the steps can be
composed in any order, and words that share a state need no separate treatment.

* `Kills`: the function `F` vanishes on matrices that do not contribute if at most `g` vectors
  follow; `Local`: it depends only on the directions of the indices that occur; `Good`: the letters
  are fine, those at given sites are still to come, and the codes are legal;
* `IsStep`: a step on states that depends on the letter; `step_letter`, `step_comp`: the matrix of
  a letter and the component of a vector in its place;
* `tot_each`, `tot_all`: the change of `tot F` by a step; `good_each`, `good_all`.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.FourLoop.TraceModel (State Vect Cols each all dg dg_pass pass Fine isOpen occurs compS
  Data fine_pass pass_first pass_second pass_other vect gam close mark subst)

variable {R : Type*} [CommRing R]

/-- The indices of the letters `r` that have been passed once. -/
def opn (r i : ℕ) : Bool := decide (i < 2) && isOpen r i

/-- The indices that occur in the letters `r`. -/
def nms (r : ℕ) : Finset ℕ := (range 2).filter fun i => occurs r i = true

theorem opn_lt {r i : ℕ} (hi : i < 2) : opn r i = isOpen r i := by simp [opn, hi]

theorem mem_nms {r i : ℕ} (hi : i < 2) : i ∈ nms r ↔ occurs r i = true := by simp [nms, hi]

theorem opn_first {r s q : ℕ} (hr : Fine r) (hs : s < 5) (hq : q < 2) (h : dg r s = 8 + q) :
    opn r q = false ∧ opn (pass r s) = Function.update (opn r) q true ∧
      nms (pass r s) = nms r := by
  obtain ⟨h1, h2, h3, h4⟩ := pass_first hr hs hq h
  refine ⟨by rw [opn_lt hq, h1], ?_, ?_⟩
  · funext i
    rcases eq_or_ne i q with rfl | hi
    · rw [Function.update_self, opn_lt hq, h2]
    · rw [Function.update_of_ne hi]
      by_cases h5 : i < 2
      · rw [opn_lt h5, opn_lt h5, (pass_other hr hs h5 (by omega) (by omega)).1]
      · simp [opn, h5]
  · refine filter_congr fun i hi => ?_
    have h6 := mem_range.1 hi
    rcases eq_or_ne i q with rfl | hi'
    · rw [h3, h4]
    · rw [(pass_other hr hs (mem_range.1 hi) (by omega) (by omega)).2]

theorem opn_second {r s q : ℕ} (hr : Fine r) (hs : s < 5) (hq : q < 2) (h : dg r s = 6 + q) :
    opn r q = true ∧ opn (pass r s) = Function.update (opn r) q false ∧
      q ∉ nms (pass r s) ∧ nms r = insert q (nms (pass r s)) := by
  obtain ⟨h1, h2, h3, h4⟩ := pass_second hr hs hq h
  refine ⟨by rw [opn_lt hq, h1], ?_, by rw [mem_nms hq, h4]; simp, ?_⟩
  · funext i
    rcases eq_or_ne i q with rfl | hi
    · rw [Function.update_self, opn_lt hq, h2]
    · rw [Function.update_of_ne hi]
      by_cases h5 : i < 2
      · rw [opn_lt h5, opn_lt h5, (pass_other hr hs h5 (by omega) (by omega)).1]
      · simp [opn, h5]
  · ext i
    rw [mem_insert]
    rcases eq_or_ne i q with rfl | hi
    · simp [mem_nms hq, h3]
    · by_cases h5 : i < 2
      · rw [mem_nms h5, mem_nms h5, (pass_other hr hs h5 (by omega) (by omega)).2]
        simp [hi]
      · simp [nms, h5, hi]

theorem opn_other {r s : ℕ} (hr : Fine r) (hs : s < 5) (h : dg r s ≤ 5) :
    opn (pass r s) = opn r ∧ nms (pass r s) = nms r := by
  refine ⟨?_, filter_congr fun i hi => ?_⟩
  · funext i
    by_cases h5 : i < 2
    · rw [opn_lt h5, opn_lt h5, (pass_other hr hs h5 (by omega) (by omega)).1]
    · simp [opn, h5]
  · rw [(pass_other hr hs (mem_range.1 hi) (by omega) (by omega)).2]

/-! ### The value of a family of states -/

variable {D : ℕ} {A : Type*} [Ring A] [Algebra R A] (G : Gammas R A D) [Invertible (2 : R)]
  (τ : A →ₗ[R] R) (V : ℕ → Fin D → R) (i₀ : Fin D)

/-- What follows a state: a linear function that depends on the letters to come and on the
directions of their indices. -/
abbrev Rest (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (D : ℕ) :=
  ℕ → (ℕ → Fin D) → A →ₗ[R] R

/-- **The sum over all states and all directions of the indices.** -/
noncomputable def tot (F : Rest R A D) : Cols R →ₗ[R] R := Finsupp.lsum R fun r =>
  ∑ i : nms r → Fin D, F r (names (nms r) i₀ i) ∘ₗ val G V (names (nms r) i₀ i)

/-- The function vanishes on matrices that do not contribute if at most `g` vectors follow. -/
def Kills (g : ℕ) (F : Rest R A D) : Prop := ∀ r β, ∀ x ∈ Null G τ g, F r β x = 0

/-- For fine letters the function depends only on the directions of the indices that occur. -/
def Local (F : Rest R A D) : Prop :=
  ∀ r β β', Fine r → (∀ i ∈ nms r, β i = β' i) → F r β = F r β'

/-- The letters are fine, those at the sites in `P` are still to come, and the codes are legal. -/
def Good (P : Finset ℕ) (X : Cols R) : Prop :=
  ∀ r, X r ≠ 0 → (Fine r ∧ ∀ s ∈ P, dg r s ≠ 0) ∧ X r ∈ Leg R (opn r)

variable {G τ V i₀} {P : Finset ℕ}

theorem tot_add (F F' : Rest R A D) (X : Cols R) :
    tot G V i₀ (F + F') X = tot G V i₀ F X + tot G V i₀ F' X := by
  rw [← LinearMap.add_apply]
  congr 1
  refine Finsupp.lhom_ext fun r S => ?_
  rw [LinearMap.add_apply]
  simp only [tot, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.comp_apply, Pi.add_apply,
    LinearMap.add_apply, sum_add_distrib]

theorem tot_smul (c : R) (F : Rest R A D) (X : Cols R) :
    tot G V i₀ (c • F) X = c * tot G V i₀ F X := by
  rw [← smul_eq_mul, ← LinearMap.smul_apply]
  congr 1
  refine Finsupp.lhom_ext fun r S => ?_
  rw [LinearMap.smul_apply]
  simp only [tot, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.comp_apply, Pi.smul_apply,
    LinearMap.smul_apply, smul_sum]

theorem tot_single (F : Rest R A D) (r : ℕ) (S : State R) : tot G V i₀ F (.single r S) =
    ∑ i : nms r → Fin D, F r (names (nms r) i₀ i) (val G V (names (nms r) i₀ i) S) := by
  rw [tot, Finsupp.lsum_single, LinearMap.sum_apply]
  rfl

theorem Kills.mono {g h : ℕ} {F : Rest R A D} (hF : Kills G τ g F) (hg : g ≤ h) :
    Kills G τ h F := fun r β x hx => hF r β x (null_mono hg hx)

omit [Invertible (2 : R)] in
theorem Good.anti {P' : Finset ℕ} {X : Cols R} (hX : Good P X) (h : P' ⊆ P) : Good P' X :=
  fun r hr => ⟨⟨(hX r hr).1.1, fun s hs => (hX r hr).1.2 s (h hs)⟩, (hX r hr).2⟩

omit [Invertible (2 : R)] in
theorem Good.add {X Y : Cols R} (hX : Good P X) (hY : Good P Y) : Good P (X + Y) := by
  intro r h
  by_cases h1 : X r = 0
  · have h2 : Y r ≠ 0 := fun h2 => h (by rw [Finsupp.add_apply, h1, h2, add_zero])
    rw [Finsupp.add_apply, h1, zero_add]
    exact hY r h2
  · refine ⟨(hX r h1).1, Submodule.add_mem _ (hX r h1).2 ?_⟩
    by_cases h2 : Y r = 0
    · rw [h2]
      exact Submodule.zero_mem _
    · exact (hY r h2).2

omit [Invertible (2 : R)] in
theorem good_zero : Good P (0 : Cols R) := fun _ h => absurd rfl h

omit [Invertible (2 : R)] in
theorem Good.smul {X : Cols R} (c : R) (hX : Good P X) : Good P (c • X) := fun r h =>
  have h1 : X r ≠ 0 := fun h1 => h (by rw [Finsupp.smul_apply, h1, smul_zero])
  ⟨(hX r h1).1, Submodule.smul_mem _ _ (hX r h1).2⟩

omit [Invertible (2 : R)] in
theorem Good.sub {X Y : Cols R} (hX : Good P X) (hY : Good P Y) : Good P (X - Y) := by
  have h : X - Y = X + (-1 : R) • Y := by
    ext r c
    simp [sub_eq_add_neg]
  rw [h]
  exact hX.add (hY.smul _)

omit [Invertible (2 : R)] in
theorem good_sum {ι : Type*} (s : Finset ι) (f : ι → Cols R) (h : ∀ i ∈ s, Good P (f i)) :
    Good P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact good_zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit [Invertible (2 : R)] in
theorem good_single {r : ℕ} {S : State R} (hr : Fine r ∧ ∀ s ∈ P, dg r s ≠ 0)
    (hS : S ∈ Leg R (opn r)) : Good P (.single r S) := by
  intro r' h
  obtain rfl : r = r' := by
    by_contra hne
    exact h (Finsupp.single_eq_of_ne (Ne.symm hne))
  rw [Finsupp.single_eq_same]
  exact ⟨hr, hS⟩

omit [Invertible (2 : R)] in
/-- Statements on the states of a good family. -/
theorem Good.induct {X : Cols R} (hX : Good P X) {f g : Cols R →ₗ[R] R}
    (h : ∀ r S, (Fine r ∧ ∀ s ∈ P, dg r s ≠ 0) → S ∈ Leg R (opn r) →
      f (.single r S) = g (.single r S)) : f X = g X := by
  rw [← Finsupp.sum_single X, Finsupp.sum, map_sum, map_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨h1, h2⟩ := hX r (Finsupp.mem_support_iff.1 hr)
  exact h r _ h1 h2

omit [Invertible (2 : R)] in
theorem Good.map {P' : Finset ℕ} {X : Cols R} (hX : Good P X) {f : Cols R →ₗ[R] Cols R}
    (h : ∀ r S, (Fine r ∧ ∀ s ∈ P, dg r s ≠ 0) → S ∈ Leg R (opn r) →
      Good P' (f (.single r S))) : Good P' (f X) := by
  rw [← Finsupp.sum_single X, Finsupp.sum, map_sum]
  refine good_sum _ _ fun r hr => ?_
  obtain ⟨h1, h2⟩ := hX r (Finsupp.mem_support_iff.1 hr)
  exact h r _ h1 h2

/-! ### Steps that read a letter -/

variable (G τ V)

/-- A step on states that depends on the letter `z`. Up to matrices that do not contribute if at
most `g` vectors follow, it is the linear map `Φ z β`. A letter `8 + q` opens the index `q`, and a
letter `6 + q` closes it, with the sum over its directions. -/
structure IsStep (g : ℕ) (f : ℕ → State R →ₗ[R] State R) (Φ : ℕ → (ℕ → Fin D) → A →ₗ[R] A) :
    Prop where
  vec : ∀ {z o} {S : State R}, z = 1 ∨ z = 3 ∨ z = 5 → S ∈ Leg R o → f z S ∈ Leg R o ∧
    ∀ β, val G V β (f z S) - Φ z β (val G V β S) ∈ Null G τ g
  first : ∀ {q o} {S : State R}, q < 2 → o q = false → S ∈ Leg R o →
    f (8 + q) S ∈ Leg R (Function.update o q true) ∧
      ∀ β, val G V β (f (8 + q) S) - Φ (8 + q) β (val G V β S) ∈ Null G τ g
  second : ∀ {q o} {S : State R}, q < 2 → o q = true → S ∈ Leg R o →
    f (6 + q) S ∈ Leg R (Function.update o q false) ∧
      ∀ β, val G V β (f (6 + q) S) - ∑ a, Φ (6 + q) (Function.update β q a)
        (val G V (Function.update β q a) S) ∈ Null G τ g

variable {G τ V}

/-- What follows a step that reads the letter at the site `s`. -/
def after (s : ℕ) (Φ : ℕ → (ℕ → Fin D) → A →ₗ[R] A) (F : Rest R A D) : Rest R A D :=
  fun r β => F (pass r s) β ∘ₗ Φ (dg r s) β

theorem site_cases {r s : ℕ} (hr : Fine r) (hs : s < 5) (h0 : dg r s ≠ 0) :
    (dg r s = 1 ∨ dg r s = 3 ∨ dg r s = 5) ∨
    (∃ q < 2, dg r s = 8 + q) ∨ ∃ q < 2, dg r s = 6 + q := by
  have h := hr.le s hs
  have h' := hr.odd s hs
  rcases Nat.lt_or_ge (dg r s) 6 with h1 | h1
  · exact .inl (by omega)
  rcases Nat.lt_or_ge (dg r s) 8 with h2 | h2
  · exact .inr (.inr ⟨dg r s - 6, by omega, by omega⟩)
  · exact .inr (.inl ⟨dg r s - 8, by omega, by omega⟩)

omit [Invertible (2 : R)] in
theorem each_single (s : ℕ) (f : ℕ → State R →ₗ[R] State R) (r : ℕ) (S : State R) :
    each s f (.single r S) = .single (pass r s) (f (dg r s) S) := by
  rw [each, Finsupp.lsum_single]
  rfl

theorem good_each {g s : ℕ} {f : ℕ → State R →ₗ[R] State R} {Φ : ℕ → (ℕ → Fin D) → A →ₗ[R] A}
    (h : IsStep G τ V g f Φ) (hs : s < 5) (hP : s ∈ P) {X : Cols R} (hX : Good P X) :
    Good (P.erase s) (each s f X) := by
  refine hX.map fun r S hr hS => ?_
  rw [each_single]
  obtain ⟨hr, h0⟩ := hr
  refine good_single ⟨fine_pass hr hs, fun t ht => ?_⟩ ?_
  · obtain ⟨h5, h6⟩ := mem_erase.1 ht
    have h7 := h0 t h6
    by_cases h8 : t < 5
    · rw [dg_pass hr hs h8, ite_eq_right h5]
      split_ifs <;> omega
    · have h9 : dg r t = 0 := by
        rw [dg, Nat.div_eq_of_lt (hr.lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
      exact absurd h9 h7
  rcases site_cases hr hs (h0 s hP) with h1 | ⟨q, hq, h1⟩ | ⟨q, hq, h1⟩
  · rw [(opn_other hr hs (by omega)).1]
    exact (h.vec h1 hS).1
  · obtain ⟨h2, h3, -⟩ := opn_first hr hs hq h1
    rw [h3, h1]
    exact (h.first hq h2 hS).1
  · obtain ⟨h2, h3, -⟩ := opn_second hr hs hq h1
    rw [h3, h1]
    exact (h.second hq h2 hS).1

/-- **A step that reads a letter**: the sum over all states and directions, in terms of the states
before the step. -/
theorem tot_each {g s : ℕ} {f : ℕ → State R →ₗ[R] State R} {Φ : ℕ → (ℕ → Fin D) → A →ₗ[R] A}
    (h : IsStep G τ V g f Φ) (hs : s < 5) (hP : s ∈ P) {F : Rest R A D} (hF : Kills G τ g F)
    (hL : Local F) {X : Cols R} (hX : Good P X) :
    tot G V i₀ F (each s f X) = tot G V i₀ (after s Φ F) X := by
  have key (r β) {x y : A} (hxy : x - y ∈ Null G τ g) : F r β x = F r β y := by
    rw [← sub_eq_zero, ← map_sub]
    exact hF r β _ hxy
  refine hX.induct (f := tot G V i₀ F ∘ₗ each s f) fun r S hr hS => ?_
  obtain ⟨hr, h0⟩ := hr
  rw [LinearMap.comp_apply, each_single, tot_single, tot_single]
  rcases site_cases hr hs (h0 s hP) with h1 | ⟨q, hq, h1⟩ | ⟨q, hq, h1⟩
  · rw [(opn_other hr hs (by omega)).2]
    exact sum_congr rfl fun i _ => key _ _ ((h.vec h1 hS).2 _)
  · obtain ⟨h2, -, h3⟩ := opn_first hr hs hq h1
    rw [h3]
    refine sum_congr rfl fun i _ => ?_
    rw [after, LinearMap.comp_apply, h1]
    exact key _ _ ((h.first hq h2 hS).2 _)
  · obtain ⟨h2, -, h3, h4⟩ := opn_second hr hs hq h1
    rw [h4, sum_names h3 i₀ fun β => after s Φ F r β (val G V β S)]
    refine sum_congr rfl fun i _ => ?_
    rw [h1, key _ _ ((h.second hq h2 hS).2 _), map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [after, LinearMap.comp_apply, h1]
    refine congrArg (fun f : A →ₗ[R] R => f _) (hL _ _ _ (fine_pass hr hs) fun i hi => ?_)
    rw [Function.update_of_ne]
    rintro rfl
    exact h3 hi

/-! ### Steps without a letter -/

omit [Invertible (2 : R)] in
theorem all_single (f : State R →ₗ[R] State R) (r : ℕ) (S : State R) :
    all f (.single r S) = .single r (f S) := by
  rw [all, Finsupp.lsum_single]
  rfl

omit [Invertible (2 : R)] in
theorem good_all {f : State R →ₗ[R] State R} (h : ∀ o, ∀ S ∈ Leg R o, f S ∈ Leg R o)
    {X : Cols R} (hX : Good P X) : Good P (all f X) := by
  refine hX.map fun r S hr hS => ?_
  rw [all_single]
  exact good_single hr (h _ _ hS)

/-- **A step without a letter.** -/
theorem tot_all {g : ℕ} {f : State R →ₗ[R] State R} {φ : A →ₗ[R] A}
    (h : ∀ o, ∀ S ∈ Leg R o, ∀ β, val G V β (f S) - φ (val G V β S) ∈ Null G τ g)
    {F : Rest R A D} (hF : Kills G τ g F) {X : Cols R} (hX : Good P X) :
    tot G V i₀ F (all f X) = tot G V i₀ (fun r β => F r β ∘ₗ φ) X := by
  refine hX.induct (f := tot G V i₀ F ∘ₗ all f) fun r S hr hS => ?_
  rw [LinearMap.comp_apply, all_single, tot_single, tot_single]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  exact hF _ _ _ (h _ _ hS _)

end QED.FourLoop.TraceBlade.Code

end
