/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceCols

/-!
# A line with all insertions, on the states of all words

* `IsData`: the data of the program belong to vectors;
* `letterAt`: the vector whose slash is the matrix of a letter; an index is a direction;
* `step_letter`, `step_comp`: the matrix of a letter, and the component of a vector in its place;
* `tot_propC`, `tot_cutC`, `tot_letterC`, `tot_compC`: the change of the sum over all states;
* `totQ`, `onLine`, `tot_lineC`: **the four families after a line with all insertions**: what
  follows the line is changed by the matrices of the line;
* `good_lineC`: the four families stay legal.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.FourLoop.TraceModel (State Vect Cols Quad each all dg dg_pass pass pass_comm Fine compS
  compC cutC Data vect gam close mark subst fine_pass)

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D}
  [Invertible (2 : R)] {τ : A →ₗ[R] R} {V : ℕ → Fin D → R} {i₀ : Fin D} {P : Finset ℕ}

/-- **The data of the program belong to vectors**: `V` are the generators, `W z` is the vector of
the letter `z`, `Q i` is the momentum of the line `i`, and `e i z` is the scalar product of `Q i`
with `W z`. -/
structure IsData (V : ℕ → Fin D → R) (W Q : ℕ → Fin D → R) (e : ℕ → ℕ → R) (E : Data R) :
    Prop where
  dim : E.dim = D
  basis : ∀ i < 5, IsVect V (E.basis i) (V i)
  k1 : IsVect V E.k1 (W 1)
  k3 : IsVect V E.k3 (W 3)
  pv : IsVect V E.pv (W 5)
  line : ∀ i < 6, IsVect V (E.line i) (Q i)
  prod : ∀ i < 6, ∀ z, z = 1 ∨ z = 3 ∨ z = 5 → e i z = ∑ a, Q i a * W z a

/-- The vector whose slash is the matrix of the letter `z`. -/
def letterAt (W : ℕ → Fin D → R) (z : ℕ) (β : ℕ → Fin D) : Fin D → R :=
  if z ≤ 5 then W z else Pi.single (β (if z ≤ 7 then z - 6 else z - 8)) 1

omit [Invertible (2 : R)] in
theorem letterAt_vec (W : ℕ → Fin D → R) {z : ℕ} (hz : z ≤ 5) (β : ℕ → Fin D) :
    letterAt W z β = W z := ite_eq_left hz

omit [Invertible (2 : R)] in
theorem letterAt_second (W : ℕ → Fin D → R) {q : ℕ} (hq : q < 2) (β : ℕ → Fin D) :
    letterAt W (6 + q) β = Pi.single (β q) 1 := by
  rw [letterAt, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

omit [Invertible (2 : R)] in
theorem letterAt_first (W : ℕ → Fin D → R) (q : ℕ) (β : ℕ → Fin D) :
    letterAt W (8 + q) β = Pi.single (β q) 1 := by
  rw [letterAt, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

variable (G) in
/-- The product with the matrix of a letter from the right. -/
noncomputable def mulLetter (W : ℕ → Fin D → R) (z : ℕ) (β : ℕ → Fin D) : A →ₗ[R] A :=
  LinearMap.mulRight R (G.slash (letterAt W z β))

/-- The scalar product of a vector with the vector of a letter. -/
def dotLetter (W : ℕ → Fin D → R) (u : Fin D → R) (z : ℕ) (β : ℕ → Fin D) : R :=
  ∑ a, u a * letterAt W z β a

section Steps

variable [IsDomain R] [CharZero R] (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x))
  {W Q : ℕ → Fin D → R} {e : ℕ → ℕ → R} {E : Data R} (hE : IsData V W Q e E)

include hD hτ hE

/-- **The matrix of a letter.** -/
theorem step_letter (g : ℕ) : IsStep G τ V g (E.letterS g) (mulLetter G W) where
  vec := by
    intro z o S hz hS
    have h1 : E.letterS g z = vect g 0 (E.vecOf z) := by
      rw [Data.letterS, ite_eq_left (by omega)]
    have h2 : IsVect V (E.vecOf z) (W z) := by
      rcases hz with rfl | rfl | rfl
      · exact hE.k1
      · exact hE.k3
      · exact hE.pv
    rw [h1]
    refine ⟨leg_vect g 0 _ hS, fun β => ?_⟩
    have h3 := near_vect (G := G) β hD hτ g 0 h2 hS
    rw [pow_zero, one_smul] at h3
    rw [mulLetter, letterAt_vec W (by omega)]
    exact SModEq.sub_mem.1 h3
  first := by
    intro q o S hq ho hS
    have h1 : E.letterS g (8 + q) = gam g q := by
      rw [Data.letterS, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [h1]
    refine ⟨leg_gam g hq ho hS, fun β => ?_⟩
    rw [mulLetter, letterAt_first, G.slash_single]
    exact SModEq.sub_mem.1 (near_gam β hD hτ g hq ho hS)
  second := by
    intro q o S hq ho hS
    have h1 : E.letterS g (6 + q) = close (D : R) E.basis g q := by
      rw [Data.letterS, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
        hE.dim]
    rw [h1]
    refine ⟨leg_close _ _ g hq ho hS, fun β => ?_⟩
    simp only [mulLetter, letterAt_second W hq, G.slash_single, Function.update_self]
    exact SModEq.sub_mem.1 (near_close β hD hτ hq ho hE.basis g hS)

omit hD hτ [IsDomain R] [CharZero R] in
/-- **The component of the momentum of a line in place of a letter.** -/
theorem step_comp (g : ℕ) {i : ℕ} (hi : i < 6) : IsStep G τ V g (compS (E.line i) (e i))
    (fun z β => dotLetter W (Q i) z β • LinearMap.id) where
  vec := by
    intro z o S hz hS
    rw [compS, ite_eq_left (by omega)]
    refine ⟨Submodule.smul_mem _ _ hS, fun β => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
      map_smul, dotLetter, letterAt_vec W (by omega), hE.prod i hi z hz, sub_self]
    exact Submodule.zero_mem _
  first := by
    intro q o S hq ho hS
    rw [compS, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    refine ⟨leg_mark 0 hq ho _ hS, fun β => ?_⟩
    rw [val_mark β hq ho (hE.line i hi).comp hS, pow_zero, one_mul, LinearMap.smul_apply,
      LinearMap.id_apply, dotLetter, letterAt_first, sum_mul_single, sub_self]
    exact Submodule.zero_mem _
  second := by
    intro q o S hq ho hS
    rw [compS, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    refine ⟨leg_subst hq ho _ hS, fun β => ?_⟩
    rw [val_subst β hq ho (hE.line i hi) hS]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, dotLetter, letterAt_second W hq,
      sum_mul_single, Function.update_self, sub_self]
    exact Submodule.zero_mem _

/-- The numerator of the line `i`. -/
theorem tot_propC {g h i : ℕ} (hi : i < 6) (hg : g ≤ h) {F : Rest R A D} (hF : Kills G τ g F)
    {X : Cols R} (hX : Good P X) : tot G V i₀ F (E.propC h i X) = tot G V i₀ (fun r β =>
      F r β ∘ₗ LinearMap.mulRight R (E.mass • (1 : A) - G.slash (Q i))) X := by
  refine tot_all (fun o S hS β => ?_) (hF.mono hg) hX
  have h1 := near_vect (G := G) β hD hτ h 1 (hE.line i hi) hS
  have h2 := near_cut (G := G) (V := V) β hD hτ h hS
  have h3 := (h2.smul E.mass).add h1
  rw [pow_one, neg_smul, one_smul] at h3
  rw [← SModEq.sub_mem]
  convert h3 using 1
  · rw [Data.prop, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  · rw [LinearMap.mulRight_apply, mul_sub, mul_smul_comm, mul_one, sub_eq_add_neg]

omit hE in
theorem tot_cutC {g h : ℕ} (hg : g ≤ h) {F : Rest R A D} (hF : Kills G τ g F)
    {X : Cols R} (hX : Good P X) : tot G V i₀ F (cutC h X) = tot G V i₀ F X := by
  refine (tot_all (φ := LinearMap.id) (fun o S hS β => ?_) (hF.mono hg) hX).trans rfl
  exact SModEq.sub_mem.1 (near_cut β hD hτ h hS)

theorem tot_letterC {g h s : ℕ} (hs : s < 5) (hP : s ∈ P) (hg : g ≤ h) {F : Rest R A D}
    (hF : Kills G τ g F) (hL : Local F) {X : Cols R} (hX : Good P X) :
    tot G V i₀ F (E.letterC h s X) = tot G V i₀ (after s (mulLetter G W) F) X :=
  tot_each (step_letter hD hτ hE h) hs hP (hF.mono hg) hL hX

omit hD hτ [IsDomain R] [CharZero R] in
theorem tot_compC {g s i : ℕ} (hi : i < 6) (hs : s < 5) (hP : s ∈ P) {F : Rest R A D}
    (hF : Kills G τ g F) (hL : Local F) {X : Cols R} (hX : Good P X) :
    tot G V i₀ F (compC (E.line i) (e i) s X) = tot G V i₀ (after s (fun z β =>
      dotLetter W (Q i) z β • LinearMap.id) F) X :=
  tot_each (step_comp hE g hi) hs hP hF hL hX

/-! ### The states stay legal -/

omit hE [IsDomain R] [CharZero R] hD hτ [Invertible (2 : R)] in
theorem good_propC (g i : ℕ) {X : Cols R} (hX : Good P X) : Good P (E.propC g i X) := by
  refine good_all (fun o S hS => ?_) hX
  rw [Data.prop, LinearMap.add_apply, LinearMap.smul_apply]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (leg_cut g hS)) (leg_vect g 1 _ hS)

omit hE [IsDomain R] [CharZero R] hD hτ [Invertible (2 : R)] in
theorem good_cutC (g : ℕ) {X : Cols R} (hX : Good P X) : Good P (cutC g X) :=
  good_all (fun _ _ hS => leg_cut g hS) hX

variable (G) in
include G in
theorem good_letterC (g : ℕ) {s : ℕ} (hs : s < 5) (hP : s ∈ P) {X : Cols R} (hX : Good P X) :
    Good (P.erase s) (E.letterC g s X) := good_each (step_letter (G := G) hD hτ hE g) hs hP hX

omit hD hτ [IsDomain R] [CharZero R] in
variable (G τ) in
include G τ in
theorem good_compC {i s : ℕ} (hi : i < 6) (hs : s < 5) (hP : s ∈ P) {X : Cols R}
    (hX : Good P X) : Good (P.erase s) (compC (E.line i) (e i) s X) :=
  good_each (step_comp (G := G) (τ := τ) hE 0 hi) hs hP hX

end Steps

/-! ### What follows a step -/

section Rest

theorem kills_after_letter {g : ℕ} {F : Rest R A D} (hF : Kills G τ g F) (W : ℕ → Fin D → R)
    (s : ℕ) : Kills G τ (g + 1) (after s (mulLetter G W) F) :=
  fun _ _ _ hx => hF _ _ _ (null_slash hx _)

theorem kills_after_dot {g : ℕ} {F : Rest R A D} (hF : Kills G τ g F)
    (c : ℕ → (ℕ → Fin D) → R) (s : ℕ) :
    Kills G τ g (after s (fun z β => c z β • LinearMap.id) F) :=
  fun _ _ _ hx => hF _ _ _ (Submodule.smul_mem _ _ hx)

theorem kills_prop {g : ℕ} {F : Rest R A D} (hF : Kills G τ g F) (m : R) (u : Fin D → R) :
    Kills G τ (g + 1) fun r β => F r β ∘ₗ LinearMap.mulRight R (m • (1 : A) - G.slash u) := by
  intro r β x hx
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_sub, mul_smul_comm, mul_one]
  exact hF _ _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (null_mono (Nat.le_succ g) hx))
    (null_slash hx _))

omit [Invertible (2 : R)] in
theorem local_prop {F : Rest R A D} (hF : Local F) (φ : A →ₗ[R] A) :
    Local fun r β => F r β ∘ₗ φ := fun r β β' hr h => by
  change F r β ∘ₗ φ = F r β' ∘ₗ φ
  rw [hF r β β' hr h]

omit [Invertible (2 : R)] in
/-- What follows a step depends only on the indices that occur, if the step depends only on the
index of its letter. -/
theorem local_after {F : Rest R A D} (hF : Local F) {s : ℕ} (hs : s < 5)
    {Φ : ℕ → (ℕ → Fin D) → A →ₗ[R] A}
    (hΦ : ∀ z β β', z ≤ 9 → (∀ i < 2, z = 8 + i ∨ z = 6 + i → β i = β' i) →
      Φ z β = Φ z β') :
    Local (after s Φ F) := by
  intro r β β' hr h
  have h1 : nms (pass r s) ⊆ nms r ∧ ∀ i < 2, dg r s = 8 + i ∨ dg r s = 6 + i → i ∈ nms r := by
    have h9 := hr.le s hs
    rcases Nat.lt_or_ge (dg r s) 6 with h2 | h2
    · refine ⟨(opn_other hr hs (by omega)).2.subset, fun i _ h3 => by omega⟩
    rcases Nat.lt_or_ge (dg r s) 8 with h3 | h3
    · obtain ⟨-, -, -, h4⟩ := opn_second (q := dg r s - 6) hr hs (by omega) (by omega)
      rw [h4]
      refine ⟨subset_insert _ _, fun i _ h5 => ?_⟩
      rw [show i = dg r s - 6 by omega]
      exact mem_insert_self _ _
    · have h5 : dg r s = 8 + (dg r s - 8) := by omega
      refine ⟨(opn_first hr hs (by omega) h5).2.2.subset, fun i hi h6 => ?_⟩
      rw [show i = dg r s - 8 by omega, mem_nms (by omega)]
      exact (TraceModel.pass_first hr hs (by omega) h5).2.2.1
  rw [after, after, hF _ β β' (fine_pass hr hs) fun i hi => h i (h1.1 hi),
    hΦ _ β β' (hr.le s hs) fun i hi h2 => h i (h1.2 i hi h2)]

omit [Invertible (2 : R)] in
theorem letterAt_congr (W : ℕ → Fin D → R) (z : ℕ) (β β' : ℕ → Fin D)
    (h : ∀ i < 2, z = 8 + i ∨ z = 6 + i → β i = β' i) (hz : z ≤ 9) :
    letterAt W z β = letterAt W z β' := by
  rw [letterAt, letterAt]
  split_ifs with h1 h2
  · rfl
  · rw [h (z - 6) (by omega) (by omega)]
  · rw [h (z - 8) (by omega) (by omega)]

end Rest

end QED.FourLoop.TraceBlade.Code

end
