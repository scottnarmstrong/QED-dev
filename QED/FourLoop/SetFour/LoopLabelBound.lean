/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopLabelGamma
public import QED.FourLoop.SetFour.LoopLabelPlace
import Mathlib.Tactic.NoncommRing

/-!
# The bound of each place of the inner photon, for matrices of any size

The bounds of the subtracted loop with five sites use only the norms of the matrices and one
identity for the propagator. So they hold for any number `D` of directions of the indices and
matrices of any size, while the momenta have four components.

* `Frame`: the matrices of the sites, the propagators and the slashes, with their bounds;
* `Frame.place`: the term of `Joint.subFive` at one place of the inner photon, for a frame;
* `Frame.norm_place_le`: its bound by the weights of the lines;
* `Frame.integrable_place`: absolute convergence in both momenta together;
* `frameE`: the matrices `gammaE`, with `frameE_place` and `integrable_subPlace`;
* `frame16`: the seven matrices `gamma16`.
-/

@[expose] public section

open MeasureTheory Matrix
open QED.TotalProof.Lbl
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.LoopB.Labels

open QED.FourLoop.Ring

/-! ### Definitions -/

/-- The matrices of a loop: `site a` for the direction `a`, `line p` for the propagator and
`slash p` for the momentum. -/
structure Frame (D : ℕ) (n : Type*) [Fintype n] [DecidableEq n] where
  site : Fin D → Matrix n n ℂ
  line : E4 → Matrix n n ℂ
  slash : E4 → Matrix n n ℂ
  site_le : ∀ a, ‖site a‖ ≤ 1
  line_le : ∀ p, ‖line p‖ ≤ ‖propE p‖
  slash_le : ∀ p, ‖slash p‖ ≤ ‖slashE (castE p)‖
  step : ∀ p l, line (p + l) = line l - line l * slash p * line (p + l)
  continuous_line : Continuous line
  continuous_slash : Continuous slash

/-- The trace of a loop with five sites `N` and the lines `S`. -/
noncomputable def fiveOf {n : Type*} [Fintype n] (N S : Fin 5 → Matrix n n ℂ) : ℂ :=
  (N 0 * S 0 * (N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4))))).trace

private theorem norm_trace_le' {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ‖A.trace‖ ≤ Fintype.card n * ‖A‖ := by
  have h (i : n) : ‖A i i‖ ≤ ‖A‖ := by
    rw [Matrix.linfty_opNorm_def, ← coe_nnnorm, NNReal.coe_le_coe]
    exact (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
  calc ‖A.trace‖ ≤ ∑ _i : n, ‖A‖ := norm_sum_le_of_le _ fun i _ => h i
    _ = _ := by simp

private theorem five_le {n : Type*} [Fintype n] {N S : Fin 5 → Matrix n n ℂ} {f : Fin 5 → ℝ}
    (h : ∀ i, ‖N i * S i‖ ≤ f i) : ‖fiveOf N S‖ ≤ Fintype.card n * ∏ i, f i := by
  refine (norm_trace_le' _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [Fin.prod_univ_five]
  refine (norm_mul_le_of_le (h 0) (norm_mul_le_of_le (h 1) (norm_mul_le_of_le (h 2)
    (norm_mul_le_of_le (h 3) (h 4))))).trans_eq (by ring)

/-- The common bound of the three kinds of corrections. -/
private theorem common {K a b c : ℝ} {P : Fin 5 → E4} {l : E4} (h : Joint.LineBounds K a b c P l)
    {N D : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D) {k : ℕ} (hk : k ≤ 11) {x : ℝ} (hx : 0 ≤ x)
    (h1 : x ≤ b ^ 2 * c + b * c ^ 2 + c ^ 3) : N * (D * (K ^ k * (a ^ 4 * x))) ≤
      N * D * K ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  have h2 := h.ha
  have h0 := zero_le_one.trans h.one_le
  calc _ = N * D * K ^ k * (a ^ 4 * x) := by ring
    _ ≤ _ := by
      gcongr
      exact h.one_le

private theorem continuous_five {n X : Type*} [Fintype n] [TopologicalSpace X]
    {N S : X → Fin 5 → Matrix n n ℂ}
    (hN : Continuous N) (hS : Continuous S) : Continuous fun x => fiveOf (N x) (S x) := by
  have f (i : Fin 5) := ((continuous_apply i).comp hN).matrix_mul ((continuous_apply i).comp hS)
  exact ((f 0).matrix_mul ((f 1).matrix_mul ((f 2).matrix_mul
    ((f 3).matrix_mul (f 4))))).matrix_trace

namespace Frame

variable {D : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (F : Frame D n)

/-- The self-energy without its two lowest orders in `p`, at the inner momentum `l`. -/
noncomputable def self (p l : E4) : Matrix n n ℂ := ∑ ν, F.site ν *
  (F.line l * F.slash p * F.line l * F.slash p * F.line (p + l)) * F.site ν

/-- The vertex correction, at the inner momentum `l`. -/
noncomputable def vert (N : Matrix n n ℂ) (p p' l : E4) : Matrix n n ℂ :=
  ∑ ν, F.site ν * F.line (p + l) * N * F.line (p' + l) * F.site ν

/-- The inner photon around the sites `j` and `j + 1`. -/
noncomputable def pair (m : Fin 5 → Fin D) (P : Fin 5 → E4) (l : E4) (j : Fin 5) : ℂ :=
  ∑ ν, fiveOf
    (Function.update (Function.update (fun i => F.site (m i)) j
      (F.site ν * F.line (P (j - 1) + l) * F.site (m j))) (j + 1)
        (F.site (m (j + 1)) * F.line (P (j + 1) + l) * F.site ν))
    (Function.update (fun i => F.line (P i)) j (F.line (P j + l)))

/-- **The term of the subtracted loop at one place** of the inner photon. -/
noncomputable def place (m : Fin 5 → Fin D) (P : Fin 5 → E4) (l : E4) (p : Place) : ℂ :=
  ![fiveOf (fun i => F.site (m i)) (Function.update (fun i => F.line (P i)) p.2
      (F.line (P p.2) * F.self (P p.2) l * F.line (P p.2))),
    fiveOf (Function.update (fun i => F.site (m i)) p.2
      (F.vert (F.site (m p.2)) (P (p.2 - 1)) (P p.2) l - F.vert (F.site (m p.2)) 0 0 l))
        fun i => F.line (P i),
    F.pair m P l p.2] p.1

theorem place_zero (m : Fin 5 → Fin D) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    F.place m P l (0, j) = fiveOf (fun i => F.site (m i)) (Function.update (fun i => F.line (P i))
      j (F.line (P j) * F.self (P j) l * F.line (P j))) := rfl

theorem place_one (m : Fin 5 → Fin D) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    F.place m P l (1, j) = fiveOf (Function.update (fun i => F.site (m i)) j
      (F.vert (F.site (m j)) (P (j - 1)) (P j) l - F.vert (F.site (m j)) 0 0 l))
        fun i => F.line (P i) := rfl

theorem place_two (m : Fin 5 → Fin D) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    F.place m P l (2, j) = F.pair m P l j := rfl

/-- A statement about all places, by the three kinds. -/
theorem _root_.QED.FourLoop.LoopB.Labels.Place.cases {p : Place → Prop} (h0 : ∀ j, p (0, j))
    (h1 : ∀ j, p (1, j)) (h2 : ∀ j, p (2, j)) : ∀ x, p x := by
  rintro ⟨i, j⟩
  revert i
  exact Fin.forall_fin_succ.2 ⟨h0 j, Fin.forall_fin_two.2 ⟨h1 j, h2 j⟩⟩

/-! ### Bounds -/

private theorem site_mul_le (a : Fin D) (A : Matrix n n ℂ) : ‖F.site a * A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (F.site_le a))

private theorem mul_site_le (a : Fin D) (A : Matrix n n ℂ) : ‖A * F.site a‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (F.site_le a))

private theorem sum_le {X : Type*} [SeminormedAddCommGroup X] {f : Fin D → X} {c : ℝ}
    (h : ∀ ν, ‖f ν‖ ≤ c) : ‖∑ ν, f ν‖ ≤ D * c :=
  (norm_sum_le_of_le _ fun ν _ => h ν).trans_eq (by simp)

private theorem prod_one (j : Fin 5) (x y : ℝ) :
    ∏ i, (if i = j then x else y) = x * y ^ 4 := by
  fin_cases j <;> simp [Fin.prod_univ_five] <;> ring

private theorem prod_two (j : Fin 5) (x y z : ℝ) :
    ∏ i, (if i = j then x else if i = j + 1 then y else z) = x * y * z ^ 3 := by
  fin_cases j <;> simp [Fin.prod_univ_five] <;> ring

section Bounds

variable {K a b c : ℝ} {P : Fin 5 → E4} {l : E4} (h : Joint.LineBounds K a b c P l)
  (m : Fin 5 → Fin D) (j : Fin 5)

include h

private theorem outer (i : Fin 5) : ‖F.line (P i)‖ ≤ K * a := (F.line_le _).trans (h.outer i)

private theorem inner (i : Fin 5) : ‖F.line (P i + l)‖ ≤ K * c := (F.line_le _).trans (h.inner i)

private theorem photon : ‖F.line l‖ ≤ K * b := (F.line_le _).trans h.photon

private theorem slash' (i : Fin 5) : ‖F.slash (P i)‖ ≤ K * a⁻¹ :=
  (F.slash_le _).trans (h.slash i)

private theorem plain (i : Fin 5) : ‖F.site (m i) * F.line (P i)‖ ≤ K * a :=
  (F.site_mul_le _ _).trans (F.outer h i)

private theorem self_le : ‖F.self (P j) l‖ ≤ D * (K ^ 5 * (a⁻¹ ^ 2 * (b ^ 2 * c))) := by
  refine sum_le fun ν => (F.mul_site_le ν _).trans ((F.site_mul_le ν _).trans ?_)
  refine (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (F.photon h)
    (F.slash' h j)) (F.photon h)) (F.slash' h j)) (F.inner h j)).trans (le_of_eq ?_)
  ring

private theorem diff_le (i : Fin 5) :
    ‖F.line (P i + l) - F.line l‖ ≤ K ^ 3 * (a⁻¹ * (b * c)) := by
  have e : F.line (P i + l) - F.line l = -(F.line l * F.slash (P i) * F.line (P i + l)) := by
    conv_lhs => rw [F.step]
    abel
  rw [e, norm_neg]
  exact (norm_mul_le_of_le (norm_mul_le_of_le (F.photon h) (F.slash' h i))
    (F.inner h i)).trans_eq (by ring)

private theorem vert_le (i : Fin 5) :
    ‖F.vert (F.site (m j)) (P i) (P j) l - F.vert (F.site (m j)) 0 0 l‖ ≤
      D * (K ^ 4 * (a⁻¹ * (b * c ^ 2 + b ^ 2 * c))) := by
  have e : F.vert (F.site (m j)) (P i) (P j) l - F.vert (F.site (m j)) 0 0 l = ∑ ν, F.site ν *
      ((F.line (P i + l) - F.line l) * (F.site (m j) * F.line (P j + l)) +
        F.line l * (F.site (m j) * (F.line (P j + l) - F.line l))) * F.site ν := by
    rw [vert, vert, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [zero_add]
    noncomm_ring
  rw [e]
  refine sum_le fun ν => (F.mul_site_le ν _).trans ((F.site_mul_le ν _).trans ?_)
  refine (norm_add_le_of_le (norm_mul_le_of_le (F.diff_le h i) ((F.site_mul_le _ _).trans
    (F.inner h j))) (norm_mul_le_of_le (F.photon h) ((F.site_mul_le _ _).trans
      (F.diff_le h j)))).trans (le_of_eq ?_)
  ring

private theorem selfFive_le : ‖fiveOf (fun i => F.site (m i))
    (Function.update (fun i => F.line (P i)) j (F.line (P j) * F.self (P j) l * F.line (P j)))‖ ≤
      Fintype.card n * D * K ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  have h1 := h.ha
  have h2 := h.hb
  have h3 := h.hc
  refine (five_le (f := fun i => if i = j then
    K * a * (D * (K ^ 5 * (a⁻¹ ^ 2 * (b ^ 2 * c)))) * (K * a) else K * a) fun i => ?_).trans ?_
  · by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Function.update_self]
      exact (F.site_mul_le _ _).trans (norm_mul_le_of_le
        (norm_mul_le_of_le (F.outer h i) (F.self_le h i)) (F.outer h i))
    · rw [ite_eq_right hij, Function.update_of_ne hij]
      exact F.plain h m i
  · rw [prod_one]
    refine (le_of_eq ?_).trans (common h (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl
      (x := b ^ 2 * c) (by positivity) ?_)
    · field_simp
    · rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)

private theorem vertFive_le : ‖fiveOf (Function.update (fun i => F.site (m i)) j
    (F.vert (F.site (m j)) (P (j - 1)) (P j) l - F.vert (F.site (m j)) 0 0 l))
      (fun i => F.line (P i))‖ ≤
        Fintype.card n * D * K ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  have h1 := h.ha
  have h2 := h.hb
  have h3 := h.hc
  refine (five_le (f := fun i => if i = j then
    D * (K ^ 4 * (a⁻¹ * (b * c ^ 2 + b ^ 2 * c))) * (K * a) else K * a) fun i => ?_).trans ?_
  · by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Function.update_self]
      exact norm_mul_le_of_le (F.vert_le h m i (i - 1)) (F.outer h i)
    · rw [ite_eq_right hij, Function.update_of_ne hij]
      exact F.plain h m i
  · rw [prod_one]
    refine (le_of_eq ?_).trans (common h (Nat.cast_nonneg _) (Nat.cast_nonneg _) (k := 9)
      (by norm_num) (x := b ^ 2 * c + b * c ^ 2)
      (by positivity) (le_add_of_nonneg_right (by positivity)))
    field_simp
    ring

private theorem pair_le : ‖F.pair m P l j‖ ≤
    Fintype.card n * D * K ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  have h1 := h.ha
  have h2 := h.hb
  have h3 := h.hc
  have hj : j ≠ j + 1 := (by decide : ∀ j : Fin 5, j ≠ j + 1) j
  refine (sum_le (c := Fintype.card n * (K ^ 7 * (a ^ 4 * c ^ 3))) fun ν => ?_).trans ?_
  · refine (five_le (f := fun i => if i = j then K * c * (K * c) else
      if i = j + 1 then K * c * (K * a) else K * a) fun i => ?_).trans (le_of_eq ?_)
    · by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, Function.update_of_ne hj, Function.update_self, Function.update_self]
        exact norm_mul_le_of_le ((F.mul_site_le _ _).trans ((F.site_mul_le _ _).trans
          (F.inner h _))) (F.inner h i)
      · rw [ite_eq_right hij, Function.update_of_ne hij]
        by_cases hi : i = j + 1
        · subst hi
          rw [ite_eq_left rfl, Function.update_self]
          exact norm_mul_le_of_le ((F.mul_site_le _ _).trans ((F.site_mul_le _ _).trans
            (F.inner h _))) (F.outer h _)
        · rw [ite_eq_right hi, Function.update_of_ne hi, Function.update_of_ne hij]
          exact F.plain h m i
    · rw [prod_two]
      ring
  · refine (le_of_eq ?_).trans (common h (N := Fintype.card n) (D := D) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (k := 7) (by norm_num) (x := c ^ 3) (by positivity)
        (le_add_of_nonneg_left (by positivity)))
    ring

/-- **The bound at each place** by the weights of the lines. -/
theorem norm_place_le (p : Place) : ‖F.place m P l p‖ ≤
    Fintype.card n * D * K ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  induction p using Place.cases with
  | h0 j => exact F.selfFive_le h m j
  | h1 j => exact F.vertFive_le h m j
  | h2 j => exact F.pair_le h m j

end Bounds

/-! ### Continuity -/

private theorem continuous_self : Continuous fun x : E4 × E4 => F.self x.1 x.2 := by
  unfold self
  refine continuous_finsetSum _ fun ν _ => ?_
  have h1 := F.continuous_line.comp (continuous_snd (X := E4) (Y := E4))
  have h2 := F.continuous_slash.comp (continuous_fst (X := E4) (Y := E4))
  have h3 := F.continuous_line.comp (f := fun x : E4 × E4 => x.1 + x.2) (by fun_prop)
  exact (continuous_const.matrix_mul ((((h1.matrix_mul h2).matrix_mul h1).matrix_mul
    h2).matrix_mul h3)).matrix_mul continuous_const

private theorem continuous_vert (N : Matrix n n ℂ) : Continuous fun x : (E4 × E4) × E4 =>
    F.vert N x.1.1 x.1.2 x.2 := by
  unfold vert
  refine continuous_finsetSum _ fun ν _ => ?_
  have h1 := F.continuous_line.comp (f := fun x : (E4 × E4) × E4 => x.1.1 + x.2) (by fun_prop)
  have h2 := F.continuous_line.comp (f := fun x : (E4 × E4) × E4 => x.1.2 + x.2) (by fun_prop)
  exact (((continuous_const.matrix_mul h1).matrix_mul continuous_const).matrix_mul h2).matrix_mul
    continuous_const

/-- The term at each place is continuous in all momenta. -/
theorem continuous_place (m : Fin 5 → Fin D) (p : Place) :
    Continuous fun x : (Fin 5 → E4) × E4 => F.place m x.1 x.2 p := by
  have hP (i : Fin 5) : Continuous fun x : (Fin 5 → E4) × E4 => x.1 i := by fun_prop
  have hS : Continuous fun x : (Fin 5 → E4) × E4 => fun i => F.line (x.1 i) :=
    continuous_pi fun i => F.continuous_line.comp (hP i)
  have hl (i : Fin 5) : Continuous fun x : (Fin 5 → E4) × E4 => F.line (x.1 i + x.2) :=
    F.continuous_line.comp ((hP i).add continuous_snd)
  have hN : Continuous fun _ : (Fin 5 → E4) × E4 => fun i => F.site (m i) := continuous_const
  induction p using Place.cases with
  | h0 j =>
    simp only [place_zero]
    have e := F.continuous_self.comp (f := fun x : (Fin 5 → E4) × E4 => (x.1 j, x.2))
      ((hP j).prodMk continuous_snd)
    have e' := F.continuous_line.comp (hP j)
    exact continuous_five hN (hS.update j ((e'.matrix_mul e).matrix_mul e'))
  | h1 j =>
    simp only [place_one]
    have e := (F.continuous_vert (F.site (m j))).comp
      (f := fun x : (Fin 5 → E4) × E4 => ((x.1 (j - 1), x.1 j), x.2))
        (((hP (j - 1)).prodMk (hP j)).prodMk continuous_snd)
    have e' := (F.continuous_vert (F.site (m j))).comp
      (f := fun x : (Fin 5 → E4) × E4 => (((0 : E4), (0 : E4)), x.2)) (by fun_prop)
    exact continuous_five (hN.update j (e.sub e')) hS
  | h2 j =>
    simp only [place_two, pair]
    refine continuous_finsetSum _ fun ν _ => ?_
    have h3 : Continuous fun x : (Fin 5 → E4) × E4 =>
        F.site ν * F.line (x.1 (j - 1) + x.2) * F.site (m j) :=
      (continuous_const.matrix_mul (hl (j - 1))).matrix_mul continuous_const
    have h4 : Continuous fun x : (Fin 5 → E4) × E4 =>
        F.site (m (j + 1)) * F.line (x.1 (j + 1) + x.2) * F.site ν :=
      (continuous_const.matrix_mul (hl (j + 1))).matrix_mul continuous_const
    exact continuous_five ((hN.update j h3).update (j + 1) h4) (hS.update j (hl j))

/-! ### Integrability -/

/-- **Absolute convergence in both momenta together, for each place**, with a small extra
power. -/
theorem integrable_place (m : Fin 5 → Fin D) (q : Fin 5 → E4) (p : Place) :
    Integrable fun x : E4 × E4 => ((Joint.room x * (sqE x.2)⁻¹ : ℝ) : ℂ) *
      F.place m (fun j => x.1 + q j) x.2 p := by
  obtain ⟨K, hK, h⟩ := Joint.exists_lineBounds q
  have hs : Continuous sqE := by unfold sqE; fun_prop
  have hr : Continuous Joint.room := by
    refine Continuous.rpow_const (by fun_prop) fun x => .inl ?_
    positivity
  have hm : Measurable fun x : E4 × E4 => ((Joint.room x * (sqE x.2)⁻¹ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hr.measurable.mul (hs.measurable.comp measurable_snd).inv)
  have hc : Continuous fun x : E4 × E4 => F.place m (fun j => x.1 + q j) x.2 p :=
    (F.continuous_place m p).comp (f := fun x : E4 × E4 => (fun j => x.1 + q j, x.2))
      (by fun_prop)
  set C : ℝ := Fintype.card n * D * K ^ 11 with hC
  have h3 : 0 ≤ C := by have := zero_le_one.trans hK; positivity
  refine (Joint.integrable_peak.const_mul (C * 96)).mono'
    (hm.aestronglyMeasurable.mul hc.aestronglyMeasurable) (.of_forall fun x => ?_)
  have h0 := inv_nonneg.2 (sqE_nonneg x.2)
  have h1 : 0 ≤ Joint.room x := by unfold Joint.room; positivity
  have h2 : ‖F.place m (fun j => x.1 + q j) x.2 p‖ ≤ C * Joint.reach x :=
    F.norm_place_le (h x) m p
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h1 h0)]
  calc _ ≤ Joint.room x * (sqE x.2)⁻¹ * (C * Joint.reach x) := by gcongr
    _ = C * (sqE x.2)⁻¹ * (Joint.room x * Joint.reach x) := by ring
    _ ≤ C * (sqE x.2)⁻¹ * (96 * Joint.peak x) :=
        mul_le_mul_of_nonneg_left (Joint.room_mul_reach_le x) (by positivity)
    _ = _ := by ring

end Frame

/-! ### The matrices of size `4` -/

/-- The matrices `gammaE` with the propagator `propE`. -/
noncomputable def frameE : Frame 4 (Fin 4) where
  site := gammaE
  line := propE
  slash p := slashE (castE p)
  site_le := gammaE_norm_le
  line_le _ := le_rfl
  slash_le _ := le_rfl
  step := Joint.propE_step
  continuous_line := continuous_propE
  continuous_slash := Joint.continuous_slash

theorem fiveOf_eq (N S : Fin 5 → Mat) : fiveOf N S = five N S := (five_eq N S).symm

/-- For `gammaE` the terms are those of `Joint.subFive`. -/
theorem frameE_place (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (p : Place) :
    frameE.place m P l p = subPlace m P l p := by
  induction p using Place.cases with
  | h0 j =>
    rw [Frame.place_zero, fiveOf_eq]
    rfl
  | h1 j =>
    rw [Frame.place_one, fiveOf_eq]
    rfl
  | h2 j =>
    rw [Frame.place_two, Frame.pair]
    simp only [fiveOf_eq]
    rfl

/-- **Absolute convergence at each place** of the inner photon, with a small extra power. -/
theorem integrable_subPlace (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (p : Place) :
    Integrable fun x : E4 × E4 => ((Joint.room x * (sqE x.2)⁻¹ : ℝ) : ℂ) *
      subPlace m (fun j => x.1 + q j) x.2 p := by
  simpa only [frameE_place] using frameE.integrable_place m q p

/-- The bound at each place by the weights of the lines. -/
theorem norm_subPlace_le {K a b c : ℝ} {P : Fin 5 → E4} {l : E4}
    (h : Joint.LineBounds K a b c P l) (m : Fin 5 → Fin 4) (p : Place) : ‖subPlace m P l p‖ ≤
      16 * K ^ 11 * (a ^ 4 * (b ^ 2 * c + b * c ^ 2 + c ^ 3)) := by
  have e := frameE.norm_place_le h m p
  rw [frameE_place, Fintype.card_fin] at e
  norm_num at e
  exact e

/-- The term at each place is continuous in all momenta. -/
theorem continuous_subPlace (m : Fin 5 → Fin 4) (p : Place) :
    Continuous fun x : (Fin 5 → E4) × E4 => subPlace m x.1 x.2 p := by
  simpa only [frameE_place] using frameE.continuous_place m p

/-! ### The matrices of size `16` -/

section Size

open scoped Kronecker

private theorem norm_kron_le {l m : Type*} [Fintype l] [Fintype m] (A : Matrix l l ℂ)
    (B : Matrix m m ℂ) : ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [← coe_nnnorm, ← coe_nnnorm A, ← coe_nnnorm B, ← NNReal.coe_mul, NNReal.coe_le_coe]
  simp only [Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ => ?_
  have e : ∑ j, ‖(A ⊗ₖ B) i j‖₊ = (∑ j, ‖A i.1 j‖₊) * ∑ j, ‖B i.2 j‖₊ := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [kroneckerMap_apply, nnnorm_mul]
  rw [e]
  exact mul_le_mul' (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ _))
    (Finset.le_sup (f := fun i => ∑ j, ‖B i j‖₊) (Finset.mem_univ _))

private theorem norm_le_one {l : Type*} [Fintype l] {A : Matrix l l ℂ}
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ 1) : ‖A‖ ≤ 1 := by
  rw [← coe_nnnorm, ← NNReal.coe_one, NNReal.coe_le_coe, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe]
  simpa using h i

private theorem kron_le_one {l m : Type*} [Fintype l] [Fintype m] {A : Matrix l l ℂ}
    {B : Matrix m m ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A ⊗ₖ B‖ ≤ 1 :=
  (norm_kron_le A B).trans ((mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem norm_lift_le (A : Matrix (Fin 4) (Fin 4) ℂ) : ‖lift A‖ ≤ ‖A‖ :=
  (norm_kron_le A 1).trans (mul_le_of_le_one_right (norm_nonneg _) norm_one.le)

private theorem norm_pauli_le (a : Fin 3) : ‖pauli a‖ ≤ 1 := by
  refine norm_le_one fun i => ?_
  fin_cases a <;> fin_cases i <;> simp [pauli]

private theorem norm_pauliTwo_le (a : Fin 4) : ‖pauliTwo a‖ ≤ 1 := by
  fin_cases a
  · exact kron_le_one (norm_pauli_le 0) norm_one.le
  · exact kron_le_one (norm_pauli_le 1) norm_one.le
  · exact kron_le_one (norm_pauli_le 2) (norm_pauli_le 0)
  · exact kron_le_one (norm_pauli_le 2) (norm_pauli_le 1)

theorem norm_gamma16_le (a : Fin 7) : ‖gamma16 a‖ ≤ 1 := by
  have h : ∀ a : Fin (4 + 4), ‖gammaAll a‖ ≤ 1 := by
    refine Fin.addCases (fun μ => ?_) fun j => ?_
    · rw [gammaAll, Fin.addCases_left]
      exact kron_le_one (gammaE_norm_le μ) norm_one.le
    · rw [gammaAll, Fin.addCases_right]
      refine kron_le_one (norm_le_one fun i => ?_) (norm_pauliTwo_le j)
      fin_cases i <;> simp [chirE, Fin.sum_univ_four, diagonal_apply]
  exact h _

theorem continuous_lift : Continuous lift := by
  refine continuous_matrix fun i j => ?_
  exact (continuous_id.matrix_elem i.1 j.1).mul continuous_const

/-- The first `D` of the seven matrices of size `16`, with the propagator `propE`. -/
noncomputable def frame16 {D : ℕ} (hD : D ≤ 7) : Frame D (Fin 4 × Fin 2 × Fin 2) where
  site a := gamma16 (Fin.castLE hD a)
  line p := lift (propE p)
  slash p := lift (slashE (castE p))
  site_le _ := norm_gamma16_le _
  line_le _ := norm_lift_le _
  slash_le _ := norm_lift_le _
  step p l := by
    rw [← lift_mul, ← lift_mul, eq_sub_iff_add_eq, ← lift_add]
    conv_rhs => rw [← sub_add_cancel (propE l)
      (propE l * slashE (castE p) * propE (p + l)), ← Joint.propE_step]
  continuous_line := continuous_lift.comp continuous_propE
  continuous_slash := continuous_lift.comp Joint.continuous_slash

end Size

end QED.FourLoop.LoopB.Labels

end
