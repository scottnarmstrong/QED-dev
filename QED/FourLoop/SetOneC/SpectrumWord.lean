/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumSquare
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Words in the line momenta

A word assigns to each line at most two components of its momentum. After completing the
square, each component is the sum of a component of the shifted loop momentum and a multiple of a
component of the external momentum. Expanding the product over the set `S` of letters which take
the external momentum gives the loop integral at a fixed point of the simplex (`fixed_word`): a
sum over `S` of the product of the components of the external momentum times a coefficient,
independent of the masses and of the external momentum, times an inverse power of the combined
mass term.
-/

@[expose] public section

open Complex MeasureTheory Filter Matrix MvPolynomial
open QED.WickModel QED.PowerCounting QED.TwoLoop
open QED.GradedProof.X0 (AffPoly)
open QED.ChainProof.SetALinkV (nu nu_pos one_le_nu)
open QED.TwoLoop.Bridge (propDenom)
open QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.ChengWu (openSimplex)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L m : ℕ}

/-- One letter: nothing, or one component of the momentum. -/
def letter (o : Option (Fin 4)) (k : Fin 4 → ℝ) : ℂ := o.elim 1 fun μ => (k μ : ℂ)

/-- The degree of a letter. -/
def size (o : Option (Fin 4)) : ℕ := o.elim 0 fun _ => 1

theorem size_le (o : Option (Fin 4)) : size o ≤ 1 := by cases o <;> simp [size]

theorem letter_poly (o : Option (Fin 4)) : AffPoly (size o) (letter o) := by
  cases o with
  | none => exact AffPoly.const 1
  | some μ =>
    refine (congrArg (AffPoly 1) (funext fun k => ?_)).mp
      (AffPoly.aff 0 fun ν => if ν = μ then 1 else 0)
    simp [letter]

/-- The positions of letters: a line and one of two places. -/
abbrev Place (m : ℕ) := Fin (m + 1) × Fin 2

/-- A word: at each place nothing or one component. -/
abbrev Word (m : ℕ) := Fin (m + 1) → Fin 2 → Option (Fin 4)

variable (a : Fin (m + 1) → Fin L → ℤ) (c : Fin (m + 1) → ℝ) (τ : Word m)

/-- The factor of a word at line `i`. -/
def letters (i : Fin (m + 1)) (k : Fin 4 → ℝ) : ℂ := ∏ j, letter (τ i j) k

/-- The number of components at line `i`. -/
def deg (i : Fin (m + 1)) : ℕ := ∑ j, size (τ i j)

theorem deg_le (i : Fin (m + 1)) : deg τ i ≤ 2 :=
  (Finset.sum_le_sum fun j _ => size_le (τ i j)).trans (by simp)

theorem letters_poly (i : Fin (m + 1)) : AffPoly (deg τ i) (letters τ i) :=
  AffPoly.prod _ _ fun j _ => letter_poly (τ i j)

/-- The places which carry a component. -/
def marked : Finset (Place m) := Finset.univ.filter fun p => (τ p.1 p.2).isSome

/-- The index of the component (irrelevant for places without one). -/
def index (p : Place m) : Fin 4 := (τ p.1 p.2).getD 0

theorem deg_eq (i : Fin (m + 1)) : ((marked τ).filter fun p => p.1 = i).card = deg τ i := by
  rw [marked, Finset.filter_filter, Finset.card_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    cases τ i j <;> simp [size]
  · intro b _ hb
    simp [hb]
  · simp

theorem prod_letter (k : Fin (m + 1) → Fin 4 → ℝ) :
    ∏ i, letters τ i (k i) = ∏ p ∈ marked τ, (k p.1 (index τ p) : ℂ) := by
  rw [marked, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  cases h : τ i j <;> simp [letter, index, h]

/-- The linear form of a component of a loop momentum combination. -/
def linear (r : Fin L → ℤ) (μ : Fin 4) : Poly L := ∑ s, C ((r s : ℤ) : ℂ) * X (s, μ)

theorem linear_homogeneous (r : Fin L → ℤ) (μ : Fin 4) : (linear r μ).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem eval_linear (r : Fin L → ℤ) (μ : Fin 4) (ℓ : Loops L) :
    eval (fun j => (ℓ j.1 j.2 : ℂ)) (linear r μ) = (reading r ℓ μ : ℂ) := by
  simp [linear, reading_apply]

theorem norm_eval_linear (r : Fin L → ℤ) (μ : Fin 4) (ℓ : Loops L) :
    ‖eval (wickArg ℓ) (linear r μ)‖ ≤ nu (reading r ℓ) := by
  have h : ‖eval (wickArg ℓ) (linear r μ)‖ = ‖reading r ℓ μ‖ := by
    simp only [linear, map_sum, map_mul, eval_C, eval_X, wickArg, reading_apply]
    by_cases hμ : μ = 0
    · subst hμ
      simp only [ite_true]
      have : ∑ s, ((r s : ℤ) : ℂ) * (I * (ℓ s 0 : ℂ)) =
          I * ((∑ s, (r s : ℝ) * ℓ s 0 : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, norm_mul, norm_I, one_mul, Complex.norm_real]
    · simp only [ite_eq_right hμ]
      rw [← Complex.norm_real]
      push_cast
      rfl
  rw [h]
  exact (norm_le_pi_norm _ μ).trans (by unfold nu; linarith)

/-- The product of the loop parts over a set of places. -/
def wordPoly (T : Finset (Place m)) : Poly L := ∏ p ∈ T, linear (a p.1) (index τ p)

theorem wordPoly_homogeneous (T : Finset (Place m)) :
    (wordPoly a τ T).IsHomogeneous T.card := by
  have h := IsHomogeneous.prod T (fun p => linear (a p.1) (index τ p)) (fun _ => 1)
    fun p _ => linear_homogeneous (a p.1) (index τ p)
  simpa [wordPoly] using h

/-- **The coefficient** of the term where the places in `S` take the external momentum. -/
def coef (S : Finset (Place m)) (x : Fin m → ℝ) : ℂ :=
  if Even (marked τ \ S).card then
    wickConst (quadMat a x) (m + 1) ((marked τ \ S).card / 2) (wordPoly a τ (marked τ \ S))
  else 0

/-- The power of the mass term. -/
def power (L : ℕ) (S : Finset (Place m)) : ℕ := m + 1 - 2 * L - (marked τ \ S).card / 2

variable {a c τ}

theorem coef_eq (ha : Spanning a) {x : Fin m → ℝ} (hx : x ∈ openSimplex m)
    (hn : (marked τ).card + 4 * L < 2 * (m + 1)) (S : Finset (Place m)) {w : ℂ}
    (hw : w.im < 0) :
    wickIntegral (quadMat a x) w (m + 1) (wordPoly a τ (marked τ \ S)) =
      coef a τ S x * (w ^ power τ L S)⁻¹ := by
  have hle : (marked τ \ S).card ≤ (marked τ).card := Finset.card_le_card Finset.sdiff_subset
  have h := wordPoly_homogeneous a τ (marked τ \ S)
  unfold coef
  split_ifs with he
  · have h2 : 2 * ((marked τ \ S).card / 2) = (marked τ \ S).card := Nat.two_mul_div_two_of_even he
    rw [← h2] at h
    exact wick_even (quadMat_posDef ha hx) h (by omega) hw
  · obtain ⟨e, he'⟩ := Nat.not_even_iff_odd.mp he
    rw [zero_mul]
    rw [he'] at h
    exact wick_odd _ h _ _

/-- **A word at a fixed point of the simplex.** -/
theorem fixed_word (ha : Spanning a) (M : Fin (m + 1) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hn : (marked τ).card + 4 * L < 2 * (m + 1)) {x : Fin m → ℝ} (hx : x ∈ openSimplex m)
    (k : Fin 4 → ℝ) :
    jointEnergyFirstIntegral L (fun ℓ =>
      (∏ i, letters τ i (momentum (a i) (c i • k) ℓ)) * ((∑ i, (simplexPoint x i : ℂ) *
        propDenom (M i) ε (momentum (a i) (c i • k) ℓ)) ^ (m + 1))⁻¹) =
    I ^ L * ∑ S ∈ (marked τ).powerset, (∏ p ∈ S, (k (index τ p) : ℂ)) *
      ((∏ p ∈ S, (resid a c x p.1 : ℂ)) * coef a τ S x *
        (term a c M ε (Minkowski.dot k k) x ^ power τ L S)⁻¹) := by
  classical
  set A := quadMat a x with hA
  have hpd : A.PosDef := quadMat_posDef ha hx
  set w := term a c M ε (Minkowski.dot k k) x with hw
  have hwi : w.im < 0 := by simpa [hw, term] using hε
  let Q : Poly L := ∑ S ∈ (marked τ).powerset,
    C (∏ p ∈ S, ((resid a c x p.1 : ℂ) * k (index τ p))) * wordPoly a τ (marked τ \ S)
  have hQd : ∀ S ∈ (marked τ).powerset,
      (C (∏ p ∈ S, ((resid a c x p.1 : ℂ) * k (index τ p))) *
        wordPoly a τ (marked τ \ S)).totalDegree + 4 * L < 2 * (m + 1) := by
    intro S _
    have h1 := ((wordPoly_homogeneous a τ (marked τ \ S)).C_mul
      (∏ p ∈ S, ((resid a c x p.1 : ℂ) * k (index τ p)))).totalDegree_le
    have h2 : (marked τ \ S).card ≤ (marked τ).card := Finset.card_le_card Finset.sdiff_subset
    omega
  have hQ : Q.totalDegree + 4 * L < 2 * (m + 1) := by
    have h1 : Q.totalDegree ≤ (marked τ).card := by
      refine totalDegree_finsetSum_le fun S _ => ?_
      exact (((wordPoly_homogeneous a τ (marked τ \ S)).C_mul _).totalDegree_le).trans
        (Finset.card_le_card Finset.sdiff_subset)
    omega
  have hev : ∀ ℓ : Loops L, ∏ i, letters τ i (momentum (a i) (c i • k) ℓ) =
      eval (fun j => ((ℓ + shifted a c x k) j.1 j.2 : ℂ)) Q := by
    intro ℓ
    rw [prod_letter]
    have h1 : ∀ p ∈ marked τ, ((momentum (a p.1) (c p.1 • k) ℓ (index τ p) : ℝ) : ℂ) =
        (resid a c x p.1 : ℂ) * k (index τ p) +
          eval (fun j => ((ℓ + shifted a c x k) j.1 j.2 : ℂ)) (linear (a p.1) (index τ p)) := by
      intro p _
      rw [eval_linear, momentum_shifted (c := c) x k]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    simp only [Q, map_sum, map_mul, eval_C, wordPoly, map_prod]
  have h1 : (fun ℓ : Loops L => (∏ i, letters τ i (momentum (a i) (c i • k) ℓ)) *
      ((∑ i, (simplexPoint x i : ℂ) *
        propDenom (M i) ε (momentum (a i) (c i • k) ℓ)) ^ (m + 1))⁻¹) =
      fun ℓ => (fun ℓ : Loops L => eval (fun j => (ℓ j.1 j.2 : ℂ)) Q *
        ((((minkQuad A ℓ : ℝ) : ℂ) + w) ^ (m + 1))⁻¹) (ℓ + shifted a c x k) := by
    funext ℓ
    rw [hev, comb_square ha M ε hx]
  rw [h1, jef_translate (fun ℓ : Loops L => eval (fun j => (ℓ j.1 j.2 : ℂ)) Q *
    ((((minkQuad A ℓ : ℝ) : ℂ) + w) ^ (m + 1))⁻¹),
    jointEnergyFirstIntegral_eval_mul_inv_minkQuad_pow hpd hwi Q hQ]
  congr 1
  change wickIntegral A w (m + 1) Q = _
  rw [wickIntegral_finsetSum hpd hwi _ _ hQd]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [wickIntegral_C_mul, coef_eq ha hx hn S hwi, Finset.prod_mul_distrib]
  ring

/-! ### Bounds on the coefficients -/

/-- The Euclidean form plus one bounds the combination of the squared line sizes. -/
theorem eucl_lower {x : Fin m → ℝ} (hx : x ∈ simplexSet m) (ℓ : Loops L) :
    ∑ i, simplexPoint x i * nu (reading (a i) ℓ) ^ 2 ≤ 2 * (euclQuad (quadMat a x) ℓ + 1) := by
  obtain ⟨h0, h1⟩ := simplexPoint_mem_stdSimplex hx
  rw [eucl_lines]
  calc ∑ i, simplexPoint x i * nu (reading (a i) ℓ) ^ 2
      ≤ ∑ i, simplexPoint x i * (2 * ∑ μ, reading (a i) ℓ μ ^ 2 + 2) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h0 i)
        have h2 : ‖reading (a i) ℓ‖ ^ 2 ≤ ∑ μ, reading (a i) ℓ μ ^ 2 := by
          obtain ⟨μ, hμ⟩ : ∃ μ, ‖reading (a i) ℓ‖ = ‖reading (a i) ℓ μ‖ := by
            obtain ⟨μ, _, hμ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
              fun μ => ‖reading (a i) ℓ μ‖
            refine ⟨μ, le_antisymm ?_ (norm_le_pi_norm _ μ)⟩
            rw [← hμ]
            exact (pi_norm_le_iff_of_nonempty _).mpr fun ν =>
              Finset.le_sup' (fun μ => ‖reading (a i) ℓ μ‖) (Finset.mem_univ ν)
          rw [hμ, Real.norm_eq_abs, sq_abs]
          exact Finset.single_le_sum (f := fun μ => reading (a i) ℓ μ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
        unfold nu
        nlinarith [sq_nonneg (1 - ‖reading (a i) ℓ‖)]
    _ = _ := by
        have h3 : ∀ i, simplexPoint x i * (2 * ∑ μ, reading (a i) ℓ μ ^ 2 + 2) =
          2 * (simplexPoint x i * ∑ μ, reading (a i) ℓ μ ^ 2) + 2 * simplexPoint x i :=
            fun i => by ring
        simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
        ring

/-- The lines which occur in a set of places. -/
def lines (S : Finset (Place m)) : Finset (Fin (m + 1)) := S.image Prod.fst

/-- The number of places on line `i` outside `S`. -/
def rest (τ : Word m) (S : Finset (Place m)) (i : Fin (m + 1)) : ℕ :=
  ((marked τ \ S).filter fun p => p.1 = i).card

theorem rest_le (S : Finset (Place m)) (i : Fin (m + 1)) : rest τ S i ≤ deg τ i := by
  rw [← deg_eq]
  exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)

theorem rest_lt {S : Finset (Place m)} (hS : S ⊆ marked τ) {i : Fin (m + 1)} (hi : i ∈ lines S) :
    rest τ S i + 1 ≤ deg τ i := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
  rw [← deg_eq]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset_filter _ Finset.sdiff_subset, fun h => ?_⟩)
  have h1 : p ∈ (marked τ).filter fun q => q.1 = p.1 :=
    Finset.mem_filter.mpr ⟨hS hp, rfl⟩
  rw [← h] at h1
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 hp

/-- The joint majorant of the coefficient of `S`. -/
def major (a : Fin (m + 1) → Fin L → ℤ) (τ : Word m)
    (S : Finset (Place m)) (x : Fin m → ℝ) (ℓ : Loops L) : ℝ :=
  (∏ i, nu (reading (a i) ℓ) ^ rest τ S i) *
    halfKernel (lines S) (fun i => nu (reading (a i) ℓ) ^ 2) x

/-- **The bound on a coefficient**, with the inverse square roots of the parameters of the lines
which occur in `S`. -/
theorem norm_coef_le (ha : Spanning a) (hm : 0 < m)
    {S : Finset (Place m)} {x : Fin m → ℝ} (hx : x ∈ openSimplex m)
    (hi : Integrable (major a τ S x)) :
    (∏ i ∈ lines S, (√(simplexPoint x i))⁻¹) * ‖coef a τ S x‖ ≤
      2 ^ (m + 1) * 2 ^ (m + 1) * ∫ ℓ, major a τ S x ℓ := by
  classical
  have hxs := open_mem hm hx
  have hpd := quadMat_posDef ha hx
  have hR0 : 0 ≤ ∏ i ∈ lines S, (√(simplexPoint x i))⁻¹ :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hR1 : 0 < ∏ i ∈ lines S, (√(simplexPoint x i))⁻¹ :=
    Finset.prod_pos fun i _ => inv_pos.mpr (Real.sqrt_pos.mpr (point_pos hx i))
  have hd : ∀ (ℓ : Loops L) i, 1 ≤ nu (reading (a i) ℓ) ^ 2 := fun ℓ i =>
    one_le_pow₀ (one_le_nu _)
  have hM0 : ∀ ℓ, 0 ≤ major a τ S x ℓ := fun ℓ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos _).le _)
      (halfKernel_nonneg (lines S) (hd ℓ) hxs)
  unfold coef
  split_ifs with he
  swap
  · rw [norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (integral_nonneg hM0)
  set P := wordPoly a τ (marked τ \ S)
  have hP : ∀ ℓ, ‖eval (wickArg ℓ) P‖ ≤ ∏ i, nu (reading (a i) ℓ) ^ rest τ S i := by
    intro ℓ
    have h1 : ‖eval (wickArg ℓ) P‖ ≤ ∏ p ∈ marked τ \ S, nu (reading (a p.1) ℓ) := by
      simp only [P, wordPoly, map_prod, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_eval_linear _ _ _
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.prod_fiberwise (marked τ \ S) (fun p => p.1)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => nu (reading (a i) ℓ)) fun p hp => by
      rw [(Finset.mem_filter.mp hp).2], Finset.prod_const, rest]
  have hE : ∀ ℓ : Loops L, ((euclQuad (quadMat a x) ℓ + 1) ^ (m + 1))⁻¹ ≤ 2 ^ (m + 1) *
      ((∑ i, simplexPoint x i * nu (reading (a i) ℓ) ^ 2) ^ (m + 1))⁻¹ := by
    intro ℓ
    have h1 := eucl_lower (a := a) hxs ℓ
    have h2 := one_pos.trans_le (one_le_comb (hd ℓ) hxs)
    have h3 := euclQuad_nonneg hpd ℓ
    rw [← inv_pow, ← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) h2]
    linarith
  have hB : ∀ ℓ : Loops L, ‖eval (wickArg ℓ) P‖ * ((euclQuad (quadMat a x) ℓ + 1) ^ (m + 1))⁻¹ ≤
      (∏ i ∈ lines S, (√(simplexPoint x i))⁻¹)⁻¹ * (2 ^ (m + 1) * major a τ S x ℓ) := by
    intro ℓ
    refine (mul_le_mul (hP ℓ) (hE ℓ) (by have := euclQuad_nonneg hpd ℓ; positivity)
      (Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos _).le _)).trans (le_of_eq ?_)
    unfold major halfKernel
    rw [mul_left_comm _ (2 ^ (m + 1)), mul_left_comm _ (2 ^ (m + 1)),
      mul_left_comm (_⁻¹) (∏ i, _ ^ rest τ S i), inv_mul_cancel_left₀ hR1.ne']
  have hmeasE : Continuous fun ℓ : Loops L => euclQuad (quadMat a x) ℓ := by
    unfold euclQuad
    fun_prop
  have hmeasP : Continuous fun ℓ : Loops L => eval (wickArg ℓ) P := by
    refine (MvPolynomial.continuous_eval P).comp ?_
    refine continuous_pi fun j => ?_
    unfold wickArg
    split_ifs <;> fun_prop
  have hG : Integrable fun ℓ : Loops L =>
      (∏ i ∈ lines S, (√(simplexPoint x i))⁻¹)⁻¹ * (2 ^ (m + 1) * major a τ S x ℓ) :=
    (hi.const_mul _).const_mul _
  have hI : Integrable fun ℓ : Loops L =>
      ‖eval (wickArg ℓ) P‖ * ((euclQuad (quadMat a x) ℓ + 1) ^ (m + 1))⁻¹ := by
    refine hG.mono' ?_ (Eventually.of_forall fun ℓ => ?_)
    · exact (hmeasP.norm.measurable.mul
        ((hmeasE.measurable.add_const 1).pow_const _).inv).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (inv_nonneg.mpr (pow_nonneg (by linarith [euclQuad_nonneg hpd ℓ]) _)))]
      exact hB ℓ
  have hc := norm_wickConst_le hpd (m + 1) ((marked τ \ S).card / 2) P hI
  have hint := integral_mono hI hG hB
  simp only [integral_const_mul] at hint
  calc _ ≤ (∏ i ∈ lines S, (√(simplexPoint x i))⁻¹) * (2 ^ (m + 1) *
        ((∏ i ∈ lines S, (√(simplexPoint x i))⁻¹)⁻¹ * (2 ^ (m + 1) * ∫ ℓ, major a τ S x ℓ))) :=
        mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hint (by positivity))) hR0
    _ = _ := by
        rw [mul_left_comm, mul_inv_cancel_left₀ hR1.ne', mul_assoc]

end

end QED.FourLoop.DressedLoop.Spectrum

end
