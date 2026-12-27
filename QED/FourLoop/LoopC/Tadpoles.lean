/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.Union
public import QED.FourLoop.SetThree.Num.SectorSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(c): the integrals over the inner photon

The inner photon is the loop momentum `3` of the union. For a factor `x` without this momentum all
integrals that occur in the subtracted terms are multiples of the value of `x / (r² + 1)³`.

* `value_shift_rest`: the lines `(p + r)² + 1` and `r² + 1` give the same tadpole;
* `value_cube`: this tadpole and the one of power `3`;
* `value_vertex`: the inner photon around a vertex;
* `value_self`: the inner photon around a propagator, on the mass shell.
-/

@[expose] public section

open Matrix Set MvPolynomial QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.DimReg.LineCone
open QED.FourLoop.SetThree.Num (Dims irr_of_dims)

namespace QED.FourLoop.LoopC

/-- The value of a rational function for the lines of the union. -/
noncomputable abbrev val (M d : ℝ) : Fld 4 →ₗ[ℝ] ℂ := value lineU (massU M) d

/-- The functions without the inner photon. -/
noncomputable abbrev Outside (M : ℝ) : Subalgebra ℝ (Fld 4) := Free lineU (massU M) 3

theorem unit_three : (Frac.unit (3 : Fin 5) : Mom) = rU := by decide

theorem unit_four : (Frac.unit (4 : Fin 5) : Mom) = ext := by decide

theorem isForm : IsForm (dotV (L := 4)) where
  symm := dotV_comm
  add v w y := by
    simp only [dotV, ← Finset.sum_add_distrib, Pi.add_apply, Int.cast_add]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem dotV_ext : dotV ext ext = (-1 : Fld 4) := by
  rw [← unit_four, dotV_unit_unit]; exact dot_last

theorem dotV_r : dotV rU rU = (Frac.dot 3 3 : Fld 4) := by rw [← unit_three, dotV_unit_unit]

theorem dotV_r_ext : dotV rU ext = (Frac.dot 3 4 : Fld 4) := by
  rw [← unit_three, ← unit_four, dotV_unit_unit]

section Lines

variable {M : ℝ}

theorem ell_photon {i : Fin 13} (h : i < 4) : ell M i = dotV (rowU i) (rowU i) := by
  rw [ell_eq, line_eq_dotV, massU_photon M h, map_zero, add_zero]

theorem ell_electron {i : Fin 13} (h : (4 ≤ i ∧ i < 9) ∨ i = 12) :
    ell M i = lineD dotV (rowU i) := by
  rw [ell_eq, line_eq_dotV, massU_electron M h, map_one, lineD]

theorem line_three : line lineU (massU M) 3 = ell M 3 := (ell_eq M 3).symm

theorem line_six : line lineU (massU M) 6 = ell M 6 := (ell_eq M 6).symm

theorem line_twelve : line lineU (massU M) 12 = ell M 12 := (ell_eq M 12).symm

theorem ell_ne (hM : 0 < M) (i : ℕ) : ell M i ≠ 0 := by
  rw [ell]
  split_ifs with h
  · exact line_ne_zero (shell_union hM).on _
  · exact one_ne_zero

/-- **The lines of the union** as functions of the momenta. -/
theorem isLines (hM : 0 < M) : IsLines dotV rU (ell M) where
  four := ell_electron (i := 4) (by decide)
  five := ell_electron (i := 5) (by decide)
  six := ell_electron (i := 6) (by decide)
  seven := ell_electron (i := 7) (by decide)
  eight := ell_electron (i := 8) (by decide)
  twelve := ell_electron (i := 12) (by decide)
  ne := ell_ne hM

theorem ell_three : ell M 3 = Frac.dot 3 3 := (ell_photon (i := 3) (by decide)).trans dotV_r

theorem ell_twelve : ell M 12 = Frac.dot 3 3 + 1 :=
  (ell_electron (i := 12) (by decide)).trans (by
    change dotV rU rU + 1 = _
    rw [dotV_r])

theorem ell_six : ell M 6 = Frac.dot 3 3 + 2 * Frac.dot 3 4 := by
  refine (ell_electron (i := 6) (by decide)).trans ?_
  change dotV (ext + rU) (ext + rU) + 1 = _
  rw [isForm.add, isForm.add_right, isForm.add_right, dotV_ext, dotV_r, dotV_r_ext,
    dotV_comm ext, dotV_r_ext]
  ring

theorem ell_mem (hM : 0 < M) (i : Fin 13) : (ell M i)⁻¹ ∈ reg lineU (massU M) univ := by
  rw [ell_eq]; exact line_inv_mem (shell_union hM).on (mem_univ i)

/-- The lines without the inner photon. -/
theorem ell_outside {i : Fin 13} (h : rowU i 3 = 0) : (ell M i)⁻¹ ∈ Outside M := by
  rw [ell_eq]; exact inv_free (by rw [lineU]; exact_mod_cast h)

theorem alone_three : ∀ a ≠ Fin.castSucc (3 : Fin 4), lineU 3 a = 0 := by
  have h : ∀ a ≠ Fin.castSucc (3 : Fin 4), rowU 3 a = 0 := by decide
  exact fun a ha => by rw [lineU, h a ha, Int.cast_zero]

theorem alone_twelve : ∀ a ≠ Fin.castSucc (3 : Fin 4), lineU 12 a = 0 := alone_three

theorem tad : Tad lineU (massU M) (3 : Fin 4) 12 3 where
  alone := alone_twelve
  one := by have h : rowU 12 (Fin.castSucc 3) = 1 := by decide
            rw [lineU, h]; norm_num
  alone' := alone_three
  one' := by have h : rowU 3 (Fin.castSucc 3) = 1 := by decide
             rw [lineU, h]; norm_num
  zero := massU_photon M (by decide)

theorem rad_three : (ell M 3)⁻¹ ∈ Rad lineU (massU M) 3 := by
  rw [show ell M 3 = _ from ell_eq M 3]; exact inv_rad alone_three

theorem rad_twelve : (ell M 12)⁻¹ ∈ Rad lineU (massU M) 3 := by
  rw [show ell M 12 = _ from ell_eq M 12]; exact inv_rad alone_twelve

end Lines

/-! ### The shift of the inner photon by the external momentum -/

/-- The change `r ↦ r - p` of the momenta. -/
def moveR : Matrix (Fin 5) (Fin 5) ℝ := 1 - single 3 4 1

/-- The change `r ↦ r + p` of the momenta. -/
def moveA : Matrix (Fin 5) (Fin 5) ℝ := 1 + single 3 4 1

theorem moveR_apply (a b : Fin 5) : moveR a b = ((if a = b then 1 else 0) -
    (if a = 3 ∧ b = 4 then 1 else 0) : ℤ) := by
  simp [moveR, one_apply, single_apply, eq_comm (a := (3 : Fin 5)), eq_comm (a := (4 : Fin 5))]

theorem fix_moveR : FixExt (L := 4) moveR where
  last j := by
    rw [moveR_apply]; revert j; exact_mod_cast (by decide : ∀ j : Fin 4,
      ((if Fin.last 4 = j.castSucc then 1 else 0) -
        if Fin.last 4 = 3 ∧ j.castSucc = 4 then 1 else 0 : ℤ) = 0)
  ext := by rw [moveR_apply]; norm_num [Fin.last, Fin.ext_iff]

theorem fix_moveA : FixExt (L := 4) moveA where
  last j := by
    have h : ∀ j : Fin 4, Fin.last 4 ≠ j.castSucc := by decide
    rw [moveA, Matrix.add_apply, one_apply_ne (h j), single_apply_of_row_ne (by decide), add_zero]
  ext := by
    rw [moveA, Matrix.add_apply, one_apply_eq, single_apply_of_row_ne (by decide), add_zero,
      one_pow]

theorem moveR_mul : moveR * moveA = 1 := by
  rw [moveR, moveA, sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    single_mul_single_of_ne _ _ _ _ (by decide)]
  abel

theorem moveA_det : |(loopBlock (L := 4) moveA).det| = 1 := by
  have h : loopBlock (L := 4) moveA = 1 := by
    ext a b
    have h1 : ∀ b : Fin 4, (4 : Fin 5) ≠ b.castSucc := by decide
    simp [loopBlock, moveA, one_apply, h1 b]
  rw [h, det_one, abs_one]

/-- The lines without the inner photon, and one line with it. -/
def rest (i : Fin 13) (h : i = 6 ∨ i = 12) : Fin 9 ↪ Fin 13 :=
  ⟨![0, 1, 2, 4, 5, 9, 10, 11, i], by rcases h with rfl | rfl <;> decide⟩

theorem row_move : ∀ (i : Fin 9) (b : Fin 5), rowU (rest 6 (.inl rfl) i) b -
    rowU (rest 6 (.inl rfl) i) 3 * (if b = 4 then 1 else 0) = rowU (rest 12 (.inr rfl) i) b := by
  decide

theorem line_move (v : Mom) (b : Fin 5) : ((fun a => (v a : ℝ)) ᵥ* moveR) b =
    ((v b - v 3 * (if b = 4 then 1 else 0) : ℤ) : ℝ) := by
  rw [moveR, vecMul_sub, vecMul_one, Pi.sub_apply, vecMul, dotProduct,
    Finset.sum_eq_single 3 (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  by_cases hb : b = 4 <;> simp [hb, eq_comm]

theorem base_rest (i : Fin 13) (h : i = 6 ∨ i = 12) :
    ∃ b, IsBase (loopPart (L := 4) (lineU ∘ rest i h)) b := by
  refine ⟨![0, 2, 5, 8], ?_⟩
  have h1 : ∀ a b : Fin 4,
      rowU (rest i h (![0, 2, 5, 8] a)) b.castSucc = if a = b then 1 else 0 := by
    rcases h with rfl | rfl <;> decide
  have h2 : (of fun k => loopPart (L := 4) (lineU ∘ rest i h) (![0, 2, 5, 8] k)) = 1 := by
    ext a b
    change ((rowU (rest i h (![0, 2, 5, 8] a)) b.castSucc : ℤ) : ℝ) = _
    rw [h1, one_apply]
    split_ifs <;> simp
  rw [IsBase, h2, det_one]
  exact one_ne_zero

theorem outside_mem {M : ℝ} (hM : 0 < M) {x : Fld 4} (hx : x ∈ Outside M) :
    x ∈ reg lineU (massU M) (range (rest 6 (.inl rfl))) := by
  have h : ∀ i : Fin 13, rowU i 3 = 0 → ∃ k, rest 6 (.inl rfl) k = i := by decide
  refine Algebra.adjoin_le (S := reg lineU (massU M) (range (rest 6 (.inl rfl)))) ?_ hx
  rintro y (⟨a, b, -, -, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact dot_mem _ _
  · exact line_inv_mem (shell_union hM).on (h i (Int.cast_eq_zero.1 hi))

/-- A function without the inner photon does not change. -/
theorem subst_outside {M : ℝ} {x : Fld 4} (hx : x ∈ Outside M) :
    subst moveR (substP_injective fix_moveR fix_moveA moveR_mul) x = x := by
  refine Algebra.adjoin_induction (p := fun x _ => subst moveR
    (substP_injective fix_moveR fix_moveA moveR_mul) x = x) ?_ (fun r => AlgHom.commutes _ r)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy]) (fun x y _ _ hx hy => by rw [map_mul, hx, hy])
        hx
  rintro y (⟨a, b, ha, hb, rfl⟩ | ⟨i, hi, rfl⟩)
  · have h (a : Fin 5) (ha : a ≠ Fin.castSucc (3 : Fin 4)) (i : Fin 5) :
        moveR a i = if a = i then 1 else 0 := by
      have h3 : a ≠ 3 := ha
      rw [moveR_apply]; simp [h3]
    rw [subst_dot fix_moveR]
    simp only [h a ha, h b hb]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp),
      Finset.sum_eq_single b (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  · rw [map_inv₀, subst_line fix_moveR (j := i) ?_ rfl]
    have h3 : rowU i 3 = 0 := Int.cast_eq_zero.1 hi
    have h1 : lineU i ᵥ* moveR = lineU i := funext fun b => by
      refine (line_move (rowU i) b).trans ?_
      rw [h3]; simp [lineU]
    rw [h1]

/-- **The tadpoles of `(p + r)² + 1` and of `r² + 1`** agree. -/
theorem value_shift_rest {M d : ℝ} (hM : 0 < M) (hd : d ∈ Dims) {x : Fld 4}
    (hx : x ∈ Outside M) : val M d (x * (ell M 6)⁻¹) = val M d (x * (ell M 12)⁻¹) := by
  have h1 (i : Fin 9) : lineU (rest 6 (.inl rfl) i) ᵥ* moveR = lineU (rest 12 (.inr rfl) i) :=
    funext fun b => (line_move _ b).trans (by rw [row_move]; rfl)
  have h2 : ∀ i, massU M (rest 6 (.inl rfl) i) = massU M (rest 12 (.inr rfl) i) := by
    have h : ∀ i, rest 6 (.inl rfl) i = rest 12 (.inr rfl) i ∨ i = 8 := by decide
    intro i
    rcases h i with e | rfl
    · rw [e]
    · exact (massU_electron M (.inl (by decide))).trans (massU_electron M (.inr rfl)).symm
  have h := value_subst (shell_union hM) (irr_of_dims hd) (by linarith [hd.1])
    fix_moveR fix_moveA moveR_mul moveA_det (f := rest 6 (.inl rfl)) (f' := rest 12 (.inr rfl))
    (hi := substP_injective fix_moveR fix_moveA moveR_mul) (fun i => by rw [h1]) h2
    (base_rest 6 _) (base_rest 12 _) (x := x * (ell M 6)⁻¹) (Subalgebra.mul_mem _
      (outside_mem hM hx) (by
        rw [show ell M 6 = _ from ell_eq M 6]
        exact line_inv_mem (shell_union hM).on ⟨8, rfl⟩))
  have h3 : subst moveR (substP_injective fix_moveR fix_moveA moveR_mul)
      (line lineU (massU M) 6) = line lineU (massU M) 12 :=
    subst_line fix_moveR (by rw [show lineU 6 ᵥ* moveR = lineU 12 from h1 8]) (h2 8)
  rw [map_mul, map_inv₀, subst_outside hx, ← line_six, h3, line_twelve] at h
  rw [← line_six]
  exact h.symm

section Values

variable {M d : ℝ} (hM : 0 < M) (hd : d ∈ Dims) {x : Fld 4} (hx : x ∈ Outside M)
include hM hd hx

/-- The tadpole of power `2`. -/
theorem value_square : ((d - 4 : ℝ) : ℂ) * val M d (x * (ell M 12)⁻¹ ^ 2) =
    -4 * val M d (x * (ell M 12)⁻¹ ^ 3) := by
  have h := value_two (shell_union hM) (irr_of_dims hd) hx tad
  rw [line_twelve, massU_electron M (.inr rfl)] at h
  have e (r : ℝ) (y : Fld 4) : x * (algebraMap ℝ _ r * y) = r • (x * y) := by
    rw [Algebra.smul_def]; ring
  rw [e, e, map_smul, map_smul, Complex.real_smul, Complex.real_smul] at h
  push_cast at h ⊢
  linear_combination h

/-- The tadpole of power `1`. -/
theorem value_simple : ((d - 2 : ℝ) : ℂ) * val M d (x * (ell M 12)⁻¹) =
    -2 * val M d (x * (ell M 12)⁻¹ ^ 2) := by
  have h := value_euler (shell_union hM) (irr_of_dims hd) hx
    (inv_rad (m := massU M) alone_twelve) (h' := -(line lineU (massU M) 12)⁻¹ ^ 2)
      fun a => inv_radial alone_twelve (tad (M := M)).one a
  rw [line_twelve] at h
  have h0 := ell_ne hM 12
  have e : x * (algebraMap ℝ (Fld 4) d * (ell M 12)⁻¹ +
      2 * Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) * -(ell M 12)⁻¹ ^ 2) =
        (d - 2) • (x * (ell M 12)⁻¹) + (2 : ℝ) • (x * (ell M 12)⁻¹ ^ 2) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_sub, map_ofNat,
      show (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) : Fld 4) = ell M 12 - 1 by
        rw [ell_twelve]; exact (add_sub_cancel_right _ _).symm]
    field_simp
    ring
  change value _ _ _ (x * (algebraMap ℝ (Fld 4) d * (ell M 12)⁻¹ + 2 *
    Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) * -(ell M 12)⁻¹ ^ 2)) = 0 at h
  rw [e, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul] at h
  push_cast at h ⊢
  linear_combination h

/-- The photon with one massive line. -/
theorem value_mixed : ((d - 2 : ℝ) : ℂ) * val M d (x * ((ell M 3)⁻¹ * (ell M 12)⁻¹)) =
    2 * val M d (x * (ell M 12)⁻¹ ^ 2) := by
  have h := value_photon (shell_union hM) (irr_of_dims hd) hx tad
  rw [line_three, line_twelve] at h
  have e (r : ℝ) (y : Fld 4) : x * (algebraMap ℝ _ r * y) = r • (x * y) := by
    rw [Algebra.smul_def]; ring
  have e2 (y : Fld 4) : x * (2 * y) = (2 : ℝ) • (x * y) := by
    rw [Algebra.smul_def, map_ofNat]; ring
  rw [e, e2, map_smul, map_smul, Complex.real_smul, Complex.real_smul] at h
  push_cast at h ⊢
  linear_combination h

end Values

end QED.FourLoop.LoopC

end
