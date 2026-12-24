/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jPCCert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The integral of the letter `PC` of f3j

`jsTerm_PC` writes the term of the forest `PC` as the soft line of the photon `0`, times the
damping of the two other photons, times the numerator `dataPC` on the sharp rainbow block.
`integral_letPC`: the term is integrable over the electron parameters and its integral vanishes.
-/

public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.SetEF3j.LetPC

open QED.Algebra.IBPCert Engine Engine.CPoly Engine.Rainbow Real LetC OneFix

variable {d a₀ a b : ℝ}

/-- The determinant of the vertex block is that of the rainbow block. -/
theorem loopU_eq (x : Fin 2 → ℝ) :
    loopU (vtxU j2bPq) (vtxV j2bPq) a b x = sym a b (x 0) (x 1) := by
  change loopU (n := 2) (fun i => (j2bPq.getD i (0, 0)).1) (fun i => (j2bPq.getD i (0, 0)).2)
    a b x = _
  rw [loopU_eq_triU (p := x 0) (q := 0) (r := x 1) (by simp [j2bPq, Fin.sum_univ_succ])
    (by simp [j2bPq, Fin.sum_univ_succ]) (by simp [j2bPq, Fin.sum_univ_succ]), triU, sym]
  ring

theorem loops (x : Fin 2 → ℝ) :
    loop00 (n := 2) (vtxU j2bPq) a x = a + x 0 + x 1 ∧
    loop01 (n := 2) (vtxU j2bPq) (vtxV j2bPq) x = x 1 ∧
    loop11 (n := 2) (vtxV j2bPq) b x = b + x 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [loop00, vtxU, j2bPq, Fin.sum_univ_succ]; ring
  · simp [loop01, vtxU, vtxV, j2bPq, Fin.sum_univ_succ]
  · simp [loop11, vtxV, j2bPq, Fin.sum_univ_succ]

/-- The entries of the inverse matrix in the variables of the rainbow block. -/
theorem loopR_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    loopR (vtxU j2bPq) (vtxV j2bPq) a b x 0 = vF a b (x 0) (x 1) ∧
    loopR (vtxU j2bPq) (vtxV j2bPq) a b x 1 = -(x 1 * uF b (x 1) * vF a b (x 0) (x 1)) ∧
    loopR (vtxU j2bPq) (vtxV j2bPq) a b x 2 =
      uF b (x 1) + (x 1) ^ 2 * uF b (x 1) ^ 2 * vF a b (x 0) (x 1) := by
  have h0 := mem_orth.1 hx 0
  have h1 := mem_orth.1 hx 1
  have hB : b + x 1 ≠ 0 := (add_pos hb h1).ne'
  have hS := (sym_pos ha hb h0 h1).ne'
  obtain ⟨e0, e1, e2⟩ := loops (a := a) (b := b) x
  have hv : vF a b (x 0) (x 1) = (b + x 1) / sym a b (x 0) (x 1) := by
    rw [vF_eq hb h1]
  have hs : sym a b (x 0) (x 1) = (a + x 0 + x 1) * (b + x 1) - x 1 ^ 2 := by rw [sym]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, ← loopU_eq]; exact congrArg (· / _) e2
  · rw [hv, uF, ← loopU_eq]
    refine (congrArg (- · / _) e1).trans ?_
    rw [loopU_eq]; field_simp
  · rw [hv, uF, ← loopU_eq]
    refine (congrArg (· / _) e0).trans ?_
    rw [loopU_eq]; field_simp; rw [hs]; ring

/-- The numerator in the atoms of the vertex block. -/
theorem eval_dataV (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    dataV.eval (fun i => vtxAtom j2bPq a b (d / 2) i x) =
      dataPC.eval fun j => at' d a b j x := by
  have h := eval_eq_zero_of_allZero subst_ok fun j => at' d a b j x
  rw [eval_sub, CPoly.eval_subst, sub_eq_zero] at h
  rw [← h]
  obtain ⟨r0, r1, r2⟩ := loopR_eq ha hb hx
  congr 1
  funext i
  match i with
  | 0 => simp [vtxAtom, toRb, at', Mono.eval]
  | 1 => simp [vtxAtom, toRb, at', Mono.eval, r0]
  | 2 => simp [vtxAtom, toRb, at', Mono.eval, r1, mul_assoc]
  | 3 => simp [vtxAtom, toRb, at', Mono.eval, r2, mul_assoc]
  | 4 =>
    refine (congrArg₂ (fun r s : ℝ => x 0 * (((1 : ℤ) : ℝ) * r + ((0 : ℤ) : ℝ) * s))
      r0 r1).trans ?_
    simp [toRb, at', Mono.eval]
  | 5 =>
    refine (congrArg₂ (fun r s : ℝ => x 0 * (((1 : ℤ) : ℝ) * r + ((0 : ℤ) : ℝ) * s))
      r1 r2).trans ?_
    simp [toRb, at', Mono.eval]; left; ring
  | 6 =>
    refine (congrArg₂ (fun r s : ℝ => x 1 * (((1 : ℤ) : ℝ) * r + ((1 : ℤ) : ℝ) * s))
      r0 r1).trans ?_
    simp [toRb, at', Mono.eval]; ring
  | 7 =>
    refine (congrArg₂ (fun r s : ℝ => x 1 * (((1 : ℤ) : ℝ) * r + ((1 : ℤ) : ℝ) * s))
      r1 r2).trans ?_
    simp [toRb, at', Mono.eval]; ring
  | i + 8 =>
    have h2 : ¬ (i + 4) / 2 < j2bPq.length := by
      change ¬ (i + 4) / 2 < 2; omega
    exact (dite_eq_right h2).trans (by simp [toRb])

/-- **The numerator of `PC` integrates to zero on the sharp rainbow block.** -/
theorem integral_dataPC (hd : 4 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : Fin 2 → ℝ => dataPC.eval (fun j => at' d a b j x) *
      sym a b (x 0) (x 1) ^ (-(d / 2))) (orth (Fin 2)) ∧
    ∫ x in orth (Fin 2), dataPC.eval (fun j => at' d a b j x) *
      sym a b (x 0) (x 1) ^ (-(d / 2)) = 0 := by
  obtain ⟨i, e⟩ := vtxValue_of (k := 0) j2bPq_conv cert_check rfl rfl a b (d / 2) ha hb
    (by linarith)
  have h : ∀ x ∈ orth (Fin 2), dataV.eval (fun i => vtxAtom j2bPq a b (d / 2) i x) *
      loopU (vtxU j2bPq) (vtxV j2bPq) a b x ^ (-(d / 2)) =
      dataPC.eval (fun j => at' d a b j x) * sym a b (x 0) (x 1) ^ (-(d / 2)) := fun x hx => by
    rw [eval_dataV ha hb hx, loopU_eq]
  rw [Int.cast_zero, zero_mul] at e
  exact ⟨IntegrableOn.congr_fun i h measurableSet_orth,
    (setIntegral_congr_fun measurableSet_orth h).symm.trans e⟩

/-- The term of the forest `PC` as a product. -/
theorem jsTerm_PC (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) {y : Fin 3 → ℝ}
    (hy : y ∈ orth (Fin 3)) : jsTerm .PC d (par a₀ a b y) =
      (-(d - 1) * (d - 2) * Real.exp (-(a + b)) * (soft d a₀ (y 0) *
        (dataPC.eval (fun j => at' d a b j (inn y)) *
          sym a b (inn y 0) (inn y 1) ^ (-(d / 2)))) : ℝ) := by
  have hp := par_pos ha₀ ha hb hy
  have h0 := mem_orth.1 hy 0
  have hS := sym_pos ha hb (mem_orth.1 hy 1) (mem_orth.1 hy 2)
  have hT : 0 < a₀ + y 0 := add_pos ha₀ h0
  have eT : jdT 1 0 (par a₀ a b y) = a₀ + y 0 := by simp [jdT, jdC, par]
  have eU : jForU .PC (par a₀ a b y) = sym a b (y 1) (y 2) * (a₀ + y 0) := by
    change jV _ * jdW 1 _ * jdT 1 0 _ = _
    rw [(blk_eq (a := a) (a₀ := a₀) hb hy).2.2.2.2, eT]
  have eE : jsE false false 1 0 (par a₀ a b y) = a + b + y 0 ^ 2 / (a₀ + y 0) := by
    rw [jsE, eT]
    simp [jdC, par]
    ring
  have hl : ∀ t ∈ jpP (jpK jpN), t.1.length = 6 := fun t ht => by
    have h := List.all_eq_true.1 (show Shape _ from shapeP) t ht
    split at h
    · rename_i e; rw [e]; rfl
    · cases h
  have hP : (∏ i, (par a₀ a b y i : ℂ) ^ (jNu i - 1)) = (y 0 ^ 2 * (y 1 ^ 2 * y 2) : ℝ) := by
    simp [Fin.prod_univ_succ, par, jNu]
  have hN : jsNum .PC (d : ℂ) (par a₀ a b y) = 1 / 4 *
      ((Real.exp (-jsE false false 1 0 (par a₀ a b y)) : ℂ) *
        jpEv d 1 0 (par a₀ a b y) (jsBase .PC)) := rfl
  rw [jsTerm, hP, hN, base_eq, jpEv_mul hp (by decide) hl, jpEv_L hb hy shapeP, jpEv_E, eU, eE,
    show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (mul_pos hS hT).le, mul_rpow hS.le hT.le, neg_add, Real.exp_add,
    dataPC, eval_labsP hb (inn_mem hy)]
  simp only [inn, soft, oneW, par, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  push_cast
  ring

/-- **The letter `PC` of f3j vanishes** at fixed photon parameters. -/
theorem integral_letPC (hd : 4 < d) (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : Fin 3 → ℝ => jsTerm .PC d ![a₀, a, b, y 0, y 1, y 2])
      (orth (Fin 3)) ∧
    ∫ y in orth (Fin 3), jsTerm .PC d ![a₀, a, b, y 0, y 1, y 2] = 0 := by
  obtain ⟨i1, e1⟩ := integral_dataPC hd ha hb
  obtain ⟨i3, -⟩ := integral_soft (by linarith : 0 < d) ha₀
  obtain ⟨i4, e4⟩ := integral_split12 i3 i1
  have hC : ∀ y ∈ orth (Fin 3), jsTerm .PC d ![a₀, a, b, y 0, y 1, y 2] = _ :=
    fun y hy => jsTerm_PC ha₀ ha hb hy
  refine ⟨IntegrableOn.congr_fun (i4.const_mul _).ofReal (fun y hy => (hC y hy).symm)
    measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth hC, integral_complex_ofReal, integral_const_mul,
    e4, e1, mul_zero, mul_zero, Complex.ofReal_zero]

end QED.ThreeLoopE.SetEF3j.LetPC
