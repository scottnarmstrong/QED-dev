/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngineLift
public import QED.ThreeLoopE.SetELetterVertex
public import QED.ThreeLoopE.SetEEngineSharp
public import QED.ThreeLoopE.SetEF3cPBlock
public import QED.ThreeLoopE.SetEF3cDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The letter `P` of `f3c` in the letter engine

The numerator of the sharp block `P` of `f3c` (the 20-term table `SetEF3c.cGTable`, times the
four electron parameters) is, up to the factor `-4 d (d - 2) (d + 2) (d + 4)`, the fourfold lift
of the trace `vNum` of the unlifted vertex block (18 terms). The kernel checks this in the
coordinates `x`, `r` (`f3cP_check`); the lift theorems of the engine then give the value
(`f3cP_val`): the integral of the letter is `κ` times that of `vNum`, for `d > 4`.

Atoms of the coordinate table `xrTable`: `x 0, …, x 3` (indices `0, …, 3`); the covariances
`r₀ = R(k₂, k₂)`, `r₁ = R(k₂, k₃)`, `r₂ = R(k₃, k₃)` (indices `4, 5, 6`); `d / 2` (index `7`).
-/

@[expose] public section

open MeasureTheory Set Real
open QED.DimReg.DilVal QED.ThreeLoopE.Sharp QED.ThreeLoopE.J2aFix QED.ThreeLoopE.Engine
open QED.ThreeLoopE.Engine.CPoly

namespace QED.ThreeLoopE.F3cP

variable {a b : ℝ}

/-- The coefficient of `k₂` in the momentum of line `k`. -/
def q0 (k : ℕ) : ℤ := if k = 3 then 0 else 1

/-- The coefficient of `k₃` in the momentum of line `k`. -/
def q1 (k : ℕ) : ℤ := if k = 0 then 0 else 1

/-- The covariance of `k₂` (`s = 0`) or `k₃` (`s = 1`) with line `k`, in the atoms `r`. -/
def rq (k : ℕ) : ℕ → CPoly
  | 0 => norm (smul (q0 k) (t1 1 4) ++ smul (q1 k) (t1 1 5))
  | _ => norm (smul (q0 k) (t1 1 5) ++ smul (q1 k) (t1 1 6))

/-- `x k ∂ₖ` of the atoms in the coordinates `x`, `r`. -/
def xrDatom (k a : ℕ) : CPoly :=
  if a < 4 then (if a = k then t1 1 a else [])
  else if a = 4 then smul (-1) (mul (t1 1 k) (mul (rq k 0) (rq k 0)))
  else if a = 5 then smul (-1) (mul (t1 1 k) (mul (rq k 0) (rq k 1)))
  else if a = 6 then smul (-1) (mul (t1 1 k) (mul (rq k 1) (rq k 1)))
  else []

/-- `x k ∂ₖ log U ^ (-d/2)` in the coordinates `x`, `r`. -/
def xrDlog (k : ℕ) : CPoly :=
  smul (-1) (mul (t1 1 7) (mul (t1 1 k) (norm (smul (q0 k) (rq k 0) ++ smul (q1 k) (rq k 1)))))

/-- The table in the coordinates `x`, `r`. -/
abbrev xrTable : Table := (sharpTable 4).withD xrDatom xrDlog [7]

theorem pR (ha : 0 < a) (hb : 0 < b) (i j : Fin 4) (x : Fin 4 → ℝ) :
    (pBlock ha hb).R i j x = (q0 i * q0 j : ℤ) * (pBlock ha hb).R 0 0 x +
      (q0 i * q1 j + q1 i * q0 j : ℤ) * (pBlock ha hb).R 0 3 x +
        (q1 i * q1 j : ℤ) * (pBlock ha hb).R 3 3 x := by
  fin_cases i <;> fin_cases j <;> simp [pBlock, block, bN, σ, q0, q1] <;> ring

/-- The atoms in the coordinates `x`, `r`. -/
noncomputable def xrAtom (ha : 0 < a) (hb : 0 < b) (s : ℝ) (i : ℕ) (x : Fin 4 → ℝ) : ℝ :=
  if h : i < 4 then x ⟨i, h⟩ else if i = 4 then (pBlock ha hb).R 0 0 x
  else if i = 5 then (pBlock ha hb).R 0 3 x else if i = 6 then (pBlock ha hb).R 3 3 x
  else if i = 7 then s else 0

theorem xrAtom_lt (ha : 0 < a) (hb : 0 < b) (s : ℝ) (k : Fin 4) (x : Fin 4 → ℝ) :
    xrAtom ha hb s k x = x k := by
  simp [xrAtom]

theorem eval_rq0 (ha : 0 < a) (hb : 0 < b) (s : ℝ) (k : Fin 4) (x : Fin 4 → ℝ) :
    (rq k 0).eval (fun j => xrAtom ha hb s j x) = (pBlock ha hb).R 0 k x := by
  rw [pR ha hb 0 k]
  fin_cases k <;> simp [rq, q0, q1, eval_norm, eval_append, eval_smul, eval_t1, xrAtom]

theorem eval_rq1 (ha : 0 < a) (hb : 0 < b) (s : ℝ) (k : Fin 4) (x : Fin 4 → ℝ) :
    (rq k 1).eval (fun j => xrAtom ha hb s j x) = (pBlock ha hb).R 3 k x := by
  rw [pR ha hb 3 k]
  fin_cases k <;> simp [rq, q0, q1, eval_norm, eval_append, eval_smul, eval_t1, xrAtom]

theorem eval_rkk (ha : 0 < a) (hb : 0 < b) (s : ℝ) (k : Fin 4) (x : Fin 4 → ℝ) :
    (norm (smul (q0 k) (rq k 0) ++ smul (q1 k) (rq k 1))).eval (fun j => xrAtom ha hb s j x) =
      (pBlock ha hb).R k k x := by
  rw [eval_norm, eval_append, eval_smul, eval_smul, eval_rq0, eval_rq1, pR ha hb k k,
    pR ha hb 0 k, pR ha hb 3 k]
  fin_cases k <;> simp [q0, q1] <;> ring

theorem pR_symm (ha : 0 < a) (hb : 0 < b) (i j : Fin 4) (x : Fin 4 → ℝ) :
    (pBlock ha hb).R i j x = (pBlock ha hb).R j i x := by
  rw [pR ha hb i j, pR ha hb j i]; ring_nf

/-- The derivatives of the block `P` in the coordinates `x`, `r`, with the weight `U ^ (-s)`. -/
noncomputable def xrBlock (ha : 0 < a) (hb : 0 < b) (s : ℝ) : DBlock xrTable where
  atom := xrAtom ha hb s
  w x := (pBlock ha hb).U x ^ (-s)
  w_pos x hx := rpow_pos_of_pos ((pBlock ha hb).U_pos x hx) _
  deriv_atom := fun (x : Fin 4 → ℝ) hx (k : Fin 4) i => by
    have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
    change HasDerivAt _ (_ * (xrDatom k i).eval _) _
    by_cases hi : i < 4
    · have h1 : HasDerivAt (fun t => Function.update x k t ⟨i, hi⟩)
          (if (⟨i, hi⟩ : Fin 4) = k then 1 else 0) (x k) := by
        by_cases h : (⟨i, hi⟩ : Fin 4) = k
        · subst h; simpa using hasDerivAt_id' (x ⟨i, hi⟩)
        · simpa [h] using hasDerivAt_const (x k) (x ⟨i, hi⟩)
      simp only [xrAtom, hi, dite_true]
      refine h1.congr_deriv ?_
      by_cases h : (⟨i, hi⟩ : Fin 4) = k
      · have h' : i = (k : ℕ) := by rw [← h]
        subst h
        simp [xrDatom, hi, eval_t1, h0]
      · have h' : i ≠ (k : ℕ) := fun e => h (Fin.ext e)
        simp [xrDatom, hi, h, h']
    · have hi' : ¬ i < 4 := hi
      rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ 7 < i) with rfl | rfl | rfl | rfl | h7
      · show HasDerivAt (fun t => (pBlock ha hb).R 0 0 (Function.update x k t)) _ _
        refine ((pBlock ha hb).deriv_R x hx 0 0 k).congr_deriv ?_
        simp only [xrDatom, show ¬ (4 : ℕ) < 4 by omega, ite_false, ite_true, eval_smul,
          eval_mul, eval_t1, eval_rq0, xrAtom_lt, pR_symm ha hb k 0]
        field_simp
        push_cast
        ring
      · show HasDerivAt (fun t => (pBlock ha hb).R 0 3 (Function.update x k t)) _ _
        refine ((pBlock ha hb).deriv_R x hx 0 3 k).congr_deriv ?_
        simp only [xrDatom, show ¬ (5 : ℕ) < 4 by omega, show (5 : ℕ) ≠ 4 by omega, ite_false,
          ite_true, eval_smul, eval_mul, eval_t1, eval_rq0, eval_rq1, xrAtom_lt,
          pR_symm ha hb k 3]
        field_simp
        push_cast
        ring
      · show HasDerivAt (fun t => (pBlock ha hb).R 3 3 (Function.update x k t)) _ _
        refine ((pBlock ha hb).deriv_R x hx 3 3 k).congr_deriv ?_
        simp only [xrDatom, show ¬ (6 : ℕ) < 4 by omega, show (6 : ℕ) ≠ 4 by omega,
          show (6 : ℕ) ≠ 5 by omega, ite_false, ite_true, eval_smul, eval_mul, eval_t1, eval_rq1,
          xrAtom_lt, pR_symm ha hb 3 k]
        field_simp
        push_cast
        ring
      · simp [xrAtom, xrDatom]
        exact hasDerivAt_const (x k) s
      · have : ¬ i < 4 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 := by omega
        simp [xrAtom, xrDatom, this]
        exact hasDerivAt_const (x k) (0 : ℝ)
  deriv_w := fun (x : Fin 4 → ℝ) hx (k : Fin 4) => by
    have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
    have hU := (pBlock ha hb).U_pos x hx
    have h1 := ((pBlock ha hb).deriv_U x hx k).rpow_const (p := -s)
      (.inl (by simpa only [Function.update_eq_self] using hU.ne'))
    simp only [Function.update_eq_self] at h1
    refine h1.congr_deriv ?_
    change _ = _ * (xrDlog k).eval _ * _
    rw [xrDlog, eval_smul, eval_mul, eval_mul, eval_t1, eval_t1, eval_rkk, xrAtom_lt,
      Real.rpow_sub_one hU.ne']
    rw [show xrAtom ha hb s 7 x = s from rfl]
    field_simp
    push_cast
    ring

/-- The trace of the unlifted vertex block of `f3c` (powers `1` on all four lines), in the atoms
`r` and `d / 2`: `-d (d-2) (d³ r₀r₁ + 2d³ r₁² + d³ r₁r₂ - 6d² r₀r₁ - 18d² r₁² + 6d² r₀r₂
- 6d² r₁r₂ - 8d r₀r₁ + 20d r₁² - 36d r₀r₂ - 8d r₁r₂ + 16 r₀r₁ + 32 r₀r₂ + 16 r₁r₂)` (generated). -/
def vNum : CPoly := norm [
  ([0,0,0,0,1,1,0,5], -32), ([0,0,0,0,0,2,0,5], -64), ([0,0,0,0,0,1,1,5], -32),
  ([0,0,0,0,1,1,0,4], 128), ([0,0,0,0,0,2,0,4], 352), ([0,0,0,0,1,0,1,4], -96),
  ([0,0,0,0,0,1,1,4], 128), ([0,0,0,0,1,1,0,3], -32), ([0,0,0,0,0,2,0,3], -448),
  ([0,0,0,0,1,0,1,3], 384), ([0,0,0,0,0,1,1,3], -32), ([0,0,0,0,1,1,0,2], -128),
  ([0,0,0,0,0,2,0,2], 160), ([0,0,0,0,1,0,1,2], -416), ([0,0,0,0,0,1,1,2], -128),
  ([0,0,0,0,1,1,0,1], 64), ([0,0,0,0,1,0,1,1], 128), ([0,0,0,0,0,1,1,1], 64)]

/-- A polynomial in `d`, written in `h = d / 2`. -/
def polyIn2h (p : List ℤ) : CPoly :=
  norm (p.zipIdx.map fun t => (List.replicate 7 0 ++ [t.2], t.1 * 2 ^ t.2))

/-- `64 G(d; r₀/2, r₁/2, r₂/2)` for the table `G = SetEF3c.cGTable`, in the atoms `r`, `h`. -/
def gPoly : CPoly :=
  sum (SetEF3c.cGTable.map fun r => mul (polyIn2h r.2.2.2) [([0, 0, 0, 0, r.1, r.2.1, r.2.2.1], 1)])

/-- The numerator of the letter, `-h (h - 1) (h + 1) (h + 2) x₀ x₁ x₂ x₃ · 64 G(d; r/2)` with
`h = d / 2`, that is `-4 d (d - 2) (d + 2) (d + 4) x₀ x₁ x₂ x₃ G(d; r/2)`. -/
def target : CPoly :=
  smul (-1) (mul (norm [([0, 0, 0, 0, 0, 0, 0, 4], 1), ([0, 0, 0, 0, 0, 0, 0, 3], 2),
    ([0, 0, 0, 0, 0, 0, 0, 2], -1), ([0, 0, 0, 0, 0, 0, 0, 1], -2)])
      (mul [([1, 1, 1, 1], 1)] gPoly))

/-- **The kernel check**: the fourfold lift of `vNum` is the numerator of the letter. -/
theorem f3cP_check : allZero (sub (xrTable.liftAll [0, 1, 2, 3] vNum) target) = true := by
  decide +kernel

/-- The atoms of the sharp table that carry `r₀, r₁, r₂, d / 2`. -/
def ren (i : ℕ) : ℕ := if i = 4 then 16 else if i = 5 then 19 else if i = 6 then 31 else 32

/-- **The value of the letter `P` of `f3c`** at fixed photon parameters, for `d > 4`: the integral
of its numerator against `U ^ (-d/2)` converges and equals that of the unlifted trace `vNum`. -/
theorem f3cP_val {d : ℝ} (hd : 4 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => target.eval ((xrBlock ha hb (d / 2)).pt x) *
      (pBlock ha hb).U x ^ (-(d / 2))) (orth (Fin 4)) ∧
    ∫ x in orth (Fin 4), target.eval ((xrBlock ha hb (d / 2)).pt x) *
        (pBlock ha hb).U x ^ (-(d / 2)) =
      ∫ x in orth (Fin 4), vNum.eval ((xrBlock ha hb (d / 2)).pt x) *
        (pBlock ha hb).U x ^ (-(d / 2)) := by
  have hs : (pBlock ha hb).s₀ < d / 2 := by simp only [pBlock]; linarith
  set S := (pBlock ha hb).toEngine hs
  set D := xrBlock ha hb (d / 2)
  set V1 := CPoly.subst (fun i => t1 1 (ren i)) vNum
  have hD : ∀ x ∈ orth (Fin 4), 0 < S.w x := fun x hx => D.w_pos x hx
  have hP : ∀ x ∈ orth (Fin 4), V1.eval ((S.toD hD).pt x) = vNum.eval (D.pt x) := by
    intro x hx
    rw [CPoly.eval_subst]
    refine eval_of_usesOnly (l := [4, 5, 6, 7]) (by decide) fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [eval_t1, Int.cast_one, one_mul]
    rcases hi with rfl | rfl | rfl | rfl
    · exact sharpAtom_c (pBlock ha hb) (d / 2) 0 0 x
    · exact sharpAtom_c (pBlock ha hb) (d / 2) 0 3 x
    · exact sharpAtom_c (pBlock ha hb) (d / 2) 3 3 x
    · exact sharpAtom_h (pBlock ha hb) (d / 2) x
  have ht := (S.toD hD).liftAll_transfer (da := xrDatom) (dl := xrDlog) (cs := [7]) D
    (fun x _ => rfl) hP [0, 1, 2, 3] (by decide)
  have hc : ∀ x ∈ orth (Fin 4), target.eval (D.pt x) =
      ((sharpTable 4).liftAll [0, 1, 2, 3] V1).eval (S.pt x) := fun x hx => by
    have e := eval_eq_zero_of_allZero f3cP_check (D.pt x)
    rw [eval_sub] at e
    rw [show S.pt x = (S.toD hD).pt x from rfl, ht x hx]
    linarith
  have hv := S.val_liftAll V1 [0, 1, 2, 3] (by decide)
  have hi := S.integrableOn ((sharpTable 4).liftAll [0, 1, 2, 3] V1)
  refine ⟨hi.congr_fun (fun x hx => by rw [hc x hx]; rfl) measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth fun x hx => by rw [hc x hx]]
  change S.val _ = _
  rw [hv, Block.val]
  refine setIntegral_congr_fun measurableSet_orth fun x hx => ?_
  rw [show S.pt x = (S.toD hD).pt x from rfl, hP x hx]
  rfl

/-! ### The polynomial `gPoly` and the landed `cG` -/

theorem eval_polyIn2h_aux (v : ℕ → ℝ) : ∀ (p : List ℤ) (n : ℕ),
    CPoly.eval ((p.zipIdx n).map fun t => (List.replicate 7 0 ++ [t.2], t.1 * 2 ^ t.2)) v =
      (2 * v 7) ^ n * QED.Algebra.IBPCert.Poly.eval (2 * v 7) p
  | [], n => by simp [QED.Algebra.IBPCert.Poly.eval]
  | a :: p, n => by
    rw [List.zipIdx_cons, List.map_cons, eval_cons, eval_polyIn2h_aux v p (n + 1),
      Mono.eval_replicate]
    simp only [Mono.eval_cons, Mono.eval_nil, QED.Algebra.IBPCert.Poly.eval_cons]
    push_cast
    ring

theorem eval_polyIn2h (p : List ℤ) (v : ℕ → ℝ) :
    (polyIn2h p).eval v = QED.Algebra.IBPCert.Poly.eval (2 * v 7) p := by
  rw [polyIn2h, eval_norm, eval_polyIn2h_aux, pow_zero, one_mul]

theorem cGTable_deg : ∀ r ∈ SetEF3c.cGTable, r.1 + r.2.1 + r.2.2.1 = 6 := by decide

theorem poly_eval_ofReal (x : ℝ) : ∀ p : List ℤ,
    ((QED.Algebra.IBPCert.Poly.eval x p : ℝ) : ℂ) = QED.Algebra.IBPCert.Poly.eval (x : ℂ) p
  | [] => by simp
  | a :: p => by simp [poly_eval_ofReal x p]

theorem gPoly_aux (v : ℕ → ℝ) : ∀ L : List (ℕ × ℕ × ℕ × List ℤ),
    (∀ r ∈ L, r.1 + r.2.1 + r.2.2.1 = 6) →
    ((((L.map fun r => mul (polyIn2h r.2.2.2) [([0, 0, 0, 0, r.1, r.2.1, r.2.2.1], 1)]).map
      fun P => P.eval v).sum : ℝ) : ℂ) =
      64 * (L.map fun r => QED.Algebra.IBPCert.Poly.eval ((2 * v 7 : ℝ) : ℂ) r.2.2.2 *
        (((v 4 / 2 : ℝ) : ℂ) ^ r.1 * ((v 5 / 2 : ℝ) : ℂ) ^ r.2.1 *
          ((v 6 / 2 : ℝ) : ℂ) ^ r.2.2.1)).sum
  | [], _ => by simp
  | r :: L, h => by
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add]
    rw [gPoly_aux v L fun r hr => h r (List.mem_cons_of_mem _ hr), mul_add]
    congr 1
    rw [eval_mul, eval_polyIn2h, Complex.ofReal_mul, poly_eval_ofReal]
    have hr := h r List.mem_cons_self
    simp only [eval_cons, eval_nil, Mono.eval_cons, Mono.eval_nil, Int.cast_one, one_mul,
      add_zero, pow_zero, mul_one]
    push_cast
    rw [div_pow, div_pow, div_pow]
    have h64 : (64 : ℂ) = 2 ^ r.1 * 2 ^ r.2.1 * 2 ^ r.2.2.1 := by
      rw [← pow_add, ← pow_add, hr]; norm_num
    rw [h64]
    field_simp

/-- **`gPoly` is the landed coefficient `cG`**: `gPoly = 64 cG(d; r₀/2, r₁/2, r₂/2)` with
`d = 2 h`, at any value of the atoms `4, 5, 6, 7 = r₀, r₁, r₂, h`. -/
theorem gPoly_eval (v : ℕ → ℝ) :
    ((gPoly.eval v : ℝ) : ℂ) = 64 * SetEF3c.cG (2 * v 7 : ℝ) (v 4 / 2 : ℝ) (v 5 / 2 : ℝ)
      (v 6 / 2 : ℝ) := by
  rw [gPoly, eval_sum, gPoly_aux v _ cGTable_deg, SetEF3c.cG]

end QED.ThreeLoopE.F3cP
