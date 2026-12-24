/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterForm
public import QED.ThreeLoopE.SetECtLowB
public import QED.ThreeLoopE.SetEF3jCLetter
public import QED.ThreeLoopE.SetESplitDefs
import QED.ThreeLoopE.SetESplitEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerators in the atoms of f3h, and the block of the lines `3`, `4`

A numerator of a term of f3h is a list of monomials in the atoms. The atoms `0, 1, 8, 9` are the
variables `u, x, v, y` of the rainbow block of the lines `3`, `4` with the photons `0`, `1`; the atoms
`2, 3` belong to the one-loop block of the line `5`.

* `sum_t2`: the value of a numerator that is linear in the atom `3`.
* `outI`: the integrand of the two-loop block with the powers `(4, 2)`; `integrable_outI`.
* `ctInt_eq`: the integrand of labels of f2b with the powers `(4, 2)`, from the check `nChk`.
-/

@[expose] public section

open MeasureTheory Set Real QED.DimReg.DilVal QED.Algebra.IBPCert
open QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.Engine.CPoly
open QED.ThreeLoopE.Engine.Rainbow QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEF3j.LetC hiding par
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum QED.ThreeLoopE.CtLowB
open QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj.F3h

/-! ### Numerators -/

/-- A numerator in the atoms of f3h: a coefficient in `d` and the powers of the atoms. -/
abbrev Num := List (List ℤ × List (ℕ × ℕ))

/-- The atoms `0, 1, 8, 9` in the variables of `CtLowB.zpt`. -/
def t2Tab : List (ℕ × ℤ) := [(3, 2), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 2),
  (0, 1)]

/-- The atoms of a numerator are `0, 1, 2, 3, 8, 9`. -/
def atOK (l : Num) : Bool := l.all fun m => m.2.all fun p => [0, 1, 2, 3, 8, 9].contains p.1

/-- A numerator as a polynomial in `d / 2` and the atoms `0, 1, 8, 9`. -/
def outP (l : Num) : CPoly := l.flatMap fun t =>
  mulT ([0, ex t.2 0, ex t.2 1, ex t.2 8, ex t.2 9], 1) (dP t.1)

/-- The value of a numerator at the atoms `0, 1, 8, 9`. -/
noncomputable def outV (l : Num) (d w x r y : ℝ) : ℝ := (l.map fun t => Poly.eval d t.1 *
  (w ^ ex t.2 0 * x ^ ex t.2 1 * r ^ ex t.2 8 * y ^ ex t.2 9)).sum

theorem eval_outP (l : Num) (d w x r y : ℝ) :
    (outP l).eval (fun j => [d / 2, w, x, r, y].getD j 0) = outV l d w x r y := by
  rw [outP, eval_flatMap, outV]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  rw [eval_mulT, eval_dP]
  simp [Mono.eval, mul_div_cancel₀]
  ring

theorem prod_ex (f : ℕ → ℂ) {m : List (ℕ × ℕ)}
    (h : (m.all fun p => [0, 1, 2, 3, 8, 9].contains p.1) = true) :
    (m.map fun p => f p.1 ^ p.2).prod = f 2 ^ ex m 2 * f 3 ^ ex m 3 *
      (f 0 ^ ex m 0 * f 1 ^ ex m 1 * f 8 ^ ex m 8 * f 9 ^ ex m 9) := by
  induction m with
  | nil => simp [ex]
  | cons p m ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.prod_cons, ih h.2]
    obtain ⟨j, k⟩ := p
    have h1 := h.1
    simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex, pow_add] <;> ring

/-- The numerator of the labels at the atoms. -/
theorem sum_t2Num {d w x r y : ℝ} {f : ℕ → ℂ} (h0 : f 0 = w) (h1 : f 1 = x) (h8 : f 8 = r)
    (h9 : f 9 = y) (l : Num) (hl : atOK l = true) (h2 : ∀ m ∈ l, ex m.2 2 = 0 ∧ ex m.2 3 = 0) :
    (l.map fun t => ThmR.evC t.1 (d : ℂ) * (t.2.map fun p => f p.1 ^ p.2).prod).sum =
      (outV l d w x r y : ℝ) := by
  induction l with
  | nil => simp [outV]
  | cons m l ih =>
    simp only [atOK, List.all_cons, Bool.and_eq_true] at hl
    have k := h2 m List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih hl.2 fun m hm => h2 m (List.mem_cons_of_mem _ hm),
      prod_ex f hl.1, k.1, k.2, h0, h1, h8, h9, evC_ofReal]
    simp only [outV, List.map_cons, List.sum_cons]
    push_cast; ring

/-- The numerator of the term `2` is linear in the atom `3`. -/
theorem sum_t2 {d w x r y w' x' : ℝ} {f : ℕ → ℂ} (h0 : f 0 = w) (h1 : f 1 = x) (h8 : f 8 = r)
    (h9 : f 9 = y) (h2 : f 2 = w') (h3 : f 3 = x') (l : Num) (hl : atOK l = true)
    (hs : (l.all fun m => Nat.beq (ex m.2 2) 1 && Nat.ble (ex m.2 3) 1) = true) :
    (l.map fun t => ThmR.evC t.1 (d : ℂ) * (t.2.map fun p => f p.1 ^ p.2).prod).sum =
      (w' * (outV (l.filter fun m => Nat.beq (ex m.2 3) 0) d w x r y +
        x' * outV (l.filter fun m => Nat.beq (ex m.2 3) 1) d w x r y) : ℝ) := by
  induction l with
  | nil => simp [outV]
  | cons m l ih =>
    simp only [atOK, List.all_cons, Bool.and_eq_true] at hl hs
    have k2 : ex m.2 2 = 1 := Nat.eq_of_beq_eq_true hs.1.1
    have k3 : ex m.2 3 ≤ 1 := Nat.le_of_ble_eq_true hs.1.2
    rw [List.map_cons, List.sum_cons, ih hl.2 hs.2, prod_ex f hl.1, k2, h0, h1, h2, h3, h8, h9,
      evC_ofReal]
    generalize hk : ex m.2 3 = k at k3
    interval_cases k <;> simp only [outV, List.filter_cons, hk, List.map_cons, List.sum_cons,
      show Nat.beq 0 0 = true from rfl, show Nat.beq 0 1 = false from rfl,
      show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, ite_true,
      Bool.false_eq_true, ite_false] <;> push_cast <;> ring

/-! ### The two-loop block -/

/-- The integrand of the two-loop block with the numerator `l`; `a`, `b` are the parameters of the
photons, `x 0`, `x 1` those of the lines, with their powers `4`, `2`. -/
noncomputable def outI (l : Num) (d a b : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ 3 * x 1 * outV l d (uF b (x 1)) (xF b (x 1)) (vF a b (x 0) (x 1)) (yF a b (x 0) (x 1)) *
    wt d a b x

theorem integrable_outI (l : Num) {d a b : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (outI l d a b) (orth (Fin 2)) := by
  refine ((block hd ha hb).integrable (mulT ([0, 3, 1], 1) (CPoly.sum (l.map fun t =>
    lab t.1 (ex t.2 0) (ex t.2 8) (ex t.2 1) (ex t.2 9))))).congr_fun (fun (x : Fin 2 → ℝ) hx => ?_)
    measurableSet_orth
  change CPoly.eval _ (fun j => at' d a b j x) * wt d a b x = _
  unfold outI outV
  rw [eval_mulT, eval_sum, List.map_map]
  congr 1
  have hm : Mono.eval [0, 3, 1] (fun j => at' d a b j x) = x 0 ^ 3 * x 1 := by
    simp [Mono.eval, at']
  simp only [hm, Int.cast_one, one_mul]
  refine congrArg (_ * List.sum ·) (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, eval_lab hb hx]
  ring

/-- The atoms of f3h are those of `CtLowB.zpt`. -/
theorem zpt_atoms {d a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    2 * zpt d ![a, b, x 0, x 1] 3 = (uF b (x 1) : ℝ) ∧
    zpt d ![a, b, x 0, x 1] 1 = (xF b (x 1) : ℝ) ∧
    2 * zpt d ![a, b, x 0, x 1] 2 = (vF a b (x 0) (x 1) : ℝ) ∧
    zpt d ![a, b, x 0, x 1] 0 = (yF a b (x 0) (x 1) : ℝ) := by
  have p0 := mem_orth.1 hx 0
  have p1 := mem_orth.1 hx 1
  have hS := sym_pos ha hb p0 p1
  have hU : U4 ![a, b, x 0, x 1] = sym a b (x 0) (x 1) := rfl
  have hC : (b + x 1 : ℂ) ≠ 0 := mod_cast (add_pos hb p1).ne'
  have hSC : (sym a b (x 0) (x 1) : ℂ) ≠ 0 := mod_cast hS.ne'
  rw [vF_eq hb p1, yF_eq hb p1]
  simp only [zpt, hU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, uF, xF]
  push_cast
  refine ⟨by ring, by ring, by ring, ?_⟩
  field_simp
  simp only [sym]
  push_cast
  ring

/-- The exponent of f2b. -/
theorem gF_phi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    gF ctLine2b ctExt2b (extT (par ![a, b, x 0, x 1])) / U4 ![a, b, x 0, x 1] =
      phi a b (x 0) (x 1) := by
  have p0 := mem_orth.1 hx 0
  have p1 := mem_orth.1 hx 1
  have hU : U4 ![a, b, x 0, x 1] = sym a b (x 0) (x 1) := rfl
  rw [phi_eq ha hb p0 p1, hU]
  congr 1
  simp [gF, gVec, gMat, ctLine2b, ctExt2b, extT, par, Matrix.adjugate_fin_three, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  ring

/-- **Labels of f2b with the powers `(4, 2)`** have the integrand `outI l`, if the check accepts
their numerator `l`. -/
theorem ctInt_eq {T : LinComb} {l : Num} (hc : nChk ctLine2b ctExt2b sgT
      [1, 1, 0, 4, 2, 0, 0, 0, 0] (ctPad2 T) F2bBare.blk t2Tab 1 l = true) (hl : atOK l = true)
    (hl' : ∀ m ∈ l, ex m.2 2 = 0 ∧ ex m.2 3 = 0) {d a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) : ctInt ctLine2b ctExt2b [1, 1, 0, 4, 2] (ctPad2 T) d
      (Fin.append ![a, b, 1] x : Fin (3 + 2) → ℝ) = (outI l d a b x : ℝ) := by
  have p0 := mem_orth.1 hx 0
  have p1 := mem_orth.1 hx 1
  have h : ∀ i, 0 < (![a, b, x 0, x 1] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;> [exact ha; exact hb; exact p0; exact p1]
  have e0 : (Fin.append ![a, b, 1] x : Fin (3 + 2) → ℝ) = par ![a, b, x 0, x 1] := by
    funext i; fin_cases i <;> rfl
  have hS := sym_pos ha hb p0 p1
  have hU : U4 ![a, b, x 0, x 1] = sym a b (x 0) (x 1) := rfl
  rw [e0]
  have h3 : zpt d ![a, b, x 0, x 1] 9 = d := rfl
  have h9 : gPt ctLine2b ctExt2b d (extT (par ![a, b, x 0, x 1])) 9 = d := rfl
  have h1 := nChk_sound hc (h9.trans h3.symm) (gPt_par d h)
  have h4 (t : List ℤ) : gPow [1, 1, 0, 4, 2] t = gPow [1, 1, 0, 4, 2, 0, 0, 0, 0] t :=
    funext fun i => by rw [gPow, gPow]; fin_cases i <;> rfl
  have e5 : (∏ i, (par ![a, b, x 0, x 1] i : ℂ) ^
      (([1, 1, 0, 4, 2] : List ℤ).getD i 0 - 1).toNat) = (x 0 : ℂ) ^ 3 * x 1 := by
    simp [Fin.prod_univ_succ, par]
  have hd : (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) := by push_cast; ring
  obtain ⟨z0, z1, z8, z9⟩ := zpt_atoms (d := d) ha hb hx
  have hF := gF_phi ha hb hx
  generalize zpt d ![a, b, x 0, x 1] = z at h1 h3 z0 z1 z8 z9
  have h2 := sum_t2Num (d := d) (f := fun j => ((t2Tab.getD j (0, 0)).2 : ℂ) *
    z (Fin.ofNat 10 (t2Tab.getD j (0, 0)).1)) ((congrArg (· * z 3) Int.cast_two).trans z0)
    ((congrArg (· * z 1) Int.cast_one).trans ((one_mul _).trans z1))
    ((congrArg (· * z 2) Int.cast_two).trans z8)
    ((congrArg (· * z 0) Int.cast_one).trans ((one_mul _).trans z9)) l hl hl'
  simp only [← h4] at h1
  rw [h3, h2, Int.cast_one, one_mul] at h1
  rw [ctInt, ctNum, e5, h1, gGauss, gU_par, hF, hU, outI, wt, hd, ← Complex.ofReal_cpow hS.le]
  push_cast
  ring

end QED.ChainProof.SetECrossMaj.F3h
