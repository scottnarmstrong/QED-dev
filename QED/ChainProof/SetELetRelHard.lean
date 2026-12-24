/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterRel
public import QED.ThreeLoopE.SetEF3jPCLetter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The hard blocks of f3b `B` and of f3i `A`, `B`

The massive two-loop blocks of these letters have the momenta `(1, 0), (1, 1)`, as `a₂` in the
family f2b. Their numerators are `-1 / 16` times the numerator of the bare term of `a₂`, before the
integration, so no integration by parts is needed.

* `toBlk`: the atoms of the massive block in the variables `d / 2, p, q, u, v` of the rainbow block
  (`SetEF3jCBlock`), with the photon parameters `a`, `b` as the variables `5`, `6`.
* `pull`: a monomial with `a ^ i v ^ j`, `i ≤ j`, in the variable `a v = 1 - y`.
* `hardOk`: the comparison of the polynomials, run by the kernel.
* `massC_hard`: the value of the block, in each order of the photons.
* `relHardB`, `relHardIA`, `relHardIB`: the relations of `SetELetterRel`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetEF3j
open QED.ThreeLoopE.SetEF3j.LetC QED.ThreeLoopE.Engine.Rainbow

namespace QED.ChainProof.SetECrossMaj

/-! ### The comparison of the numerators -/

/-- The atoms of the massive block `p, q, a, b, R₀₀, R₁₁, S₁, S₀, R₀₁, d / 2` in the variables
`d / 2, p, q, u, v, a, b`. -/
def toBlk : ℕ → CPoly
  | 0 => CPoly.var 1
  | 1 => CPoly.var 2
  | 2 => CPoly.var 5
  | 3 => CPoly.var 6
  | 4 => CPoly.var 4
  | 5 => [([0, 0, 0, 1], 1), ([0, 0, 2, 2, 1], 1)]
  | 6 => [([0, 0, 1, 1], 1), ([0, 1, 1, 1, 1], -1), ([0, 0, 2, 1, 1], -1), ([0, 0, 3, 2, 1], 1)]
  | 7 => [([0, 1, 0, 0, 1], 1), ([0, 0, 1, 0, 1], 1), ([0, 0, 2, 1, 1], -1)]
  | 8 => [([0, 0, 1, 1, 1], -1)]
  | 9 => CPoly.var 0
  | _ => []

/-- Every power of `a` comes with at least this power of `v`. -/
def pullOk : Mono → Bool
  | _ :: _ :: _ :: _ :: j :: i :: _ => Nat.ble i j
  | _ => true

/-- `a ^ i v ^ j` as `(a v) ^ i v ^ (j - i)`. -/
def pull : Mono → Mono
  | e₀ :: e₁ :: e₂ :: e₃ :: j :: i :: m => e₀ :: e₁ :: e₂ :: e₃ :: (j - i) :: i :: m
  | m => m

/-- The variables, with `1 - y` for `a v`. -/
def pullSub : ℕ → CPoly
  | 5 => [([], 1), ([0, 1, 0, 0, 1], -1), ([0, 0, 1, 0, 1], -1), ([0, 0, 2, 1, 1], 1)]
  | i => CPoly.var i

/-- **The check**: `16 N` is minus the numerator of the bare term of `a₂`. -/
def hardOk (N : CPoly) : Bool :=
  let P := CPoly.subst toBlk N
  P.all (fun t => pullOk t.1) && CPoly.allZero (CPoly.sub
    (CPoly.smul 16 (CPoly.subst pullSub (P.map fun t => (pull t.1, t.2)))) (CPoly.smul (-1) valueP))

theorem hardOk_B : hardOk F3b.BG0 = true := by decide +kernel

theorem hardOk_IA : hardOk F3i.AG0 = true := by decide +kernel

theorem hardOk_IB : hardOk F3i.BG0 = true := by decide +kernel

/-- **Control**: a changed coefficient is rejected. -/
theorem hardOk_control : hardOk (([2, 1], 1) :: F3b.BG0) = false := by decide +kernel

/-! ### Values -/

theorem eval_pull {w w' : ℕ → ℝ} (h5 : w' 5 = w 4 * w 5) (h : ∀ i, i ≠ 5 → w' i = w i) :
    ∀ m : Mono, pullOk m = true → (pull m).eval w' = m.eval w
  | e₀ :: e₁ :: e₂ :: e₃ :: j :: i :: m, hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_ble_eq_true hm)
    simp only [pull, Mono.eval, Nat.reduceAdd, h5, h 0 (by decide), h 1 (by decide),
      h 2 (by decide), h 3 (by decide), h 4 (by decide), Nat.add_sub_cancel_left]
    have e : (fun i => w' (i + 1 + 1 + 1 + 1 + 1 + 1)) =
        fun i => w (i + 1 + 1 + 1 + 1 + 1 + 1) := by
      funext n; exact h _ (by omega)
    rw [e]
    ring
  | [], _ => rfl
  | [_], _ => by simp [pull, Mono.eval, h]
  | [_, _], _ => by simp [pull, Mono.eval, h]
  | [_, _, _], _ => by simp [pull, Mono.eval, h]
  | [_, _, _, _], _ => by simp [pull, Mono.eval, h]
  | [_, _, _, _, _], _ => by simp [pull, Mono.eval, h]

theorem eval_map_pull {w w' : ℕ → ℝ} (h5 : w' 5 = w 4 * w 5) (h : ∀ i, i ≠ 5 → w' i = w i)
    {P : CPoly} (hP : P.all (fun t => pullOk t.1) = true) :
    CPoly.eval (P.map fun t => (pull t.1, t.2)) w' = P.eval w := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    rw [List.all_cons, Bool.and_eq_true] at hP
    rw [List.map_cons, CPoly.eval_cons, CPoly.eval_cons, ih hP.2, eval_pull h5 h t.1 hP.1]

/-- The variables of the rainbow block, with `a`, `b` as `5`, `6`. -/
noncomputable def blkVar (d a b : ℝ) (x : Fin 2 → ℝ) : ℕ → ℝ
  | 5 => a
  | 6 => b
  | i => at' d a b i x

variable {d a b : ℝ}

theorem loop_sums (x : Fin 2 → ℝ) :
    ∑ i : Fin 2, x i * vtxU j2bPq i = x 0 + x 1 ∧ ∑ i : Fin 2, x i * vtxV j2bPq i = x 1 := by
  constructor <;> simp [vtxU, vtxV, j2bPq, Fin.sum_univ_succ]

theorem yF_poly (b p q : ℝ) (hb : b + q ≠ 0) :
    yF a b p q = (p + q - q ^ 2 * uF b q) * vF a b p q := by
  rw [yF, xF, uF]
  field_simp
  ring

/-- The means of the block. -/
theorem loopS_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    loopS (n := 2) (vtxU j2bPq) (vtxV j2bPq) a b x 0 = yF a b (x 0) (x 1) ∧
      loopS (n := 2) (vtxU j2bPq) (vtxV j2bPq) a b x 1 =
        x 1 * uF b (x 1) * (1 - yF a b (x 0) (x 1)) := by
  obtain ⟨r0, r1, r2⟩ := LetPC.loopR_eq ha hb hx
  obtain ⟨s0, s1⟩ := loop_sums x
  have hy := yF_poly (a := a) b (x 0) (x 1) (add_pos hb (mem_orth.1 hx 1)).ne'
  constructor
  · change loopR (n := 2) (vtxU j2bPq) (vtxV j2bPq) a b x 0 * (∑ i : Fin 2, x i * vtxU j2bPq i) +
      loopR (n := 2) (vtxU j2bPq) (vtxV j2bPq) a b x 1 * (∑ i : Fin 2, x i * vtxV j2bPq i) = _
    refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) r0 s0) (congrArg₂ (· * ·) r1 s1)).trans ?_
    rw [hy]; ring
  · change loopR (n := 2) (vtxU j2bPq) (vtxV j2bPq) a b x 1 * (∑ i : Fin 2, x i * vtxU j2bPq i) +
      loopR (n := 2) (vtxU j2bPq) (vtxV j2bPq) a b x 2 * (∑ i : Fin 2, x i * vtxV j2bPq i) = _
    refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) r1 s0) (congrArg₂ (· * ·) r2 s1)).trans ?_
    rw [hy]; ring

theorem eval_toBlk (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) (i : ℕ) :
    (toBlk i).eval (blkVar d a b x) = mtAtom j2bPq a b (d / 2) i x := by
  obtain ⟨r0, r1, r2⟩ := LetPC.loopR_eq ha hb hx
  obtain ⟨s0, s1⟩ := loopS_eq ha hb hx
  have hy := yF_poly (a := a) b (x 0) (x 1) (add_pos hb (mem_orth.1 hx 1)).ne'
  match i with
  | 0 => simp [toBlk, CPoly.var, Mono.eval, blkVar, at', mtAtom, j2bPq]
  | 1 => simp [toBlk, CPoly.var, Mono.eval, blkVar, at', mtAtom, j2bPq]
  | 2 => simp [toBlk, CPoly.var, Mono.eval, blkVar, mtAtom, j2bPq]
  | 3 => simp [toBlk, CPoly.var, Mono.eval, blkVar, mtAtom, j2bPq]
  | 4 =>
    refine Eq.trans ?_ r0.symm
    simp [toBlk, CPoly.var, Mono.eval, blkVar, at']
  | 5 =>
    refine Eq.trans ?_ r2.symm
    simp [toBlk, Mono.eval, blkVar, at']; ring
  | 6 =>
    refine Eq.trans ?_ s1.symm
    rw [hy]
    simp [toBlk, Mono.eval, blkVar, at']; ring
  | 7 =>
    refine Eq.trans ?_ s0.symm
    rw [hy]
    simp [toBlk, Mono.eval, blkVar, at']; ring
  | 8 =>
    refine Eq.trans ?_ r1.symm
    simp [toBlk, Mono.eval, blkVar, at']; ring
  | 9 => simp [toBlk, CPoly.var, Mono.eval, blkVar, at', mtAtom, j2bPq]
  | n + 10 => simp [toBlk, mtAtom, j2bPq]

/-- **The numerators agree** before the integration. -/
theorem eval_hard {N : CPoly} (h : hardOk N = true) (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ}
    (hx : x ∈ orth (Fin 2)) :
    16 * N.eval (fun i => mtAtom j2bPq a b (d / 2) i x) =
      -valueP.eval fun j => at' d a b j x := by
  simp only [hardOk, Bool.and_eq_true] at h
  have h1 := mem_orth.1 hx 1
  have hp : a + x 0 + b * xF b (x 1) ≠ 0 := by
    have := mem_orth.1 hx 0
    have : 0 < xF b (x 1) := mul_pos h1 (inv_pos.2 (add_pos hb h1))
    positivity
  have hv : vF a b (x 0) (x 1) * a = 1 - yF a b (x 0) (x 1) := by
    rw [yF, vF]; field_simp; ring
  have hy := yF_poly (a := a) b (x 0) (x 1) (add_pos hb h1).ne'
  have e1 : (CPoly.subst toBlk N).eval (blkVar d a b x) =
      N.eval fun i => mtAtom j2bPq a b (d / 2) i x := by
    rw [CPoly.eval_subst]
    exact congrArg _ (funext fun i => eval_toBlk ha hb hx i)
  -- the valuation with `1 - y` at the place of `a`
  have e2 := eval_map_pull (w := blkVar d a b x)
    (w' := fun i => (pullSub i).eval (blkVar d a b x))
    (by
      refine Eq.trans ?_ hv.symm
      rw [hy]
      simp [pullSub, Mono.eval, blkVar, at']; ring)
    (fun i hi => by
      have : pullSub i = CPoly.var i := by
        unfold pullSub; split
        · exact absurd rfl hi
        · rfl
      rw [this]; exact CPoly.eval_var i _) h.1
  rw [← CPoly.eval_subst, e1] at e2
  have e3 := CPoly.eval_eq_zero_of_allZero h.2 (blkVar d a b x)
  rw [CPoly.eval_sub, CPoly.eval_smul, CPoly.eval_smul, e2] at e3
  have e4 : valueP.eval (blkVar d a b x) = valueP.eval fun j => at' d a b j x :=
    CPoly.eval_of_usesOnly (l := [0, 1, 2, 3, 4]) (by decide +kernel) fun i hi => by
      fin_cases hi <;> rfl
  rw [e4] at e3
  push_cast at e3
  linarith

/-- The weights agree. -/
theorem massTwoW_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    massTwoW j2bPq a b (d / 2) x = wt d a b x := by
  obtain ⟨s0, s1⟩ := loopS_eq ha hb hx
  obtain ⟨t0, t1⟩ := loop_sums x
  refine congrArg₂ (fun u f => u ^ (-(d / 2)) * Real.exp (-f)) (LetPC.loopU_eq x) ?_
  refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) t0 s0) (congrArg₂ (· * ·) t1 s1)).trans ?_
  rw [phi, xF]

/-- **The value of the hard block**, in each order of the photons. -/
theorem massC_hard {N : CPoly} (h : hardOk N = true) (d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    16 * massC [(1, 0), (1, 1)] N d a b = -F3j.a2bBare d a b := by
  have e : F3j.a2bBare d a b = ((-16 * massVal j2bPq N d a b : ℝ) : ℂ) := by
    rw [massVal, ← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_orth fun x hx => ?_
    have h1 := eval_hard (d := d) h ha hb hx
    refine (bareA2_eq (d := d) ha hb hx).trans (congrArg Complex.ofReal ?_)
    rw [← massTwoW_eq ha hb hx]
    linear_combination massTwoW j2bPq a b (d / 2) x * h1
  rw [e]
  change 16 * ((massVal j2bPq N d a b : ℝ) : ℂ) = _
  push_cast
  ring

/-! ### The relations -/

theorem forPh_hard {N : CPoly} (h : hardOk N = true) : ForPh₂ fun d x y =>
    16 * (massC [(1, 0), (1, 1)] N d x y + massC [(1, 0), (1, 1)] N d y x) =
      -(F3j.a2bBare d x y + F3j.a2bBare d y x) := fun d _ _ x y hx hy => by
  beta_reduce
  rw [mul_add, massC_hard h d hx hy, massC_hard h d hy hx]
  ring

/-- **The hard block of the letter `B` of f3b.** -/
theorem relHardB : RelHardB := forPh_hard hardOk_B

/-- **The hard block of the letter `A` of f3i.** -/
theorem relHardIA : RelHardIA := forPh_hard hardOk_IA

/-- **The hard block of the letter `B` of f3i.** -/
theorem relHardIB : RelHardIB := forPh_hard hardOk_IB

end QED.ChainProof.SetECrossMaj
