/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESplitBlocks
public import QED.ThreeLoopE.SetETermF3cP
import QED.ThreeLoopE.SetESplitEval
import QED.ThreeLoopE.SetESplitSound
import Mathlib.Tactic.FieldSimp

/-!
# The letter `P` of f3c

At fixed photon parameters `a 0, a 1, a 2` and for `d > 4` the integral of the landed subtraction
term `SetEF3c.cTermSharpP` over the five electron parameters is an elementary factor times the
outer one-loop integral times the value of the sharp two-loop block, the integral of its trace
`cPV` at zero momentum (`cTermSharpP_value`).
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.ThreeLoopE.ThmR

namespace QED.ThreeLoopE.Engine

open CPoly SetEF3c

/-- `(d - 1) (d - 2) ^ 2 (d + 2) (d + 4)` in `d / 2`. -/
def cPNorm : CPoly := [([], -32), ([1], 80), ([2], 16), ([3], -112), ([4], 16), ([5], 32)]

/-- The numerator `x ((d - 2) s ^ 2 - 2 s)` of the outer factor, `s = x / (a + x)`. -/
def cPOuter : CPoly := [([0, 0, 1, 1], -2), ([0, 0, 2, 1], -2), ([1, 0, 2, 1], 2)]

/-- The term `P` of f3c is a massive block with one line times a sharp two-loop block. -/
def splitF3cP : Split :=
  ⟨3, 5, [oneFac 8 0 3, vtxFac 8 1 2 cPq [4, 5, 6, 7]], [[], [0]],
    [(0, var 11), (1, var 12), (2, var 13), (3, var 10)], [[cPOuter, mul cPNorm cPData]]⟩

theorem splitF3cP_check : splitF3cP.check TermEq.f3c TermEq.f3cP = true := by decide +kernel

/-- Control: without the elementary factor the check fails. -/
theorem splitF3cP_control :
    { splitF3cP with num := [[cPOuter, cPData]] }.check TermEq.f3c TermEq.f3cP = false := by
  decide +kernel

/-- The outer factor of the letter `P` of f3c. -/
noncomputable def cPOut (d a : ℝ) : ℝ :=
  ∫ x in Ioi 0, x * ((d - 2) * (x / (a + x)) ^ 2 - 2 * (x / (a + x))) * OneFix.oneW d a x

/-- The value of the sharp block `P` of f3c: the integral of the trace at zero momentum. -/
noncomputable def cPVal (d a b : ℝ) : ℝ :=
  ∫ x in orth (Fin 4), cPV.eval (fun i => vtxAtom cPq a b (d / 2) i x) *
    loopU (vtxU cPq) (vtxV cPq) a b x ^ (-(d / 2))

/-- **The letter `P` of f3c** at fixed photon parameters, for `d > 4`. -/
theorem cTermSharpP_value {d : ℝ} (hd : 4 < d) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 5 → ℝ => cTermSharpP d (Fin.append a y)) (orth (Fin 5)) ∧
      ∫ y in orth (Fin 5), cTermSharpP d (Fin.append a y) =
        (-(4 * (d - 1) * (d - 2) / d) * Real.exp (-(a 1 + a 2)) * cPOut d (a 0) *
          cPVal d (a 1) (a 2) : ℝ) := by
  have h1 := oneFac_val (N := 8) (i := 0) (l := 3) ha (by omega) (by omega) (by omega)
    (by linarith : 0 < d) cPOuter
  have h2 := vtxFac_val (N := 8) (i := 1) (j := 2) (q := cPq) (ls := [4, 5, 6, 7]) (by omega)
    (by omega) rfl (by decide) (by decide) ha (by linarith : 2 < d / 2) cPCert_value
    (P := mul cPNorm cPData) (c := -(16 * (d - 1) * (d - 2) / d)) fun x => by
      change _ = _ * cPCert.data.eval fun m => vtxAtom cPq (a 1) (a 2) (d / 2) m x
      change (mul cPNorm cPData).eval (vtxVar cPq (a 1) (a 2) (d / 2) x) = _
      have h := eval_of_liftEq cPV_lift (a 1) (a 2) (d / 2) x
      have e0 : vtxVar cPq (a 1) (a 2) (d / 2) x 0 = d / 2 := rfl
      have e1 : cPCert.data = liftAll (vtxTable cPq) cPV cPSteps := rfl
      rw [e1, eval_mul]
      simp only [eval_smul, cPKappa, cPNorm, eval_cons, eval_nil, Mono.eval_cons, Mono.eval_nil,
        e0] at h ⊢
      push_cast at h ⊢
      have : d ≠ 0 := by linarith
      field_simp
      linear_combination 32 * (d - 1) * (d - 2) * h
  have h := Split.sound splitF3cP TermEq.f3c TermEq.f3cP splitF3cP_check d a ha
    fun Ns hN k hk => by
      obtain rfl := List.mem_singleton.1 hN
      match k, hk with
      | 0, _ => exact h1.1
      | 1, _ => exact h2.1
  have hL (y : Fin 5 → ℝ) (hy : y ∈ orth (Fin 5)) : cTermSharpP d (Fin.append a y) =
      (1 / 4 : ℂ) * TermEq.f3c.letter TermEq.f3cP d (Fin.append a y) := by
    rw [TermEq.f3cP_letter d fun i => ?_]
    · ring
    · refine Fin.addCases (m := 3) (n := 5) (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact ha j
      · rw [Fin.append_right]; exact mem_orth.1 hy j
  refine ⟨IntegrableOn.congr_fun (h.1.const_mul (1 / 4 : ℂ)) (fun y hy => (hL y hy).symm)
    measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth hL, integral_const_mul]
  have ec : splitF3cP.cst TermEq.f3c TermEq.f3cP a = a 1 + a 2 := by
    simp [Split.cst, splitF3cP, TermEq.f3cP, TermEq.f3c, Data.p, Mono.eval_cons, Mono.eval_nil,
      place]
    ring_nf
  have e1 : ∫ x in Ioi 0, cPOuter.eval (oneVar (d / 2) (a 0) x) * OneFix.oneW d (a 0) x =
      cPOut d (a 0) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [cPOuter, eval_cons, eval_nil, Mono.eval_cons, Mono.eval_nil, oneVar]
    push_cast; ring
  have e2 : (splitF3cP.num.map fun Ns => ∏ b : Fin splitF3cP.fs.length,
      (splitF3cP.fac b).val splitF3cP.N (d / 2) a (Ns.getD b [])).sum =
      cPOut d (a 0) * (-(16 * (d - 1) * (d - 2) / d) * ((1 : ℤ) * cPVal d (a 1) (a 2))) := by
    change [∏ k : Fin 2, _].sum = _
    rw [List.sum_singleton, Fin.prod_univ_two]
    exact congrArg₂ (· * ·) (h1.2.trans e1) h2.2
  have e3 := h.2.trans (congrArg Complex.ofReal
    (congrArg₂ (fun s t => Real.exp (-s) * t) ec e2))
  refine (congrArg _ e3).trans ?_
  push_cast
  ring

end QED.ThreeLoopE.Engine
