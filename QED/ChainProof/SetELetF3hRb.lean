/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3hT1
public import QED.ChainProof.SetELetterV1bNum
public import QED.ThreeLoopE.SetEF3jALetter
import QED.ThreeLoopE.SetESplitEval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two outer functions of f3h without the inner denominator

The outer block of the term `1` of f3h has the additional atom `1 / (b + y)`. In the variables
`d / 2, p, q, u, v` of the rainbow block all its atoms are polynomials.

* `hD_eq_scal`: the coefficient `hD` of `fFix` is a scalar integral of the massive block, with the
  third power of the outer line. Two integrations by parts; the second primitive is `p ^ 3` times
  the logarithmic derivative of the weight in `p`.
* `hM_eq_massVal`: the coefficient `hM` of `m1Fix` is the integral of `V1b.hN`, which contains only
  the atoms of the massive two-loop block. The two integrands are equal.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetEF3j
open QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj.F3h

variable {d a b : ℝ}

/-- The atoms of the massive two-loop block in the variables `d / 2, p, q, u, v` of the rainbow
block. The photon parameters have no entry. -/
def massSub : List CPoly := (List.range 10).map LetA.toRb

/-- The atoms of the outer block in the variables `d / 2, p, q, u, v` of the rainbow block. -/
def nestSub : List CPoly := CPoly.var 3 :: massSub

theorem eval_nestSub (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) {i : ℕ}
    (hi : i ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10]) :
    (nestSub.getD i []).eval (fun j => Rainbow.at' d a b j x) = nestAt d a b x i := by
  obtain ⟨k0, k1, k4, k5, k6, k7, k8, k9⟩ := LetA.atoms_eq ha hb hx (d / 2)
  have hy := LetA.eval_yP' (d := d) (a₀ := a) hb hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CPoly.eval_var 3 _
  · refine .trans (?_ : (LetA.toRb 0).eval _ = _) k0.symm
    simp [LetA.toRb, CPoly.eval_eq_sum, Rainbow.at', Mono.eval]
  · refine .trans (?_ : (LetA.toRb 1).eval _ = _) k1.symm
    simp [LetA.toRb, CPoly.eval_eq_sum, Rainbow.at', Mono.eval]
  · refine .trans (?_ : (LetA.toRb 4).eval _ = _) k4.symm
    simp [LetA.toRb, CPoly.eval_eq_sum, Rainbow.at', Mono.eval]
  · refine .trans (?_ : (LetA.toRb 5).eval _ = _) k5.symm
    simp [LetA.toRb, CPoly.eval_eq_sum, Rainbow.at', Mono.eval, mul_assoc]
  · refine .trans (?_ : (LetA.toRb 6).eval _ = _) k6.symm
    simp only [LetA.toRb, CPoly.eval_mul, CPoly.eval_sub, hy]
    simp [Rainbow.xP, CPoly.eval_eq_sum, Rainbow.at', Mono.eval, Rainbow.xF]
  · exact hy.trans k7.symm
  · refine .trans (?_ : (LetA.toRb 8).eval _ = _) k8.symm
    simp [LetA.toRb, CPoly.eval_eq_sum, Rainbow.at', Mono.eval, mul_assoc]
  · refine .trans (?_ : (LetA.toRb 9).eval _ = _) k9.symm
    simp [LetA.toRb, CPoly.eval_eq_sum, Rainbow.at', Mono.eval]

/-- A numerator in the variables of the rainbow block. -/
theorem eval_nestAt (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) {N : CPoly}
    (h : N.usesOnly [0, 1, 2, 5, 6, 7, 8, 9, 10] = true) :
    N.eval (nestAt d a b x) =
      (CPoly.rawSubst nestSub N).eval fun j => Rainbow.at' d a b j x := by
  rw [CPoly.eval_rawSubst]
  exact CPoly.eval_of_usesOnly h fun i hi => (eval_nestSub ha hb hx hi).symm

/-! ### The coefficient of `fFix` -/

/-- The numerator of `hD`. -/
def hDN : CPoly := CPoly.smul (-1) t1G0 ++ CPoly.smul 4 t1G1

/-- `p ^ 2` times `512 (d - 1)`. -/
def hDP₀ : CPoly := [([0, 2], -512), ([1, 2], 1024)]

/-- `512 (d - 1) p ^ 3 (v d / 2 + 2 y - y ^ 2)`: minus the logarithmic derivative of the weight in
`p`. -/
def hDP₁ : CPoly := CPoly.mul (CPoly.mul [([0, 1], 1)] hDP₀)
  (CPoly.sub (CPoly.add [([1, 0, 0, 0, 1], 1)] (CPoly.smul 2 Rainbow.yP))
    (CPoly.mul Rainbow.yP Rainbow.yP))

/-- **The certificate**: `data` is by definition the value and the two integrations by parts;
`hDN_ok` compares it with the numerator. -/
def hDCert : LetterCert where
  data := CPoly.add [([0, 2], 1536), ([1, 2], -3072)]
    (CPoly.add (Rainbow.table.ibp 0 hDP₀) (Rainbow.table.ibp 1 hDP₁))
  kNum := [([], 1536), ([1], -3072)]
  kDen := [([], 1)]
  value := [([0, 2], 1)]
  prim := [(0, hDP₀), (1, hDP₁)]
  mult := []

theorem hDCert_check : hDCert.check Rainbow.table = true := by decide +kernel

theorem hDN_ok : CPoly.eqvCode (CPoly.rawSubst nestSub hDN) hDCert.data = true := by
  decide +kernel

/-- **Control**: with one more monomial the check fails. -/
theorem hDN_control : CPoly.eqvCode (CPoly.rawSubst nestSub (([], 1) :: hDN)) hDCert.data =
    false := by decide +kernel

/-- **The coefficient of `fFix`** in the term `1` of f3h is a scalar integral. -/
theorem hD_eq_scal (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    hD d a b = -384 * (d - 1) * (d - 2) * massVal t1q [([2], 1)] d a b := by
  have hx₀ : (fun _ => 1 : Fin 2 → ℝ) ∈ orth (Fin 2) := mem_orth.2 fun _ => one_pos
  obtain ⟨-, e⟩ := LetterCert.sound _ _ (Rainbow.block hd.le ha hb) hDCert_check _ hx₀
    (by simp [hDCert, CPoly.eval_eq_sum, Mono.eval])
  have hk : hDCert.kNum.eval ((Rainbow.block hd.le ha hb).pt fun _ => (1 : ℝ)) /
      hDCert.kDen.eval ((Rainbow.block hd.le ha hb).pt fun _ => (1 : ℝ)) = -1536 * (d - 1) := by
    have h0 : (Rainbow.block hd.le ha hb).pt (fun _ => (1 : ℝ)) 0 = d / 2 := rfl
    simp only [hDCert, CPoly.eval_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Mono.eval_cons, Mono.eval_nil, h0]
    push_cast
    ring
  replace e := e.trans (congrArg (· * _) hk)
  have h1 : nestVal hDN d a b = (Rainbow.block hd.le ha hb).val hDCert.data := by
    refine setIntegral_congr_fun measurableSet_orth fun x hx => ?_
    simp only [eval_nestAt ha hb hx (N := hDN) (by decide +kernel), CPoly.eval_of_eqvCode hDN_ok]
    exact congrArg _ (LetA.massTwoW_eq ha hb hx)
  have h2 : (Rainbow.block hd.le ha hb).val hDCert.value = massVal t1q [([2], 1)] d a b := by
    refine setIntegral_congr_fun measurableSet_orth fun (x : Fin 2 → ℝ) hx => ?_
    refine congrArg₂ (· * ·) ?_ (LetA.massTwoW_eq ha hb hx).symm
    have k0 : mtAtom t1q a b (d / 2) 0 x = x 0 := (LetA.atoms_eq ha hb hx (d / 2)).1
    have k1 : Rainbow.at' d a b 1 x = x 0 := rfl
    change CPoly.eval [([0, 2], 1)] (fun j => Rainbow.at' d a b j x) =
      CPoly.eval [([2], 1)] fun i => mtAtom t1q a b (d / 2) i x
    simp only [CPoly.eval_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Mono.eval_cons, Mono.eval_nil]
    simp [k0, k1]
  change (d - 2) / 4 * nestVal hDN d a b = _
  rw [h1, e, h2]
  ring

/-! ### The coefficient of `m1Fix` -/

/-- The atoms of the massive two-loop block in those of the outer block, without `R₁₁`, `S₁` and
`R₀₁`. -/
def outSub : List CPoly := [CPoly.var 1, CPoly.var 2, CPoly.var 3, CPoly.var 4, CPoly.var 5,
  [([1], 1), ([2, 0, 2, 0, 0, 1], 1)], [([1, 0, 1], 1), ([1, 0, 1, 0, 0, 0, 0, 0, 1], -1)],
  CPoly.var 8, [([1, 0, 1, 0, 0, 1], -1)], CPoly.var 10]

theorem eval_outSub (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) {i : ℕ}
    (hi : i < 10) :
    (outSub.getD i []).eval (nestAt d a b x) = mtAtom t1q a b (d / 2) i x := by
  obtain ⟨-, k1, k4, k5, k6, k7, k8, -⟩ := LetA.atoms_eq ha hb hx (d / 2)
  have n0 : nestAt d a b x 0 = Rainbow.uF b (x 1) := rfl
  have n2 : nestAt d a b x 2 = x 1 := k1
  have n5 : nestAt d a b x 5 = Rainbow.vF a b (x 0) (x 1) := k4
  have n8 : nestAt d a b x 8 = Rainbow.yF a b (x 0) (x 1) := k7
  interval_cases i
  · exact CPoly.eval_var 1 _
  · exact CPoly.eval_var 2 _
  · exact CPoly.eval_var 3 _
  · exact CPoly.eval_var 4 _
  · exact CPoly.eval_var 5 _
  · refine .trans (?_ : CPoly.eval [([1], 1), ([2, 0, 2, 0, 0, 1], 1)] _ = _) k5.symm
    simp [CPoly.eval_eq_sum, Mono.eval, n0, n2, n5]
    ring
  · refine .trans (?_ : CPoly.eval [([1, 0, 1], 1), ([1, 0, 1, 0, 0, 0, 0, 0, 1], -1)] _ = _)
      k6.symm
    simp [CPoly.eval_eq_sum, Mono.eval, n0, n2, n8, Rainbow.xF]
    ring
  · exact CPoly.eval_var 8 _
  · refine .trans (?_ : CPoly.eval [([1, 0, 1, 0, 0, 1], -1)] _ = _) k8.symm
    simp [CPoly.eval_eq_sum, Mono.eval, n0, n2, n5]
    ring
  · exact CPoly.eval_var 10 _

/-- The numerator of `hM`. -/
def hMN : CPoly :=
  t1G0 ++ CPoly.mul [([], -8), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 8)] t1G1

/-- `d / 2 - 1` in the atoms of the outer block. -/
def hMc : CPoly := [([], -1), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1)]

theorem hMN_ok : CPoly.eqvCode (CPoly.rawMul hMc hMN)
    (CPoly.smul 4 (CPoly.rawSubst outSub V1b.hN)) = true := by decide +kernel

/-- **Control**: with one more monomial the check fails. -/
theorem hMN_control : CPoly.eqvCode (CPoly.rawMul hMc (([], 1) :: hMN))
    (CPoly.smul 4 (CPoly.rawSubst outSub V1b.hN)) = false := by decide +kernel

/-- **The coefficient of `m1Fix`** in the term `1` of f3h is the integral of `V1b.hN`. -/
theorem hM_eq_massVal (ha : 0 < a) (hb : 0 < b) : hM d a b = massVal t1q V1b.hN d a b := by
  change (d - 2) / 8 * nestVal hMN d a b = _
  rw [nestVal, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_orth fun x hx => ?_
  have e := CPoly.eval_of_eqvCode hMN_ok (nestAt d a b x)
  have hN : (CPoly.rawSubst outSub V1b.hN).eval (nestAt d a b x) =
      V1b.hN.eval fun i => mtAtom t1q a b (d / 2) i x := by
    rw [CPoly.eval_rawSubst]
    exact CPoly.eval_of_usesOnly (l := List.range 10) (by decide +kernel) fun i hi =>
      eval_outSub ha hb hx (List.mem_range.1 hi)
  have h10 : nestAt d a b x 10 = d / 2 := mtAtom_add (q := t1q) (a := a) (b := b) 7 x
  have hc : hMc.eval (nestAt d a b x) = d / 2 - 1 := by
    simp only [hMc, CPoly.eval_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Mono.eval_cons, Mono.eval_nil, h10]
    push_cast
    ring
  rw [CPoly.eval_rawMul, CPoly.eval_smul, hN, hc] at e
  push_cast at e
  change (d - 2) / 8 * (hMN.eval (nestAt d a b x) * massTwoW t1q a b (d / 2) x) =
    V1b.hN.eval (fun i => mtAtom t1q a b (d / 2) i x) * massTwoW t1q a b (d / 2) x
  linear_combination massTwoW t1q a b (d / 2) x / 4 * e

end QED.ChainProof.SetECrossMaj.F3h
