/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtLift
public import QED.ThreeLoopE.SetECtLowY
import QED.DimReg.OrthantFTC
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# One more power of an electron line

`eInt_lift_succ`: raising the power of an electron line from `k + 1` to `k + 2` multiplies the
integral over the electrons by `k + 1`, the quotient of the values of `Γ`. `eInt_lift` is the case
`k = 0`. `ctTwoB_lift_fst`: the lift of the first electron line of f2b from the power `3` to the
power `4` does not change a factor `ctTwoB`.
-/

public section

open MvPolynomial MeasureTheory QED.DimReg QED.DimReg.DilVal QED.Algebra.IBPCert
open QED.ThreeLoopE.SetEGauss QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom

namespace QED.ThreeLoopE.CtLift

variable {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}

private theorem append_update' {q : ℕ} (a : Fin 3 → ℝ) (y : Fin q → ℝ) (j : Fin q) (t : ℝ) :
    Fin.append a (Function.update y j t) =
      Function.update (Fin.append a y) (Fin.natAdd 3 j) t := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Fin.append_left, Function.update_of_ne, Fin.append_left]
    exact fun h => by have := congrArg Fin.val h; simp at this; omega
  · rcases eq_or_ne l j with rfl | h
    · simp
    · rw [Fin.append_right, Function.update_of_ne h, Function.update_of_ne, Fin.append_right]
      exact fun h1 => h (Fin.natAdd_injective _ _ h1)

/-- **One more power of an electron line**, under the integral over the electrons. -/
theorem eInt_lift_succ {q : ℕ} (hq : 3 + q ≤ 9) {k k' : Fin (3 + q) → ℕ} {j : Fin q} {m : ℕ}
    (hj : k (Fin.natAdd 3 j) = m) (hk : k' = Function.update k (Fin.natAdd 3 j) (m + 1))
    {P : MvPolynomial (Fin 10) ℤ} {d : ℂ} {a : Fin 3 → ℝ}
    (hU : ∀ y ∈ orth (Fin q), 0 < gU L (extT (Fin.append a y)))
    (h1 : IntegrableOn (fun y => term L e k P d (Fin.append a y)) (orth (Fin q)))
    (h2 : IntegrableOn (fun y => term L e k' (gOp L e ((Fin.natAdd 3 j).castLE hq) P) d
      (Fin.append a y)) (orth (Fin q))) :
    eInt (term L e k' (gOp L e ((Fin.natAdd 3 j).castLE hq) P) d) a =
      (m + 1) * eInt (term L e k P d) a := by
  set i := (Fin.natAdd 3 j).castLE hq
  let R (y : Fin q → ℝ) : ℂ :=
    ∏ l ∈ Finset.univ.erase (Fin.natAdd 3 j), ((Fin.append a y l : ℝ) : ℂ) ^ k l
  have hm (y : Fin q → ℝ) (t : ℝ) : ∏ l, ((Fin.append a (Function.update y j t) l : ℝ) : ℂ) ^ k l =
      (t : ℂ) ^ m * R y := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.natAdd 3 j)), hj, append_update',
      Function.update_self]
    refine congrArg _ (Finset.prod_congr rfl fun l hl => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hm0 (y : Fin q → ℝ) : ∏ l, ((Fin.append a y l : ℝ) : ℂ) ^ k l = (y j : ℂ) ^ m * R y := by
    have h := hm y (y j)
    rwa [Function.update_eq_self] at h
  have hm' (y : Fin q → ℝ) : ∏ l, ((Fin.append a y l : ℝ) : ℂ) ^ k' l =
      (y j : ℂ) ^ (m + 1) * R y := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.natAdd 3 j)), hk, Function.update_self,
      Fin.append_right]
    refine congrArg _ (Finset.prod_congr rfl fun l hl => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have h := integral_posOrthant_eq_zero_of_hasDerivAt j
    (φ := fun y => (y j : ℂ) * term L e k P d (Fin.append a y))
    (φ' := fun y => (m + 1 : ℂ) * term L e k P d (Fin.append a y) -
      term L e k' (gOp L e i P) d (Fin.append a y)) (fun y hy => ?_)
    ((h1.const_mul (m + 1 : ℂ)).sub h2) ?_
  · rw [eInt, eInt, ← integral_const_mul]
    exact (sub_eq_zero.1 ((integral_sub (h1.const_mul (m + 1 : ℂ)) h2).symm.trans h)).symm
  · have hβ := hU y hy
    have g := (hasDerivAt_gGauss (e := e) d _ i hβ).fun_mul
      (hasDerivAt_aeval (hasDerivAt_gPt (e := e) d _ i hβ.ne') P)
    have hi : extT (Fin.append a y) i = y j := by
      have h := congrFun (extT_update hq a y j (y j)) i
      rwa [Function.update_eq_self, Function.update_self] at h
    rw [hi] at g
    have g0 := ((hasDerivAt_id' (y j)).ofReal_comp).fun_pow (m + 1)
    have g1 := (g0.mul_const (R y)).fun_mul g
    have hu : Function.update (extT (Fin.append a y)) i (y j) = extT (Fin.append a y) := by
      rw [← hi, Function.update_eq_self]
    have hf (t : ℝ) : ((Function.update y j t j : ℝ) : ℂ) *
        term L e k P d (Fin.append a (Function.update y j t)) = (t : ℂ) ^ (m + 1) * R y *
          (gGauss L e d (Function.update (extT (Fin.append a y)) i t) *
            aeval (gPt L e d (Function.update (extT (Fin.append a y)) i t)) P) := by
      rw [term, hm, extT_update hq, Function.update_self]; ring
    simp only [hf]
    refine g1.congr_deriv ?_
    rw [hu]
    simp only [term, hm0, hm', gOp, map_sub, map_mul, map_sum, aeval_gMul, Nat.add_sub_cancel]
    push_cast
    ring
  · refine h1.congr_fun (fun y hy => ?_) measurableSet_orth
    have h0 : (y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mem_orth.1 hy j).ne'
    simp only [Complex.real_smul, Complex.ofReal_inv]
    rw [inv_mul_cancel_left₀ h0]

end QED.ThreeLoopE.CtLift

namespace QED.ThreeLoopE.CtLowB

open CtLift CtLowY

/-- **The lift of the first electron line of f2b from the power `3` to the power `4`** does not
change a factor `ctTwoB`. -/
theorem ctTwoB_lift_fst (m : ℤ) {T : LinComb} (hT : ∀ t ∈ T, t.1.getD 2 0 ≤ 3) {d : ℂ}
    (hd : 0 ≤ d.re) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ctTwoB 4 m T d x y = ctTwoB 3 m T d x y := by
  have hf : 3 * ctFac [4, m] = ctFac [3, m] := by
    simp [ctFac, Nat.factorial]
    ring
  let k : Fin (3 + 2) → ℕ := fun i => (([1, 1, 0, 3, m] : List ℤ).getD i 0 - 1).toNat
  let k' : Fin (3 + 2) → ℕ := fun i => (([1, 1, 0, 4, m] : List ℤ).getD i 0 - 1).toNat
  have hk : k' = Function.update k (Fin.natAdd 3 0) (2 + 1) := by
    funext i; fin_cases i <;> rfl
  have hN : ctNum ctLine2b ctExt2b [1, 1, 0, 4, m] (ctPad2 T) =
      gOp ctLine2b ctExt2b 3 (ctNum ctLine2b ctExt2b [1, 1, 0, 3, m] (ctPad2 T)) := by
    refine ctNum_succ 3 fun t ht => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have h := hT u hu
    funext i
    fin_cases i <;> simp [gPow, Function.update]
    simp only [List.getD_eq_getElem?_getD] at h
    omega
  have h := eInt_lift_succ (L := ctLine2b) (e := ctExt2b) (q := 2) (by decide) (k := k) (k' := k')
    (j := 0) (m := 2) rfl hk (P := ctNum ctLine2b ctExt2b [1, 1, 0, 3, m] (ctPad2 T)) (d := d)
    (a := ![x, y, 1]) (fun w hw => by
      have h2 : (Fin.append ![x, y, 1] w : Fin (3 + 2) → ℝ) = par ![x, y, w 0, w 1] := by
        funext i; fin_cases i <;> rfl
      rw [h2, gU_par]
      exact U4_pos fun i => by
        fin_cases i <;> [exact hx; exact hy; exact mem_orth.1 hw 0; exact mem_orth.1 hw 1])
    (integrable_term hd hx hy _ _) (integrable_term hd hx hy _ _)
  rw [show (Fin.natAdd 3 (0 : Fin 2)).castLE (by decide) = (3 : Fin 9) from rfl, ← hN] at h
  have h' : eInt (q := 2) (ctInt ctLine2b ctExt2b [1, 1, 0, 4, m] (ctPad2 T) d) ![x, y, 1] =
      3 * eInt (q := 2) (ctInt ctLine2b ctExt2b [1, 1, 0, 3, m] (ctPad2 T) d) ![x, y, 1] := by
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · congr 1; push_cast; norm_num
  rw [ctTwoB, ctTwoB, h', ← hf]
  ring

end QED.ThreeLoopE.CtLowB
