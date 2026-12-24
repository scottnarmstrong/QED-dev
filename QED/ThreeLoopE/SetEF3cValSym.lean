/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cValDef
public import QED.DimReg.F3cJetSym
public import QED.ThreeLoopE.SetECertRelI6Data2
public import QED.ThreeLoopE.SetECertRelI7Data2
public import QED.Algebra.IBPCertSym
import Mathlib.Tactic.Linarith

/-!
# The relabelling symmetries used by the certificates of `I₆` and `I₇`

The certificates use three, respectively seven, relabellings at fixed labels. Those with a target
off the six lines hold by the definition of `f3cPartner`. The others are checked relabellings of
the face family, for the derivatives of the polynomial where a label has a negative power
(`JetFamily.jetVal_eq_of_check`).
-/

public section

open Complex QED.Algebra.IBPCert QED.DimReg QED.DimReg.F3cJet QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The dimension `4 - 2 ε` is not rational for nonreal `ε`. -/
theorem irr_four_sub_two_mul {ε : ℂ} (h : ε.im ≠ 0) : Irr (4 - 2 * ε) := by
  intro q hq
  have H := congrArg Complex.im hq
  norm_num [sub_im, mul_im] at H
  exact h (by linarith)

private theorem f3cVal_sym {A : JetFamily 6 9} {T : List (List ℤ × List ℤ)} {ν ν' : List ℤ}
    (p p' : List ℤ) (hp : f3cPartner T (toVec 9 ν) = toVec 9 p)
    (hp' : f3cPartner T (toVec 9 ν') = toVec 9 p')
    (hs : ∑ b, toVec 9 ν' b = ∑ b, toVec 9 ν b) {d : ℂ}
    (h : A.jetVal (toVec 9 p') d = A.jetVal (toVec 9 p) d) :
    f3cVal A T (toVec 9 ν') d = f3cVal A T (toVec 9 ν) d := by
  rw [f3cVal, f3cVal, hp, hp', hs, h]

private theorem f3cEmb6_list : (List.ofFn fun i => (f3cEmb6 i : ℕ)) = [3, 5, 7, 0, 1, 2] := by
  decide +kernel

private theorem f3cEmb7_list : (List.ofFn fun i => (f3cEmb7 i : ℕ)) = [4, 6, 7, 0, 1, 2] := by
  decide +kernel

/-! ### The relation of `I₆` -/

private def f3cBasis6 : List (ℕ × List ℤ) :=
  [(6, [-2, -1, -1, 0, -1, 0]), (9, [0, 0, 1, 0, 0, 0]), (14, [1, 1, 0, 0, 1, 0]),
    (17, [1, 0, 0, 0, 1, 0]), (22, [0, 0, 0, 0, -1, 0])]

private theorem f3cSym6A : JetFamily.symOk 6 9 [3, 5, 7, 0, 1, 2] f3cLP i6SixLine.G
    [-2, 1, 0, 1, 0, 1, 0, 2, 0] [-2, 1, 0, 1, 0, 2, 0, 1, 0] 0 0 2 [0, 2, 1, 3, 4, 5]
    f3cBasis6 = true := by
  decide +kernel

private theorem f3cSym6B : JetFamily.symOk 6 9 [3, 5, 7, 0, 1, 2] f3cLP i6SixLine.G
    [-1, 1, 0, 1, 0, 1, 0, 1, 0] [0, 1, -1, 1, 0, 1, 0, 1, 0] 0 2 1 [1, 2, 0, 5, 4, 3]
    f3cBasis6 = true := by
  decide +kernel

/-- **The relabelling symmetries** of the certificate of `I₆`. -/
theorem f3cI6_symHoldsAt {d : ℂ} (hd : Irr d) :
    ∀ e ∈ f3cRelI6Syms, f3c.SymHoldsAt f3cI6 d e.1 e.2.1 := by
  have hl : f3cRelI6Syms.map (fun e => (e.2.1, permLabel e.1 e.2.1)) =
      [([-2, 1, 0, 1, 0, 1, 0, 2, 0], [-2, 1, 0, 1, 0, 2, 0, 1, 0]),
        ([-1, 1, 0, 1, 0, 1, 0, 1, 0], [0, 1, -1, 1, 0, 1, 0, 1, 0]),
        ([0, 0, 0, 1, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 0, 1, 1, 0])] := by
    decide +kernel
  intro e he
  have hm := List.mem_map_of_mem (f := fun e => (e.2.1, permLabel e.1 e.2.1)) he
  rw [hl] at hm
  change f3cVal f3cJet6 f3cTab6 (toVec 9 (permLabel e.1 e.2.1)) d =
    f3cVal f3cJet6 f3cTab6 (toVec 9 e.2.1) d
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1]
  · exact f3cVal_sym _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (f3cJet6.jetVal_eq_of_check rfl rfl f3cEmb6_list f3cSym6A hd)
  · exact f3cVal_sym _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (f3cJet6.jetVal_eq_of_check rfl rfl f3cEmb6_list f3cSym6B hd)
  · exact f3cVal_sym [0, 0, 0, 1, 0, 1, 0, 1, 0] [0, 0, 0, 1, 0, 1, 0, 1, 0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

/-! ### The relation of `I₇` -/

private def f3cBasis7A : List (ℕ × List ℤ) :=
  [(5, [-2, -1, -1, -1, 0, 0]), (7, [0, 0, 1, 0, 0, 0]), (10, [1, 1, 0, 1, 0, 0]),
    (14, [1, 0, 0, 1, 0, 0]), (21, [0, 0, 0, -1, 0, 0])]

private def f3cBasis7B : List (ℕ × List ℤ) :=
  [(1, [0, 0, -1, 1, 1, 0]), (2, [0, 0, 1, 0, 0, 0]), (13, [-1, 0, 0, -2, -1, 0]),
    (14, [0, 0, 0, 0, -1, 0]), (31, [1, 0, 0, 1, 1, 0])]

private def f3cBasis7C : List (ℕ × List ℤ) :=
  [(11, [-1, 0, 0, 0, 1, 1]), (17, [0, -1, 0, 0, -2, -1]), (18, [0, 0, 0, 0, 0, -1]),
    (25, [0, 1, 0, 0, 1, 1]), (29, [1, 0, 0, 0, 0, 0])]

private theorem f3cSym7A : JetFamily.symOk 6 9 [4, 6, 7, 0, 1, 2] f3cLP i7SixLine.G
    [1, 0, -2, 0, 1, 0, 1, 2, 0] [1, 0, 0, 0, 2, 0, 1, 1, -2] 2 8 2 [2, 0, 1, 3, 4, 5]
    f3cBasis7A = true := by
  decide +kernel

private theorem f3cSym7B : JetFamily.symOk 6 9 [4, 6, 7, 0, 1, 2] f3cLP i7SixLine.G
    [1, 1, 0, 0, 1, 0, 1, 0, 0] [1, 1, 0, 0, 1, 0, 0, 1, 0] 0 0 0 [0, 2, 1, 3, 4, 5]
    f3cBasis7B = true := by
  decide +kernel

private theorem f3cSym7C : JetFamily.symOk 6 9 [4, 6, 7, 0, 1, 2] f3cLP i7SixLine.G
    [1, 1, 0, 0, 1, 0, 1, 0, 0] [0, 1, 1, 0, 1, 0, 1, 0, 0] 0 0 0 [1, 0, 2, 5, 3, 4]
    f3cBasis7C = true := by
  decide +kernel

/-- **The relabelling symmetries** of the certificate of `I₇`. -/
theorem f3cI7_symHoldsAt {d : ℂ} (hd : Irr d) :
    ∀ e ∈ f3cRelI7Syms, f3c.SymHoldsAt f3cI7 d e.1 e.2.1 := by
  have hl : ∀ q ∈ f3cRelI7Syms.map (fun e => (e.2.1, permLabel e.1 e.2.1)), q ∈
      [([1, 0, -2, 0, 1, 0, 1, 2, 0], [1, 0, 0, 0, 2, 0, 1, 1, -2]),
        ([1, 1, 0, 0, 1, 0, 1, 0, 0], [1, 1, 0, 0, 1, 0, 0, 1, 0]),
        ([1, 1, 0, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0, 1, 0, 0]),
        ([0, 0, 0, 0, 1, 0, 1, 1, 0], [0, 0, 0, 1, 0, 0, 1, 1, 0]),
        ([1, 0, 0, 0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 0, 1, 0, 1, 0]),
        ([1, 0, 1, 0, 1, 0, 1, 0, 0], [1, 1, 0, 0, 0, 1, 0, 1, 0]),
        ([1, 1, 0, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0, 0])] := by
    decide +kernel
  intro e he
  have hm := hl _ (List.mem_map_of_mem (f := fun e => (e.2.1, permLabel e.1 e.2.1)) he)
  change f3cVal f3cJet7 f3cTab7 (toVec 9 (permLabel e.1 e.2.1)) d =
    f3cVal f3cJet7 f3cTab7 (toVec 9 e.2.1) d
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2, h1]
  · exact f3cVal_sym _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (f3cJet7.jetVal_eq_of_check rfl rfl f3cEmb7_list f3cSym7A hd)
  · exact f3cVal_sym _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (f3cJet7.jetVal_eq_of_check rfl rfl f3cEmb7_list f3cSym7B hd)
  · exact f3cVal_sym _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (f3cJet7.jetVal_eq_of_check rfl rfl f3cEmb7_list f3cSym7C hd)
  · exact f3cVal_sym [0, 0, 0, 0, 1, 0, 1, 1, 0] [0, 0, 0, 0, 1, 0, 1, 1, 0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  · exact f3cVal_sym [1, 0, 0, 0, 1, 0, 1, 1, 0] [1, 0, 0, 0, 1, 0, 1, 1, 0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  · exact f3cVal_sym [1, 0, 1, 0, 1, 0, 1, 0, 0] [1, 0, 1, 0, 1, 0, 1, 0, 0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  · exact f3cVal_sym [1, 1, 0, 0, 1, 0, 1, 0, 0] [1, 1, 0, 0, 1, 0, 1, 0, 0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

end QED.ThreeLoopE
