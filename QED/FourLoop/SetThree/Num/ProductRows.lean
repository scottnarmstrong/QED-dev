/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyBad
public import QED.FourLoop.SetThree.Num.AssemblyParts
public import QED.FourLoop.SetThree.Num.CtRed.Limit

/-!
# The products of integrals

Fifteen labels of the bare families are products of an integral of one loop and an integral of two
loops: the tadpole of the electron or of the photon, or the massive bubble without external
momentum, times a massless or a massive integral of two loops. Each one is a combination of the
fourteen labels of the sectors 25 and 26 which occur in the counterterms, exactly in `d` and `T`.
`productRows` is the list of these rows in the form for the assembly, `productRows_holds` the
proof.

The reductions of the factors are certificates for relations by integration by parts, checked by
the kernel (`red_val`); the product of two reduced factors is `product25` and `product26`.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

open CtRed

/-! ### General statements -/

/-- The certificate of a label as an equation between values of labels. -/
theorem red_val {P : Prob} {d t : ℝ} (hP : P.Good d t) {W D : ℕ} {S : T} {κ : ℕ}
    {q : List PolyXY} {V : CombL} {l : List (Stp P)}
    (hc : checkC W D S [(q, [(κ, fc 1)]), ([fc (-1)], V)] l = true) {k K : ℕ}
    (hK : (P.sec k).N + (P.sec k).M = K) (h9 : K ≤ 9) {n : List ℤ} {y : LabList}
    (hy : (decide (V = keys k y) && labOk K y) = true)
    (hn : (decide (packLab k n = κ) && labOk K [(fc 1, n)]) = true) :
    facs (d : ℂ) (t : ℂ) q * LabList.val P d t k [(fc 1, n)] = LabList.val P d t k y := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hn
  have h1 := checkC_sound hP hc
  simp only [cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_cons, facs_nil, evL_fc, add_zero] at h1
  push_cast at h1
  rw [val_keys hK h9 hn.2, val_keys hK h9 hy.2, ← hy.1]
  simp only [keys, List.map_cons, List.map_nil, cmb_cons, cmb_nil, evL_fc, hn.1]
  push_cast
  linear_combination h1

/-- Two labels with vanishing difference have the same value. -/
theorem value_of_eqC {d t : ℝ} {κ κ' : ℕ}
    (he : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC κ κ') = 0) :
    prob.value d t κ = prob.value d t κ' := by
  simp only [eqC, cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_nil, evL_fc] at he
  push_cast at he
  linear_combination he

section Products

variable {d t : ℝ} (h : Gen d t) {n₁ n₂ : List ℤ} {q₁ q₂ : List PolyXY} {y₁ y₂ : LabList}

include h

/-- A label which is the product of a massive one-loop and a massless two-loop label. -/
theorem product25
    (h₁ : facs (d : ℂ) (t : ℂ) q₁ * LabList.val probOne d t 1 [(fc 1, n₁)] =
      LabList.val probOne d t 1 y₁)
    (h₂ : facs (d : ℂ) (t : ℂ) q₂ * LabList.val probTwo d t 0 [(fc 1, n₂)] =
      LabList.val probTwo d t 0 y₂) {κ κ' : ℕ}
    (hm : (decide (packLab 25 (glueLab pat25 n₁ n₂) = κ') &&
      labOk 9 (prodLabs pat25 [(fc 1, n₁)] [(fc 1, n₂)])) = true)
    (hp : labOk 9 (prodLabs pat25 y₁ y₂) = true)
    (he : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC κ κ') = 0) :
    facs (d : ℂ) (t : ℂ) (q₁ ++ q₂) * prob.value d t κ =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 y₁ y₂)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have h4 := val_mul25 (l₁ := [(fc 1, n₁)]) (l₂ := [(fc 1, n₂)]) h.irr h.posT
  have h5 : keys 25 (prodLabs pat25 [(fc 1, n₁)] [(fc 1, n₂)]) = [(κ', mulL (fc 1) (fc 1))] := by
    rw [← hm.1]; rfl
  rw [val_keys (P := prob) (k := 25) rfl le_rfl hm.2, h5, cmb_cons, cmb_nil, evL_mulL,
    evL_fc] at h4
  push_cast at h4
  rw [← piece25 h h₁ h₂ hp, h4, value_of_eqC he]
  ring

/-- A label which is the product of a massless one-loop and a massive two-loop label. -/
theorem product26
    (h₁ : facs (d : ℂ) (t : ℂ) q₁ * LabList.val probOne d t 0 [(fc 1, n₁)] =
      LabList.val probOne d t 0 y₁)
    (h₂ : facs (d : ℂ) (t : ℂ) q₂ * LabList.val probTwo d t 1 [(fc 1, n₂)] =
      LabList.val probTwo d t 1 y₂) {κ κ' : ℕ}
    (hm : (decide (packLab 26 (glueLab pat25 n₁ n₂) = κ') &&
      labOk 9 (prodLabs pat25 [(fc 1, n₁)] [(fc 1, n₂)])) = true)
    (hp : labOk 9 (prodLabs pat25 y₁ y₂) = true)
    (he : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC κ κ') = 0) :
    facs (d : ℂ) (t : ℂ) (q₁ ++ q₂) * prob.value d t κ =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 26 (prodLabs pat25 y₁ y₂)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have h4 := val_mul26 (l₁ := [(fc 1, n₁)]) (l₂ := [(fc 1, n₂)]) h.irr h.posT
  have h5 : keys 26 (prodLabs pat25 [(fc 1, n₁)] [(fc 1, n₂)]) = [(κ', mulL (fc 1) (fc 1))] := by
    rw [← hm.1]; rfl
  rw [val_keys (P := prob) (k := 26) rfl le_rfl hm.2, h5, cmb_cons, cmb_nil, evL_mulL,
    evL_fc] at h4
  push_cast at h4
  rw [← piece26 h h₁ h₂ hp, h4, value_of_eqC he]
  ring

end Products

/-- The conditions of the exact relations hold near each mass which is not exceptional. -/
theorem near_gen : Near badSet Gen := fun _ h0 hS =>
  eventually_gen (l := toFour) nhdsWithin_le_nhds (toFour_dims.mono fun _ h => irr_of_dims h) h0
    (fun e => hS (by simp [badSet, e])) (fun e => hS (by simp [badSet, e]))

/-- An exact relation for a label is a row of each order. -/
theorem holds_red {κ : ℕ} {q : List PolyXY} {R : CombL}
    (h : ∀ {d t : ℝ}, Gen d t → facs (d : ℂ) (t : ℂ) q * prob.value d t κ =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) R) (hq : ∀ f ∈ q, IsFac f) (w : ℤ) :
    (Row.ofLabel κ (polyComb 1 q R) w).Holds prob badSet :=
  Row.holds_polyComb w (near_gen.mono fun _ _ hg => ⟨facs_ne_zero hg hq, h hg⟩)

/-! ### Certificates and rows -/

/-- The denominator of a reduction, as a list of factors. -/
def qM1J01 : List PolyXY := [fd 2, fd 4]

/-- A reduced combination. -/
def vM1J01 : CombL := [(68719476886, [(0, 0, 8)])]

/-- The reduction of a label. -/
def eM1J01 : List (List PolyXY × CombL) := [(qM1J01,
  [(68719476854, fc 1)]), ([fc (-1)], vM1J01)]

/-- The labels of a check, as a tree. -/
def tM1J01 : T := .nd 68719476870 (.nd 68719476869 (.nd 68719476854 (.lf 68719476854 0 0) (.lf
  68719476869 0 0)) (.lf 68719476870 0 0)) (.nd 68719476885 (.lf 68719476885 0 0) (.lf 68719476886
  0 0))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1J01_0 : List (Stp probOne) := [.mov mo2 [(68719476854, ⟨4, 2, 1, 73⟩), (68719476870, ⟨3, 1,
  1, 2⟩)], .mov mo3 [(68719476854, ⟨4, 2, 1, 73⟩), (68719476870, ⟨3, 1, 1, 2⟩)]]

theorem chkM1J01 : checkC (P := probOne) 11 4 tM1J01 eM1J01 (sM1J01_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qN1J01 : List PolyXY := [fd 2, fd 4]

/-- A reduced combination. -/
def vN1J01 : CombL := [(150, [(0, 0, 8)])]

/-- The reduction of a label. -/
def eN1J01 : List (List PolyXY × CombL) := [(qN1J01, [(118, fc
  1)]), ([fc (-1)], vN1J01)]

/-- The labels of a check, as a tree. -/
def tN1J01 : T := .nd 134 (.nd 133 (.nd 118 (.lf 118 0 0) (.lf 133 0 0)) (.lf 134 0 0)) (.nd 149
  (.lf 149 0 0) (.lf 150 0 0))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sN1J01_0 : List (Stp probOne) := [.mov mo0 [(118, ⟨4, 2, 1, 73⟩), (134, ⟨3, 1, 1, 2⟩)], .mov
  mo1 [(118, ⟨4, 2, 1, 73⟩), (134, ⟨3, 1, 1, 2⟩)]]

theorem chkN1J01 : checkC (P := probOne) 10 4 tN1J01 eN1J01 (sN1J01_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1J10 : List PolyXY := [fc (-1), fd 2, fd 4]

/-- A reduced combination. -/
def vM1J10 : CombL := [(68719476841, [(0, 2, -8)])]

/-- The reduction of a label. -/
def eM1J10 : List (List PolyXY × CombL) := [(qM1J10,
  [(68719476839, fc 1)]), ([fc (-1)], vM1J10)]

/-- The labels of a check, as a tree. -/
def tM1J10 : T := .nd 68719476840 (.nd 68719476839 (.lf 68719476839 0 0) (.lf 68719476840 0 0))
  (.lf 68719476841 0 0)

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1J10_0 : List (Stp probOne) := [.mov mo2 [(68719476839, ⟨4, 2, 1, 199⟩), (68719476840, ⟨3,
  1, 2, 38⟩)]]

theorem chkM1J10 : checkC (P := probOne) 10 4 tM1J10 eM1J10 (sM1J10_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qM1J11 : List PolyXY := [fd 3, fd 4]

/-- A reduced combination. -/
def vM1J11 : CombL := [(68719476841, [(0, 1, -8)]), (68719476871, [(0, 0, 16), (0, 1, -4), (1, 0,
  -4), (1, 1, 1)]), (68719476886, [(0, 0, 4)])]

/-- The reduction of a label. -/
def eM1J11 : List (List PolyXY × CombL) := [(qM1J11,
  [(68719476855, fc 1)]), ([fc (-1)], vM1J11)]

/-- The labels of a check, as a tree. -/
def tM1J11 : T := .nd 68719476856 (.nd 68719476841 (.nd 68719476840 (.lf 68719476840 0 0) (.lf
  68719476841 0 0)) (.nd 68719476855 (.lf 68719476855 0 0) (.lf 68719476856 0 0))) (.nd
  68719476871 (.nd 68719476870 (.lf 68719476870 0 0) (.lf 68719476871 0 0)) (.nd 68719476885 (.lf
  68719476885 0 0) (.lf 68719476886 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sM1J11_0 : List (Stp probOne) := [.mov mo2 [(68719476870, ⟨2, 1, 1, 1⟩), (68719476840, ⟨3, 1,
  1, 6⟩), (68719476855, ⟨4, 2, 1, 73⟩)], .mov mo3 [(68719476870, ⟨2, 1, 1, 1⟩), (68719476855, ⟨5,
  2, 1, 274⟩)]]

theorem chkM1J11 : checkC (P := probOne) 11 4 tM1J11 eM1J11 (sM1J11_0) = true := by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qL0_00101 : List PolyXY := [fd 2, fd 2, fd 4, fd 4]

/-- A reduced combination. -/
def vL0_00101 : CombL := [(616806, [(0, 0, 64)])]

/-- The reduction of a label. -/
def eL0_00101 : List (List PolyXY × CombL) := [(qL0_00101,
  [(485222, fc 1)]), ([fc (-1)], vL0_00101)]

/-- The labels of a check, as a tree. -/
def tL0_00101 : T := .nd 551014 (.nd 485733 (.nd 485477 (.nd 485222 (.lf 485222 0 0) (.lf 485477 0
  0)) (.nd 485478 (.lf 485478 0 0) (.lf 485733 0 0))) (.nd 550758 (.nd 485734 (.lf 485734 0 0)
  (.lf 550758 0 0)) (.lf 551014 0 0))) (.nd 616805 (.nd 616549 (.nd 616294 (.lf 616294 0 0) (.lf
  616549 0 0)) (.nd 616550 (.lf 616550 0 0) (.lf 616805 0 0))) (.nd 681830 (.nd 616806 (.lf 616806
  0 0) (.lf 681830 0 0)) (.lf 682086 0 0)))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sL0_00101_0 : List (Stp probTwo) := [.mov mt24 [(485222, ⟨7, 4, 1, 68688705⟩), (485478, ⟨6, 3,
  1, 68382⟩), (616294, ⟨7, 2, 1, 4168⟩), (616550, ⟨6, 1, 1, 16⟩)], .mov mt26 [(485222, ⟨7, 4, 1,
  68688705⟩), (485478, ⟨6, 3, 1, 68382⟩), (616294, ⟨7, 2, 1, 4168⟩), (616550, ⟨6, 1, 1, 16⟩)],
  .sym rt3 [(485734, 616294, ⟨8, 3, 1, 12603528⟩)]]

theorem chkL0_00101 : checkC (P := probTwo) 15 6 tL0_00101 eL0_00101 (sL0_00101_0) = true :=
  by decide +kernel

/-- The denominator of a reduction, as a list of factors. -/
def qL0_00111 : List PolyXY := [f3 10, f3 8, fd 3, fd 4, fd 4]

/-- A reduced combination. -/
def vL0_00111 : CombL := [(432486, [(0, 0, 128), (1, 0, -64)]), (493670, [(0, 0, -4096), (1, 0,
  3072), (2, 0, -768), (3, 0, 64)]), (616806, [(0, 0, 1088), (1, 0, -288)])]

/-- The reduction of a label. -/
def eL0_00111 : List (List PolyXY × CombL) := [(qL0_00111,
  [(489318, fc 1)]), ([fc (-1)], vL0_00111)]

/-- The labels of a check, as a tree. -/
def tL0_00111 : T := .nd 555110 (.nd 493654 (.nd 489573 (.nd 432230 (.nd 428134 (.nd 428133 (.nd
  427878 (.lf 427878 0 0) (.lf 428133 0 0)) (.lf 428134 0 0)) (.nd 431974 (.nd 428390 (.lf 428390
  0 0) (.lf 431974 0 0)) (.lf 432230 0 0))) (.nd 485733 (.nd 485478 (.nd 432486 (.lf 432486 0 0)
  (.lf 485478 0 0)) (.lf 485733 0 0)) (.nd 489318 (.nd 485734 (.lf 485734 0 0) (.lf 489318 0 0))
  (.lf 489573 0 0)))) (.nd 493158 (.nd 489829 (.nd 489828 (.nd 489574 (.lf 489574 0 0) (.lf 489828
  0 0)) (.lf 489829 0 0)) (.nd 490086 (.nd 489830 (.lf 489830 0 0) (.lf 490086 0 0)) (.lf 493158 0
  0))) (.nd 493414 (.nd 493413 (.nd 493398 (.lf 493398 0 0) (.lf 493413 0 0)) (.lf 493414 0 0))
  (.nd 493653 (.lf 493653 0 0) (.lf 493654 0 0))))) (.nd 551013 (.nd 497509 (.nd 493670 (.nd
  493669 (.nd 493668 (.lf 493668 0 0) (.lf 493669 0 0)) (.lf 493670 0 0)) (.nd 493926 (.nd 493925
  (.lf 493925 0 0) (.lf 493926 0 0)) (.lf 497509 0 0))) (.nd 497766 (.nd 497765 (.nd 497510 (.lf
  497510 0 0) (.lf 497765 0 0)) (.lf 497766 0 0)) (.nd 550758 (.lf 550758 0 0) (.lf 551013 0 0))))
  (.nd 554854 (.nd 554598 (.nd 551270 (.nd 551014 (.lf 551014 0 0) (.lf 551270 0 0)) (.lf 554598 0
  0)) (.nd 554853 (.nd 554838 (.lf 554838 0 0) (.lf 554853 0 0)) (.lf 554854 0 0))) (.nd 555108
  (.nd 555094 (.nd 555093 (.lf 555093 0 0) (.lf 555094 0 0)) (.lf 555108 0 0)) (.nd 555109 (.lf
  555109 0 0) (.lf 555110 0 0)))))) (.nd 620645 (.nd 559206 (.nd 558934 (.nd 558693 (.nd 555366
  (.nd 555365 (.lf 555365 0 0) (.lf 555366 0 0)) (.lf 558693 0 0)) (.nd 558933 (.nd 558694 (.lf
  558694 0 0) (.lf 558933 0 0)) (.lf 558934 0 0))) (.nd 558950 (.nd 558949 (.nd 558948 (.lf 558948
  0 0) (.lf 558949 0 0)) (.lf 558950 0 0)) (.nd 559205 (.lf 559205 0 0) (.lf 559206 0 0)))) (.nd
  616805 (.nd 616294 (.nd 563046 (.nd 563045 (.lf 563045 0 0) (.lf 563046 0 0)) (.lf 616294 0 0))
  (.nd 616550 (.nd 616549 (.lf 616549 0 0) (.lf 616550 0 0)) (.lf 616805 0 0))) (.nd 620389 (.nd
  620374 (.nd 616806 (.lf 616806 0 0) (.lf 620374 0 0)) (.lf 620389 0 0)) (.nd 620390 (.lf 620390
  0 0) (.lf 620645 0 0))))) (.nd 206158854502 (.nd 685926 (.nd 624486 (.nd 624485 (.nd 620646 (.lf
  620646 0 0) (.lf 624485 0 0)) (.lf 624486 0 0)) (.nd 682086 (.nd 681830 (.lf 681830 0 0) (.lf
  682086 0 0)) (.lf 685926 0 0))) (.nd 206158797158 (.nd 206158796902 (.nd 206158792806 (.lf
  206158792806 0 0) (.lf 206158796902 0 0)) (.lf 206158797158 0 0)) (.nd 206158854246 (.lf
  206158854246 0 0) (.lf 206158854502 0 0)))) (.nd 206158858854 (.nd 206158858342 (.nd
  206158858326 (.nd 206158858086 (.lf 206158858086 0 0) (.lf 206158858326 0 0)) (.lf 206158858342
  0 0)) (.nd 206158858598 (.nd 206158858597 (.lf 206158858597 0 0) (.lf 206158858598 0 0)) (.lf
  206158858854 0 0))) (.nd 206158862438 (.nd 206158862422 (.nd 206158862182 (.lf 206158862182 0 0)
  (.lf 206158862422 0 0)) (.lf 206158862438 0 0)) (.nd 206158862678 (.lf 206158862678 0 0) (.lf
  206158862694 0 0))))))

/-- The steps of a check: relations and vanishing labels with their multipliers. -/
def sL0_00111_0 : List (Stp probTwo) := [.mov mt24 [(550758, ⟨9, 4, 1, 17272262914⟩), (485478, ⟨6,
  4, 1, 4408865⟩), (616294, ⟨7, 3, 1, 535612⟩), (616550, ⟨10, 2, 1, 246344⟩), (489318, ⟨12, 5, 1,
  0xda01a0ab277f809⟩), (554854, ⟨10, 4, 1, 0xf00809b1f6⟩), (493414, ⟨11, 4, 1, 0xd00802443f4⟩),
  (489574, ⟨8, 4, 1, 3225457790⟩), (558950, ⟨10, 3, 1, 269091312⟩), (620390, ⟨11, 3, 1,
  6444024864⟩), (555110, ⟨10, 3, 1, 805700112⟩), (493670, ⟨10, 3, 1, 269091312⟩), (554853, ⟨9, 4,
  1, 55868278013⟩), (554838, ⟨9, 4, 1, 55868278013⟩), (489573, ⟨9, 4, 1, 12985679107⟩)], .mov mt26
  [(550758, ⟨9, 4, 1, 17272262914⟩), (485478, ⟨6, 4, 1, 4408865⟩), (616294, ⟨7, 3, 1, 535612⟩),
  (616550, ⟨10, 2, 1, 246344⟩), (489318, ⟨11, 5, 1, 0x7200816a9d6c06⟩), (554854, ⟨10, 4, 1,
  962274615800⟩), (489574, ⟨10, 4, 1, 962274615800⟩), (554853, ⟨9, 4, 1, 55868278013⟩), (489573,
  ⟨9, 4, 1, 12985679107⟩)], .mov mt27 [(489318, ⟨10, 5, 1, 0x340182c476203⟩), (489574, ⟨10, 4, 1,
  275616580100⟩), (493414, ⟨11, 4, 1, 0x301801bc40c⟩), (558950, ⟨10, 3, 1, 805700112⟩), (555110,
  ⟨10, 3, 1, 805700112⟩), (493670, ⟨10, 3, 1, 805700112⟩), (489830, ⟨11, 3, 1, 6444024864⟩)], .mov
  mt28 [(489573, ⟨9, 4, 1, 12985679107⟩)], .mov mt29 [(206158858342, ⟨9, 3, 1, 25342196⟩)], .mov
  mt31 [(206158858342, ⟨9, 3, 1, 25342196⟩)], .mov mt32 [(206158854246, ⟨9, 4, 1, 55868278013⟩),
  (206158858342, ⟨9, 3, 1, 109138188⟩), (206158858598, ⟨7, 2, 1, 4176⟩)], .mov mt33
  [(206158858598, ⟨7, 2, 1, 4176⟩)], .mov mt34 [(206158854246, ⟨9, 4, 1, 55868278013⟩),
  (206158858342, ⟨9, 3, 1, 109138188⟩), (206158858598, ⟨7, 2, 1, 4176⟩)], .sym rt3 [(485478,
  550758, ⟨8, 5, 1, 278641020031⟩), (485734, 616294, ⟨8, 4, 1, 3224412284⟩), (551270, 616550, ⟨11,
  3, 1, 6444024864⟩), (489574, 554854, ⟨12, 5, 1, 0x580c005d887c7f6⟩), (493670, 558950, ⟨13, 4, 1,
  0xc002802300fe0⟩), (489830, 620390, ⟨12, 4, 1, 0x200d006a0820⟩), (489573, 554838, ⟨10, 5, 1,
  0xc0e813c8a1fd⟩), (493413, 493398, ⟨12, 5, 1, 0xbc03c09cc7aa806⟩), (493669, 558934, ⟨10, 4, 1,
  962274615800⟩), (493654, 558949, ⟨10, 4, 1, 138311803400⟩)], .sym rt4 [(432486, 206158862694,
  ⟨9, 2, 1, 65856⟩), (427878, 206158858086, ⟨12, 5, 1, 0x440c406348567fa⟩), (428134, 206158858342,
  ⟨11, 4, 1, 0xc809023a3f6⟩), (428390, 206158858598, ⟨11, 3, 1, 2150106080⟩)], .sym rt5 [(554598,
  206158854246, ⟨9, 4, 1, 12985679107⟩), (493158, 206158858086, ⟨11, 5, 1, 0x7200816a9d6c06⟩),
  (558694, 206158858342, ⟨10, 4, 1, 962274615800⟩), (558693, 206158858326, ⟨9, 4, 1,
  55868278013⟩)]]

theorem chkL0_00111 : checkC (P := probTwo) 20 7 tL0_00111 eL0_00111 (sL0_00111_0) = true :=
  by decide +kernel

/-- A reduced combination, as labels. -/
def yM1J01 : LabList := [([(0, 0, 8)], [0, 3])]

theorem valM1J01 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qM1J01 * LabList.val probOne d t 1
  [(fc 1, [0, 1])] = LabList.val probOne d t 1 yM1J01 := red_val (goodOne h) chkM1J01 (K := 2) rfl
  (by decide) (by decide +kernel) (by decide +kernel)

/-- A reduced combination, as labels. -/
def yL0_00101 : LabList := [([(0, 0, 64)], [0, 0, 3, 0, 3])]

theorem valL0_00101 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qL0_00101 * LabList.val probTwo
  d t 0 [(fc 1, [0, 0, 1, 0, 1])] = LabList.val probTwo d t 0 yL0_00101 := red_val (goodTwo h)
  chkL0_00101 (K := 5) rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem prE0_000110100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27504637542 1745491555942) = 0 := eqC_zero (goodProb h) ⟨0, 25, [(3, 3), (4, 4), (6, 6)], [[1,
  0, 0, 0], [1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [-1, 1, 0], [1, -1, 1]], (1,
  1), ([[1, 0, 0], [-1, 1, 0], [1, -1, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_000110100 : List PolyXY := [fd 2, fd 2, fd 2, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_000110100 : CombL := [(1745525249638, [(0, 0, 512)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_000110100 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def prT0_000110100 : T := .lf 1745525249638 0 0

theorem prC0_000110100 : checkI 14 1 prT0_000110100 (([], keys 25 (prodLabs pat25 yM1J01
  yL0_00101)) :: (fc (-1) :: [], prR0_000110100) :: flatC prZ0_000110100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `000110100` of the sector 0. -/
theorem product0_000110100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_000110100 *
  prob.value d t 27504637542 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_000110100 := reduce_sound
  (Z := prZ0_000110100) h prC0_000110100 (q := qM1J01 ++ qL0_00101) (W' := 100) (D' := 9)
  (by rw [product25 h (valM1J01 h) (valL0_00101 h) (κ' := 1745491555942) (by decide +kernel)
  (by decide +kernel) (prE0_000110100 h)]; simp [evL_fc]) (List.forall_mem_nil _)
  (by decide +kernel) (by isFacs)

/-- A reduced combination, as labels. -/
def yM1J10 : LabList := [([(0, 2, -8)], [3, 0])]

theorem valM1J10 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qM1J10 * LabList.val probOne d t 1
  [(fc 1, [1, 0])] = LabList.val probOne d t 1 yM1J10 := red_val (goodOne h) chkM1J10 (K := 2) rfl
  (by decide) (by decide +kernel) (by decide +kernel)

theorem prE0_100010100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27504633447 1745491551847) = 0 := eqC_zero (goodProb h) ⟨0, 25, [(0, 0), (4, 4), (6, 6)], [[1,
  0, 0, 0], [1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [-1, 1, 0], [1, -1, 1]], (1,
  1), ([[1, 0, 0], [-1, 1, 0], [1, -1, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_100010100 : List PolyXY := [fd 2, fd 2, fd 2, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_100010100 : CombL := [(1745525237353, [(0, 2, 512)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_100010100 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def prT0_100010100 : T := .lf 1745525237353 0 0

theorem prC0_100010100 : checkI 14 1 prT0_100010100 (([], keys 25 (prodLabs pat25 yM1J10
  yL0_00101)) :: (fc (-1) :: [fc (-1)], prR0_100010100) :: flatC prZ0_100010100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `100010100` of the sector 0. -/
theorem product0_100010100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_100010100 *
  prob.value d t 27504633447 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_100010100 := reduce_sound
  (Z := prZ0_100010100) h prC0_100010100 (q := qM1J10 ++ qL0_00101) (W' := 100) (D' := 9)
  (by rw [product25 h (valM1J10 h) (valL0_00101 h) (κ' := 1745491551847) (by decide +kernel)
  (by decide +kernel) (prE0_100010100 h)]; simp [evL_fc]) (List.forall_mem_nil _)
  (by decide +kernel) (by isFacs)

/-- A reduced combination, as labels. -/
def yM1J11 : LabList := [([(0, 1, -8)], [3, 0]), ([(0, 0, 16), (0, 1, -4), (1, 0, -4), (1, 1, 1)],
  [1, 2]), ([(0, 0, 4)], [0, 3])]

theorem valM1J11 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qM1J11 * LabList.val probOne d t 1
  [(fc 1, [1, 1])] = LabList.val probOne d t 1 yM1J11 := red_val (goodOne h) chkM1J11 (K := 2) rfl
  (by decide) (by decide +kernel) (by decide +kernel)

theorem prE0_100110100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27504637543 1745491555943) = 0 := eqC_zero (goodProb h) ⟨0, 25, [(0, 0), (3, 3), (4, 4), (6,
  6)], [[1, 0, 0, 0], [1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [-1, 1, 0], [1, -1,
  1]], (1, 1), ([[1, 0, 0, 0], [-1, 0, 1, 0], [1, 0, -1, 1]], [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0,
  0, 1]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_100110100 : List PolyXY := [fd 2, fd 2, fd 3, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_100110100 : CombL := [(1745525237353, [(0, 1, -512)]), (1745525245543, [(0, 0, 1024), (0,
  1, -256), (1, 0, -256), (1, 1, 64)]), (1745525249638, [(0, 0, 256)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_100110100 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def prT0_100110100 : T := .nd 1745525245543 (.nd 1745525237353 (.lf 1745525237353 0 0) (.lf
  1745525245543 0 0)) (.lf 1745525249638 0 0)

theorem prC0_100110100 : checkI 15 2 prT0_100110100 (([], keys 25 (prodLabs pat25 yM1J11
  yL0_00101)) :: (fc (-1) :: [], prR0_100110100) :: flatC prZ0_100110100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `100110100` of the sector 0. -/
theorem product0_100110100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_100110100 *
  prob.value d t 27504637543 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_100110100 := reduce_sound
  (Z := prZ0_100110100) h prC0_100110100 (q := qM1J11 ++ qL0_00101) (W' := 100) (D' := 9)
  (by rw [product25 h (valM1J11 h) (valL0_00101 h) (κ' := 1745491555943) (by decide +kernel)
  (by decide +kernel) (prE0_100110100 h)]; simp [evL_fc]) (List.forall_mem_nil _)
  (by decide +kernel) (by isFacs)

/-- A reduced combination, as labels. -/
def yL0_00111 : LabList := [([(0, 0, 128), (1, 0, -64)], [0, 0, 3, 3, 0]), ([(0, 0, -4096), (1, 0,
  3072), (2, 0, -768), (3, 0, 64)], [0, 0, 2, 2, 1]), ([(0, 0, 1088), (1, 0, -288)], [0, 0, 3, 0,
  3])]

theorem valL0_00111 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qL0_00111 * LabList.val probTwo
  d t 0 [(fc 1, [0, 0, 1, 1, 1])] = LabList.val probTwo d t 0 yL0_00111 := red_val (goodTwo h)
  chkL0_00111 (K := 5) rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem prE25_000333000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1745478063718 1745525249638) = 0 := eqC_zero (goodProb h) ⟨25, 25, [(3, 3), (4, 4), (5, 6)],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, -1, 1]],
  (1, 1), ([[1, 0, 0], [0, 1, 0], [0, -1, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX3_000333000 : PolyXY := [(0, 0, -1024), (1, 0, 512)]

theorem prE0_000111100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27505686118 1745492604518) = 0 := eqC_zero (goodProb h) ⟨0, 25, [(3, 4), (4, 5), (5, 6), (6,
  3)], [[0, 1, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [[0, 1, 0], [0, 0, 1], [1, 0,
  -1]], (1, 1), ([[1, 0, 0, 0], [-1, 1, 0, 0], [1, -1, 0, 1]], [[0, 0, 0, 1], [1, 0, 0, 0], [-1,
  1, 0, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_000111100 : List PolyXY := [f3 10, f3 8, fd 2, fd 3, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_000111100 : CombL := [(1745493726822, [(0, 0, -32768), (1, 0, 24576), (2, 0, -6144), (3,
  0, 512)]), (1745525249638, [(0, 0, 9728), (1, 0, -2816)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_000111100 : List (List PolyXY × List (List PolyXY × CombL)) := [([prX3_000333000], eqC
  1745478063718 1745525249638)]

/-- The labels of a check, as a tree. -/
def prT0_000111100 : T := .nd 1745493726822 (.nd 1745478063718 (.lf 1745478063718 0 0) (.lf
  1745493726822 0 0)) (.lf 1745525249638 0 0)

theorem prC0_000111100 : checkI 20 4 prT0_000111100 (([], keys 25 (prodLabs pat25 yM1J01
  yL0_00111)) :: (fc (-1) :: [], prR0_000111100) :: flatC prZ0_000111100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `000111100` of the sector 0. -/
theorem product0_000111100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_000111100 *
  prob.value d t 27505686118 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_000111100 := reduce_sound
  (Z := prZ0_000111100) h prC0_000111100 (q := qM1J01 ++ qL0_00111) (W' := 100) (D' := 10)
  (by rw [product25 h (valM1J01 h) (valL0_00111 h) (κ' := 1745492604518) (by decide +kernel)
  (by decide +kernel) (prE0_000111100 h)]; simp [evL_fc]) (List.forall_mem_cons.2 ⟨prE25_000333000
  h, List.forall_mem_nil _⟩) (by decide +kernel) (by isFacs)

theorem prE0_011100100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27504572278 1745475762038) = 0 := eqC_zero (goodProb h) ⟨0, 25, [(1, 1), (2, 2), (3, 3), (6,
  5)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0,
  1]], (1, 1), ([[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0,
  0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_011100100 : List PolyXY := [fd 2, fd 4]

/-- A product by the fourteen labels. -/
def prR0_011100100 : CombL := [(1745475770230, [(0, 0, 8)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_011100100 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def prT0_011100100 : T := .lf 1745475770230 0 0

theorem prC0_011100100 : checkI 8 1 prT0_011100100 (([], keys 25 (prodLabs pat25 yM1J01 [(fc 1,
  [1, 1, 0, 1, 0])])) :: (fc (-1) :: [], prR0_011100100) :: flatC prZ0_011100100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `011100100` of the sector 0. -/
theorem product0_011100100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_011100100 *
  prob.value d t 27504572278 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_011100100 := reduce_sound
  (Z := prZ0_011100100) h prC0_011100100 (q := qM1J01 ++ []) (W' := 100) (D' := 5)
  (by rw [product25 h (valM1J01 h) (n₂ := [1, 1, 0, 1, 0]) (one_mul _) (κ' := 1745475762038)
  (by decide +kernel) (by decide +kernel) (prE0_011100100 h)]; simp [evL_fc]) (List.forall_mem_nil
  _) (by decide +kernel) (by isFacs)

theorem prE25_300033000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1745478051433 1745525237353) = 0 := eqC_zero (goodProb h) ⟨25, 25, [(0, 0), (4, 4), (5, 6)],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, -1, 1]],
  (1, 1), ([[1, 0, 0], [0, 1, 0], [0, -1, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX5_300033000 : PolyXY := [(0, 2, 1024), (1, 2, -512)]

theorem prE0_100001110 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27774051943 1745492600423) = 0 := eqC_zero (goodProb h) ⟨0, 25, [(0, 0), (5, 4), (6, 5), (7,
  6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0,
  1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, -1,
  1, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_100001110 : List PolyXY := [f3 10, f3 8, fd 2, fd 3, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_100001110 : CombL := [(1745493714537, [(0, 2, -32768), (1, 2, 24576), (2, 2, -6144), (3,
  2, 512)]), (1745525237353, [(0, 2, 9728), (1, 2, -2816)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_100001110 : List (List PolyXY × List (List PolyXY × CombL)) := [([prX5_300033000], eqC
  1745478051433 1745525237353)]

/-- The labels of a check, as a tree. -/
def prT0_100001110 : T := .nd 1745493714537 (.nd 1745478051433 (.lf 1745478051433 0 0) (.lf
  1745493714537 0 0)) (.lf 1745525237353 0 0)

theorem prC0_100001110 : checkI 20 4 prT0_100001110 (([], keys 25 (prodLabs pat25 yM1J10
  yL0_00111)) :: (fc (-1) :: [fc (-1)], prR0_100001110) :: flatC prZ0_100001110) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `100001110` of the sector 0. -/
theorem product0_100001110 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_100001110 *
  prob.value d t 27774051943 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_100001110 := reduce_sound
  (Z := prZ0_100001110) h prC0_100001110 (q := qM1J10 ++ qL0_00111) (W' := 100) (D' := 10)
  (by rw [product25 h (valM1J10 h) (valL0_00111 h) (κ' := 1745492600423) (by decide +kernel)
  (by decide +kernel) (prE0_100001110 h)]; simp [evL_fc]) (List.forall_mem_cons.2 ⟨prE25_300033000
  h, List.forall_mem_nil _⟩) (by decide +kernel) (by isFacs)

/-- The coefficient of an equality of two labels. -/
def prX6_000333000 : PolyXY := [(0, 0, -512), (1, 0, 256)]

theorem prE25_100233000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1745478059623 1745525245543) = 0 := eqC_zero (goodProb h) ⟨25, 25, [(0, 0), (3, 3), (4, 4), (5,
  6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, -1,
  1]], (1, 1), ([[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, -1, 1]], [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0,
  0, 1]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX6_100233000 : PolyXY := [(0, 0, -2048), (0, 1, 512), (1, 0, 1536), (1, 1, -384), (2, 0,
  -256), (2, 1, 64)]

/-- The coefficient of an equality of two labels. -/
def prX6_300033000 : PolyXY := [(0, 1, 1024), (1, 1, -512)]

theorem prE0_100101110 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27774056039 1745492604519) = 0 := eqC_zero (goodProb h) ⟨0, 25, [(0, 0), (3, 3), (5, 4), (6, 5),
  (7, 6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0,
  1]], (1, 1), ([[1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, -1, 1, 0]], [[1, 0, 0, 0, 0], [0, 0, 1,
  0, 0], [0, 0, -1, 1, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_100101110 : List PolyXY := [f3 10, f3 8, fd 3, fd 3, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_100101110 : CombL := [(1745493714537, [(0, 1, 32768), (1, 1, -24576), (2, 1, 6144), (3,
  1, -512)]), (1745493722727, [(0, 0, -65536), (0, 1, 16384), (1, 0, 65536), (1, 1, -16384), (2,
  0, -24576), (2, 1, 6144), (3, 0, 4096), (3, 1, -1024), (4, 0, -256), (4, 1, 64)]),
  (1745493726822, [(0, 0, -16384), (1, 0, 12288), (2, 0, -3072), (3, 0, 256)]), (1745525237353,
  [(0, 1, -9728), (1, 1, 2816)]), (1745525245543, [(0, 0, 19456), (0, 1, -4864), (1, 0, -10496),
  (1, 1, 2624), (2, 0, 1408), (2, 1, -352)]), (1745525249638, [(0, 0, 4864), (1, 0, -1408)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_100101110 : List (List PolyXY × List (List PolyXY × CombL)) := [([prX6_000333000], eqC
  1745478063718 1745525249638), ([prX6_100233000], eqC 1745478059623 1745525245543),
  ([prX6_300033000], eqC 1745478051433 1745525237353)]

/-- The labels of a check, as a tree. -/
def prT0_100101110 : T := .nd 1745493722727 (.nd 1745478063718 (.nd 1745478059623 (.nd
  1745478051433 (.lf 1745478051433 0 0) (.lf 1745478059623 0 0)) (.lf 1745478063718 0 0)) (.nd
  1745493714537 (.lf 1745493714537 0 0) (.lf 1745493722727 0 0))) (.nd 1745525237353 (.nd
  1745493726822 (.lf 1745493726822 0 0) (.lf 1745525237353 0 0)) (.nd 1745525245543 (.lf
  1745525245543 0 0) (.lf 1745525249638 0 0)))

theorem prC0_100101110 : checkI 22 5 prT0_100101110 (([], keys 25 (prodLabs pat25 yM1J11
  yL0_00111)) :: (fc (-1) :: [], prR0_100101110) :: flatC prZ0_100101110) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `100101110` of the sector 0. -/
theorem product0_100101110 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_100101110 *
  prob.value d t 27774056039 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_100101110 := reduce_sound
  (Z := prZ0_100101110) h prC0_100101110 (q := qM1J11 ++ qL0_00111) (W' := 100) (D' := 10)
  (by rw [product25 h (valM1J11 h) (valL0_00111 h) (κ' := 1745492604519) (by decide +kernel)
  (by decide +kernel) (prE0_100101110 h)]; simp [evL_fc]) (List.forall_mem_cons.2 ⟨prE25_000333000
  h, List.forall_mem_cons.2 ⟨prE25_100233000 h, List.forall_mem_cons.2 ⟨prE25_300033000 h,
  List.forall_mem_nil _⟩⟩⟩) (by decide +kernel) (by isFacs)

theorem prE0_111000100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27504568183 1745475757943) = 0 := eqC_zero (goodProb h) ⟨0, 25, [(0, 0), (1, 1), (2, 2), (6,
  5)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0,
  1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1,
  0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_111000100 : List PolyXY := [fd 2, fd 4]

/-- A product by the fourteen labels. -/
def prR0_111000100 : CombL := [(1745475757945, [(0, 2, 8)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_111000100 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def prT0_111000100 : T := .lf 1745475757945 0 0

theorem prC0_111000100 : checkI 8 1 prT0_111000100 (([], keys 25 (prodLabs pat25 yM1J10 [(fc 1,
  [1, 1, 0, 1, 0])])) :: (fc (-1) :: [fc (-1)], prR0_111000100) :: flatC prZ0_111000100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `111000100` of the sector 0. -/
theorem product0_111000100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_111000100 *
  prob.value d t 27504568183 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_111000100 := reduce_sound
  (Z := prZ0_111000100) h prC0_111000100 (q := qM1J10 ++ []) (W' := 100) (D' := 5)
  (by rw [product25 h (valM1J10 h) (n₂ := [1, 1, 0, 1, 0]) (one_mul _) (κ' := 1745475757943)
  (by decide +kernel) (by decide +kernel) (prE0_111000100 h)]; simp [evL_fc]) (List.forall_mem_nil
  _) (by decide +kernel) (by isFacs)

theorem prE0_111100100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27504572279 1745475762039) = 0 := eqC_zero (goodProb h) ⟨0, 25, [(0, 0), (1, 1), (2, 2), (3, 3),
  (6, 5)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0,
  1]], (1, 1), ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]], [[1, 0, 0, 0, 0], [0, 1, 0,
  0, 0], [0, 0, 1, 0, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_111100100 : List PolyXY := [fd 3, fd 4]

/-- A product by the fourteen labels. -/
def prR0_111100100 : CombL := [(1745475757945, [(0, 1, -8)]), (1745475766135, [(0, 0, 16), (0, 1,
  -4), (1, 0, -4), (1, 1, 1)]), (1745475770230, [(0, 0, 4)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_111100100 : List (List PolyXY × List (List PolyXY × CombL)) := []

/-- The labels of a check, as a tree. -/
def prT0_111100100 : T := .nd 1745475766135 (.nd 1745475757945 (.lf 1745475757945 0 0) (.lf
  1745475766135 0 0)) (.lf 1745475770230 0 0)

theorem prC0_111100100 : checkI 9 2 prT0_111100100 (([], keys 25 (prodLabs pat25 yM1J11 [(fc 1,
  [1, 1, 0, 1, 0])])) :: (fc (-1) :: [], prR0_111100100) :: flatC prZ0_111100100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `111100100` of the sector 0. -/
theorem product0_111100100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_111100100 *
  prob.value d t 27504572279 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_111100100 := reduce_sound
  (Z := prZ0_111100100) h prC0_111100100 (q := qM1J11 ++ []) (W' := 100) (D' := 5)
  (by rw [product25 h (valM1J11 h) (n₂ := [1, 1, 0, 1, 0]) (one_mul _) (κ' := 1745475762039)
  (by decide +kernel) (by decide +kernel) (prE0_111100100 h)]; simp [evL_fc]) (List.forall_mem_nil
  _) (by decide +kernel) (by isFacs)

/-- A reduced combination, as labels. -/
def yN1J01 : LabList := [([(0, 0, 8)], [0, 3])]

theorem valN1J01 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qN1J01 * LabList.val probOne d t 0
  [(fc 1, [0, 1])] = LabList.val probOne d t 0 yN1J01 := red_val (goodOne h) chkN1J01 (K := 2) rfl
  (by decide) (by decide +kernel) (by decide +kernel)

/-- A reduced combination, as labels. -/
def yL1_10011 : LabList := [([(0, 2, 1024), (0, 3, -448), (0, 4, 128), (1, 2, -256), (1, 3, 128),
  (1, 4, -32)], [3, 0, 0, 3, 0]), ([(0, 2, 1024), (0, 3, -512), (0, 4, 64), (1, 2, -1024), (1, 3,
  512), (1, 4, -64), (2, 2, 320), (2, 3, -160), (2, 4, 20), (3, 2, -32), (3, 3, 16), (3, 4, -2)],
  [2, 0, 0, 2, 1]), ([(0, 2, -1024), (0, 3, 576), (1, 2, 256), (1, 3, -128)], [3, 0, 0, 0, 3]),
  ([(0, 1, -384), (0, 2, -64), (1, 1, 128)], [0, 0, 0, 3, 3])]

theorem valL1_10011 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qL1_10011 * LabList.val probTwo
  d t 1 [(fc 1, [1, 0, 0, 1, 1])] = LabList.val probTwo d t 1 yL1_10011 := red_val (goodTwo h)
  chkL1_10011 (K := 5) rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem prE26_000303300 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814247675494 1745525249638) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(3, 3), (5, 4), (6, 6)],
  [[1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, -1], [0, 0, 1]],
  (1, 1), ([[1, 0, 0], [0, 1, -1], [0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX9_000303300 : PolyXY := [(0, 1, 3072), (0, 2, 512), (1, 1, -1024)]

theorem prE26_030300300 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814244529814 1745525237353) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(1, 0), (3, 4), (6, 6)],
  [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[0, 1, 0], [1, 0, 0], [0, 0, 1]], (1,
  1), ([[0, 1, 0], [1, 0, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩ (by decide +kernel)
  (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX9_030300300 : PolyXY := [(0, 2, 8192), (0, 3, -4608), (1, 2, -2048), (1, 3, 1024)]

theorem prE26_030303000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814197343894 1745525237353) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(1, 0), (3, 4), (5, 6)],
  [[0, 1, 0, 0], [1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[0, 1, 0], [1, 0, 0], [-1, 0, 1]],
  (1, 1), ([[0, 1, 0], [1, 0, 0], [-1, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX9_030303000 : PolyXY := [(0, 2, -8192), (0, 3, 3584), (0, 4, -1024), (1, 2, 2048), (1, 3,
  -1024), (1, 4, 256)]

theorem prE0_100011100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27505682023 1814212015734) = 0 := eqC_zero (goodProb h) ⟨0, 26, [(0, 1), (4, 5), (5, 6), (6,
  3)], [[0, 1, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [[0, 1, 0], [0, 0, 1], [1, 0,
  -1]], (1, 1), ([[1, 0, 0, 0], [-1, 1, 0, 0], [1, -1, 0, 1]], [[0, 0, 0, 1], [1, 0, 0, 0], [-1,
  1, 0, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_100011100 : List PolyXY := [fd 2, fd 2, fd 3, fd 4, fd 4, fd 4, fm]

/-- A product by the fourteen labels. -/
def prR0_100011100 : CombL := [(1745525237353, [(0, 2, 512), (0, 3, 512), (1, 3, -128)]),
  (1745525249638, [(0, 0, -1536), (0, 1, -256), (1, 0, 512)]), (1814213072518, [(0, 1, 4096), (0,
  2, -2048), (0, 3, 256), (1, 1, -4096), (1, 2, 2048), (1, 3, -256), (2, 1, 1280), (2, 2, -640),
  (2, 3, 80), (3, 1, -128), (3, 2, 64), (3, 3, -8)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_100011100 : List (List PolyXY × List (List PolyXY × CombL)) := [([prX9_000303300], eqC
  1814247675494 1745525249638), ([prX9_030300300], eqC 1814244529814 1745525237353),
  ([prX9_030303000], eqC 1814197343894 1745525237353)]

/-- The labels of a check, as a tree. -/
def prT0_100011100 : T := .nd 1814197343894 (.nd 1745525249638 (.nd 1745525237353 (.lf
  1745525237353 0 0) (.lf 1745525249638 0 0)) (.lf 1814197343894 0 0)) (.nd 1814244529814 (.nd
  1814213072518 (.lf 1814213072518 0 0) (.lf 1814244529814 0 0)) (.lf 1814247675494 0 0))

theorem prC0_100011100 : checkI 19 4 prT0_100011100 (([], keys 26 (prodLabs pat25 yN1J01
  yL1_10011)) :: (fc (-1) :: [fc (2), ft 0], prR0_100011100) :: flatC prZ0_100011100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `100011100` of the sector 0. -/
theorem product0_100011100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_100011100 *
  prob.value d t 27505682023 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_100011100 := reduce_sound
  (Z := prZ0_100011100) h prC0_100011100 (q := qN1J01 ++ qL1_10011) (W' := 100) (D' := 10)
  (by rw [product26 h (valN1J01 h) (valL1_10011 h) (κ' := 1814212015734) (by decide +kernel)
  (by decide +kernel) (prE0_100011100 h)]; simp [evL_fc]) (List.forall_mem_cons.2 ⟨prE26_000303300
  h, List.forall_mem_cons.2 ⟨prE26_030300300 h, List.forall_mem_cons.2 ⟨prE26_030303000 h,
  List.forall_mem_nil _⟩⟩⟩) (by decide +kernel) (by isFacs)

/-- A reduced combination, as labels. -/
def yL1_10111 : LabList := [([(0, 1, 1280), (0, 2, -640), (1, 1, -384), (1, 2, 192)], [3, 0, 0, 3,
  0]), ([(0, 0, -2560), (0, 1, 1920), (0, 2, -320), (1, 0, 1408), (1, 1, -1056), (1, 2, 176), (2,
  0, -192), (2, 1, 144), (2, 2, -24)], [1, 0, 2, 3, 0]), ([(0, 0, -1280), (0, 1, 160), (1, 0,
  384), (1, 1, -64)], [0, 0, 3, 3, 0]), ([(0, 1, -3840), (0, 2, 960), (1, 1, 4352), (1, 2, -1088),
  (2, 1, -1840), (2, 2, 460), (3, 1, 344), (3, 2, -86), (4, 1, -24), (4, 2, 6)], [1, 0, 1, 2, 1]),
  ([(0, 1, -1024), (1, 1, 768), (2, 1, -192), (3, 1, 16)], [0, 0, 2, 2, 1]), ([(0, 1, -1280), (1,
  1, 384)], [3, 0, 0, 0, 3]), ([(0, 0, 2560), (0, 1, -640), (1, 0, -1408), (1, 1, 352), (2, 0,
  192), (2, 1, -48)], [1, 0, 2, 0, 3]), ([(0, 0, 1280), (0, 1, 32), (1, 0, -384)], [0, 0, 3, 0,
  3]), ([(0, 1, 352), (1, 1, -96)], [0, 0, 0, 3, 3])]

theorem valL1_10111 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qL1_10111 * LabList.val probTwo
  d t 1 [(fc 1, [1, 0, 1, 1, 1])] = LabList.val probTwo d t 1 yL1_10111 := red_val (goodTwo h)
  chkL1_10111 (K := 5) rfl (by decide) (by decide +kernel) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX10_000303300 : PolyXY := [(0, 1, -2816), (1, 1, 768)]

theorem prE26_000322100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814213203558 1745493726822) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(3, 3), (4, 4), (5, 5), (6,
  6)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0,
  1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, -1,
  1, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX10_000322100 : PolyXY := [(0, 1, 8192), (1, 1, -6144), (2, 1, 1536), (3, 1, -128)]

theorem prE26_000330300 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814244726374 1745525249638) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(3, 3), (4, 4), (6, 6)],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1,
  1), ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩ (by decide +kernel)
  (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX10_000330300 : PolyXY := [(0, 0, -10240), (0, 1, -256), (1, 0, 3072)]

theorem prE26_000333000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814197540454 1745525249638) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(3, 3), (4, 4), (5, 6)],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, -1, 1]],
  (1, 1), ([[1, 0, 0], [0, 1, 0], [0, -1, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])⟩
  (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX10_000333000 : PolyXY := [(0, 0, 10240), (0, 1, -1280), (1, 0, -3072), (1, 1, 512)]

theorem prE26_010320300 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814244660854 1745525245543) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(1, 0), (3, 4), (4, 3), (6,
  6)], [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[0, 1, 0], [1, 0, 0], [0, 0,
  1]], (1, 1), ([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0,
  1]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX10_010320300 : PolyXY := [(0, 0, -20480), (0, 1, 5120), (1, 0, 11264), (1, 1, -2816), (2,
  0, -1536), (2, 1, 384)]

theorem prE26_010323000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  1814197474934 1745525245543) = 0 := eqC_zero (goodProb h) ⟨26, 25, [(1, 0), (3, 4), (4, 3), (5,
  6)], [[0, 1, 0, 0], [1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], [[0, 1, 0], [1, 0, 0], [-1, 0,
  1]], (1, 1), ([[0, 1, 0, 0], [1, 0, 0, 0], [-1, 0, 0, 1]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0,
  0, 1]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX10_010323000 : PolyXY := [(0, 0, 20480), (0, 1, -15360), (0, 2, 2560), (1, 0, -11264), (1,
  1, 8448), (1, 2, -1408), (2, 0, 1536), (2, 1, -1152), (2, 2, 192)]

/-- The coefficient of an equality of two labels. -/
def prX10_030300300 : PolyXY := [(0, 1, 10240), (1, 1, -3072)]

/-- The coefficient of an equality of two labels. -/
def prX10_030303000 : PolyXY := [(0, 1, -10240), (0, 2, 5120), (1, 1, 3072), (1, 2, -1536)]

theorem prE0_100111100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27505686119 1814212081270) = 0 := eqC_zero (goodProb h) ⟨0, 26, [(0, 1), (3, 4), (4, 5), (5, 6),
  (6, 3)], [[0, 1, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [[0, 1, 0], [0, 0, 1], [1, 0,
  -1]], (1, 1), ([[1, 0, 0, 0, 0], [-1, 0, 1, 0, 0], [1, 0, -1, 0, 1]], [[0, 0, 0, 0, 1], [1, 0,
  0, 0, 0], [-1, 0, 1, 0, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_100111100 : List PolyXY := [f3 10, fd 2, fd 3, fd 3, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_100111100 : CombL := [(1745493726822, [(0, 0, -4096), (1, 0, 3072), (2, 0, -768), (3, 0,
  64)]), (1745525237353, [(0, 1, -2560), (1, 1, 768)]), (1745525245543, [(0, 0, 5120), (0, 1,
  -1280), (1, 0, -2816), (1, 1, 704), (2, 0, 384), (2, 1, -96)]), (1745525249638, [(0, 0, 2176),
  (1, 0, -640)]), (1814213138038, [(0, 0, -15360), (0, 1, 3840), (1, 0, 17408), (1, 1, -4352), (2,
  0, -7360), (2, 1, 1840), (3, 0, 1376), (3, 1, -344), (4, 0, -96), (4, 1, 24)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_100111100 : List (List PolyXY × List (List PolyXY × CombL)) := [([prX10_000303300], eqC
  1814247675494 1745525249638), ([prX10_000322100], eqC 1814213203558 1745493726822),
  ([prX10_000330300], eqC 1814244726374 1745525249638), ([prX10_000333000], eqC 1814197540454
  1745525249638), ([prX10_010320300], eqC 1814244660854 1745525245543), ([prX10_010323000], eqC
  1814197474934 1745525245543), ([prX10_030300300], eqC 1814244529814 1745525237353),
  ([prX10_030303000], eqC 1814197343894 1745525237353)]

/-- The labels of a check, as a tree. -/
def prT0_100111100 : T := .nd 1814197540454 (.nd 1745525249638 (.nd 1745525237353 (.nd
  1745493726822 (.lf 1745493726822 0 0) (.lf 1745525237353 0 0)) (.nd 1745525245543 (.lf
  1745525245543 0 0) (.lf 1745525249638 0 0))) (.nd 1814197474934 (.nd 1814197343894 (.lf
  1814197343894 0 0) (.lf 1814197474934 0 0)) (.lf 1814197540454 0 0))) (.nd 1814244529814 (.nd
  1814213203558 (.nd 1814213138038 (.lf 1814213138038 0 0) (.lf 1814213203558 0 0)) (.lf
  1814244529814 0 0)) (.nd 1814244726374 (.nd 1814244660854 (.lf 1814244660854 0 0) (.lf
  1814244726374 0 0)) (.lf 1814247675494 0 0)))

theorem prC0_100111100 : checkI 21 5 prT0_100111100 (([], keys 26 (prodLabs pat25 yN1J01
  yL1_10111)) :: (fc (-1) :: [fc (2), ft 0], prR0_100111100) :: flatC prZ0_100111100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `100111100` of the sector 0. -/
theorem product0_100111100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_100111100 *
  prob.value d t 27505686119 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_100111100 := reduce_sound
  (Z := prZ0_100111100) h prC0_100111100 (q := qN1J01 ++ qL1_10111) (W' := 100) (D' := 10)
  (by rw [product26 h (valN1J01 h) (valL1_10111 h) (κ' := 1814212081270) (by decide +kernel)
  (by decide +kernel) (prE0_100111100 h)]; simp [evL_fc]) (List.forall_mem_cons.2 ⟨prE26_000303300
  h, List.forall_mem_cons.2 ⟨prE26_000322100 h, List.forall_mem_cons.2 ⟨prE26_000330300 h,
  List.forall_mem_cons.2 ⟨prE26_000333000 h, List.forall_mem_cons.2 ⟨prE26_010320300 h,
  List.forall_mem_cons.2 ⟨prE26_010323000 h, List.forall_mem_cons.2 ⟨prE26_030300300 h,
  List.forall_mem_cons.2 ⟨prE26_030303000 h, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel)
  (by isFacs)

/-- A reduced combination, as labels. -/
def yL1_11010 : LabList := [([(0, 0, -1792), (0, 1, 1344), (0, 2, -1280), (1, 0, 1408), (1, 1,
  -1120), (1, 2, 1008), (2, 0, -368), (2, 1, 308), (2, 2, -264), (3, 0, 32), (3, 1, -28), (3, 2,
  23)], [2, 1, 0, 2, 0]), ([(0, 1, 896), (0, 2, -704), (0, 3, 384), (1, 1, -480), (1, 2, 400), (1,
  3, -208), (2, 1, 64), (2, 2, -56), (2, 3, 28)], [3, 1, 0, 2, 0]), ([(0, 1, -448), (0, 2, -384),
  (1, 1, 128), (1, 2, 112)], [3, 0, 0, 3, 0]), ([(0, 1, 64), (0, 2, 512), (1, 1, -16), (1, 2,
  -272), (2, 2, 36)], [2, 1, 0, 3, 0])]

theorem valL1_11010 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qL1_11010 * LabList.val probTwo
  d t 1 [(fc 1, [1, 1, 0, 1, 0])] = LabList.val probTwo d t 1 yL1_11010 := red_val (goodTwo h)
  chkL1_11010 (K := 5) rfl (by decide) (by decide +kernel) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX11_030303000 : PolyXY := [(0, 1, 3584), (0, 2, 3072), (1, 1, -1024), (1, 2, -896)]

theorem prE0_110010100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27504633463 1814195238774) = 0 := eqC_zero (goodProb h) ⟨0, 26, [(0, 1), (1, 2), (4, 5), (6,
  3)], [[0, 1, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [[0, 1, 0], [0, 0, 1], [1, 0,
  -1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 0, 1]], [[0, 0, 0, 1], [1, 0, 0, 0], [0, 1,
  0, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_110010100 : List PolyXY := [f3 10, f3 8, fd 2, fd 3, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_110010100 : CombL := [(1745525237353, [(0, 1, 3584), (0, 2, 3072), (1, 1, -1024), (1, 2,
  -896)]), (1814196295558, [(0, 0, 14336), (0, 1, -10752), (0, 2, 10240), (1, 0, -11264), (1, 1,
  8960), (1, 2, -8064), (2, 0, 2944), (2, 1, -2464), (2, 2, 2112), (3, 0, -256), (3, 1, 224), (3,
  2, -184)]), (1814196295574, [(0, 1, -7168), (0, 2, 5632), (0, 3, -3072), (1, 1, 3840), (1, 2,
  -3200), (1, 3, 1664), (2, 1, -512), (2, 2, 448), (2, 3, -224)]), (1814197344134, [(0, 1, -512),
  (0, 2, -4096), (1, 1, 128), (1, 2, 2176), (2, 2, -288)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_110010100 : List (List PolyXY × List (List PolyXY × CombL)) := [([prX11_030303000], eqC
  1814197343894 1745525237353)]

/-- The labels of a check, as a tree. -/
def prT0_110010100 : T := .nd 1814196295574 (.nd 1814196295558 (.nd 1745525237353 (.lf
  1745525237353 0 0) (.lf 1814196295558 0 0)) (.lf 1814196295574 0 0)) (.nd 1814197343894 (.lf
  1814197343894 0 0) (.lf 1814197344134 0 0))

theorem prC0_110010100 : checkI 21 4 prT0_110010100 (([], keys 26 (prodLabs pat25 yN1J01
  yL1_11010)) :: (fc (-1) :: [fc (-1)], prR0_110010100) :: flatC prZ0_110010100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `110010100` of the sector 0. -/
theorem product0_110010100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_110010100 *
  prob.value d t 27504633463 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_110010100 := reduce_sound
  (Z := prZ0_110010100) h prC0_110010100 (q := qN1J01 ++ qL1_11010) (W' := 100) (D' := 10)
  (by rw [product26 h (valN1J01 h) (valL1_11010 h) (κ' := 1814195238774) (by decide +kernel)
  (by decide +kernel) (prE0_110010100 h)]; simp [evL_fc]) (List.forall_mem_cons.2 ⟨prE26_030303000
  h, List.forall_mem_nil _⟩) (by decide +kernel) (by isFacs)

/-- A reduced combination, as labels. -/
def yL1_11020 : LabList := [([(0, 0, 448), (0, 1, -240), (1, 0, -352), (1, 1, 200), (2, 0, 92),
  (2, 1, -55), (3, 0, -8), (3, 1, 5)], [2, 1, 0, 2, 0]), ([(0, 1, -224), (0, 2, 48), (1, 1, 120),
  (1, 2, -28), (2, 1, -16), (2, 2, 4)], [3, 1, 0, 2, 0]), ([(0, 1, 112), (1, 1, -32)], [3, 0, 0,
  3, 0]), ([(0, 1, -16), (1, 1, 4)], [2, 1, 0, 3, 0])]

theorem valL1_11020 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qL1_11020 * LabList.val probTwo
  d t 1 [(fc 1, [1, 1, 0, 2, 0])] = LabList.val probTwo d t 1 yL1_11020 := red_val (goodTwo h)
  chkL1_11020 (K := 5) rfl (by decide) (by decide +kernel) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX12_030303000 : PolyXY := [(0, 1, -896), (1, 1, 256)]

theorem prE0_110020100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27504698999 1814196287350) = 0 := eqC_zero (goodProb h) ⟨0, 26, [(0, 1), (1, 2), (4, 5), (6,
  3)], [[0, 1, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [[0, 1, 0], [0, 0, 1], [1, 0,
  -1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 0, 1]], [[0, 0, 0, 1], [1, 0, 0, 0], [0, 1,
  0, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_110020100 : List PolyXY := [f3 10, fd 2, fd 3, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_110020100 : CombL := [(1745525237353, [(0, 1, -896), (1, 1, 256)]), (1814196295558, [(0,
  0, -3584), (0, 1, 1920), (1, 0, 2816), (1, 1, -1600), (2, 0, -736), (2, 1, 440), (3, 0, 64), (3,
  1, -40)]), (1814196295574, [(0, 1, 1792), (0, 2, -384), (1, 1, -960), (1, 2, 224), (2, 1, 128),
  (2, 2, -32)]), (1814197344134, [(0, 1, 128), (1, 1, -32)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_110020100 : List (List PolyXY × List (List PolyXY × CombL)) := [([prX12_030303000], eqC
  1814197343894 1745525237353)]

/-- The labels of a check, as a tree. -/
def prT0_110020100 : T := .nd 1814196295574 (.nd 1814196295558 (.nd 1745525237353 (.lf
  1745525237353 0 0) (.lf 1814196295558 0 0)) (.lf 1814196295574 0 0)) (.nd 1814197343894 (.lf
  1814197343894 0 0) (.lf 1814197344134 0 0))

theorem prC0_110020100 : checkI 18 4 prT0_110020100 (([], keys 26 (prodLabs pat25 yN1J01
  yL1_11020)) :: (fc (-1) :: [fc (-1)], prR0_110020100) :: flatC prZ0_110020100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `110020100` of the sector 0. -/
theorem product0_110020100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_110020100 *
  prob.value d t 27504698999 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_110020100 := reduce_sound
  (Z := prZ0_110020100) h prC0_110020100 (q := qN1J01 ++ qL1_11020) (W' := 100) (D' := 9)
  (by rw [product26 h (valN1J01 h) (valL1_11020 h) (κ' := 1814196287350) (by decide +kernel)
  (by decide +kernel) (prE0_110020100 h)]; simp [evL_fc]) (List.forall_mem_cons.2 ⟨prE26_030303000
  h, List.forall_mem_nil _⟩) (by decide +kernel) (by isFacs)

/-- A reduced combination, as labels. -/
def yL1_12010 : LabList := [([(0, 0, 64), (0, 1, 80), (1, 0, -32), (1, 1, -40), (2, 0, 4), (2, 1,
  5)], [2, 1, 0, 2, 0]), ([(0, 1, -32), (0, 2, -16), (1, 1, 8), (1, 2, 4)], [3, 1, 0, 2, 0]),
  ([(0, 1, 16)], [3, 0, 0, 3, 0]), ([(0, 1, -48), (1, 1, 12)], [2, 1, 0, 3, 0])]

theorem valL1_12010 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qL1_12010 * LabList.val probTwo
  d t 1 [(fc 1, [1, 2, 0, 1, 0])] = LabList.val probTwo d t 1 yL1_12010 := red_val (goodTwo h)
  chkL1_12010 (K := 5) rfl (by decide) (by decide +kernel) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX13_030303000 : PolyXY := [(0, 1, -128)]

theorem prE7_210011000 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  508525241976 1814195239030) = 0 := eqC_zero (goodProb h) ⟨7, 26, [(0, 2), (1, 1), (4, 5), (5,
  3)], [[1, 1, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [[0, 0, 1], [0, 1, 0], [1, -1,
  -1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [-1, -1, 0, 1]], [[0, 0, 0, 1], [0, 1, 0, 0], [1, 0,
  0, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD7_210011000 : List PolyXY := [f3 10, fd 2, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR7_210011000 : CombL := [(1745525237353, [(0, 1, -128)]), (1814196295558, [(0, 0, -512), (0,
  1, -640), (1, 0, 256), (1, 1, 320), (2, 0, -32), (2, 1, -40)]), (1814196295574, [(0, 1, 256),
  (0, 2, 128), (1, 1, -64), (1, 2, -32)]), (1814197344134, [(0, 1, 384), (1, 1, -96)])]

/-- The equalities used for a product, with their factors. -/
def prZ7_210011000 : List (List PolyXY × List (List PolyXY × CombL)) := [([prX13_030303000], eqC
  1814197343894 1745525237353)]

/-- The labels of a check, as a tree. -/
def prT7_210011000 : T := .nd 1814196295574 (.nd 1814196295558 (.nd 1745525237353 (.lf
  1745525237353 0 0) (.lf 1814196295558 0 0)) (.lf 1814196295574 0 0)) (.nd 1814197343894 (.lf
  1814197343894 0 0) (.lf 1814197344134 0 0))

theorem prC7_210011000 : checkI 15 3 prT7_210011000 (([], keys 26 (prodLabs pat25 yN1J01
  yL1_12010)) :: (fc (-1) :: [fc (-1)], prR7_210011000) :: flatC prZ7_210011000) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `210011000` of the sector 7. -/
theorem product7_210011000 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD7_210011000 *
  prob.value d t 508525241976 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR7_210011000 :=
  reduce_sound (Z := prZ7_210011000) h prC7_210011000 (q := qN1J01 ++ qL1_12010) (W' := 100) (D'
  := 8) (by rw [product26 h (valN1J01 h) (valL1_12010 h) (κ' := 1814195239030) (by decide +kernel)
  (by decide +kernel) (prE7_210011000 h)]; simp [evL_fc]) (List.forall_mem_cons.2 ⟨prE26_030303000
  h, List.forall_mem_nil _⟩) (by decide +kernel) (by isFacs)

/-- A reduced combination, as labels. -/
def yL1_21010 : LabList := [([(0, 0, 192), (0, 1, -400), (1, 0, -160), (1, 1, 312), (2, 0, 44),
  (2, 1, -81), (3, 0, -4), (3, 1, 7)], [2, 1, 0, 2, 0]), ([(0, 1, -96), (0, 2, 112), (1, 1, 56),
  (1, 2, -60), (2, 1, -8), (2, 2, 8)], [3, 1, 0, 2, 0]), ([(0, 1, -112), (1, 1, 32)], [3, 0, 0, 3,
  0]), ([(0, 1, 176), (1, 1, -92), (2, 1, 12)], [2, 1, 0, 3, 0])]

theorem valL1_21010 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) qL1_21010 * LabList.val probTwo
  d t 1 [(fc 1, [2, 1, 0, 1, 0])] = LabList.val probTwo d t 1 yL1_21010 := red_val (goodTwo h)
  chkL1_21010 (K := 5) rfl (by decide) (by decide +kernel) (by decide +kernel)

/-- The coefficient of an equality of two labels. -/
def prX14_030303000 : PolyXY := [(0, 1, 896), (1, 1, -256)]

theorem prE0_210010100 {d t : ℝ} (h : Gen d t) : cmbs (prob.value d t) (d : ℂ) (t : ℂ) (eqC
  27504633464 1814195238790) = 0 := eqC_zero (goodProb h) ⟨0, 26, [(0, 1), (1, 2), (4, 5), (6,
  3)], [[0, 1, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [[0, 1, 0], [0, 0, 1], [1, 0,
  -1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 0, 1]], [[0, 0, 0, 1], [1, 0, 0, 0], [0, 1,
  0, 0]])⟩ (by decide +kernel) (by decide) (by decide +kernel)

/-- The denominator of a product, as a list of factors. -/
def prD0_210010100 : List PolyXY := [f3 10, fd 2, fd 3, fd 4, fd 4, fd 4]

/-- A product by the fourteen labels. -/
def prR0_210010100 : CombL := [(1745525237353, [(0, 1, -896), (1, 1, 256)]), (1814196295558, [(0,
  0, 1536), (0, 1, -3200), (1, 0, -1280), (1, 1, 2496), (2, 0, 352), (2, 1, -648), (3, 0, -32),
  (3, 1, 56)]), (1814196295574, [(0, 1, -768), (0, 2, 896), (1, 1, 448), (1, 2, -480), (2, 1,
  -64), (2, 2, 64)]), (1814197344134, [(0, 1, 1408), (1, 1, -736), (2, 1, 96)])]

/-- The equalities used for a product, with their factors. -/
def prZ0_210010100 : List (List PolyXY × List (List PolyXY × CombL)) := [([prX14_030303000], eqC
  1814197343894 1745525237353)]

/-- The labels of a check, as a tree. -/
def prT0_210010100 : T := .nd 1814196295574 (.nd 1814196295558 (.nd 1745525237353 (.lf
  1745525237353 0 0) (.lf 1814196295558 0 0)) (.lf 1814196295574 0 0)) (.nd 1814197343894 (.lf
  1814197343894 0 0) (.lf 1814197344134 0 0))

theorem prC0_210010100 : checkI 18 4 prT0_210010100 (([], keys 26 (prodLabs pat25 yN1J01
  yL1_21010)) :: (fc (-1) :: [], prR0_210010100) :: flatC prZ0_210010100) = true :=
  by decide +kernel

/-- **A product of integrals**, the label `210010100` of the sector 0. -/
theorem product0_210010100 {d t : ℝ} (h : Gen d t) : facs (d : ℂ) (t : ℂ) prD0_210010100 *
  prob.value d t 27504633464 = cmb (prob.value d t) (d : ℂ) (t : ℂ) prR0_210010100 := reduce_sound
  (Z := prZ0_210010100) h prC0_210010100 (q := qN1J01 ++ qL1_21010) (W' := 100) (D' := 9)
  (by rw [product26 h (valN1J01 h) (valL1_21010 h) (κ' := 1814195238790) (by decide +kernel)
  (by decide +kernel) (prE0_210010100 h)]; simp [evL_fc]) (List.forall_mem_cons.2 ⟨prE26_030303000
  h, List.forall_mem_nil _⟩) (by decide +kernel) (by isFacs)

/-- **The rows of the products of integrals**: fifteen labels by the fourteen labels of the
sectors 25 and 26. The relations are exact, so that the order can be any number. -/
noncomputable def productRows (w : ℤ) : List Row := [.ofLabel 27504637542 (polyComb 1
  prD0_000110100 prR0_000110100) w, .ofLabel 27504633447 (polyComb 1 prD0_100010100
  prR0_100010100) w, .ofLabel 27504637543 (polyComb 1 prD0_100110100 prR0_100110100) w, .ofLabel
  27505686118 (polyComb 1 prD0_000111100 prR0_000111100) w, .ofLabel 27504572278 (polyComb 1
  prD0_011100100 prR0_011100100) w, .ofLabel 27774051943 (polyComb 1 prD0_100001110
  prR0_100001110) w, .ofLabel 27774056039 (polyComb 1 prD0_100101110 prR0_100101110) w, .ofLabel
  27504568183 (polyComb 1 prD0_111000100 prR0_111000100) w, .ofLabel 27504572279 (polyComb 1
  prD0_111100100 prR0_111100100) w, .ofLabel 27505682023 (polyComb 1 prD0_100011100
  prR0_100011100) w, .ofLabel 27505686119 (polyComb 1 prD0_100111100 prR0_100111100) w, .ofLabel
  27504633463 (polyComb 1 prD0_110010100 prR0_110010100) w, .ofLabel 27504698999 (polyComb 1
  prD0_110020100 prR0_110020100) w, .ofLabel 508525241976 (polyComb 1 prD7_210011000
  prR7_210011000) w, .ofLabel 27504633464 (polyComb 1 prD0_210010100 prR0_210010100) w]

theorem productRows_holds (w : ℤ) : ∀ r ∈ productRows w, r.Holds prob badSet :=
  List.forall_mem_cons.2 ⟨holds_red product0_000110100 (by unfold prD0_000110100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_100010100 (by unfold prD0_100010100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_100110100 (by unfold prD0_100110100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_000111100 (by unfold prD0_000111100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_011100100 (by unfold prD0_011100100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_100001110 (by unfold prD0_100001110; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_100101110 (by unfold prD0_100101110; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_111000100 (by unfold prD0_111000100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_111100100 (by unfold prD0_111100100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_100011100 (by unfold prD0_100011100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_100111100 (by unfold prD0_100111100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_110010100 (by unfold prD0_110010100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_110020100 (by unfold prD0_110020100; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product7_210011000 (by unfold prD7_210011000; isFacs) w,
  List.forall_mem_cons.2 ⟨holds_red product0_210010100 (by unfold prD0_210010100; isFacs) w,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end QED.FourLoop.SetThree.Num

end
