/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BLt1
public import QED.ThreeLoopE.SetEI1BLt2
public import QED.ThreeLoopE.SetEI1BLt3
public import QED.ThreeLoopE.SetEI1BLtConv
public import QED.ThreeLoopE.SetEI1BLtRows
public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1TabWB2
import Mathlib.Tactic.FieldSimp

/-!
# The `s` step of side B in the chart `lt`

`i1B_lt`: for all `g > 0` the finite part over `s` of the density `i1fKLt i1TabWB2` is
`i1BTabWB3lt g`. In `s` the prefactors have simple poles at `0`, `(2 g + 1) / g ^ 2` and
`(g + 1) ^ 2 / g ^ 2`; the three lists `i1BLt1P`, `i1BLt2P`, `i1BLt3P` are the parts with different
rational factors in `g`.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE

namespace H9Lt

variable {g : ℝ}

theorem i1BLtW_Ok : i1BLtW.Ok (serV 0 i1BLim i1BLtT i1BLtW) (atomV i1BLim i1BLtA) :=
  Table.ok_of_rows i1BLtT_ok (Gaps.good_of_ok i1BLtG_ok) i1BLtW_ok

/-- The moving words with constant value. -/
theorem i1BLtZ_eq (g : ℝ) (hg : 0 < g) (k : ℕ) :
    digitProd (fun id => mwordInf ((dec 5 (i1BLtW.code id)).map (i1BLtC · g))) (i1BLtZ k) =
      i1WB2Const k := by
  have c0 : i1BLtC 0 g = 0 := by simp [i1BLtC, i1BLtNum]
  have c9 : i1BLtC 9 g = 1 := by
    simp only [i1BLtC, i1BLtNum, i1BLtDen]
    field_simp
  set V : ℕ → ℝ := fun id => mwordInf ((dec 5 (i1BLtW.code id)).map (i1BLtC · g)) with hV
  have h0 : V 0 = 1 := by
    simp only [hV]
    rw [show dec 5 (i1BLtW.code 0) = [] by decide +kernel]
    simp
  have h1 : V 1 = π ^ 2 / 6 := by
    simp only [hV]
    rw [show dec 5 (i1BLtW.code 1) = [0, 9] by decide +kernel]
    simp [c0, c9, mwordInf_c01]
  have h2 : V 2 = zeta3 := by
    simp only [hV]
    rw [show dec 5 (i1BLtW.code 2) = [0, 9, 9] by decide +kernel]
    simp [c0, c9, mwordInf_c011]
  match k with
  | 0 => simp [i1BLtZ, i1WB2Const]
  | 1 => rw [i1BLtZ, digitProd_one h0 (by norm_num), h1, i1WB2Const]
  | 2 => rw [i1BLtZ, digitProd_one h0 (by norm_num), h2, i1WB2Const]
  | k + 3 =>
    rw [i1BLtZ, digitProd_two h0 (show 1 < 4096 by norm_num) (show 1 < 4096 by norm_num)
      (show 1 * 4096 + 1 = 4097 by norm_num), h1, i1WB2Const, pow_two (π ^ 2 / 6)] <;> simp

/-- The value of lists of `WB2` with the letters of the chart `lt`. -/
noncomputable def i1BLtVal (g : ℝ) (P : List (ℤ × ℕ × List I1TabTerm)) : ℝ :=
  packVal (fun w => mwordInf (w.map (i1BLtC · g))) (fun w => mword (w.map i1WB2GLt) g) P

/-- One identity: from the check to the list of `WB3`. -/
theorem i1BLt_identity (hg : 0 < g) {P : List (ℤ × ℕ × List I1TabTerm)} {E m : Sum} {F : Target}
    {L : List I1BTerm} (hP : packOk i1BLtW i1BLtZ i1BLtR P E = true)
    (hE : checkTop i1BLtW E m F = true)
    (hF : F.Holds (atomV i1BLim i1BLtA) (fun k => WordSeries.der k
      (E.eval (keySeries (serV 0 i1BLim i1BLtT i1BLtW)))) 0)
    (hC : convOk i1BLtCo 1 m F L = true) : i1BLtVal g P = i1BSum L g := by
  have h := pack_eq_of_eval (i1BLt_family (g + 1)) i1BLtT_ok i1BLtW_wordOk
    (eval_of_top i1BLtW_Ok hE hF) ⟨hg, by linarith⟩ (i1BLtZ_eq g hg) hP
  rw [conv_eq i1BLtCo_eq rfl hC (fun a ha => ?_) g, Int.cast_one, one_mul] at h
  · rw [← h, i1BLtVal]
    congr 1
    funext w
    let c : ℕ → ℝ := fun k => if k = 0 then 0 else if k = 1 then 1 else 1 / 2
    have hc (a : ℕ) : c (i1BLtR a) = i1WB2GLt a := by
      rcases a with _ | _ | a <;> simp [c, i1BLtR, i1WB2GLt]
    rw [mwordK_eq_mword (c := c) (fun a _ => ?_) (List.forall_mem_map.2 fun a _ t => ?_),
      List.map_map, show c ∘ i1BLtR = i1WB2GLt from funext hc]
    · by_cases h0 : a = 0
      · simp [c, h0]
      · by_cases h1 : a = 1 <;> simp [c, h0, h1]
    · rcases a with _ | _ | a <;> simp [c, i1BLtR, i1BKerX, i1BKer]
  · interval_cases a <;> rfl

theorem i1BLt1_eq (hg : 0 < g) : i1BLtVal g i1BLt1P = i1BSum i1BWB3Lt1 g :=
  i1BLt_identity hg i1BLt1_pack i1BLt1_top
    ⟨by decide, eval_of_branch i1BLtW_Ok i1BLt1_branch1, by decide,
      eval_of_branch i1BLtW_Ok i1BLt1_branch2, by decide, eval_of_branch i1BLtW_Ok i1BLt1_branch3,
      by decide, eval_of_branch i1BLtW_Ok i1BLt1_branch4, trivial⟩ (by decide +kernel)

theorem i1BLt2_eq (hg : 0 < g) : i1BLtVal g i1BLt2P = i1BSum i1BWB3Lt2 g :=
  i1BLt_identity hg i1BLt2_pack i1BLt2_top
    ⟨by decide, eval_of_branch i1BLtW_Ok i1BLt2_branch1, by decide,
      eval_of_branch i1BLtW_Ok i1BLt2_branch2, by decide, eval_of_branch i1BLtW_Ok i1BLt2_branch3,
      by decide, eval_of_branch i1BLtW_Ok i1BLt2_branch4, trivial⟩ (by decide +kernel)

theorem i1BLt3_eq (hg : 0 < g) : i1BLtVal g i1BLt3P = i1BSum i1BWB3Lt3 g :=
  i1BLt_identity hg i1BLt3_pack i1BLt3_top
    ⟨by decide, eval_of_branch i1BLtW_Ok i1BLt3_branch1, by decide,
      eval_of_branch i1BLtW_Ok i1BLt3_branch2, by decide, eval_of_branch i1BLtW_Ok i1BLt3_branch3,
      by decide, eval_of_branch i1BLtW_Ok i1BLt3_branch4, trivial⟩ (by decide +kernel)

/-- All words in `s` have letters below `9`. -/
def i1BLtLetters (T : List I1TabTerm) : Bool :=
  T.all fun t => t.2.2.2.1.all fun a => Nat.blt a 9

theorem i1TabSum_letters (hg : 0 < g) {T : List I1TabTerm} (h : i1BLtLetters T = true) (s : ℝ) :
    i1TabSum (i1WB2SLt g) i1WB2GLt T s g = i1TabSum (i1BLtC · g) i1WB2GLt T s g := by
  rw [i1TabSum, i1TabSum]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [List.map_congr_left fun a ha => (i1BLtC_eq hg (Nat.le_of_ble_eq_true
    (List.all_eq_true.1 (List.all_eq_true.1 h t ht) a ha))).symm]

theorem i1BLtC_nonneg (hg : 0 < g) (k : ℕ) : 0 ≤ i1BLtC k g := by
  refine div_nonneg ?_ (i1BLtDen_pos k hg).le
  unfold i1BLtNum
  split <;> simp only [] <;> positivity

theorem i1BLt_hasFP (hg : 0 < g) (P : List (ℤ × ℕ × List I1TabTerm)) :
    HasFP (fun s => (P.map fun p => (p.1 : ℝ) * (s * (s + i1BLtC p.2.1 g)⁻¹) *
      i1TabSum (i1BLtC · g) i1WB2GLt p.2.2 s g).sum) (i1BLtVal g P) :=
  pack_hasFP (i1BLtC_nonneg hg) g P

end H9Lt

open H9Lt in
/-- **The `s` step in the chart `lt`.** -/
theorem i1B_lt {g : ℝ} (hg : 0 < g) :
    HasFP (fun s => i1fKLt i1TabWB2 s g) (i1BTabWB3lt g) := by
  have H := (((i1BLt_hasFP hg i1BLt1P).const_mul ((g + 1) / (6 * (2 * g + 1)))).add
    ((i1BLt_hasFP hg i1BLt2P).const_mul ((g ^ 2 * (g + 1)) / (6 * (2 * g + 1) ^ 2)))).add
      ((i1BLt_hasFP hg i1BLt3P).const_mul (g ^ 4 / (6 * (g + 1) * (2 * g + 1) ^ 2)))
  rw [i1BLt1_eq hg, i1BLt2_eq hg, i1BLt3_eq hg] at H
  refine (H.congr fun s hs => ?_).congr_val rfl
  have hs : 0 < s := hs
  have c0 : i1BLtC 0 g = 0 := by simp [i1BLtC, i1BLtNum]
  have c1 : i1BLtC 1 g = (2 * g + 1) / g ^ 2 := i1BLtC_eq hg (by norm_num)
  have c2 : i1BLtC 2 g = (g + 1) ^ 2 / g ^ 2 := i1BLtC_eq hg (by norm_num)
  have hQ : 0 < (1 + g) ^ 2 / g ^ 2 - 1 + s := by
    have : (1 + g) ^ 2 / g ^ 2 - 1 = (2 * g + 1) / g ^ 2 := by field_simp; ring
    rw [this]; positivity
  rw [i1fKLt, i1fLtQ, i1TabWB2_lt hs hg, i1WB2Lt,
    i1TabSum_letters hg (show i1BLtLetters i1WB2Lt1 = true by decide +kernel),
    i1TabSum_letters hg (show i1BLtLetters i1WB2Lt2 = true by decide +kernel),
    i1TabSum_letters hg (show i1BLtLetters i1WB2Lt3 = true by decide +kernel),
    i1TabSum_letters hg (show i1BLtLetters i1WB2Lt4 = true by decide +kernel),
    i1TabSum_letters hg (show i1BLtLetters i1WB2Lt5 = true by decide +kernel)]
  simp only [i1BLt1P, i1BLt2P, i1BLt3P, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    c0, c1, c2]
  generalize i1TabSum (i1BLtC · g) i1WB2GLt i1WB2Lt1 s g = A₁
  generalize i1TabSum (i1BLtC · g) i1WB2GLt i1WB2Lt2 s g = A₂
  generalize i1TabSum (i1BLtC · g) i1WB2GLt i1WB2Lt3 s g = A₃
  generalize i1TabSum (i1BLtC · g) i1WB2GLt i1WB2Lt4 s g = A₄
  generalize i1TabSum (i1BLtC · g) i1WB2GLt i1WB2Lt5 s g = A₅
  have e1 : g ^ 2 * s + 2 * g + 1 = g ^ 2 * (s + (2 * g + 1) / g ^ 2) := by field_simp; ring
  have e2 : g ^ 2 * s + g ^ 2 + 2 * g + 1 = g ^ 2 * (s + (g + 1) ^ 2 / g ^ 2) := by
    field_simp; ring
  have h1 : 0 < g ^ 2 * s + 2 * g + 1 := by positivity
  have h2 : 0 < g ^ 2 * s + g ^ 2 + 2 * g + 1 := by positivity
  have f1 : (s + (2 * g + 1) / g ^ 2)⁻¹ = g ^ 2 / (g ^ 2 * s + 2 * g + 1) := by
    rw [e1]; field_simp
  have f2 : (s + (g + 1) ^ 2 / g ^ 2)⁻¹ = g ^ 2 / (g ^ 2 * s + g ^ 2 + 2 * g + 1) := by
    rw [e2]; field_simp
  have f3 : (1 + g) ^ 2 / g ^ 2 + s = (g ^ 2 * s + g ^ 2 + 2 * g + 1) / g ^ 2 := by
    field_simp; ring
  rw [f1, f2, f3, add_zero, mul_inv_cancel₀ hs.ne']
  generalize (1 + g) ^ 2 / g ^ 2 - 1 + s = R at hQ
  push_cast
  field_simp
  ring

end QED.ThreeLoopE

end
