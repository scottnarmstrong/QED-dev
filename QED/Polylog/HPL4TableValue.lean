/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Table
public import QED.Polylog.HPLCertTable
import QED.Polylog.FinitePartLog

/-!
# Finite parts of tables of words with known values

If a table of words in `g` involves only the letters `0, 1, -1` at `y = g / (1 + g)`, its finite
part over `g` is a rational combination of the constants of `QED.Polylog.HPL.hplCertMono`, which the
kernel computes with the table of the values at `1` (`hasFP_of_value`). Powers of logarithms are
multiplied into a table by shuffles (`mulLin`).
-/

@[expose] public section

open Real Set
open QED.Polylog.HPL

namespace QED.Polylog.HPL4

open Letter4

/-! ### Values of tries -/

/-- The rational number with the same value. -/
def ofRat (q : ℚ) : HplCertQ := ⟨q.num, q.den - 1⟩

theorem val_ofRat (q : ℚ) : (ofRat q).val = q := by
  have h : ((q.den - 1 : ℕ) : ℝ) + 1 = q.den := by
    exact_mod_cast Nat.sub_add_cancel q.pos
  rw [HplCertQ.val, ofRat, h]
  exact_mod_cast Rat.num_div_den q

/-- The sum of two values, if both are known. -/
def addOpt : Option HplCertK → Option HplCertK → Option HplCertK
  | some a, some b => some (HplCertK.add a b)
  | _, _ => none

theorem addOpt_sound {a b : Option HplCertK} {K : HplCertK} {x y : ℝ}
    (h : addOpt a b = some K) (ha : ∀ A, a = some A → x = A.val)
    (hb : ∀ B, b = some B → y = B.val) : x + y = K.val := by
  match a, b, h with
  | some A, some B, h =>
    simp only [addOpt, Option.some.injEq] at h
    rw [← h, HplCertK.val_add, ha A rfl, hb B rfl]

/-- The value of a trie, when the values of the words are given by `f`. -/
def trieVal : WTrie → (List Dig → Option HplCertK) → Option HplCertK
  | .nil, _ => some []
  | .node c t0 t1 t2 t3 t4 t5 t6, f =>
    addOpt (if c = 0 then some [] else (f []).map (HplCertK.smul (ofRat c)))
      (addOpt (trieVal t0 fun w => f (.d0 :: w)) (addOpt (trieVal t1 fun w => f (.d1 :: w))
        (addOpt (trieVal t2 fun w => f (.d2 :: w)) (addOpt (trieVal t3 fun w => f (.d3 :: w))
          (addOpt (trieVal t4 fun w => f (.d4 :: w)) (addOpt (trieVal t5 fun w => f (.d5 :: w))
            (trieVal t6 fun w => f (.d6 :: w))))))))

theorem trieVal_sound : ∀ (t : WTrie) {f : List Dig → Option HplCertK} {φ : List Dig → ℝ}
    {K : HplCertK}, (∀ w A, f w = some A → φ w = A.val) → trieVal t f = some K →
    t.eval φ = K.val
  | .nil, f, φ, K, _, h => by
    simp only [trieVal, Option.some.injEq] at h
    simp [WTrie.eval, ← h]
  | .node c t0 t1 t2 t3 t4 t5 t6, f, φ, K, hf, h => by
    have hc : ∀ A, (if c = 0 then some [] else (f []).map (HplCertK.smul (ofRat c))) = some A →
        (c : ℝ) * φ [] = HplCertK.val A := by
      intro A hA
      split_ifs at hA with h0
      · simp only [Option.some.injEq] at hA
        simp [h0, ← hA]
      · obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 hA
        rw [HplCertK.val_smul, val_ofRat, hf [] B hB]
    simp only [WTrie.eval, add_assoc]
    exact addOpt_sound h hc fun _ h => addOpt_sound h
      (fun _ h => trieVal_sound t0 (fun w => hf _) h) fun _ h => addOpt_sound h
      (fun _ h => trieVal_sound t1 (fun w => hf _) h) fun _ h => addOpt_sound h
      (fun _ h => trieVal_sound t2 (fun w => hf _) h) fun _ h => addOpt_sound h
      (fun _ h => trieVal_sound t3 (fun w => hf _) h) fun _ h => addOpt_sound h
      (fun _ h => trieVal_sound t4 (fun w => hf _) h) fun _ h => addOpt_sound h
      (fun _ h => trieVal_sound t5 (fun w => hf _) h) fun _ h =>
      trieVal_sound t6 (fun w => hf _) h

/-- The word in the letters `0, 1, -1` of a code. -/
def digWord : List Dig → Option (List Letter)
  | [] => some []
  | .d0 :: w => (digWord w).map (Letter.zero :: ·)
  | .d1 :: w => (digWord w).map (Letter.one :: ·)
  | .d2 :: w => (digWord w).map (Letter.negOne :: ·)
  | _ :: _ => none

theorem digWord_sound : ∀ {w : List Dig} {v : List Letter}, digWord w = some v →
    w.map digLetter = v.map to4
  | [], v, h => by
    simp only [digWord, Option.some.injEq] at h
    simp [← h]
  | d :: w, v, h => by
    cases d <;> simp only [digWord, Option.map_eq_some_iff, reduceCtorEq] at h
    all_goals
      obtain ⟨u, hu, rfl⟩ := h
      simp [digWord_sound hu, digLetter, to4]

/-- The value of a code: a constant and a word in the letters `0, 1, -1`. -/
def codeVal (κK : Dig → HplCertK) : List Dig → Option HplCertK
  | [] => some []
  | k :: w => match digWord w with
    | none => none
    | some v => (hplCertTable.get v).map (HplCertK.mul (κK k))

/-- The function of codes that belongs to `codeVal`. -/
noncomputable def codeFun (κ : Dig → ℝ) : List Dig → ℝ
  | [] => 0
  | k :: w => κ k * hpl4 (w.map digLetter) 1

theorem codeVal_sound {κ : Dig → ℝ} {κK : Dig → HplCertK} (hκ : ∀ k, κ k = (κK k).val)
    (w : List Dig) (A : HplCertK) (h : codeVal κK w = some A) : codeFun κ w = A.val := by
  cases w with
  | nil =>
    simp only [codeVal, Option.some.injEq] at h
    simp [codeFun, ← h]
  | cons k w =>
    unfold codeVal at h
    cases hw : digWord w with
    | none => simp [hw] at h
    | some v =>
      simp only [hw] at h
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [codeFun, digWord_sound hw, ← hpl_eq_hpl4, hplCertTable_sound hB, hκ, HplCertK.val_mul]

/-! ### Finite parts -/

/-- The trie of the finite part of a list of rows. -/
def rowsTrie (R : List YRow) : WTrie :=
  WTrie.sum (fun r : YRow => WTrie.sum (fun s => WTrie.sum (fun t =>
    WTrie.single (r.1 * s.1 * (t.1 : ℚ)) (r.2.1 :: codeWord t.2))
    (hpl4Conv s.2)) (val4 r.2.2.1 r.2.2.2)) R

theorem eval_rowsTrie (κ : Dig → ℝ) (R : List YRow) : (rowsTrie R).eval (codeFun κ) =
    (R.map fun r => (r.1 : ℝ) * κ r.2.1 * regEval (val4 r.2.2.1 r.2.2.2)).sum := by
  simp only [rowsTrie, WTrie.eval_sum, WTrie.eval_single, codeFun, map_codeWord]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [regEval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [hpl4Reg_eq_hpl4Conv, hpl4Eval, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  push_cast
  ring

/-- The trie of the power-divergent term with the `j`-th power of the logarithm. -/
def leadTrie (j : ℕ) (R : List YRow) : WTrie :=
  WTrie.sum (fun r : YRow => WTrie.sum (fun t =>
    WTrie.single (r.1 * (t.1 : ℚ)) (r.2.1 :: codeWord t.2)) (leadConv j r.2.2.1 r.2.2.2)) R

theorem eval_leadTrie (κ : Dig → ℝ) (j : ℕ) (R : List YRow) : (leadTrie j R).eval (codeFun κ) =
    (R.map fun r => (r.1 : ℝ) * κ r.2.1 * leadRow j r.2.2.1 r.2.2.2).sum := by
  simp only [leadTrie, WTrie.eval_sum, WTrie.eval_single, codeFun, map_codeWord]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [leadRow_eq, hpl4Eval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  push_cast
  ring

/-- Whether a value is known and equal to `K`. -/
def isVal (a : Option HplCertK) (K : HplCertK) : Bool :=
  match a with
  | none => false
  | some A => (HplCertK.add A (HplCertK.smul ⟨-1, 0⟩ K)).isZero

theorem isVal_sound {a : Option HplCertK} {K : HplCertK} (h : isVal a K = true) :
    ∃ A, a = some A ∧ A.val = K.val := by
  cases a with
  | none => simp [isVal] at h
  | some A =>
    refine ⟨A, rfl, ?_⟩
    have := HplCertK.val_eq_zero (a := HplCertK.add A (HplCertK.smul ⟨-1, 0⟩ K)) h
    rw [HplCertK.val_add, HplCertK.val_smul, HplCertQ.val] at this
    norm_num at this
    linarith

/-- The check of a value and of the power-divergent terms. -/
def valueOK (κK : Dig → HplCertK) (R : List YRow) (K : HplCertK) (n : ℕ) : Bool :=
  isVal (trieVal (rowsTrie R) (codeVal κK)) K &&
    ((R.all fun r => decide (r.2.2.2.length ≤ n)) &&
      (List.range (n + 1)).all fun j => isVal (trieVal (leadTrie j R) (codeVal κK)) [])

/-- **The finite part of a table with a known value.** -/
theorem hasFP_of_value {K : ℕ → ℝ → ℝ} {G : ℕ → List (ℤ × Letter4)} {κ : Dig → ℝ}
    {κK : Dig → HplCertK} (hκ : ∀ k, κ k = (κK k).val) (hgood : ∀ c B, MwordGood K 0 B c)
    (hK : ∀ c g, 0 < g → g * K c g = ((G c).map fun p => (p.1 : ℝ) * gKernel p.2 g).sum)
    {T : List GRow} {R : List YRow} {V : HplCertK} {n : ℕ}
    (hR : rowsOK G T R = true) (hV : valueOK κK R V n = true) :
    HasFP (fun g => (T.map fun t => gRowFun K κ t g).sum) V.val := by
  simp only [valueOK, Bool.and_eq_true] at hV
  obtain ⟨hV, hn, hD⟩ := hV
  have h := hasFP_table (R.map fun r => ((r.1 : ℝ) * κ r.2.1, r.2.2.1, r.2.2.2)) fun j => by
    rw [List.map_map]
    by_cases hj : j ≤ n
    · obtain ⟨A, hA, hA0⟩ := isVal_sound (List.all_eq_true.1 hD j (List.mem_range.2 (by omega)))
      have h1 := trieVal_sound _ (codeVal_sound hκ) hA
      rw [eval_leadTrie, hA0] at h1
      exact h1
    · refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      have h1 : r.2.2.2.length ≤ n := by simpa using List.all_eq_true.1 hn r hr
      have h2 : leadRow j r.2.2.1 r.2.2.2 = 0 := by
        cases r.2.2.1 <;> simp only [leadRow]
        exact leadReg_eq_zero j _ (by omega)
      simp [h2]
  rw [List.map_map] at h
  simp only [List.map_map] at h
  obtain ⟨A, hA, hAV⟩ := isVal_sound hV
  have h1 := trieVal_sound _ (codeVal_sound hκ) hA
  rw [eval_rowsTrie, hAV] at h1
  rw [← h1]
  exact h.congr fun g hg => (rowsOK_sound κ hgood hK hR hg).symm

/-! ### Products with logarithms -/

/-- The value of a list of terms in the variable `g`. -/
noncomputable def termsFun (K : ℕ → ℝ → ℝ) (κ : Dig → ℝ) (T : List (ℚ × Dig × List ℕ))
    (g : ℝ) : ℝ := (T.map fun c => (c.1 : ℝ) * κ c.2.1 * mwordK K 0 c.2.2 g).sum

/-- The product of a list of terms with a combination of words of one letter. -/
def mulLin (M : List (ℚ × ℕ)) (T : List (ℚ × Dig × List ℕ)) : List (ℚ × Dig × List ℕ) :=
  M.flatMap fun m => T.flatMap fun c => (shuffle [m.2] c.2.2).map fun w => (m.1 * c.1, c.2.1, w)

theorem termsFun_flatMap {β : Type*} (K : ℕ → ℝ → ℝ) (κ : Dig → ℝ) (g : ℝ)
    (f : β → List (ℚ × Dig × List ℕ)) (L : List β) :
    termsFun K κ (L.flatMap f) g = (L.map fun x => termsFun K κ (f x) g).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [termsFun]

theorem termsFun_mulLin {K : ℕ → ℝ → ℝ} (hgood : ∀ c B, MwordGood K 0 B c) (κ : Dig → ℝ)
    (M : List (ℚ × ℕ)) (T : List (ℚ × Dig × List ℕ)) {g : ℝ} (hg : 0 < g) :
    termsFun K κ (mulLin M T) g =
      (M.map fun m => (m.1 : ℝ) * mwordK K 0 [m.2] g).sum * termsFun K κ T g := by
  rw [mulLin, termsFun_flatMap, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  rw [termsFun_flatMap, termsFun, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  have h := mwordK_mul (K := K) (o := 0) (B := g + 1) [m.2] c.2.2 (fun a _ => hgood a _)
    (fun a _ => hgood a _) g ⟨hg, by linarith⟩
  rw [termsFun, List.map_map]
  simp only [Function.comp_def]
  rw [List.sum_map_mul_left, ← h]
  push_cast
  ring

/-- The product of the lists of terms of a table with the `n`-th power of a combination. -/
def mulPow (M : List (ℚ × ℕ)) (T : List GRow) (n : ℕ) : List GRow :=
  T.map fun t => (t.1, (mulLin M)^[n] t.2)

theorem sum_mulPow {K : ℕ → ℝ → ℝ} (hgood : ∀ c B, MwordGood K 0 B c) (κ : Dig → ℝ)
    (M : List (ℚ × ℕ)) (T : List GRow) (n : ℕ) {g : ℝ} (hg : 0 < g) :
    ((mulPow M T n).map fun t => gRowFun K κ t g).sum =
      (T.map fun t => gRowFun K κ t g).sum *
        (M.map fun m => (m.1 : ℝ) * mwordK K 0 [m.2] g).sum ^ n := by
  have key : ∀ (n : ℕ) (S : List (ℚ × Dig × List ℕ)), termsFun K κ ((mulLin M)^[n] S) g =
      termsFun K κ S g * (M.map fun m => (m.1 : ℝ) * mwordK K 0 [m.2] g).sum ^ n := by
    intro n
    induction n with
    | zero => intro S; simp
    | succ n ih =>
      intro S
      rw [Function.iterate_succ_apply, ih, termsFun_mulLin hgood κ M S hg]
      ring
  rw [mulPow, List.map_map, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  have := key n t.2
  simp only [termsFun] at this
  simp only [Function.comp, gRowFun, this]
  ring

end QED.Polylog.HPL4

end
