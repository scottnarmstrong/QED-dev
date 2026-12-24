/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1USliceCheck
public import QED.ThreeLoopE.SetEI1USliceWords

/-!
# A slice of the `u` integration with two vanishing letters

`slDensity s g u` is `u` times the function with denominator `s g⁴ - u (g + 1)² (2 g + 1)` and
numerator a sum of 37 iterated integrals of weight two along the path `(g, s, u)`. A second letter,
`u (g + 1)² (s g² + 2 g + 1) - s g⁴`, vanishes inside these words. `sl_principalValue`: for all
`s, g > 0` the principal value at the pole, as a finite part in `dlog u`, is the sum `slF s g` of
173 terms with positive letters.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- The letter `i` as a function of `u` vanishes at `u = -c` for `c` in the list. -/
noncomputable def slPolesU (s g : ℝ) : ℕ → List ℝ
  | 8 => [0]
  | 9 => [-(g ^ 4 * s / ((g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1)))]
  | 10 => [g ^ 2 * s / (g + 1) ^ 2]
  | 11 => [(g ^ 2 * s + (g + 1) ^ 2) / (g + 1) ^ 2]
  | _ => []

/-- The letter `i` as a function of `s` at `u = 0` vanishes at `s = -c` for `c` in the list. -/
noncomputable def slPolesS (g : ℝ) : ℕ → List ℝ
  | 1 | 9 | 10 => [0]
  | 4 => [(g + 1) / g ^ 2]
  | 5 => [(g + 1) * (2 * g + 1) / g ^ 2]
  | 6 => [(2 * g + 1) / g ^ 2]
  | 7 | 11 => [(g + 1) ^ 2 / g ^ 2]
  | _ => []

/-- The leading coefficient at `u = s = 0` of the letter `i` vanishes at `g = -c` for `c` in the
list, with multiplicity. -/
noncomputable def slPolesG : ℕ → List ℝ
  | 0 => [0]
  | 2 | 4 => [1]
  | 3 | 6 => [1 / 2]
  | 5 => [1 / 2, 1]
  | 7 | 11 => [1, 1]
  | 9 => [0, 0, 0, 0]
  | 10 => [0, 0]
  | _ => []

/-- The iterated integral of a word, outermost letter first, along `(g, s)` at `u = 0`. -/
noncomputable def slPath (s g : ℝ) : List ℕ → ℝ :=
  mwordConv (pathSum (slPolesS g) (mword · s)) (pathSum slPolesG (mword · g))

/-- The numerator: 37 words along `(g, s, u)`, continued in `u` through the root by `log |x|`. -/
noncomputable def slW (s g u : ℝ) : ℝ := (slWords.map fun a => (a.2 : ℝ) *
  mwordConv (pathSum (slPolesU s g) (pvLogWord · u)) (slPath s g) a.1.reverse).sum

/-- The density with respect to `du / u`. -/
noncomputable def slDensity (s g u : ℝ) : ℝ :=
  u * ((g + 1) ^ 2 * (2 * g + 1) / (s * g ^ 4 - u * ((g + 1) ^ 2 * (2 * g + 1)))) * slW s g u

/-- The sum of 173 terms. -/
noncomputable def slF (s g : ℝ) : ℝ := (slValue.map fun a =>
  ((a.2.1 : ℝ) + a.2.2 * (π ^ 2 / 6)) * slPath s g a.1.reverse).sum

variable {s g : ℝ}

theorem slPolesU_eq (hs : 0 < s) (hg : 0 < g) (i : ℕ) :
    slPolesU s g i = (slCodeU i).map (slLet s g) := by
  unfold slPolesU slCodeU
  split <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] <;>
    first | (sl_letters; done) | sl_rel

theorem slPolesS_eq (i : ℕ) : slPolesS g i = (slCodeS i).map (slRootsS g) := by
  unfold slPolesS slCodeS; split <;> simp [slRootsS]

theorem slPolesG_eq {f : ℕ → ℝ} {h : ℕ} (h0 : f 0 = 0) (h1 : f 1 = 1) (hh : f h = 1 / 2) (i : ℕ) :
    slPolesG i = (slCodeG 0 1 h i).map f := by
  unfold slPolesG slCodeG; split <;> simp [h0, h1, hh]

/-- Nested sums over the cuts and poles. -/
theorem slPath_eq {f : ℕ → ℝ} {h : ℕ} (h0 : f 0 = 0) (h1 : f 1 = 1) (hh : f h = 1 / 2)
    (w : List ℕ) : slPath s g w = ((splits w).map fun q => ((pathWords slCodeS q.1).map fun y =>
      ((pathWords (slCodeG 0 1 h) q.2).map fun z =>
        mword (y.map (slRootsS g)) s * mword (z.map f) g).sum).sum).sum := by
  rw [slPath, mwordConv_splits, funext slPolesS_eq, funext (slPolesG_eq h0 h1 hh)]
  simp only [pathSum_eq, List.sum_map_mul_left, List.sum_map_mul_right]

theorem slKerS_eq (hg : 0 < g) (y : List ℕ) :
    mwordK (i7FibKernel (slRootsS g)) 0 y s = mword (y.map (slRootsS g)) s := by
  refine mwordK_eq_mword (fun k _ => ⟨fun h => by rw [h]; rfl, fun h => ?_⟩) (fun _ _ _ => rfl) s
  by_contra h0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact (slRootsS_pos hg k).ne' h

theorem slKerG_eq (z : List ℕ) :
    mwordK (i7FibKernel slRootsG) 0 z g = mword (z.map slRootsG) g := by
  refine mwordK_eq_mword (fun k _ => ⟨fun h => by rw [h]; rfl, fun h => ?_⟩) (fun _ _ _ => rfl) g
  by_contra h0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact (slRootsG_pos k).ne' h

theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (h : β → ℝ) :
    ((l.flatMap f).map h).sum = (l.map fun i => ((f i).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem slInput_value (c K : ℕ → ℝ → ℝ) (S : MwordSum) (y : ℝ) :
    MwordTable.inputValue 0 c K (slInput S) y =
      value 0 (fun i => c i y) (fun w => mwordK K 0 w y) S := by
  simp only [MwordTable.inputValue, slInput, value, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, keyValue]
  ring

theorem slTerm_value {Λ : ℕ → ℝ} {Y : List ℕ → ℝ} (m : ℤ) (y : List ℕ) (S : WordSum) :
    value 0 Λ Y (slTerm m y S) = m * (Y y * symVal Λ S) := by
  have h (l : List (List ℕ)) : ((l.foldr insAtom []).map fun w => mwordInf (w.map Λ)).prod =
      (l.map fun w => mwordInf (w.map Λ)).prod := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, insAtom_prod, ih, List.map_cons, List.prod_cons]
  simp only [value, slTerm, symVal, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, keyValue, List.headD_cons, List.tail_cons, h, poly_cons, poly_nil]
  push_cast; ring

/-- The kernel check, as an identity of real numbers. -/
theorem slRaw_value (hs : 0 < s) (hg : 0 < g) :
    value 0 (slLet s g) (fun y => mword (y.map (slRootsS g)) s) slRaw = slF s g := by
  have h := sl_check
  rw [forceSum_eq] at h
  have h := mwordChain₂_sound (s := 0) (sl_familyS hg (s + 1)) (sl_familyG (g + 1))
    (by decide +kernel) (by decide +kernel) ⟨hs, by linarith⟩ ⟨hg, by linarith⟩
    (by decide +kernel) h
  rw [slInput_value, collect_value] at h
  simp only [slKerS_eq hg, slKerG_eq] at h
  refine h.trans ?_
  simp only [slF, slTarget, sum_map_flatMap, slPath_eq (f := slRootsG) (h := 2) rfl rfl rfl,
    ← List.sum_map_mul_left]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, poly_cons, poly_nil,
    keyValue, List.headD_cons, List.tail_cons, List.prod_nil, List.prod_cons, ite_true,
    Nat.one_ne_zero, ite_false, mwordInf_c01]
  iterate 4 refine congrArg List.sum (List.map_congr_left fun _ _ => ?_)
  ring

/-- One word in `u` against the pole. -/
theorem sl_word (hs : 0 < s) (hg : 0 < g) {x : List ℕ} (hx : x ∈ slX) :
    HasPVFP (fun u => u * (u - slLet s g 9)⁻¹ * pvLogWord (x.map (slLet s g)) u) (slLet s g 9)
      (symVal (slLet s g) (slJ x)) := by
  obtain ⟨h9, h11, h12, h18, h19⟩ := slLet_pos hs hg
  have ha := slLet_add hs hg
  have e0 : slLet s g 0 = 0 := by sl_letters
  have e1 : slLet s g 1 = 1 := by sl_letters
  have e16 : slLet s g 16 = -slLet s g 9 := by sl_rel
  have e17 : slLet s g 17 = -slLet s g 11 := by sl_rel
  have hS : ∀ i ∈ 16 :: x, i ∈ [16, 17, 18, 19, 0] := by revert x; decide
  have hv : symVal (slLet s g) (slJ x) = mwordGlueInf (slLet s g 11)
      (mwordGlueInf (slLet s g 9 - slLet s g 11) mwordInf) (-slLet s g 9 :: x.map (slLet s g)) := by
    rw [slJ, symPrune_value e1, ← e16, show slLet s g 9 - slLet s g 11 = slLet s g slRootA.root by
      rw [ha]; simp [slRootA]]
    exact symGlue_value (slRootB_ok hs hg) hS (slRootB_shift hs hg) fun v hv =>
      (symPrune_value e1 _).trans (symGlue_value (slRootA_ok hs hg) hv (fun i hi =>
        ⟨List.mem_map_of_mem hi, slRootA_shift hs hg i hi⟩) fun v _ => symInf_value v)
  rw [hv]
  have key (hw : ∀ r ∈ x.map (slLet s g), 0 ≤ r ∨ r = -slLet s g 11)
      (hd : (x.map (slLet s g)).head? ≠ some (-slLet s g 11) ∨
        (x.map (slLet s g)).tail.head? ≠ some (-slLet s g 11))
      (e : ∀ u > 0, u ≠ slLet s g 11 → pvLogWord (x.map (slLet s g)) u =
        mwordGlue (slLet s g 11) mword (x.map (slLet s g)) u) :=
    (hasPVFP_two h11 (by linarith) hw hd).congr h9 fun u hu _ hub => by rw [← e u hu hub]
  have n18 : slLet s g 18 ≠ -slLet s g 11 := by linarith
  have n19 : slLet s g 19 ≠ -slLet s g 11 := by linarith
  simp only [slX, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.map_cons, List.map_nil, e0, e17] at key ⊢ <;>
    refine key (by simp [h18.le, h19.le]) (by simp [n18, n19]) fun u hu hub => ?_
  · exact ((mwordCont_mword.glue h11).nil u).symm
  · exact (mwordGlue_one h11 (.inl le_rfl) hu hub).symm
  · exact (mwordGlue_one h11 (.inr rfl) hu hub).symm
  · exact (mwordGlue_one h11 (.inl h18.le) hu hub).symm
  · exact (mwordGlue_one h11 (.inl h19.le) hu hub).symm
  · exact (mwordGlue_outer h11 h18 hu hub).symm
  · exact (mwordGlue_inner h11 h19 hu hub).symm
  · exact (mwordGlue_inner h11 h18 hu hub).symm
  · exact (mwordGlue_zero h11 h18 hu hub).symm

theorem HasPVFP.list_sum {α : Type*} {a : ℝ} {φ : α → ℝ → ℝ} {v : α → ℝ}
    (h0 : HasPVFP (fun _ => 0) a 0) (l : List α) (h : ∀ i ∈ l, HasPVFP (φ i) a (v i)) :
    HasPVFP (fun u => (l.map fun i => φ i u).sum) a (l.map v).sum := by
  induction l with
  | nil => exact h0
  | cons i l ih =>
    simpa using (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- **The slice.** For all `s, g > 0`, the principal value at the pole, as a finite part in
`dlog u`, of the 37 term function is the sum of 173 terms `slF`. -/
theorem sl_principalValue (hs : 0 < s) (hg : 0 < g) :
    HasPVFP (slDensity s g) (g ^ 4 * s / ((g + 1) ^ 2 * (2 * g + 1))) (slF s g) := by
  have e9 : slLet s g 9 = g ^ 4 * s / ((g + 1) ^ 2 * (2 * g + 1)) := by sl_rel
  have h9 := (slLet_pos hs hg).1
  have f0 : slLet s g 0 = 0 := by sl_letters
  have f1 : slLet s g 1 = 1 := by sl_letters
  have f23 : slLet s g 23 = 1 / 2 := by sl_letters
  have h0 : HasPVFP (fun _ => 0) (slLet s g 9) 0 := by
    simpa using (sl_word hs hg (x := []) (by decide)).const_mul 0
  have H := HasPVFP.list_sum h0 slWords fun a ha => HasPVFP.list_sum h0 (splits a.1.reverse)
    fun p hp => HasPVFP.list_sum h0 (pathWords slCodeU p.1) fun x hx =>
      (sl_word hs hg (x := x) (by
        have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 slX_mem a ha) p hp) x hx
        simpa using h)).const_mul (-(a.2 : ℝ) * slPath s g p.2)
  rw [← e9]
  convert H.congr (b := 0) h9 (ψ := slDensity s g) fun u hu hua _ => ?_ using 1
  · rw [← slRaw_value hs hg]
    simp only [slRaw, value, sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun a ha => congrArg List.sum
      (List.map_congr_left fun p hp => congrArg List.sum (List.map_congr_left fun x _ => ?_)))
    rw [slPath_eq (f := slLet s g) f0 f1 f23]
    simp only [← List.sum_map_mul_left, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun q hq => congrArg List.sum
      (List.map_congr_left fun y _ => congrArg List.sum (List.map_congr_left fun z hz => ?_)))
    have hG := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
      slG_mem a ha) p hp) q hq) z hz
    have hG : ∀ i ∈ z, i ∈ [0, 1, 23] := by simpa using hG
    have hp : ∀ r ∈ z.map (slLet s g), 0 ≤ r := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have := hG i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> simp [f0, f1, f23]
    have h2 : slLet s g slRootG.root = g := by sl_letters
    have hA := (symAt_value (slRootG_ok hg) hG).trans (mwordAt_of_nonneg (h2.symm ▸ hg) hp)
    refine (slTerm_value _ _ _).trans ?_
    rw [symVal_mul, symPrune_value f1, hA, h2]
    push_cast; ring
  · have h3 : u * ((g + 1) ^ 2 * (2 * g + 1) / (s * g ^ 4 - u * ((g + 1) ^ 2 * (2 * g + 1)))) =
        -(u * (u - slLet s g 9)⁻¹) := by
      have hC : 0 < (g + 1) ^ 2 * (2 * g + 1) := by positivity
      have h4 : u - slLet s g 9 ≠ 0 := sub_ne_zero.2 hua
      have h5 : s * g ^ 4 - u * ((g + 1) ^ 2 * (2 * g + 1)) =
          -((g + 1) ^ 2 * (2 * g + 1) * (u - slLet s g 9)) := by rw [e9]; field_simp; ring
      rw [h5]; field_simp
    simp only [slDensity, slW, h3, mwordConv_splits, funext (slPolesU_eq hs hg), pathSum_eq,
      ← List.sum_map_mul_left, ← List.sum_map_mul_right]
    iterate 3 refine congrArg List.sum (List.map_congr_left fun _ _ => ?_)
    ring

end QED.ThreeLoopE
