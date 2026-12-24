/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordCross
public import QED.ThreeLoopE.SetEI1USlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The 37 words of the slice as words at infinity

`lk_slW`: for `s, g, u > 0` off the root `b` of `u (g + 1)² (s g² + 2 g + 1) - s g⁴`, the function
`slW` of the slice is a sum of words at infinity of length two whose letters move with `u`. The
words are expanded in `u` across `b` (`mwordCross_glue`), then in `s` and in `g`.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.MwordSum QED.Polylog.MwordTable

namespace QED.ThreeLoopE

/-! ### Three fibrations in a row across a root -/

section Chain

variable {T₁ T₂ T₃ : MwordTable} {B₂ B₃ s x y z : ℝ} {c₁ c₂ c₂' K₂ c₃ c₃' K₃ : ℕ → ℝ → ℝ}
  {Λ : ℕ → ℝ} {U V : List (List ℕ)} {F : MwordTable.Input} {E : MwordTarget} {Y : List ℕ → ℝ}

/-- `mwordChain_sound` with any words `Y` in the first variable. -/
theorem mwordChain_sound_of (hY : Mult Y)
    (h₁ : ∀ w : List ℕ, (∀ i ∈ w, i < T₁.lead.length) → okWord T₁ (w ++ [0]) = true →
      mwordInf (w.map (c₁ · x)) = (fib T₁ w.length w).value s (c₂ · y) Y)
    (h₂ : MwordFamily T₂ B₂ s c₂ c₂' K₂ (c₃ · z)) (h₃ : MwordFamily T₃ B₃ s c₃ c₃' K₃ Λ)
    (o₂ : T₂.ok = true) (o₃ : T₃.ok = true)
    (hy : y ∈ Ioo 0 B₂) (hz : z ∈ Ioo 0 B₃) (hU : U.Nodup) (hV : V.Nodup)
    (h : mwordChain T₁ T₂ T₃ U V F E = true) :
    (F.map fun q => poly s q.1 * ((q.2.1.map fun w => mwordInf (w.map (c₁ · x))).prod *
      Y q.2.2)).sum = (E.map fun e => Y e.1 * (mwordK K₂ 0 e.2.1 y *
        (poly s e.2.2.2 * keyValue Λ (fun w => mwordK K₃ 0 w z) e.2.2.1))).sum := by
  simp only [mwordChain, forceTarget_eq, forceSum_eq, Bool.and_eq_true] at h
  obtain ⟨h1, ⟨h3, h4⟩, h5⟩ := h
  have hterm (q : List ℤ × List (List ℕ) × List ℕ) (hq : ∀ w ∈ q.2.1,
      (∀ i ∈ w, i < T₁.lead.length) ∧ okWord T₁ (w ++ [0]) = true) :
      (expandTerm T₁ q).value s (c₂ · y) Y = poly s q.1 *
        ((q.2.1.map fun w => mwordInf (w.map (c₁ · x))).prod * Y q.2.2) := by
    obtain ⟨a, L, v⟩ := q
    rw [expandTerm]
    induction L with
    | nil => simp [keyValue]
    | cons w L ih =>
      have h3 := hq w List.mem_cons_self
      simp only [List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
      rw [mul_value s _ hY, ih fun w hw => hq w (List.mem_cons_of_mem _ hw), ← h₁ w h3.1 h3.2]
      ring
  have h6 : (F.map fun q => poly s q.1 * ((q.2.1.map fun w => mwordInf (w.map (c₁ · x))).prod *
      Y q.2.2)).sum = (T₁.expand F).value s (c₂ · y) Y := by
    rw [expand, collect_value, value, sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun q hq => ((hterm q fun w hw => ?_).symm))
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 h1 q hq) w hw
    rw [Bool.and_eq_true, List.all_eq_true] at h3
    exact ⟨fun i hi => by simpa using h3.1 i hi, h3.2⟩
  rw [h6, value_eq_wordCoeff (K₂ := K₂) hU _ h3,
    wordSel_sum (fun e : List ℕ × List ℕ × (MwordKey × List ℤ) => e.1) _ hU h4]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  rw [mwordChain₂_sound h₂ h₃ o₂ o₃ hy hz hV (List.all_eq_true.1 h5 u hu),
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  rw [mem_wordSel he]

end Chain

/-! ### Letters and tables -/

/-- The letters in `u`. -/
def lkRatU (s g : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [g ^ 2 * s * (g ^ 2 * s + (g + 1) ^ 2), g ^ 2 * s * (g + 1) ^ 2],
      [g ^ 2 * s * (g ^ 2 * s + (g + 1) ^ 2), (g + 1) ^ 2 * (g ^ 2 * s + (g + 1) ^ 2)]⟩
  | 2 => ⟨0, 0, [g ^ 2 * s], [g ^ 2 * s, (g + 1) ^ 2]⟩
  | 3 => ⟨0, 0, [g ^ 2 * s + 2 * g + 1], [g ^ 2 * s + (g + 1) ^ 2]⟩
  | 4 => ⟨0, 0, [1], [1]⟩
  | 5 => ⟨0, 0, [(g ^ 2 * s + g + 1) * (g ^ 2 * s + (g + 1) * (2 * g + 1))],
      [(g ^ 2 * s + (g + 1) ^ 2) ^ 2]⟩
  | 6 => ⟨0, 0, [g ^ 4 * s], [(g ^ 2 * s + g + 1) * (g ^ 2 * s + (g + 1) * (2 * g + 1))]⟩
  | _ => ⟨0, 0, [], [1]⟩

/-- The letters in `s`. -/
def lkRatS (g : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [2 * g + 1, g ^ 2], [(g + 1) ^ 2, g ^ 2]⟩
  | 3 => ⟨0, 0, [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4],
      [(g + 1) ^ 4, 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4]⟩
  | 4 => ⟨1, 0, [g ^ 4], [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4]⟩
  | _ => ⟨0, 0, [], [1]⟩

/-- Table for the letters in `u`. -/
def lkTabU : MwordTable where
  gaps := [(0, 1, [(3, 1), (2, -1)]), (0, 2, [(2, -1)]), (0, 3, []), (0, 4, []), (0, 5, []),
    (0, 6, []), (1, 4, [(0, 1), (2, -1)]), (1, 2, [(0, 1), (2, -1)]), (1, 5, [(1, 1), (2, -1)]),
    (3, 4, []), (3, 2, [(1, 1), (2, -1)]), (3, 5, [])]
  lead := [(0, 0), (0, 1), (0, 1), (0, 2), (0, 1), (0, 3), (0, 4)]
  scales := [0]
  atoms := []

/-- Table for the letters in `s`. -/
def lkTabS : MwordTable where
  gaps := [(0, 1, []), (0, 2, [(3, 1), (4, -1)]), (0, 3, [(1, 1), (2, 1), (4, -2)]),
    (0, 4, [(0, 1), (1, -1), (2, -1)]), (1, 2, [(4, -1)]), (1, 3, [(4, -2)]),
    (2, 3, [(0, 1), (4, -2)])]
  lead := [(0, 0), (0, 1), (0, 7), (0, 7), (1, 8)]
  scales := [0, 1]
  atoms := []

/-- The kernels in `u` are `1 / (u + lkRootsU s g k)`; root `1` is `-b`. -/
noncomputable def lkRootsU (s g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(g ^ 4 * s / ((g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1)))
  | 2 => g ^ 2 * s / (g + 1) ^ 2
  | 3 => (g ^ 2 * s + (g + 1) ^ 2) / (g + 1) ^ 2
  | _ => 1

/-- The poles in `u` of the letters of the slice, as numbers of kernels. -/
def lkCodeU : ℕ → List ℕ
  | 8 => [0] | 9 => [1] | 10 => [2] | 11 => [3] | _ => []

/-- The sum of words at infinity. -/
def lkInput : MwordTable.Input :=
  [([1], [[6], [1]], []), ([-1], [[6], [3]], []), ([-1], [[1]], [1]), ([1], [[3]], [1]),
    ([-1], [[1, 4]], []), ([1], [[1, 2]], []), ([1], [[1, 5]], []), ([1], [[3, 4]], []),
    ([-1], [[3, 2]], []), ([-1], [[3, 5]], [])]

/-- The 37 words of the slice, cut along the path. -/
def lkTarget : MwordTarget :=
  slWords.flatMap fun a => (splits a.1.reverse).flatMap fun p =>
    (splits p.2).flatMap fun q => (pathWords slCodeS q.1).flatMap fun y =>
      (pathWords (slCodeG 0 1 2) q.2).flatMap fun z => (pathWords lkCodeU p.1).map fun x =>
        (x, y, ([z], [a.2]))

/-- Words of length at most two in the letters `0, …, n - 1`. -/
def lkShort (n : ℕ) : List (List ℕ) :=
  [] :: (List.range n).map (fun i => [i]) ++
    (List.range n).flatMap fun i => (List.range n).map fun j => [i, j]

theorem lk_check :
    mwordChain lkTabU lkTabS slTabG (lkShort 4) (lkShort 5) lkInput lkTarget = true := by
  decide +kernel

/-! ### The families -/

variable {s g u : ℝ}

/-- The root `b`. -/
noncomputable def lkB (s g : ℝ) : ℝ := g ^ 4 * s / ((g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1))

theorem lkRootsU_cases (hs : 0 < s) (hg : 0 < g) :
    ∀ k, 0 < k → 0 < lkRootsU s g k ∨ lkRootsU s g k = -lkB s g
  | 1, _ => .inr rfl
  | 2, _ | 3, _ => .inl (by simp only [lkRootsU]; positivity)
  | _ + 4, _ => .inl one_pos

theorem lk_gapsS (hg : 0 < g) {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ lkTabS.gaps, SlGap (i7FibKernel (slRootsS g)) (lkRatS g) y p := by
  simp only [lkTabS, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> sl_gap [lkRatS, i7FibKernel, slRootsS]

theorem lk_familyS (hg : 0 < g) (B : ℝ) : MwordFamily lkTabS B 0
    (fun i => (lkRatS g i).val) (fun i => (lkRatS g i).val') (i7FibKernel (slRootsS g))
      fun i => (slRatG i).val g := by
  refine mwordFamily_ratio rfl (fun i hi h0 y hy => ?_)
    (i7Fib_kernel_good rfl (slRootsS_pos hg) B) (fun p hp y hy => lk_gapsS hg hy p hp)
    (by sl_unfold [slRatG]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) (by simp [lkTabS]) <;>
    simp only [lkTabS, List.length_cons, List.length_nil] at hi
  · interval_cases i <;> sl_unfold [lkRatS] <;> constructor <;> positivity
  · interval_cases i <;> sl_unfold [lkTabS, slRatG] <;> positivity
  · interval_cases i <;> sl_unfold [lkTabS, lkRatS, slRatG] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | ring1 | (field_simp; done) | (field_simp; ring1)

theorem lk_gapsU (hs : 0 < s) (hg : 0 < g) (hu : 0 < u) (hb : u ≠ lkB s g) :
    ∀ p ∈ lkTabU.gaps, SlGap (fun k y => (y + lkRootsU s g k)⁻¹) (lkRatU s g) u p := by
  have h2 : (u + -(g ^ 4 * s / ((g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1))))⁻¹ *
      (u * ((g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1)) - g ^ 4 * s) =
        (g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1) := by
    have h3 : u + -(g ^ 4 * s / ((g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1))) ≠ 0 := fun h =>
      hb (by rw [lkB]; linarith)
    rw [inv_mul_eq_iff_eq_mul₀ h3]
    field_simp
    ring
  simp only [lkTabU, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg] <;> sl_unfold [lkRatU, lkRootsU] <;>
    (try generalize (u + -(_ / _))⁻¹ = κ at h2 ⊢) <;>
    first | (field_simp; done) | (field_simp; ring1) |
      linear_combination (norm := (field_simp; ring1)) -(g + 1) ^ 2 /
        ((g ^ 2 * s + (g + 1) ^ 2 * u) * (g ^ 2 * s + (g + 1) ^ 2) ^ 2) * h2 |
      linear_combination (norm := (field_simp; ring1))
        1 / ((g ^ 2 * s + (g + 1) ^ 2 * u) * (g ^ 2 * s + (g + 1) ^ 2)) * h2

theorem lk_ratU_pos (hs : 0 < s) (hg : 0 < g) (hu : 0 ≤ u) (i : ℕ) (h0 : 0 < i)
    (hi : i < lkTabU.lead.length) : 0 < (lkRatU s g i).num u ∧ 0 < (lkRatU s g i).den u := by
  simp only [lkTabU, List.length_cons, List.length_nil] at hi
  interval_cases i <;> sl_unfold [lkRatU] <;> constructor <;> positivity

theorem lk_familyU (hs : 0 < s) (hg : 0 < g) : MwordFamily lkTabU (lkB s g) 0
    (fun i => (lkRatU s g i).val) (fun i => (lkRatU s g i).val')
      (fun k y => (y + lkRootsU s g k)⁻¹) fun i => (lkRatS g i).val s where
  zero y := by sl_unfold [lkRatU]
  zero' y := by sl_unfold [lkRatU]
  pos i hi hl y hy := (lk_ratU_pos hs hg hy.1.le i hi hl).elim div_pos
  deriv i hi hl y hy := RatLetter.val_hasDerivAt (lk_ratU_pos hs hg hy.1.le i hi hl).2.ne'
  cont i hi hl := RatLetter.val'_continuousOn fun y hy =>
    (lk_ratU_pos hs hg hy.1.le i hi hl).2.ne'
  good k := by
    have hG := mwordGood_real (B := lkB s g) (r := lkRootsU s g k)
      (k.eq_zero_or_pos.elim (fun h => .inl (h ▸ le_rfl)) fun h =>
        (lkRootsU_cases hs hg k h).imp le_of_lt le_of_eq)
    refine ⟨fun hk t => by simp [hk, lkRootsU], hG.cont, fun hk b hb => hG.bdd ?_ b hb⟩
    have hB : 0 < lkB s g := by unfold lkB; positivity
    rcases lkRootsU_cases hs hg k (Nat.pos_of_ne_zero hk) with h | h
    · exact h.ne'
    · exact h ▸ neg_ne_zero.2 hB.ne'
  gap p hp y hy := lk_gapsU hs hg hy.1 hy.2.ne p hp
  lim_zero := by sl_unfold [lkRatS]
  lim_pos i hi hl := by
    simp only [lkTabU, List.length_cons, List.length_nil] at hl
    interval_cases i <;> sl_unfold [lkTabU, lkRatS] <;> positivity
  lead i hi hl := by
    simp only [lkTabU, List.length_cons, List.length_nil] at hl
    refine RatLetter.lead ?_ ?_ ?_ <;> interval_cases i <;> sl_unfold [lkTabU, lkRatU, lkRatS] <;>
      first | positivity | (norm_num; done) | exact div_self (by positivity) |
        (field_simp; done) | (field_simp; ring1)
  atom := by simp [lkTabU]

/-! ### The identity -/

/-- The words in `u` of the slice, continued through `b`. -/
noncomputable def lkY (s g u : ℝ) (w : List ℕ) : ℝ :=
  mwordGlue (lkB s g) mword (w.map (lkRootsU s g)) u

theorem lk_chain (hs : 0 < s) (hg : 0 < g) (hu : 0 < u) (hb : u ≠ lkB s g) :
    (lkInput.map fun q => poly 0 q.1 * ((q.2.1.map fun w =>
      mwordInf (w.map fun i => (lkRatU s g i).val u)).prod * lkY s g u q.2.2)).sum =
    (lkTarget.map fun e => lkY s g u e.1 * (mword (e.2.1.map (slRootsS g)) s *
      (poly 0 e.2.2.2 * keyValue (fun i => if i = 0 then 0 else 1)
        (fun w => mword (w.map slRootsG) g) e.2.2.1))).sum := by
  have hB : 0 < lkB s g := by unfold lkB; positivity
  have key : Mult (lkY s g u) ∧ ∀ w : List ℕ, (∀ i ∈ w, i < lkTabU.lead.length) →
      okWord lkTabU (w ++ [0]) = true → mwordInf (w.map fun i => (lkRatU s g i).val u) =
        (fib lkTabU w.length w).value 0 (fun i => (lkRatS g i).val s) (lkY s g u) := by
    rcases lt_or_gt_of_ne hb with h | h
    · have h1 : lkY s g u = fun w => mwordK (fun k y => (y + lkRootsU s g k)⁻¹) 0 w u := by
        funext w
        refine (ite_eq_left h).trans (mwordK_eq_mword (fun k _ => ⟨fun h => h ▸ rfl, fun h => ?_⟩)
          (fun _ _ _ => rfl) u).symm
        by_contra h0
        rcases lkRootsU_cases hs hg k (Nat.pos_of_ne_zero h0) with h1 | h1 <;> linarith
      rw [h1]
      exact ⟨mwordK_mult (lk_familyU hs hg).good ⟨hu, h⟩, fun w hw hok =>
        (lk_familyU hs hg).fib_eq hB (by decide) _ w le_rfl hw hok u ⟨hu, h⟩⟩
    · exact mwordCross_glue (B := u + 1) hB rfl (lkRootsU_cases hs hg) (by decide)
        (lk_familyU hs hg)
        (fun i hi hl y hy => (lk_ratU_pos hs hg (hB.le.trans hy.1) i hi hl).elim div_pos)
        (fun i hi hl y hy => RatLetter.val_hasDerivAt
          (lk_ratU_pos hs hg (hB.le.trans hy.1) i hi hl).2.ne')
        (fun i hi hl => RatLetter.val'_continuousOn fun y hy =>
          (lk_ratU_pos hs hg (hB.trans hy.1).le i hi hl).2.ne')
        (fun p hp y hy => lk_gapsU hs hg (hB.trans hy.1) hy.1.ne' p hp) u ⟨h, by linarith⟩
  have h := mwordChain_sound_of (s := 0) (x := u) key.1 key.2 (lk_familyS hg (s + 1))
    (sl_familyG (g + 1)) (by decide +kernel) (by decide +kernel) ⟨hs, by linarith⟩
    ⟨hg, by linarith⟩ (by decide +kernel) (by decide +kernel) lk_check
  simpa only [slKer_eq (R := slRootsS g) rfl (slRootsS_pos hg), slKer_eq (R := slRootsG) rfl
    slRootsG_pos] using h

theorem lkX_mem : (slWords.all fun a => (splits a.1.reverse).all fun p =>
    (pathWords lkCodeU p.1).all fun x => [[], [0], [1], [2], [3], [1, 2], [3, 1], [2, 1],
      [0, 2]].contains x) = true := by decide +kernel

theorem lkY_eq (hs : 0 < s) (hg : 0 < g) (hu : 0 < u) (hb : u ≠ lkB s g) {x : List ℕ}
    (hx : x ∈ [[], [0], [1], [2], [3], [1, 2], [3, 1], [2, 1], [0, 2]]) :
    pvLogWord (x.map (lkRootsU s g)) u = lkY s g u x := by
  have h1 : 0 < lkB s g := by unfold lkB; positivity
  have h2 : 0 < lkRootsU s g 2 := by simp only [lkRootsU]; positivity
  have h3 : 0 < lkRootsU s g 3 := by simp only [lkRootsU]; positivity
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((mwordCont_mword.glue h1).nil u).symm
  · exact (mwordGlue_one h1 (.inl le_rfl) hu hb).symm
  · exact (mwordGlue_one h1 (.inr rfl) hu hb).symm
  · exact (mwordGlue_one h1 (.inl h2.le) hu hb).symm
  · exact (mwordGlue_one h1 (.inl h3.le) hu hb).symm
  · exact (mwordGlue_outer h1 h2 hu hb).symm
  · exact (mwordGlue_inner h1 h3 hu hb).symm
  · exact (mwordGlue_inner h1 h2 hu hb).symm
  · exact (mwordGlue_zero h1 h2 hu hb).symm

/-- **The 37 words of the slice as words at infinity.** -/
theorem lk_slW (hs : 0 < s) (hg : 0 < g) (hu : 0 < u) (hb : u ≠ lkB s g) :
    slW s g u = (lkInput.map fun q => poly 0 q.1 * ((q.2.1.map fun w =>
      mwordInf (w.map fun i => (lkRatU s g i).val u)).prod * lkY s g u q.2.2)).sum := by
  have hU (i : ℕ) : slPolesU s g i = (lkCodeU i).map (lkRootsU s g) := by
    unfold slPolesU lkCodeU; split <;> simp [lkRootsU]
  rw [lk_chain hs hg hu hb]
  simp only [slW, lkTarget, mwordConv_splits, funext hU, pathSum_eq, sum_map_flatMap, List.map_map,
    slPath_eq (f := slRootsG) (h := 2) rfl rfl rfl, ← List.sum_map_mul_left,
    ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun a ha => congrArg List.sum
    (List.map_congr_left fun p hp => ?_))
  iterate 3 refine congrArg List.sum (List.map_congr_left fun _ _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  rw [lkY_eq hs hg hu hb (by simpa using List.all_eq_true.1 (List.all_eq_true.1
    (List.all_eq_true.1 lkX_mem a ha) p hp) x hx)]
  simp only [Function.comp_apply, poly_cons, poly_nil, keyValue, List.headD_cons, List.tail_cons,
    List.map_nil, List.prod_nil]
  ring

end QED.ThreeLoopE
