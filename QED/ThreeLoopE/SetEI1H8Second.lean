/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.ThreeLoopE.SetEI1H8Charts

/-!
# The five rows of `WB1` with a pole at a second root

For the rows `i1BGt13`, `i1BGt14`, `i1BLt13`, `i1BLt18`, `i1BLt19` the hypothesis of `h8_i1BGt` and
`h8_i1BLt` is reduced to one identity between values of words at the root: `h8SecGt`, `h8SecLt`.
The roots below the pole that are needed are none (`gt`), that of the letter 8 (`i1BLt13`), and
those of the letters 8, 2, 11 (`i1BLt18`, `i1BLt19`).
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog

namespace QED.ThreeLoopE

variable {s g : ℝ}

/-- The value of the words `T` at the root of the letter `j`, chart `gt`. -/
noncomputable def h8SecGt (s g : ℝ) (j : ℕ) (l : List ℝ) (T : List I1B1Term) : ℝ :=
  (T.map fun c => h8Coef (i1BSGt g) i1BGGt s g c *
    h8At 0 l (-i1BUGt s g j) (c.2.2.1.map (i1BUGt s g))).sum

/-- The value of the words `T` at the root of the letter `j`, chart `lt`. -/
noncomputable def h8SecLt (s g : ℝ) (j : ℕ) (l : List ℝ) (T : List I1B1Term) : ℝ :=
  (T.map fun c => h8Coef (i1BSLt g) i1BGLt s g c *
    h8At 0 l (-i1BULt s g j) (c.2.2.1.map (i1BULt s g))).sum

/-- All letters in `u` of the words `T` are in `I`. -/
def h8Uses (I : List ℕ) (T : List I1B1Term) : Bool :=
  T.all fun c => c.2.2.1.all fun i => I.contains i

theorem h8Uses.mem {I : List ℕ} {T : List I1B1Term} (h : h8Uses I T = true) :
    ∀ c ∈ T, ∀ i ∈ c.2.2.1, i ∈ I := fun c hc i hi => by
  simpa using List.all_eq_true.1 (List.all_eq_true.1 h c hc) i hi

/-! ### Chart `gt` -/

theorem h8_gt_order (hs : 0 < s) (hg : 0 < g) :
    0 < -i1BUGt s g 4 ∧ -i1BUGt s g 4 < -i1BUGt s g 2 ∧ -i1BUGt s g 2 < -i1BUGt s g 8 ∧
      -i1BUGt s g 8 < -i1BUGt s g 5 := by
  simp only [i1BUGt, neg_neg]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_one (by positivity), ← sub_pos]
    ring_nf; positivity
  · rw [one_lt_div (by positivity), ← sub_pos]
    ring_nf; positivity
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
    ring_nf; positivity

theorem h8_gt_second (hs : 0 < s) (hg : 0 < g) (T : List I1B1Term)
    (hT : h8Uses [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14] T = true)
    (h0 : h8SecGt s g 4 [] T = 0) :
    Tendsto (fun u => i1B1Sum (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt T u s g)
      (𝓝[≠] (-i1BUGt s g 4)) (𝓝 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h8_gt_order hs hg
  have hU := i1BUGt_ok hs hg
  refine h8_table_root hU (l := []) (l₂ := [-i1BUGt s g 2, -i1BUGt s g 8, -i1BUGt s g 5])
    ?_ ?_ T (fun c hc i hi => ?_) h0
  · simp only [List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · simp [i1BZGt]
  · have hi := h8Uses.mem hT c hc i hi
    have h5 : i ∉ [2, 4, 5, 8, 9] → H8Let ([] ++ -i1BUGt s g 4 ::
        [-i1BUGt s g 2, -i1BUGt s g 8, -i1BUGt s g 5]) (i1BUGt s g i) ∧
          i1BUGt s g i ≠ i1BUGt s g 4 := fun h => by
      have h6 : 0 ≤ i1BUGt s g i := by
        rcases eq_or_ne i 0 with rfl | h0
        · exact hU.zero.ge
        · exact (hU.pos i h0 h).le
      exact ⟨.inl h6, by intro e; linarith⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact h5 (by decide)
      | exact ⟨.inr (by simp), by intro e; linarith⟩

theorem h8_gt13 (hs : 0 < s) (hg : 0 < g) (h0 : h8SecGt s g 4 [] i1BGt13 = 0) :
    Tendsto (fun u => i1B1Sum (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt i1BGt13 u s g)
      (𝓝[≠] (-i1BUGt s g 4)) (𝓝 0) :=
  h8_gt_second hs hg _ (by decide +kernel) h0

theorem h8_gt14 (hs : 0 < s) (hg : 0 < g) (h0 : h8SecGt s g 4 [] i1BGt14 = 0) :
    Tendsto (fun u => i1B1Sum (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt i1BGt14 u s g)
      (𝓝[≠] (-i1BUGt s g 4)) (𝓝 0) :=
  h8_gt_second hs hg _ (by decide +kernel) h0

/-! ### Chart `lt` -/

theorem h8_lt_order (hs : 0 < s) (hg : 0 < g) :
    0 < -i1BULt s g 8 ∧ -i1BULt s g 8 < -i1BULt s g 5 ∧ -i1BULt s g 8 < -i1BULt s g 2 ∧
      -i1BULt s g 2 < -i1BULt s g 11 ∧ -i1BULt s g 11 < -i1BULt s g 9 := by
  simp only [i1BULt, neg_neg]
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
    ring_nf; positivity
  · rw [div_lt_one (by positivity), ← sub_pos]
    ring_nf; positivity
  · rw [one_lt_div (by positivity), ← sub_pos]
    ring_nf; positivity
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
    ring_nf; positivity

theorem h8_lt13 (hs : 0 < s) (hg : 0 < g)
    (h0 : h8SecLt s g 5 [-i1BULt s g 8] i1BLt13 = 0) :
    Tendsto (fun u => i1B1Sum (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt i1BLt13 u s g)
      (𝓝[≠] (-i1BULt s g 5)) (𝓝 0) := by
  obtain ⟨h1, h2, -, -, -⟩ := h8_lt_order hs hg
  have hU := i1BULt_ok hs hg
  refine h8_table_root hU (l := [-i1BULt s g 8]) (l₂ := []) ?_ ?_ _ (fun c hc i hi => ?_) h0
  · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil, and_true]
    exact ⟨⟨h1, h1.trans h2⟩, h2⟩
  · simp [i1BZLt]
  · have hi := h8Uses.mem (I := [0, 3, 7, 8]) (by decide +kernel) c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have h3 := hU.pos 3 (by decide) (by decide)
    have h7 := hU.pos 7 (by decide) (by decide)
    have hz := hU.zero
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨.inl hz.ge, by intro e; linarith⟩
    · exact ⟨.inl h3.le, by intro e; linarith⟩
    · exact ⟨.inl h7.le, by intro e; linarith⟩
    · exact ⟨.inr (by simp), by intro e; linarith⟩

theorem h8_lt_second (hs : 0 < s) (hg : 0 < g) (T : List I1B1Term)
    (hT : h8Uses [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14] T = true)
    (h0 : h8SecLt s g 9 [-i1BULt s g 8, -i1BULt s g 2, -i1BULt s g 11] T = 0) :
    Tendsto (fun u => i1B1Sum (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt T u s g)
      (𝓝[≠] (-i1BULt s g 9)) (𝓝 0) := by
  obtain ⟨h1, -, h2, h3, h4⟩ := h8_lt_order hs hg
  have hU := i1BULt_ok hs hg
  refine h8_table_root hU (l := [-i1BULt s g 8, -i1BULt s g 2, -i1BULt s g 11]) (l₂ := [])
    ?_ ?_ T (fun c hc i hi => ?_) h0
  · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · simp [i1BZLt]
  · have hi := h8Uses.mem hT c hc i hi
    have h5 : i ∉ [2, 5, 6, 8, 9, 11] → H8Let ([-i1BULt s g 8, -i1BULt s g 2, -i1BULt s g 11] ++
        -i1BULt s g 9 :: []) (i1BULt s g i) ∧ i1BULt s g i ≠ i1BULt s g 9 := fun h => by
      have h6 : 0 ≤ i1BULt s g i := by
        rcases eq_or_ne i 0 with rfl | h0
        · exact hU.zero.ge
        · exact (hU.pos i h0 h).le
      exact ⟨.inl h6, by intro e; linarith⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact h5 (by decide)
      | exact ⟨.inr (by simp), by intro e; linarith⟩

theorem h8_lt18 (hs : 0 < s) (hg : 0 < g)
    (h0 : h8SecLt s g 9 [-i1BULt s g 8, -i1BULt s g 2, -i1BULt s g 11] i1BLt18 = 0) :
    Tendsto (fun u => i1B1Sum (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt i1BLt18 u s g)
      (𝓝[≠] (-i1BULt s g 9)) (𝓝 0) :=
  h8_lt_second hs hg _ (by decide +kernel) h0

theorem h8_lt19 (hs : 0 < s) (hg : 0 < g)
    (h0 : h8SecLt s g 9 [-i1BULt s g 8, -i1BULt s g 2, -i1BULt s g 11] i1BLt19 = 0) :
    Tendsto (fun u => i1B1Sum (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt i1BLt19 u s g)
      (𝓝[≠] (-i1BULt s g 9)) (𝓝 0) :=
  h8_lt_second hs hg _ (by decide +kernel) h0

/-! ### The principal values with the five identities as hypotheses -/

/-- `h8_i1BGt` with the two identities at the second root. -/
theorem h8_i1BGt_of (hs : 0 < s) (hg : 0 < g) (h13 : h8SecGt s g 4 [] i1BGt13 = 0)
    (h14 : h8SecGt s g 4 [] i1BGt14 = 0) :
    HasPVFP (fun u => u * i1B1Gt s g u) (-i1BUGt s g 5) ((H8.rowsGt s g).map fun ρ =>
      ρ.1 * h8TabV (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt ρ.2.1 ρ.2.2.1 ρ.2.2.2 s g).sum :=
  h8_i1BGt hs hg (h8_gt13 hs hg h13) (h8_gt14 hs hg h14)

/-- `h8_i1BLt` with the three identities at the second root. -/
theorem h8_i1BLt_of (hs : 0 < s) (hg : 0 < g)
    (h13 : h8SecLt s g 5 [-i1BULt s g 8] i1BLt13 = 0)
    (h18 : h8SecLt s g 9 [-i1BULt s g 8, -i1BULt s g 2, -i1BULt s g 11] i1BLt18 = 0)
    (h19 : h8SecLt s g 9 [-i1BULt s g 8, -i1BULt s g 2, -i1BULt s g 11] i1BLt19 = 0) :
    HasPVFP (fun u => u * i1B1Lt s g u) (-i1BULt s g 8) ((H8.rowsLt s g).map fun ρ =>
      ρ.1 * h8TabV (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt ρ.2.1 ρ.2.2.1 ρ.2.2.2 s g).sum :=
  h8_i1BLt hs hg (h8_lt13 hs hg h13) (h8_lt18 hs hg h18) (h8_lt19 hs hg h19)

end QED.ThreeLoopE

end
