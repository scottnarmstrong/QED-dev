/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Root
public import QED.ThreeLoopE.SetEI1TabWB1Def

/-!
# The principal value over `u` for the rows of a table

The theorem `h8_row` for letters given by their numbers, in the form of `i1TabWB1`: `U` are the
letters in `u`, `N` the numbers of the letters with a positive root, `Z` the set of these roots and
`ia` the number of the letter with the root `p / q`. All conditions on a row except the vanishing at
a second root are the Boolean `h8Ok`.

* `h8_table_row`, `h8_table`: one row and the sum of the rows.
* `h8_table_root`: the vanishing at a second root from an identity between values at the root.
* `i1BUGt_ok`, `i1BULt_ok`: the conditions on the letters for the two charts of `i1TabWB1`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog

namespace QED.ThreeLoopE

variable {Z : Finset ℝ} {U S G : ℕ → ℝ} {N : List ℕ} {ia j k : ℕ} {s g : ℝ}

/-- The conditions on the letters. -/
structure H8Letters (Z : Finset ℝ) (U : ℕ → ℝ) (N : List ℕ) : Prop where
  zero : U 0 = 0
  pos : ∀ i, i ≠ 0 → i ∉ N → 0 < U i
  root : ∀ i ∈ N, -U i ∈ Z
  roots : ∀ z ∈ Z, 0 < z

/-- The pole number `j` and the order `k` of a row are allowed. -/
def h8Ok (N : List ℕ) (j k : ℕ) : Bool :=
  k == 1 || (k == 2 && j != 0 && !N.contains j)

/-- The coefficient of a term, with the words in `s` and `g`. -/
noncomputable def h8Coef (S G : ℕ → ℝ) (s g : ℝ) (c : I1B1Term) : ℝ :=
  (c.1 : ℝ) * i1WB2Const c.2.1 * mword (c.2.2.2.1.map S) s * mword (c.2.2.2.2.map G) g

/-- The value of the words `T` against the pole number `j` of order `k`. -/
noncomputable def h8TabV (Z : Finset ℝ) (U S G : ℕ → ℝ) (j k : ℕ) (T : List I1B1Term) (s g : ℝ) :
    ℝ :=
  (T.map fun c => h8Coef S G s g c * h8V (Z.sort (· ≤ ·)) k (U j) (c.2.2.1.map U)).sum

theorem h8_sort (hZ : ∀ z ∈ Z, 0 < z) : (0 :: Z.sort (· ≤ ·)).Pairwise (· < ·) :=
  List.pairwise_cons.2 ⟨fun r hr => hZ r ((Finset.mem_sort _).1 hr),
    ((Finset.pairwise_sort Z _).and (Finset.sort_nodup Z _)).imp fun h => lt_of_le_of_ne h.1 h.2⟩

theorem H8Letters.let (h : H8Letters Z U N) (i : ℕ) : H8Let (Z.sort (· ≤ ·)) (U i) := by
  by_cases hi : i ∈ N
  · exact .inr ((Finset.mem_sort _).2 (h.root i hi))
  · rcases eq_or_ne i 0 with rfl | h0
    · exact .inl h.zero.ge
    · exact .inl (h.pos i h0 hi).le

theorem h8_tab_sum (T : List I1B1Term) : (fun u => i1B1Sum Z U S G T u s g) =
    h8S (Z.sort (· ≤ ·)) (T.map fun c => (h8Coef S G s g c, c.2.2.1.map U)) := by
  funext u
  rw [i1B1Sum, h8S, List.map_map]
  refine congrArg _ (List.map_congr_left fun c _ => ?_)
  simp only [Function.comp_apply, h8Coef]
  ring

/-- **One row of a table.** -/
theorem h8_table_row (h : H8Letters Z U N) (ha : ia ∈ N) (hk : h8Ok N j k = true) (A : ℝ)
    (T : List I1B1Term)
    (hv : j ∈ N → j ≠ ia →
      Tendsto (fun u => i1B1Sum Z U S G T u s g) (𝓝[≠] (-U j)) (𝓝 0)) :
    HasPVFP (fun u => u * (A / (u + U j) ^ k * i1B1Sum Z U S G T u s g)) (-U ia)
      (A * h8TabV Z U S G j k T s g) := by
  have hp : H8Pole (Z.sort (· ≤ ·)) k (U j) := by
    simp only [h8Ok, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hk
    rcases hk with rfl | ⟨⟨rfl, h0⟩, hj⟩
    · exact .inl ⟨rfl, h.let j⟩
    · exact .inr ⟨rfl, h.pos j h0 hj⟩
  have e (u : ℝ) := congrFun (h8_tab_sum (Z := Z) (U := U) (S := S) (G := G) (s := s) (g := g) T) u
  have H := h8_row (h8_sort h.roots) ((Finset.mem_sort _).2 (h.root ia ha)) hp A
    (T.map fun c => (h8Coef S G s g c, c.2.2.1.map U)) (fun q hq x hx => ?_) fun h1 h2 => ?_
  · simp only [← e, List.map_map] at H
    exact H
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h.let i
  · rw [← h8_tab_sum]
    refine hv (by_contra fun hj => ?_) fun h3 => h2 (by rw [h3])
    have h4 := h.roots _ ((Finset.mem_sort _).1 h1)
    rcases eq_or_ne j 0 with rfl | h0
    · rw [h.zero] at h4; simp at h4
    · linarith [h.pos j h0 hj]

/-- **The sum of the rows** `(A, j, k, T)`. -/
theorem h8_table (h : H8Letters Z U N) (ha : ia ∈ N) (R : List (ℝ × ℕ × ℕ × List I1B1Term))
    (hk : ∀ ρ ∈ R, h8Ok N ρ.2.1 ρ.2.2.1 = true)
    (hv : ∀ ρ ∈ R, ρ.2.1 ∈ N → ρ.2.1 ≠ ia →
      Tendsto (fun u => i1B1Sum Z U S G ρ.2.2.2 u s g) (𝓝[≠] (-U ρ.2.1)) (𝓝 0)) :
    HasPVFP (fun u => u * (R.map fun ρ =>
        ρ.1 / (u + U ρ.2.1) ^ ρ.2.2.1 * i1B1Sum Z U S G ρ.2.2.2 u s g).sum) (-U ia)
      (R.map fun ρ => ρ.1 * h8TabV Z U S G ρ.2.1 ρ.2.2.1 ρ.2.2.2 s g).sum := by
  simp only [← List.sum_map_mul_left (l := R)]
  exact hasPVFP_list (h.roots _ (h.root ia ha)) R fun ρ hρ =>
    h8_table_row h ha (hk ρ hρ) ρ.1 ρ.2.2.2 (hv ρ hρ)

/-- **The vanishing at a second root** `r = -U j`: `l` are the roots below `r` of the letters that
occur, `l₂` contains the roots of those above. -/
theorem h8_table_root (h : H8Letters Z U N) {l l₂ : List ℝ}
    (hl : (0 :: (l ++ -U j :: l₂)).Pairwise (· < ·)) (hs : ∀ x ∈ l ++ -U j :: l₂, x ∈ Z)
    (T : List I1B1Term)
    (hw : ∀ c ∈ T, ∀ i ∈ c.2.2.1, H8Let (l ++ -U j :: l₂) (U i) ∧ U i ≠ U j)
    (h0 : (T.map fun c => h8Coef S G s g c * h8At 0 l (-U j) (c.2.2.1.map U)).sum = 0) :
    Tendsto (fun u => i1B1Sum Z U S G T u s g) (𝓝[≠] (-U j)) (𝓝 0) := by
  rw [h8_tab_sum]
  refine h8_root_zero (h8_sort h.roots) hl (fun x hx => (Finset.mem_sort _).2 (hs x hx)) _
    (fun q hq x hx => ?_) (by rw [List.map_map]; exact h0)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact ⟨(hw c hc i hi).1, by simpa using (hw c hc i hi).2⟩

/-! ### The two charts -/

theorem i1BUGt_ok (hs : 0 < s) (hg : 0 < g) :
    H8Letters (i1BZGt s g) (i1BUGt s g) [2, 4, 5, 8, 9] where
  zero := rfl
  pos i h0 hi := by
    match i, h0, hi with
    | 1, _, _ | 3, _, _ | 6, _, _ | 7, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ =>
      simp only [i1BUGt]; positivity
    | n + 14, _, _ => simpa only [i1BUGt] using hs
  root i hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [i1BZGt]
  roots z hz := by
    simp only [i1BZGt, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp only [i1BUGt, neg_neg] <;> positivity

theorem i1BULt_ok (hs : 0 < s) (hg : 0 < g) :
    H8Letters (i1BZLt s g) (i1BULt s g) [2, 5, 6, 8, 9, 11] where
  zero := rfl
  pos i h0 hi := by
    match i, h0, hi with
    | 1, _, _ | 3, _, _ | 4, _, _ | 7, _, _ | 10, _, _ | 12, _, _ | 13, _, _ =>
      simp only [i1BULt]; positivity
    | n + 14, _, _ => simp only [i1BULt]; positivity
  root i hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [i1BZLt]
  roots z hz := by
    simp only [i1BZLt, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [i1BULt, neg_neg] <;> positivity

end QED.ThreeLoopE

end
