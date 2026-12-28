/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineFamily
public import QED.DimReg.WeightPole

/-!
# Labels of lines whose slacks are all positive

`Strict u Hv El y` are the strict forms of the inequalities `Bounds`, for nonempty sets of lines. If
they hold for the powers of a label, divided by half of the dimension, then every row of the family
of the lines has a positive slack (`lineFamily_slack_pos`), so the integral converges. The proof
moves the point `y` a little away from a term on which the row is positive; `Bounds` still holds
there, so the row is not negative there.

The slack of the total degree need not be positive, because the Gamma factor of the integral removes
its pole. `Conv u Hv El n j c` are the inequalities for a label with the total degree less than
`(L + 1) (2 + j) + c`. The relation of the total degree raises such a label by bases, and after `c`
steps the inequalities are strict (`Conv.isBigO_normJ`).
-/

@[expose] public section

open Matrix Finset Filter Topology Asymptotics QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.LineCont.FacetPole (raise)

namespace QED.DimReg.LineCone

variable {L N : ℕ} {u : Fin N → Fin L → ℝ} {Hv El : Fin N → Prop}
  {Phi : (Fin (L + 1) → Fin N) → Prop}

/-- **The strict inequalities.** Each is witnessed by one base. -/
structure Strict (u : Fin N → Fin L → ℝ) (Hv El : Fin N → Prop) (y : Fin N → ℝ) : Prop where
  total : ∑ i, y i < L + 1
  lower : ∀ S : Finset (Fin N), S.Nonempty → ∃ b, IsBase u b ∧ (cnt b S : ℝ) < ∑ i ∈ S, y i
  upper : ∀ A E : Finset (Fin N), (∀ i ∈ A, ¬ Hv i ∧ ¬ El i) → (∀ i ∈ E, El i) →
    (A ∪ E).Nonempty → ∃ b, IsBase u b ∧ 2 * ∑ i ∈ A, y i + ∑ i ∈ E, y i < 2 * cnt b (A ∪ E)

/-- **A good row is positive at a point with the strict inequalities.** -/
theorem Strict.row_pos (hK : Kinds u Hv El Phi) (h0 : ∃ b, IsBase u b) {y : Fin N → ℝ}
    (hy : Strict u Hv El y) {r : Fin N → ℤ} {e : ℤ} (hg : Good u Phi r e) :
    0 < ∑ i, (r i : ℝ) * y i + (e : ℝ) := by
  classical
  -- a term on which the row is positive
  obtain ⟨z, hz⟩ : ∃ z : Fin N → ℝ, 1 ≤ ∑ i, (r i : ℝ) * z i + (e : ℝ) := by
    have h1 {M : ℕ} (q : Fin M → Fin N) (h : 1 ≤ ∑ k, r (q k) + e) :
        1 ≤ ∑ i, (r i : ℝ) * (cnt q {i} : ℝ) + (e : ℝ) := by
      rw [sum_mul_cnt q fun i => (r i : ℝ)]
      exact_mod_cast h
    rcases hg.pos with ⟨b, -, h⟩ | ⟨q, -, h⟩
    exacts [⟨_, h1 b h⟩, ⟨_, h1 q h⟩]
  let y' (ε : ℝ) (i : Fin N) : ℝ := (1 + ε) * y i - ε * z i
  have hcont (S : Finset (Fin N)) :
      Tendsto (fun ε => ∑ i ∈ S, y' ε i) (𝓝 0) (𝓝 (∑ i ∈ S, y i)) := by
    have : Continuous fun ε => ∑ i ∈ S, y' ε i := by simp only [y']; fun_prop
    exact this.tendsto' _ _ (by simp [y'])
  -- the inequalities still hold for small `ε`
  have hB : ∀ᶠ ε in 𝓝 (0 : ℝ), Bounds u Hv El (y' ε) := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∑ i, y' ε i < L + 1 :=
      (hcont univ).eventually_lt_const hy.total
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ S : Finset (Fin N), S.Nonempty →
        ∃ b, IsBase u b ∧ (cnt b S : ℝ) < ∑ i ∈ S, y' ε i := by
      refine eventually_all.2 fun S => ?_
      by_cases hS : S.Nonempty
      · obtain ⟨b, hb, h⟩ := hy.lower S hS
        filter_upwards [(hcont S).eventually_const_lt h] with ε hε _ using ⟨b, hb, hε⟩
      · exact .of_forall fun ε h => absurd h hS
    have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ A E : Finset (Fin N), (∀ i ∈ A, ¬ Hv i ∧ ¬ El i) →
        (∀ i ∈ E, El i) → (A ∪ E).Nonempty →
          ∃ b, IsBase u b ∧ 2 * ∑ i ∈ A, y' ε i + ∑ i ∈ E, y' ε i < 2 * cnt b (A ∪ E) := by
      refine eventually_all.2 fun A => eventually_all.2 fun E => ?_
      by_cases h : (∀ i ∈ A, ¬ Hv i ∧ ¬ El i) ∧ (∀ i ∈ E, El i) ∧ (A ∪ E).Nonempty
      · obtain ⟨b, hb, h4⟩ := hy.upper A E h.1 h.2.1 h.2.2
        filter_upwards [(((hcont A).const_mul 2).add (hcont E)).eventually_lt_const h4]
          with ε hε _ _ _ using ⟨b, hb, hε⟩
      · exact .of_forall fun ε h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
    filter_upwards [h1, h2, h3] with ε h1 h2 h3
    refine ⟨h1.le, fun S m hm => ?_, fun A E m hA hE hm => ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · obtain ⟨b, hb⟩ := h0
        have h4 := hm b hb
        have h5 : cnt b ∅ = 0 := by simp [cnt]
        rw [sum_empty]
        exact_mod_cast h4.trans h5.le
      · obtain ⟨b, hb, h4⟩ := h2 S hS
        exact (Nat.cast_le.2 (hm b hb)).trans h4.le
    · rcases (A ∪ E).eq_empty_or_nonempty with he | hne
      · rw [union_eq_empty] at he
        rw [he.1, he.2]
        simp
      · obtain ⟨b, hb, h4⟩ := h3 A E hA hE hne
        have h5 : (cnt b (A ∪ E) : ℝ) ≤ m := by exact_mod_cast hm b hb
        linarith
  obtain ⟨ε, h1, h2⟩ := ((hB.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hε : 0 < ε := h2
  -- the row at the new point
  have h3 : 0 ≤ ∑ i, (r i : ℝ) * y' ε i + (e : ℝ) := by
    rcases hK.exists_le h1 h0 fun i => (r i : ℝ) with ⟨b, hb, h⟩ | ⟨q, hq, h⟩
    · have h4 : (0 : ℝ) ≤ ∑ k, (r (b k) : ℝ) + e := by exact_mod_cast hg.base b hb
      linarith
    · have h4 : (0 : ℝ) ≤ ∑ k, (r (q k) : ℝ) + e := by exact_mod_cast hg.phi q hq
      linarith
  have h4 : ∑ i, (r i : ℝ) * y' ε i + (e : ℝ) =
      (1 + ε) * (∑ i, (r i : ℝ) * y i + (e : ℝ)) - ε * (∑ i, (r i : ℝ) * z i + (e : ℝ)) := by
    have h5 : ∑ i, (r i : ℝ) * y' ε i =
        (1 + ε) * ∑ i, (r i : ℝ) * y i - ε * ∑ i, (r i : ℝ) * z i := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [y']; ring
    rw [h5]
    ring
  have h5 : 0 < (1 + ε) * (∑ i, (r i : ℝ) * y i + (e : ℝ)) := by nlinarith
  exact pos_of_mul_pos_right h5 (by linarith)

/-- **All slacks of a label are positive** if the strict inequalities hold for its powers, divided
by half of the dimension `4 + 2 j`. -/
theorem lineFamily_slack_pos (hK : Kinds u Hv El Phi) (h0 : ∃ b, IsBase u b) (hu : ∀ i, u i ≠ 0)
    (hS : NonSplit u Hv El) {n : Fin N → ℤ} {j : ℕ}
    (h : Strict u Hv El fun i => (n i : ℝ) / (2 + j)) :
    ∀ w ∈ (lineFamily hK h0 hu hS).U, 1 ≤ FacetPole.slack4 N w n j := by
  intro w hw
  obtain ⟨r, e, -, hg, rfl⟩ := mem_allRows.1 hw
  have h1 := h.row_pos hK h0 hg
  have hj : (0 : ℝ) < 2 + j := by positivity
  have h2 : ((FacetPole.slack4 N (rowL r e) n j : ℤ) : ℝ) =
      (2 + j) * (∑ i, (r i : ℝ) * ((n i : ℝ) / (2 + j)) + (e : ℝ)) := by
    simp only [FacetPole.slack4, rowL_getD, rowL_getD_last]
    push_cast
    rw [mul_add (2 + (j : ℝ)), mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by field_simp
    · ring
  have h3 : (0 : ℝ) < (FacetPole.slack4 N (rowL r e) n j : ℤ) := h2 ▸ mul_pos hj h1
  exact_mod_cast h3

/-! ### Labels with a large total degree -/

theorem sum_cnt {M : ℕ} (b : Fin M → Fin N) (S : Finset (Fin N)) :
    ∑ i ∈ S, (cnt b {i} : ℤ) = cnt b S := by
  have h := sum_mul_cnt b fun i => if i ∈ S then (1 : ℤ) else 0
  simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at h
  rw [h, cnt_eq_sum]
  push_cast
  rfl

/-- **The inequalities for a label without a pole.** The total degree is less than
`(L + 1) (2 + j) + c`. The upper inequalities may use `c` times a number `g` by which the inequality
of the term of each base is not sharp. -/
structure Conv (u : Fin N → Fin L → ℝ) (Hv El : Fin N → Prop) (n : Fin N → ℤ) (j c : ℕ) :
    Prop where
  total : ∑ i, n i < (L + 1) * (2 + j) + c
  lower : ∀ S : Finset (Fin N), S.Nonempty →
    ∃ b, IsBase u b ∧ (2 + j) * (cnt b S : ℤ) < ∑ i ∈ S, n i
  upper : ∀ A E : Finset (Fin N), (∀ i ∈ A, ¬ Hv i ∧ ¬ El i) → (∀ i ∈ E, El i) →
    (A ∪ E).Nonempty → ∃ b, IsBase u b ∧ ∃ g : ℕ,
      (∀ b', IsBase u b' → 2 * cnt b' A + cnt b' E + g ≤ 2 * cnt b (A ∪ E)) ∧
        2 * ∑ i ∈ A, n i + ∑ i ∈ E, n i < 2 * (2 + j) * (cnt b (A ∪ E) : ℤ) + c * g

theorem Conv.strict {n : Fin N → ℤ} {j : ℕ} (h : Conv u Hv El n j 0) :
    Strict u Hv El fun i => (n i : ℝ) / (2 + j) := by
  have hj : (0 : ℝ) < 2 + j := by positivity
  have hsum (S : Finset (Fin N)) :
      ∑ i ∈ S, (n i : ℝ) / (2 + j) = ((∑ i ∈ S, n i : ℤ) : ℝ) / (2 + j) := by
    rw [← sum_div]
    push_cast
    rfl
  refine ⟨?_, fun S hS => ?_, fun A E hA hE hne => ?_⟩
  · have h1 : ((∑ i, n i : ℤ) : ℝ) < (L + 1) * (2 + j) := by
      have := h.total
      rw [Nat.cast_zero, add_zero] at this
      exact_mod_cast this
    rwa [hsum, div_lt_iff₀ hj]
  · obtain ⟨b, hb, h1⟩ := h.lower S hS
    refine ⟨b, hb, ?_⟩
    rw [hsum, lt_div_iff₀ hj, mul_comm]
    exact_mod_cast h1
  · obtain ⟨b, hb, g, -, h1⟩ := h.upper A E hA hE hne
    refine ⟨b, hb, ?_⟩
    rw [Nat.cast_zero, zero_mul, add_zero] at h1
    have h2 : (2 : ℝ) * ((∑ i ∈ A, n i : ℤ) : ℝ) + ((∑ i ∈ E, n i : ℤ) : ℝ) <
        2 * (2 + j) * (cnt b (A ∪ E) : ℝ) := by exact_mod_cast h1
    rw [hsum, hsum, ← mul_div_assoc, ← add_div, div_lt_iff₀ hj]
    linarith

/-- The inequalities after a raise by a base. -/
theorem Conv.raise {n : Fin N → ℤ} {j c : ℕ} (h : Conv u Hv El n j (c + 1)) {b : Fin L → Fin N}
    (hb : IsBase u b) : Conv u Hv El (raise n (expL b)) (j + 1) c := by
  have hsum (S : Finset (Fin N)) :
      ∑ i ∈ S, FacetPole.raise n (expL b) i = ∑ i ∈ S, n i + cnt b S := by
    simp only [FacetPole.raise, expL_getD]
    rw [sum_add_distrib, sum_cnt]
  refine ⟨?_, fun S hS => ?_, fun A E hA hE hne => ?_⟩
  · have h1 := h.total
    have h2 : cnt b univ = L := by simp [cnt]
    rw [hsum, h2]
    push_cast at h1 ⊢
    linarith
  · -- take a base with the least number of lines in `S`
    obtain ⟨b₀, hb₀, h1⟩ := h.lower S hS
    obtain ⟨b₁, hb₁, hmin⟩ := (Set.toFinite {b | IsBase u b}).exists_minimalFor
      (fun b => cnt b S) _ ⟨b, hb⟩
    have h2 (b' : Fin L → Fin N) (h : IsBase u b') : cnt b₁ S ≤ cnt b' S :=
      (le_total _ _).elim id fun h' => hmin h h'
    refine ⟨b₁, hb₁, ?_⟩
    have h3 : (cnt b₁ S : ℤ) ≤ cnt b₀ S := by exact_mod_cast h2 b₀ hb₀
    have h4 : (cnt b₁ S : ℤ) ≤ cnt b S := by exact_mod_cast h2 b hb
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ 2 + j by positivity)
    rw [hsum]
    push_cast
    linarith
  · obtain ⟨b₀, hb₀, g, h1, h2⟩ := h.upper A E hA hE hne
    refine ⟨b₀, hb₀, g, h1, ?_⟩
    have h3 : (2 : ℤ) * cnt b A + cnt b E + g ≤ 2 * cnt b₀ (A ∪ E) := by exact_mod_cast h1 b hb
    rw [hsum, hsum]
    push_cast at h2 ⊢
    linarith

/-- **The integrals at these labels are bounded** near `d = 4`, uniformly in the coefficients. -/
theorem Conv.isBigO_normJ {X : Type*} {l : Filter X} {hK : Kinds u Hv El Phi}
    {h0 : ∃ b, IsBase u b} {hu : ∀ i, u i ≠ 0} {hS : NonSplit u Hv El}
    (A : WeightFamily.Params (lineFamily hK h0 hu hS) l) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i)
    {j c : ℕ} (h : Conv u Hv El n j c) : A.normJ n j =O[l] fun _ => (1 : ℂ) := by
  induction c generalizing n j with
  | zero => exact A.isBigO_normJ_base hn (lineFamily_slack_pos hK h0 hu hS h.strict)
  | succ c ih =>
    have hrow : rowL (fun _ => -1) (L + 1) ∈ (lineFamily hK h0 hu hS).U := mem_allRows.2 ⟨_, _,
      ⟨fun i => by norm_num, by omega, by omega⟩, good_total h0, rfl⟩
    have hdeg : FacetFamily.isDeg N (lineFamily hK h0 hu hS).Lp
        (rowL (fun _ : Fin N => -1) (L + 1)) = true := by
      simp only [FacetFamily.isDeg, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        rowL_getD, rowL_getD_last]
      exact ⟨fun _ _ => trivial, by simp [lineFamily]⟩
    obtain ⟨T, hT, hr⟩ := A.normJ_relation hrow hn j
    simp only [hdeg, ite_true, one_mul] at hr
    suffices hsum : (fun x => (T.map fun t => (rowNat N (rowL (fun _ => -1) (L + 1)) t.1 : ℂ) *
        t.2 x * A.normJ (FacetPole.raise n t.1) (j + 1) x).sum) =O[l] fun _ => (1 : ℂ) from
      hsum.congr' (hr.mono fun _ h => h.symm) EventuallyEq.rfl
    refine FacetPole.isBigO_list_sum T fun t ht => ?_
    obtain ⟨ha, hb⟩ := hT t ht
    obtain ⟨t', ht', h1⟩ := List.mem_map.1 ha
    obtain ⟨⟨b, hb', h2⟩ | ⟨q, -, h2⟩, -⟩ := mem_allG.1 ht'
    · rw [← h1, ← h2]
      have hK' := ih (n := FacetPole.raise n (expL b)) (j := j + 1) (fun i => by
        have := hn i
        simp only [FacetPole.raise]
        omega) (h.raise hb')
      simpa only [one_mul] using (hb.const_mul_left _).mul hK'
    · have h3 : rowNat N (rowL (fun _ : Fin N => -1) (L + 1)) t.1 = 0 := by
        rw [← h1, ← h2, rowNat_expL]
        simp
      simp only [h3, Int.cast_zero, zero_mul]
      exact isBigO_zero _ l

end QED.DimReg.LineCone

end
