/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetBound
public import QED.DimReg.LineRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Orders of poles from the rank of the rows that vanish

The facet relations are used in this order: first the rows with a negative slack at `d = 4` and the
free rows, which cost nothing, and then the rows with the slack `0`. A division by a slack that
vanishes at `d = 4` costs one power of `d - 4`, and it makes the span of the rows with the slack
`0` smaller, because the slacks do not decrease. So the order of the pole is at most the rank of
these rows, and no table is needed.

* `isBigO_of_rank`: the general statement;
* `Params.isBigO_normJ_of_rank`: the integrals of a facet family, uniformly in the coefficients;
* `JetParams.isBigO_jetJ_of_bound`: the same bound for the integrals with numerators.
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.DimReg.LineCone (rowV)

namespace QED.DimReg.LineCont.FacetPole

variable {N : ℕ}

/-- The rows with the slack `0` at `d = 4`, as vectors. -/
def zeroRows (U : List (List ℤ)) (n : Fin N → ℤ) (j : ℕ) : Set ((Fin N → ℝ) × ℝ) :=
  rowV N '' {u | u ∈ U ∧ slack4 N u n j = 0}

/-- The value of a row at an exponent, as a linear form of the row. -/
noncomputable def expForm (N : ℕ) (a : List ℕ) : ((Fin N → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin N, v.1 i * (a.getD i 0 : ℝ) + v.2
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, RingHom.id_apply, mul_add]

theorem expForm_rowV (u : List ℤ) (a : List ℕ) : expForm N a (rowV N u) = rowNat N u a := by
  simp [expForm, rowV, rowNat]

/-- **A raise by an exponent on which a row with the slack `0` is positive makes the rank
smaller.** No slack is negative. -/
theorem finrank_zeroRows_lt {U : List (List ℤ)} {a : List ℕ} (ha : ∀ u ∈ U, 0 ≤ rowNat N u a)
    {n : Fin N → ℤ} {j : ℕ} (h0 : ∀ u ∈ U, 0 ≤ slack4 N u n j) {u : List ℤ} (hu : u ∈ U)
    (hs : slack4 N u n j = 0) (h1 : 1 ≤ rowNat N u a) :
    Module.finrank ℝ (Submodule.span ℝ (zeroRows U (raise n a) (j + 1))) <
      Module.finrank ℝ (Submodule.span ℝ (zeroRows U n j)) := by
  have h2 (w) (hw : w ∈ U) (h : slack4 N w (raise n a) (j + 1) = 0) :
      slack4 N w n j = 0 ∧ rowNat N w a = 0 := by
    rw [slack4_raise] at h
    have h3 := h0 w hw
    have h4 := ha w hw
    omega
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (Submodule.span_mono ?_) fun h => ?_)
  · rintro _ ⟨w, ⟨hw, h⟩, rfl⟩
    exact ⟨w, ⟨hw, (h2 w hw h).1⟩, rfl⟩
  · have h3 : Submodule.span ℝ (zeroRows U (raise n a) (j + 1)) ≤ (expForm N a).ker := by
      rw [Submodule.span_le]
      rintro _ ⟨w, ⟨hw, h⟩, rfl⟩
      change expForm N a (rowV N w) = 0
      rw [expForm_rowV, (h2 w hw h).2, Int.cast_zero]
    have h4 : rowV N u ∈ Submodule.span ℝ (zeroRows U n j) :=
      Submodule.subset_span ⟨u, ⟨hu, hs⟩, rfl⟩
    rw [← h] at h4
    have h5 : expForm N a (rowV N u) = 0 := h3 h4
    rw [expForm_rowV] at h5
    have h6 : rowNat N u a = 0 := by exact_mod_cast h5
    omega

section Recursion

variable {X : Type*} {L : Filter X} {y : X → ℂ} {U : List (List ℤ)} {D : List ℤ → Bool}
  {A : List (List ℕ)} {K : (Fin N → ℤ) → ℕ → X → ℂ}

/-- One use of the relation of the row `u`. -/
theorem isBigO_step (hL : Tendsto y L (𝓝 4)) (hne : ∀ᶠ d in L, y d ≠ 4)
    (hUA : ∀ u ∈ U, ∀ a ∈ A, 0 ≤ rowNat N u a)
    (hrel : ∀ u ∈ U, ∀ n j, (∀ i, 1 ≤ n i) → ∃ T : List (List ℕ × (X → ℂ)),
      (∀ t ∈ T, t.1 ∈ A ∧ t.2 =O[L] fun _ => (1 : ℂ)) ∧
      ∀ᶠ d in L, (if D u then 1 else
          (slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((y d - 4) / 2)) * K n j d =
        (T.map fun t => (rowNat N u t.1 : ℂ) * t.2 d * K (raise n t.1) (j + 1) d).sum)
    {u : List ℤ} (hu : u ∈ U) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {j q : ℕ}
    (hc : slack4 N u n j ≠ 0 ∨ u.getD N 0 ≠ 0)
    (h : ∀ a ∈ A, 1 ≤ rowNat N u a →
      K (raise n a) (j + 1) =O[L] fun d => ((y d - 4)⁻¹) ^ q) :
    K n j =O[L] fun d => ((y d - 4)⁻¹) ^ (q + cost (D u) (slack4 N u n j)) := by
  obtain ⟨T, hT, hr⟩ := hrel u hu n j hn
  have hsum : (fun d => (T.map fun t => (rowNat N u t.1 : ℂ) * t.2 d *
      K (raise n t.1) (j + 1) d).sum) =O[L] fun d => ((y d - 4)⁻¹) ^ q := by
    refine isBigO_list_sum T fun t ht => ?_
    obtain ⟨ha, hb⟩ := hT t ht
    by_cases hz : rowNat N u t.1 = 0
    · simp only [hz, Int.cast_zero, zero_mul]
      exact isBigO_zero _ L
    have h2 := hUA u hu _ ha
    have h3 := (hb.const_mul_left (rowNat N u t.1 : ℂ)).mul (h _ ha (by omega))
    simpa only [one_mul] using h3
  cases hD : D u with
  | true =>
    simp only [hD, ite_true, one_mul] at hr
    simp only [cost, Bool.true_eq_false, false_and, ite_false, add_zero]
    exact hsum.congr' (hr.mono fun _ h => h.symm) EventuallyEq.rfl
  | false =>
    simp only [hD, Bool.false_eq_true, ite_false] at hr
    exact isBigO_of_slack hL hne hc (by simp [cost]) hr hsum

/-- If no slack is negative and the slacks of the free rows are positive, then the order of the
pole is at most the rank of the rows with the slack `0`. -/
theorem isBigO_of_nonneg (hL : Tendsto y L (𝓝 4)) (hne : ∀ᶠ d in L, y d ≠ 4)
    (hUA : ∀ u ∈ U, ∀ a ∈ A, 0 ≤ rowNat N u a)
    (hbase : ∀ n j, (∀ i, 1 ≤ n i) → (∀ u ∈ U, 1 ≤ slack4 N u n j) →
      K n j =O[L] fun _ => (1 : ℂ))
    (hrel : ∀ u ∈ U, ∀ n j, (∀ i, 1 ≤ n i) → ∃ T : List (List ℕ × (X → ℂ)),
      (∀ t ∈ T, t.1 ∈ A ∧ t.2 =O[L] fun _ => (1 : ℂ)) ∧
      ∀ᶠ d in L, (if D u then 1 else
          (slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((y d - 4) / 2)) * K n j d =
        (T.map fun t => (rowNat N u t.1 : ℂ) * t.2 d * K (raise n t.1) (j + 1) d).sum)
    (hc : ∀ u ∈ U, ∀ (n : Fin N → ℤ) (j : ℕ), (∀ i, 1 ≤ n i) → slack4 N u n j = 0 →
      u.getD N 0 ≠ 0)
    {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {j : ℕ} (h0 : ∀ u ∈ U, 0 ≤ slack4 N u n j)
    (h1 : ∀ u ∈ U, D u = true → 1 ≤ slack4 N u n j) :
    K n j =O[L] fun d =>
      ((y d - 4)⁻¹) ^ Module.finrank ℝ (Submodule.span ℝ (zeroRows U n j)) := by
  induction hm : defect U n j using Nat.strong_induction_on generalizing n j with
  | _ m ih =>
  by_cases hall : ∀ u ∈ U, slack4 N u n j ≠ 0
  · refine IsBigO.trans ?_ (isBigO_mono hL hne (Nat.zero_le _))
    simpa using hbase n j hn fun u hu => by
      have := h0 u hu
      have := hall u hu
      omega
  push Not at hall
  obtain ⟨u, hu, hs⟩ := hall
  have hD : D u = false := by
    by_contra h
    have := h1 u hu (by simpa using h)
    omega
  have hN := hc u hu n j hn hs
  have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (zeroRows U n j)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨rowV N u, Submodule.subset_span ⟨u, ⟨hu, hs⟩, rfl⟩⟩, fun h => hN ?_⟩
    have h2 : (u.getD N 0 : ℝ) = 0 := congrArg Prod.snd (congrArg Subtype.val h)
    exact_mod_cast h2
  have h2 := isBigO_step hL hne hUA hrel hu hn (.inr hN)
    (q := Module.finrank ℝ (Submodule.span ℝ (zeroRows U n j)) - 1) fun a ha h2 => by
      have h3 := finrank_zeroRows_lt (fun w hw => hUA w hw a ha) h0 hu hs h2
      refine (ih _ (hm ▸ defect_lt (fun w hw => hUA w hw a ha) hu hs.le h2) (fun i => ?_)
        (fun w hw => ?_) (fun w hw hDw => ?_) rfl).trans (isBigO_mono hL hne (by omega))
      · have := hn i
        simp only [raise]
        omega
      · have := h0 w hw
        have := hUA w hw a ha
        rw [slack4_raise]
        omega
      · have := h1 w hw hDw
        have := hUA w hw a ha
        rw [slack4_raise]
        omega
  refine h2.trans (isBigO_mono hL hne ?_)
  simp only [cost, hD, hs, and_self, ite_true]
  omega

/-- **The bound for the poles from the rank.** The hypotheses `hbase` and `hrel` are those of
`isBigO_of_table`. If at each positive label without negative slacks, and with positive slacks of
the free rows, the rows with the slack `0` have at most the rank `p`, then `K n j` is
`O((d - 4) ^ (-p))` for every positive label `n`. -/
theorem isBigO_of_rank (hL : Tendsto y L (𝓝 4)) (hne : ∀ᶠ d in L, y d ≠ 4)
    (hUA : ∀ u ∈ U, ∀ a ∈ A, 0 ≤ rowNat N u a)
    (hbase : ∀ n j, (∀ i, 1 ≤ n i) → (∀ u ∈ U, 1 ≤ slack4 N u n j) →
      K n j =O[L] fun _ => (1 : ℂ))
    (hrel : ∀ u ∈ U, ∀ n j, (∀ i, 1 ≤ n i) → ∃ T : List (List ℕ × (X → ℂ)),
      (∀ t ∈ T, t.1 ∈ A ∧ t.2 =O[L] fun _ => (1 : ℂ)) ∧
      ∀ᶠ d in L, (if D u then 1 else
          (slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((y d - 4) / 2)) * K n j d =
        (T.map fun t => (rowNat N u t.1 : ℂ) * t.2 d * K (raise n t.1) (j + 1) d).sum)
    (hc : ∀ u ∈ U, ∀ (n : Fin N → ℤ) (j : ℕ), (∀ i, 1 ≤ n i) → slack4 N u n j = 0 →
      u.getD N 0 ≠ 0) {p : ℕ}
    (hrank : ∀ (n : Fin N → ℤ) (j : ℕ), (∀ i, 1 ≤ n i) → (∀ u ∈ U, 0 ≤ slack4 N u n j) →
      (∀ u ∈ U, D u = true → 1 ≤ slack4 N u n j) →
        Module.finrank ℝ (Submodule.span ℝ (zeroRows U n j)) ≤ p)
    {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) (j : ℕ) :
    K n j =O[L] fun d => ((y d - 4)⁻¹) ^ p := by
  induction hm : defect U n j using Nat.strong_induction_on generalizing n j with
  | _ m ih =>
  by_cases h : ∃ u ∈ U, slack4 N u n j < 0 ∨ D u = true ∧ slack4 N u n j ≤ 0
  · obtain ⟨u, hu, h⟩ := h
    have h2 := isBigO_step hL hne hUA hrel hu hn (j := j) (q := p)
      (by
        rcases h with h | ⟨-, h⟩
        · exact .inl h.ne
        · rcases h.eq_or_lt with h | h
          · exact .inr (hc u hu n j hn h)
          · exact .inl h.ne)
      fun a ha h2 => ih _ (hm ▸ defect_lt (fun w hw => hUA w hw a ha) hu
        (h.elim le_of_lt fun h => h.2) h2) (fun i => by
          have := hn i
          simp only [raise]
          omega) _ rfl
    have h3 : cost (D u) (slack4 N u n j) = 0 := by
      rw [cost, ite_eq_right_iff]
      rintro ⟨h3, h4⟩
      rcases h with h | ⟨h, -⟩
      · omega
      · rw [h3] at h
        exact absurd h Bool.false_ne_true
    rwa [h3, add_zero] at h2
  · push Not at h
    have h0 (u) (hu : u ∈ U) : 0 ≤ slack4 N u n j := (h u hu).1
    have h1 (u) (hu : u ∈ U) (hD : D u = true) : 1 ≤ slack4 N u n j := (h u hu).2 hD
    exact (isBigO_of_nonneg hL hne hUA hbase hrel hc hn h0 h1).trans
      (isBigO_mono hL hne (hrank n j hn h0 h1))

end Recursion

end QED.DimReg.LineCont.FacetPole

namespace QED.DimReg.LineCont.WeightFamily

open QED.DimReg.LineCont.FacetPole

variable {N : ℕ} {F : FacetFamily N} {X : Type*} {L : Filter X}

/-- A row that does not contain the dimension has a positive slack at each positive label. -/
theorem slack4_ne_zero {u : List ℤ} (hu : u ∈ F.U) {n : Fin N → ℤ} {j : ℕ} (hn : ∀ i, 1 ≤ n i)
    (h : slack4 N u n j = 0) : u.getD N 0 ≠ 0 := fun h0 => by
  obtain ⟨h1, i, hi⟩ := F.zero_row u hu h0
  rw [slack4, h0, zero_mul, add_zero] at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (h1 i) (zero_le_one.trans (hn i))).1 h i (Finset.mem_univ i)
  have h3 := hn i
  rcases mul_eq_zero.1 h2 with h4 | h4 <;> omega

/-- **The order of the poles of a family from the rank of its rows**, uniformly in the
coefficients. -/
theorem Params.isBigO_normJ_of_rank (A : Params F L) {p : ℕ}
    (hrank : ∀ (n : Fin N → ℤ) (j : ℕ), (∀ i, 1 ≤ n i) → (∀ u ∈ F.U, 0 ≤ slack4 N u n j) →
      (∀ u ∈ F.U, FacetFamily.isDeg N F.Lp u = true → 1 ≤ slack4 N u n j) →
        Module.finrank ℝ (Submodule.span ℝ (zeroRows F.U n j)) ≤ p)
    {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) (j : ℕ) :
    A.normJ n j =O[L] fun x => ((A.y x - 4)⁻¹) ^ p := by
  refine isBigO_of_rank (D := FacetFamily.isDeg N F.Lp) (A := F.G.map Prod.fst) A.tendsto ?_ ?_
    (fun n j hn => A.isBigO_normJ_base hn) (fun u hu n j hn => A.normJ_relation hu hn j)
    (fun u hu n j hn h => slack4_ne_zero hu hn h) hrank hn j
  · filter_upwards [A.irr] with x hx h4
    exact hx 4 (by simpa using h4)
  · intro u hu a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact F.valid u hu t ht

end QED.DimReg.LineCont.WeightFamily

namespace QED.DimReg.LineCont.JetBound

open MvPolynomial QED.DimReg.F3cJet QED.DimReg.LineCont.FacetPole
open WeightFamily (Params)
open QED.DimReg.TwoLoopSESector (poch)

variable {N K : ℕ} {F : FacetFamily N} {X : Type*} {L : Filter X} {A : Params F L}

/-- **The bound for the integrals with numerators**: if the integrals at all positive labels and
all dimensions `y + 2 j` are `O((y - 4) ^ (-p))`, then so is the integral at each label that is
positive on the face. -/
theorem JetParams.isBigO_jetJ_of_bound (J : JetParams A K) {p : ℕ}
    (hb : ∀ (m : Fin N → ℤ) (j : ℕ), (∀ i, 1 ≤ m i) →
      A.normJ m j =O[L] fun x => ((A.y x - 4)⁻¹) ^ p)
    {n : Fin K → ℤ} (hn : ∀ i, 1 ≤ n (J.g i)) :
    J.jetJ n =O[L] fun x => ((A.y x - 4)⁻¹) ^ p := by
  classical
  obtain ⟨T, hT⟩ : FinExps J.P := by
    refine ⟨(J.E.map fun e => Finsupp.equivFunOnFinite.symm (exF K e)).toFinset, fun x β hβ => ?_⟩
    obtain ⟨e, he, h1⟩ := J.exps x β hβ
    refine List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, ?_⟩)
    rw [h1]
    exact Finsupp.equivFunOnFinite.symm_apply_apply β
  obtain ⟨S, hS⟩ := fin_jetPow ⟨T, hT⟩ (negPart n)
  let φ (α : Option (Fin K) →₀ ℕ) (x : X) : ℂ :=
    if ∀ b ∉ Set.range J.g, α (some b) = 0 then
      (-1) ^ α none * poch (F.Lp * A.y x / 2 - ∑ b, (n b : ℂ))
          (F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b)) *
        (∏ i, poch (n (J.g i) : ℂ) (α (some (J.g i)))) *
        valJ A (fun i => n (J.g i) + (α (some (J.g i)) : ℤ)) (α none) x else 0
  have hsum : ∀ x, J.jetJ n x = (-1) ^ (∑ b, negPart n b) *
      ∑ α ∈ S, (jetPow (J.P x) (negPart n) 1).coeff α * φ α x := fun x => by
    rw [jetJ, jetLin_apply]
    refine congrArg _ (Finset.sum_subset (hS x) fun α _ hα => ?_)
    rw [notMem_support_iff.1 hα, zero_mul]
  rw [funext hsum]
  refine IsBigO.const_mul_left (IsBigO.fun_sum fun α _ => ?_) _
  by_cases hα : ∀ b ∉ Set.range J.g, α (some b) = 0
  swap
  · simpa only [φ, hα, ite_false, mul_zero] using isBigO_zero _ L
  have hJ := hb (fun i => n (J.g i) + (α (some (J.g i)) : ℤ)) (α none)
    fun i => by have := hn i; omega
  have hpoch : (fun x => poch (F.Lp * A.y x / 2 - ∑ b, (n b : ℂ))
      (F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b))) =O[L] fun _ => (1 : ℂ) :=
    A.isBigO_one_of_continuous (f := fun d => poch (F.Lp * d / 2 - ∑ b, (n b : ℂ))
      (F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b))) (by unfold poch; fun_prop)
  have hG : (fun x => Complex.Gamma ((A.y x + 2 * (α none : ℕ)) / 2)) =O[L] fun _ => (1 : ℂ) := by
    refine A.isBigO_one_of_continuous (f := fun d => Complex.Gamma ((d + 2 * (α none : ℕ)) / 2)) ?_
    refine ContinuousAt.comp_of_eq (y := ((2 + α none : ℕ) : ℂ))
      (Complex.differentiableAt_Gamma _ fun m => ?_).continuousAt (by fun_prop)
      (by push_cast; ring)
    exact_mod_cast (show ((2 + α none : ℕ) : ℤ) ≠ -m by omega)
  have key := (((bdd_jetPow J.bdd (negPart n) α).mul hpoch).mul hG).mul hJ
  simp only [one_mul] at key
  refine (key.const_mul_left ((-1) ^ α none * (∏ i, poch (n (J.g i) : ℂ) (α (some (J.g i)))) *
    ∏ i, (Complex.Gamma ((n (J.g i) + (α (some (J.g i)) : ℤ) : ℤ) : ℂ))⁻¹)).congr_left fun x => ?_
  simp only [φ]
  rw [ite_eq_left hα, valJ]
  push_cast
  ring

end QED.DimReg.LineCont.JetBound

end
