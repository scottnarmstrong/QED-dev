/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussLines
public import QED.DimReg.GaussPower
import Mathlib.Tactic.Linarith

/-!
# Decay by a power of the mass for a set of lines

For the family of a set of lines the condition `RowsPos` follows from strict inequalities for the
sums of the powers over sets of lines:

* the sum over a nonempty set `S` is greater than `D = d / 2` times the least number of lines of
  `S` in a base (no divergence for large momenta);
* twice the sum over photons `A` plus the sum over electrons `E` is less than `2 D` times the
  greatest number of lines of `A ∪ E` in a base (no divergence for small momenta).

These conditions are sufficient. The second one is not necessary for all sets: for an electron
alone it excludes powers for which the integral converges.

* `StrictBounds`: these inequalities; `StrictBounds.of_bases`: one base for each set is enough;
* `StrictBounds.exists_rowsPos`: they give positive rows after some raisings;
* `exists_decayOn_of_lines`, `exists_val_le_of_lines`: **the values decay like `t ^ (-θ)`**,
  uniformly for `d` near `d₀`.
-/

@[expose] public section

open Matrix Finset QED.DimReg.Sector QED.DimReg.LineCont Filter Topology

namespace QED.DimReg.LineCone

variable {L N : ℕ} {u : Fin N → Fin L → ℝ} {Hv El : Fin N → Prop}
  {Phi : (Fin (L + 1) → Fin N) → Prop} {ν : Fin N → ℝ} {D : ℝ}

/-- **Sufficient conditions of convergence** for the powers `ν` and the half dimension `D`. -/
structure StrictBounds (u : Fin N → Fin L → ℝ) (Hv El : Fin N → Prop) (ν : Fin N → ℝ) (D : ℝ) :
    Prop where
  lower : ∀ (S : Finset (Fin N)) (m : ℕ), S.Nonempty → (∀ b, IsBase u b → m ≤ cnt b S) →
    m * D < ∑ i ∈ S, ν i
  upper : ∀ (A E : Finset (Fin N)) (m : ℕ), (A ∪ E).Nonempty → (∀ i ∈ A, ¬ Hv i ∧ ¬ El i) →
    (∀ i ∈ E, El i) → (∀ b, IsBase u b → cnt b (A ∪ E) ≤ m) →
      2 * ∑ i ∈ A, ν i + ∑ i ∈ E, ν i < 2 * m * D

/-- One base for each set is enough. -/
theorem StrictBounds.of_bases (hD : 0 ≤ D)
    (h1 : ∀ S : Finset (Fin N), S.Nonempty → ∃ b, IsBase u b ∧ cnt b S * D < ∑ i ∈ S, ν i)
    (h2 : ∀ A E : Finset (Fin N), (A ∪ E).Nonempty → (∀ i ∈ A, ¬ Hv i ∧ ¬ El i) →
      (∀ i ∈ E, El i) → ∃ b, IsBase u b ∧
        2 * ∑ i ∈ A, ν i + ∑ i ∈ E, ν i < 2 * cnt b (A ∪ E) * D) :
    StrictBounds u Hv El ν D where
  lower S m hS hm := by
    obtain ⟨b, hb, h⟩ := h1 S hS
    have h3 : (m : ℝ) ≤ cnt b S := by exact_mod_cast hm b hb
    exact (mul_le_mul_of_nonneg_right h3 hD).trans_lt h
  upper A E m hne hA hE hm := by
    obtain ⟨b, hb, h⟩ := h2 A E hne hA hE
    have h3 : (cnt b (A ∪ E) : ℝ) ≤ m := by exact_mod_cast hm b hb
    exact h.trans_le (by gcongr)

theorem sum_expL_mem (q : Fin L → Fin N) (S : Finset (Fin N)) :
    ∑ i ∈ S, ((expL q).getD i 0 : ℝ) = cnt q S := by
  have h := sum_mul_cnt q fun i => if i ∈ S then (1 : ℝ) else 0
  simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at h
  simp only [expL_getD]
  rw [h, cnt_eq_sum]
  push_cast
  rfl

/-- The conditions are kept by a raising. -/
theorem StrictBounds.raise (h : StrictBounds u Hv El ν D) {b : Fin L → Fin N} (hb : IsBase u b) :
    StrictBounds u Hv El (fun i => ν i + ((expL b).getD i 0 : ℝ)) (D + 1) where
  lower S m hS hm := by
    have h1 : (m : ℝ) ≤ cnt b S := by exact_mod_cast hm b hb
    rw [sum_add_distrib, sum_expL_mem]
    linarith [h.lower S m hS hm]
  upper A E m hne hA hE hm := by
    have hd : Disjoint A E := disjoint_left.2 fun i h1 h2 => (hA i h1).2 (hE i h2)
    have h1 : (cnt b A : ℝ) + cnt b E ≤ m := by
      have := hm b hb
      rw [cnt_union b hd] at this
      exact_mod_cast this
    have h2 : (0 : ℝ) ≤ cnt b E := Nat.cast_nonneg _
    rw [sum_add_distrib, sum_add_distrib, sum_expL_mem, sum_expL_mem]
    linarith [h.upper A E m hne hA hE hm]

/-- **The conditions are open** in the powers and the dimension. -/
theorem StrictBounds.eventually (h : StrictBounds u Hv El ν D) (hD : 0 < D) :
    ∀ᶠ p : (Fin N → ℝ) × ℝ in 𝓝 (ν, D), StrictBounds u Hv El p.1 p.2 := by
  have h1 : ∀ᶠ p : (Fin N → ℝ) × ℝ in 𝓝 (ν, D), ∀ (S : Finset (Fin N)) (m : Fin (L + 1)),
      S.Nonempty → (∀ b, IsBase u b → (m : ℕ) ≤ cnt b S) → (m : ℕ) * p.2 < ∑ i ∈ S, p.1 i := by
    refine eventually_all.2 fun S => eventually_all.2 fun m => ?_
    by_cases hc : S.Nonempty ∧ ∀ b, IsBase u b → (m : ℕ) ≤ cnt b S
    · filter_upwards [ContinuousAt.eventually_lt (f := fun p : (Fin N → ℝ) × ℝ => (m : ℕ) * p.2)
        (g := fun p => ∑ i ∈ S, p.1 i) (by fun_prop) (by fun_prop) (h.lower S m hc.1 hc.2)]
        with p hp _ _ using hp
    · exact .of_forall fun p h1 h2 => absurd ⟨h1, h2⟩ hc
  have h2 : ∀ᶠ p : (Fin N → ℝ) × ℝ in 𝓝 (ν, D), ∀ (A E : Finset (Fin N)) (m : Fin (L + 1)),
      (A ∪ E).Nonempty → (∀ i ∈ A, ¬ Hv i ∧ ¬ El i) → (∀ i ∈ E, El i) →
        (∀ b, IsBase u b → cnt b (A ∪ E) ≤ (m : ℕ)) →
          2 * ∑ i ∈ A, p.1 i + ∑ i ∈ E, p.1 i < 2 * (m : ℕ) * p.2 := by
    refine eventually_all.2 fun A => eventually_all.2 fun E => eventually_all.2 fun m => ?_
    by_cases hc : (A ∪ E).Nonempty ∧ (∀ i ∈ A, ¬ Hv i ∧ ¬ El i) ∧ (∀ i ∈ E, El i) ∧
        ∀ b, IsBase u b → cnt b (A ∪ E) ≤ (m : ℕ)
    · filter_upwards [ContinuousAt.eventually_lt
        (f := fun p : (Fin N → ℝ) × ℝ => 2 * ∑ i ∈ A, p.1 i + ∑ i ∈ E, p.1 i)
        (g := fun p => 2 * (m : ℕ) * p.2) (by fun_prop) (by fun_prop)
        (h.upper A E m hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)] with p hp _ _ _ _ using hp
    · exact .of_forall fun p h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc
  by_cases h0 : ∃ b, IsBase u b
  · obtain ⟨b₀, hb₀⟩ := h0
    filter_upwards [h1, h2, (continuous_snd.tendsto (ν, D)).eventually (lt_mem_nhds hD)]
      with p h3 h4 h5
    refine ⟨fun S m hS hm => ?_, fun A E m hne hA hE hm => ?_⟩
    · exact h3 S ⟨m, by have := (hm b₀ hb₀).trans (cnt_le_card b₀ S); omega⟩ hS hm
    · refine (h4 A E ⟨min m L, by omega⟩ hne hA hE fun b hb =>
        le_min (hm b hb) (cnt_le_card b _)).trans_le ?_
      have h6 : ((min m L : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left m L
      have h7 : 0 ≤ p.2 := le_of_lt h5
      gcongr
  · -- without a base the conditions cannot hold for all `m`, if there is a line
    rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨i⟩⟩
    · refine .of_forall fun p => ⟨fun S m hS _ => ?_, fun A E m hne _ _ _ => ?_⟩
      · exact absurd hS.choose_spec (hN.elim hS.choose)
      · exact absurd hne.choose_spec (hN.elim hne.choose)
    · exfalso
      obtain ⟨m, hm⟩ := exists_nat_gt ((∑ i ∈ {i}, ν i) / D)
      rw [div_lt_iff₀ hD] at hm
      exact (h.lower {i} m (singleton_nonempty i) fun b hb => absurd ⟨b, hb⟩ h0).not_gt hm

/-- A valid row is positive, if the strict conditions and that on the sum of all powers hold. -/
theorem StrictBounds.row_pos (hK : Kinds u Hv El Phi) (h0 : ∃ b, IsBase u b) (hD : 0 < D)
    (h : StrictBounds u Hv El ν D) (ht : ∑ i, ν i < (L + 1) * D) {r : Fin N → ℤ} {e : ℤ}
    (hg : Good u Phi r e) : 0 < ∑ i, (r i : ℝ) * ν i + (e : ℝ) * D := by
  -- valid rows are not negative at each point that satisfies the conditions
  have key (y : Fin N → ℝ) (hy : StrictBounds u Hv El y D) (hy' : ∑ i, y i < (L + 1) * D) :
      0 ≤ ∑ i, (r i : ℝ) * y i + (e : ℝ) * D := by
    have hB : Bounds u Hv El fun i => y i / D := by
      refine ⟨?_, fun S m hm => ?_, fun A E m hA hE hm => ?_⟩
      · rw [← sum_div, div_le_iff₀ hD]
        exact hy'.le
      · rcases S.eq_empty_or_nonempty with rfl | hS
        · obtain ⟨b, hb⟩ := h0
          have h1 := hm b hb
          have h2 : cnt b ∅ = 0 := by simp [cnt]
          rw [sum_empty]
          exact_mod_cast h1.trans h2.le
        · rw [← sum_div, le_div_iff₀ hD]
          exact (hy.lower S m hS hm).le
      · rcases (A ∪ E).eq_empty_or_nonempty with he | hne
        · rw [union_eq_empty] at he
          rw [he.1, he.2]
          simp
        · rw [← sum_div, ← sum_div, ← mul_div_assoc, ← add_div, div_le_iff₀ hD]
          exact (hy.upper A E m hne hA hE hm).le
    have h3 : 0 ≤ ∑ i, (r i : ℝ) * (y i / D) + e := by
      rcases hK.exists_le hB h0 fun i => (r i : ℝ) with ⟨b, hb, h1⟩ | ⟨q, hq, h1⟩
      · have h2 : (0 : ℝ) ≤ ∑ k, (r (b k) : ℝ) + e := by exact_mod_cast hg.base b hb
        linarith
      · have h2 : (0 : ℝ) ≤ ∑ k, (r (q k) : ℝ) + e := by exact_mod_cast hg.phi q hq
        linarith
    have h4 := mul_nonneg h3 hD.le
    rw [add_mul, sum_mul] at h4
    refine h4.trans_eq ?_
    congr 1
    exact sum_congr rfl fun i _ => by field_simp
  by_cases hr : ∀ i, r i = 0
  · have he : 1 ≤ e := by
      rcases hg.pos with ⟨b, -, h1⟩ | ⟨q, -, h1⟩ <;> simpa [hr] using h1
    have he' : (0 : ℝ) < e := by exact_mod_cast (zero_lt_one.trans_le he)
    simp only [hr, Int.cast_zero, zero_mul, sum_const_zero, zero_add]
    positivity
  push Not at hr
  obtain ⟨i₀, hi₀⟩ := hr
  -- a small step against the row
  have hc : Tendsto (fun η : ℝ => ((fun i => ν i - η * r i : Fin N → ℝ), D)) (𝓝[>] 0)
      (𝓝 (ν, D)) := by
    have h1 : Continuous fun η : ℝ => ((fun i => ν i - η * r i : Fin N → ℝ), D) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_mul, sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ p : (Fin N → ℝ) × ℝ in 𝓝 (ν, D), ∑ i, p.1 i < (L + 1) * p.2 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ht
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ := ((hc.eventually ((h.eventually hD).and hs)).and
    self_mem_nhdsWithin).exists
  have h4 := key _ h1 h2
  have h5 : ∑ i, (r i : ℝ) * (ν i - η * r i) = ∑ i, (r i : ℝ) * ν i - η * ∑ i, (r i : ℝ) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h6 : 0 < ∑ i, (r i : ℝ) ^ 2 := sum_pos' (fun i _ => sq_nonneg _)
    ⟨i₀, mem_univ _, by have : (r i₀ : ℝ) ≠ 0 := by exact_mod_cast hi₀
                        positivity⟩
  have h7 : 0 < η := h3
  rw [h5] at h4
  nlinarith [mul_pos h7 h6]

/-- **The rows are positive after some raisings.** -/
theorem StrictBounds.exists_rowsPos (hK : Kinds u Hv El Phi) (h0 : ∃ b, IsBase u b) (hD : 0 < D)
    (h : StrictBounds u Hv El ν D) {F : FacetFamily N} (hG : F.G = allG u Phi)
    (hU : F.U = allRows u Phi) : ∃ r, RowsPos F L r ν D := by
  have key (r : ℕ) : ∀ (ν : Fin N → ℝ) (D : ℝ), 0 < D → StrictBounds u Hv El ν D →
      ∑ i, ν i < (L + 1) * D + r → RowsPos F L r ν D := by
    induction r with
    | zero =>
      intro ν D hD h ht a ha
      rw [hU, mem_allRows] at ha
      obtain ⟨r, e, -, hg, rfl⟩ := ha
      simp only [rowL_getD, rowL_getD_last]
      exact h.row_pos hK h0 hD (by simpa using ht) hg
    | succ r ih =>
      intro ν D hD h ht t htG hL
      rw [hG, mem_allG] at htG
      rcases htG.1 with ⟨b, hb, h1⟩ | ⟨q, -, h1⟩
      · rw [← h1]
        refine ih _ _ (by linarith) (h.raise hb) ?_
        have h2 : ∑ i : Fin N, ((expL b).getD i 0 : ℝ) = L := by exact_mod_cast sum_expL b
        rw [sum_add_distrib, h2]
        push_cast at ht
        linarith
      · rw [← h1, sum_expL] at hL
        omega
  obtain ⟨r, hr⟩ := exists_nat_gt (∑ i, ν i - (L + 1) * D)
  exact ⟨r, key r ν D hD h (by linarith)⟩

end QED.DimReg.LineCone

/-! ### The values -/

namespace QED.DimReg.GaussForm

open LineCone

variable {L K N : ℕ} {g : Fin N ↪ Fin K} {E : ℝ → GaussForm L K} {a b : Fin N → ℝ}
  {u : Fin N → Fin (L + 1) → ℝ}

/-- **The value of a convergent label decays like `t ^ (-θ)`**, `θ = ∑ q i`. The lines are given by
the vectors `u i`; their constants are `a i + b i t`. The powers of the label are `n (g i) ≥ 1`,
without numerators, and the conditions `StrictBounds` hold for the real powers `n (g i) - q i` in
the dimension `d₀`, where `q i ≥ 0`, and `q i ≠ 0` only if `b i > 0`. The value is
convex in `d`; the constant is the same for all `d` near `d₀` for which the values exist. -/
theorem exists_decayOn_of_lines (hB : ∀ t t', (E t).B = (E t').B)
    (hm : ∀ t i, (E t).m (g i) = a i + b i * t) (hb : ∀ i, 0 ≤ b i) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hsymm : ∀ h, ((E t₀).B h).IsSymm) (hu : ∀ i, (E t₀).B (g i) = vecMulVec (u i) (u i))
    (hs : OnShell u fun i => (E t₀).m (g i)) (hsign : Signs u fun i => (E t₀).m (g i))
    (hbase : ∃ b, IsBase (loopPart u) b)
    (hn : NonSplit (loopPart u) (IsHeavy u fun i => (E t₀).m (g i)) (IsElectron u))
    {q : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i) (hqb : ∀ i, q i ≠ 0 → 0 < b i) (h0 : 0 < ∑ i, q i)
    {n : Fin K → ℤ} (hn1 : ∀ i, 1 ≤ n (g i)) (hn0 : ∀ b ∉ Set.range g, n b = 0) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (h : StrictBounds (loopPart u) (IsHeavy u fun i => (E t₀).m (g i))
      (IsElectron u) (fun i => (n (g i) : ℝ) - q i) (d₀ / 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ I : ℝ → ℝ → ℝ,
      DecayOn (Set.Icc (d₀ - δ) (d₀ + δ)) (2 * t₀) C (∑ i, q i) I ∧
        ∀ d ∈ Set.Icc (d₀ - δ) (d₀ + δ), ∀ t : ℝ, 2 * t₀ ≤ t → (E t).Valued g d (-1) →
          (E t).val g d (-1) n = I d t := by
  have hc : Tendsto (fun d : ℝ => ((fun i => (n (g i) : ℝ) - q i : Fin N → ℝ), d / 2)) (𝓝 d₀)
      (𝓝 (fun i => (n (g i) : ℝ) - q i, d₀ / 2)) :=
    Continuous.tendsto (f := fun d : ℝ => ((fun i => (n (g i) : ℝ) - q i : Fin N → ℝ), d / 2))
      (by fun_prop) d₀
  obtain ⟨δ', hδ', h1⟩ := Metric.eventually_nhds_iff.1
    ((hc.eventually (h.eventually (half_pos hd₀))).and (lt_mem_nhds hd₀))
  have hδ : 0 < δ' / 2 := half_pos hδ'
  have h2 (d : ℝ) (hd : |d - d₀| ≤ δ' / 2) := h1 (y := d) (by
    rw [Real.dist_eq]
    linarith)
  obtain ⟨h3, h4⟩ := h2 (d₀ - δ' / 2) (by simp [abs_of_pos hδ])
  obtain ⟨h5, h6⟩ := h2 (d₀ + δ' / 2) (by simp [abs_of_pos hδ])
  have hK := hs.kinds hsign
  let A : (E t₀).Family g (-1) := hs.family hsign hsymm hu hbase hn
  obtain ⟨r₁, hr₁⟩ := StrictBounds.exists_rowsPos hK hbase (half_pos h4) h3
    (F := A.W.F) rfl rfl
  obtain ⟨r₂, hr₂⟩ := StrictBounds.exists_rowsPos hK hbase (half_pos h6) h5
    (F := A.W.F) rfl rfl
  exact ⟨δ' / 2, hδ, exists_decayOn hB hm hb ht₀ A hq hqb h0 hn1 hn0 h4.le h6.le hr₁ hr₂⟩

/-- The bound of `exists_decayOn_of_lines` alone. -/
theorem exists_val_le_of_lines (hB : ∀ t t', (E t).B = (E t').B)
    (hm : ∀ t i, (E t).m (g i) = a i + b i * t) (hb : ∀ i, 0 ≤ b i) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hsymm : ∀ h, ((E t₀).B h).IsSymm) (hu : ∀ i, (E t₀).B (g i) = vecMulVec (u i) (u i))
    (hs : OnShell u fun i => (E t₀).m (g i)) (hsign : Signs u fun i => (E t₀).m (g i))
    (hbase : ∃ b, IsBase (loopPart u) b)
    (hn : NonSplit (loopPart u) (IsHeavy u fun i => (E t₀).m (g i)) (IsElectron u))
    {q : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i) (hqb : ∀ i, q i ≠ 0 → 0 < b i) (h0 : 0 < ∑ i, q i)
    {n : Fin K → ℤ} (hn1 : ∀ i, 1 ≤ n (g i)) (hn0 : ∀ b ∉ Set.range g, n b = 0) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (h : StrictBounds (loopPart u) (IsHeavy u fun i => (E t₀).m (g i))
      (IsElectron u) (fun i => (n (g i) : ℝ) - q i) (d₀ / 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, |d - d₀| ≤ δ → ∀ t : ℝ, 2 * t₀ ≤ t →
      (E t).Valued g d (-1) →
        ∃ v : ℝ, (E t).val g d (-1) n = v ∧ 0 ≤ v ∧ v ≤ C * t ^ (-∑ i, q i) := by
  obtain ⟨δ, hδ, C, hC, I, hI, h1⟩ := exists_decayOn_of_lines hB hm hb ht₀ hsymm hu hs hsign
    hbase hn hq hqb h0 hn1 hn0 hd₀ h
  refine ⟨δ, hδ, C, hC, fun d hd t ht hv => ?_⟩
  have hd' : d ∈ Set.Icc (d₀ - δ) (d₀ + δ) := by
    obtain ⟨h8, h9⟩ := abs_le.1 hd
    exact ⟨by linarith, by linarith⟩
  exact ⟨I d t, h1 d hd' t ht hv, hI.nonneg d hd' t ht, hI.le d hd' t ht⟩

end QED.DimReg.GaussForm

end
