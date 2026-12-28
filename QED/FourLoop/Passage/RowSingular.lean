/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowEnds

/-!
# Rows with poles, powers of the logarithm and square roots at a singular point

Near a singular point `p` of the system, the row is a sum of a part with a limit and of finitely
many terms `√(|x - p| / ρ) ^ s * log (|x - p| / ρ) ^ b * q x / (x - p) ^ a` with a row `q` that is
analytic at `p` (`Term`). The scale `ρ > 0` is free, for example the length of the interval; it may
be different on the two sides of `p`. The product with an analytic solution has a limit if the
coefficients of the singular functions vanish. The number `coef p Q G s b r` is the coefficient of
`√(|x - p| / ρ) ^ s * log (|x - p| / ρ) ^ b / (x - p) ^ r`, a combination of derivatives of the
solution at `p`. Only the sum over all terms with the same `s` and `b` has to vanish.

* `tendsto_terms`, `Solution.tendsto_singular`: the limit of the product;
* `RowData.endOk_singular`, `RowData.jointOk_singular`: the conditions of `RowData` at the first
  point and at a joint, for rows of this form on each side.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set Matrix

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] {e : ι → ℝ → ℝ}
  {m : ι → ι → ℝ → ℝ} {G : ℝ → ι → ℝ} {p ρ ρ' : ℝ}

/-- One singular term of a row: the powers of the square root, of the logarithm and of the pole, and
the row in front. -/
structure Term (ι : Type*) where
  /-- the power of the square root of the distance -/
  s : ℕ
  /-- the power of the logarithm -/
  b : ℕ
  /-- the order of the pole -/
  a : ℕ
  /-- the row -/
  q : ℝ → ι → ℝ

/-- The function in front of the pole, with the scale `ρ`. -/
noncomputable def weight (ρ p : ℝ) (s b : ℕ) (x : ℝ) : ℝ :=
  √(|x - p| / ρ) ^ s * Real.log (|x - p| / ρ) ^ b

/-- The value of a term. -/
noncomputable def Term.val (t : Term ι) (ρ p x : ℝ) (i : ι) : ℝ :=
  weight ρ p t.s t.b x * (t.q x i / (x - p) ^ t.a)

/-- The coefficient of the order `n` of the expansion at `p`. -/
noncomputable def tcoef (p : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ := iteratedDeriv n f p / n.factorial

/-- **The coefficient of a singular function** in the product of the terms with `G`: that of
`√|x - p| ^ s * log |x - p| ^ b / (x - p) ^ r`. -/
noncomputable def coef (p : ℝ) (Q : κ → Term ι) (G : ℝ → ι → ℝ) (s b r : ℕ) : ℝ :=
  ∑ t, if (Q t).s = s ∧ (Q t).b = b ∧ r ≤ (Q t).a then
    tcoef p ((Q t).a - r) (fun x => (Q t).q x ⬝ᵥ G x) else 0

theorem tendsto_sub_punctured (p : ℝ) : Tendsto (fun x => x - p) (𝓝[≠] p) (𝓝 0) := by
  have : Tendsto (fun x : ℝ => x - p) (𝓝 p) (𝓝 (p - p)) := tendsto_id.sub_const p
  rw [sub_self] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- Powers of the logarithm are smaller than the distance to a power. -/
theorem tendsto_log_pow_mul_sub (p : ℝ) (b : ℕ) :
    Tendsto (fun x => Real.log |x - p| ^ b * (x - p)) (𝓝[≠] p) (𝓝 0) := by
  have h := tendsto_log_pow_mul_div_pow (H := fun x => x - p) (p := p) (n := 0) b (by fun_prop)
    fun i hi => by simp [Nat.le_zero.1 hi]
  simpa using h

/-- A positive power of the square root is smaller than every power of the logarithm. -/
theorem tendsto_sqrt_log {s : ℕ} (hs : s ≠ 0) (b : ℕ) :
    Tendsto (fun x => √|x - p| ^ s * Real.log |x - p| ^ b) (𝓝[≠] p) (𝓝 0) := by
  -- the square is a power of the logarithm times the distance
  have h1 : Tendsto (fun x => √|x - p| * Real.log |x - p| ^ b) (𝓝[≠] p) (𝓝 0) := by
    have h2 := ((tendsto_log_pow_mul_sub p (2 * b)).abs).sqrt
    rw [abs_zero, Real.sqrt_zero] at h2
    refine squeeze_zero_norm (fun x => le_of_eq ?_) h2
    have h3 : |Real.log |x - p| ^ (2 * b) * (x - p)| = (|Real.log |x - p| ^ b|) ^ 2 * |x - p| := by
      rw [abs_mul, sq_abs, ← pow_mul, mul_comm b 2, abs_of_nonneg (Even.pow_nonneg (by simp) _)]
    rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  have h3 : Tendsto (fun x => √|x - p| ^ (s - 1)) (𝓝[≠] p) (𝓝 (0 ^ (s - 1))) := by
    have h4 := ((tendsto_sub_punctured p).abs).sqrt
    rw [abs_zero, Real.sqrt_zero] at h4
    exact h4.pow _
  have h5 := h3.mul h1
  rw [mul_zero] at h5
  refine h5.congr fun x => ?_
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  rw [Nat.succ_sub_one, pow_succ, mul_assoc]

theorem weight_eq (hρ : 0 < ρ) (s b : ℕ) (x : ℝ) :
    weight ρ p s b x = √|(x - p) / ρ - 0| ^ s * Real.log |(x - p) / ρ - 0| ^ b := by
  rw [weight, sub_zero, abs_div, abs_of_pos hρ]

theorem tendsto_scaled (hρ : 0 < ρ) : Tendsto (fun x => (x - p) / ρ) (𝓝[≠] p) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_sub_punctured p).div_const ρ, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_ne_zero (sub_ne_zero.2 hx) hρ.ne'

theorem tendsto_weight (hρ : 0 < ρ) {s : ℕ} (hs : s ≠ 0) (b : ℕ) :
    Tendsto (weight ρ p s b) (𝓝[≠] p) (𝓝 0) :=
  ((tendsto_sqrt_log hs b).comp (tendsto_scaled hρ)).congr fun x => (weight_eq hρ s b x).symm

theorem tendsto_weight_mul_sub (hρ : 0 < ρ) (s b : ℕ) :
    Tendsto (fun x => weight ρ p s b x * (x - p)) (𝓝[≠] p) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h := ((tendsto_log_pow_mul_sub 0 b).comp (tendsto_scaled (p := p) hρ)).mul_const ρ
    rw [zero_mul] at h
    refine h.congr fun x => ?_
    rw [weight_eq hρ]
    simp only [Function.comp_def, pow_zero, one_mul]
    rw [mul_assoc, sub_zero, div_mul_cancel₀ _ hρ.ne']
  · simpa using (tendsto_weight hρ hs.ne' b).mul (tendsto_sub_punctured p)

/-- The expansion of an analytic function over a pole. -/
theorem exists_div_pow {f : ℝ → ℝ} (hf : AnalyticAt ℝ f p) (a : ℕ) :
    ∃ K : ℝ → ℝ, ContinuousAt K p ∧ ∀ x ≠ p, f x / (x - p) ^ a =
      (∑ r ∈ Finset.range (a + 1), tcoef p (a - r) f / (x - p) ^ r) + (x - p) * K x := by
  have h1 : AnalyticAt ℝ (fun z => f (p + z)) 0 :=
    (show AnalyticAt ℝ f (p + 0) by simpa using hf).comp (f := fun z => p + z) (by fun_prop)
  obtain ⟨K, hK, h2⟩ := h1.exists_eq_sum_add_pow_mul (a + 1)
  have hK' : ContinuousAt K (p - p) := by simpa using hK.continuousAt
  refine ⟨fun x => K (x - p), hK'.comp (f := fun x => x - p) (by fun_prop), fun x hx => ?_⟩
  have h3 := h2 (x - p)
  have h4 : x - p ≠ 0 := sub_ne_zero.2 hx
  simp only [iteratedDeriv_comp_const_add, add_zero, add_sub_cancel, smul_eq_mul] at h3
  rw [h3, add_div, ← Finset.sum_range_reflect, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    have h5 : r ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have h6 : (x - p) ^ a = (x - p) ^ (a - r) * (x - p) ^ r := by rw [← pow_add]; congr 1; omega
    rw [show a + 1 - 1 - r = a - r by omega, tcoef, h6]
    field_simp
  · rw [pow_succ]; field_simp

/-- **The limit of a sum of singular terms.** -/
theorem tendsto_terms {Q : κ → Term ι} (hρ : 0 < ρ) (hG : AnalyticAt ℝ G p)
    (hQ : ∀ t, AnalyticAt ℝ (Q t).q p)
    (h0 : ∀ s b r, (1 ≤ r ∨ s = 0 ∧ b ≠ 0) → coef p Q G s b r = 0) :
    Tendsto (fun x => ∑ t, (Q t).val ρ p x ⬝ᵥ G x) (𝓝[≠] p) (𝓝 (coef p Q G 0 0 0)) := by
  classical
  let f (t : κ) (x : ℝ) : ℝ := (Q t).q x ⬝ᵥ G x
  have hf (t : κ) : AnalyticAt ℝ (f t) p := Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_pi_iff.1 (hQ t) i).mul (analyticAt_pi_iff.1 hG i)
  choose K hK h1 using fun t => exists_div_pow (hf t) (Q t).a
  let R : ℕ := Finset.univ.sup fun t => (Q t).a
  let c (t : κ) (r : ℕ) : ℝ := if r ≤ (Q t).a then tcoef p ((Q t).a - r) (f t) else 0
  let key (t : κ) : ℕ × ℕ := ((Q t).s, (Q t).b)
  -- the terms with the same function in front, together
  have h2 (r : ℕ) (x : ℝ) : ∑ t, weight ρ p (Q t).s (Q t).b x * c t r =
      ∑ k ∈ Finset.univ.image key, weight ρ p k.1 k.2 x * coef p Q G k.1 k.2 r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := Finset.univ.image key)
      fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coef, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : key t = k
    · subst h
      simp [key, c, f]
    · have h' : ¬((Q t).s = k.1 ∧ (Q t).b = k.2 ∧ r ≤ (Q t).a) :=
        fun h3 => h (Prod.ext h3.1 h3.2.1)
      rw [ite_eq_right h, ite_eq_right h', mul_zero]
  -- the product, outside the point
  have h3 (x : ℝ) (hx : x ≠ p) : ∑ t, (Q t).val ρ p x ⬝ᵥ G x =
      (∑ k ∈ Finset.univ.image key, weight ρ p k.1 k.2 x * coef p Q G k.1 k.2 0) +
        ∑ t, weight ρ p (Q t).s (Q t).b x * (x - p) * K t x := by
    have h4 (t : κ) : (Q t).val ρ p x ⬝ᵥ G x = (∑ r ∈ Finset.range (R + 1),
        weight ρ p (Q t).s (Q t).b x * c t r / (x - p) ^ r) +
          weight ρ p (Q t).s (Q t).b x * (x - p) * K t x := by
      have h5 : (Q t).val ρ p x ⬝ᵥ G x =
          weight ρ p (Q t).s (Q t).b x * (f t x / (x - p) ^ (Q t).a) := by
        simp only [f, dotProduct, Term.val, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h6 : (Q t).a ≤ R := Finset.le_sup (f := fun t => (Q t).a) (Finset.mem_univ t)
      rw [h5, h1 t x hx, mul_add, Finset.mul_sum, mul_assoc]
      congr 1
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h6)) fun r _ hr => by
        simp only [c, ite_eq_right (show ¬r ≤ (Q t).a by simpa using hr), mul_zero, zero_div]]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [c, ite_eq_left (show r ≤ (Q t).a by simpa using hr), mul_div_assoc]
    rw [Finset.sum_congr rfl fun t _ => h4 t, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    simp only [← Finset.sum_div, h2]
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun r _ => ?_]
    · simp
    · simp [h0 _ _ (r + 1) (.inl (by omega))]
  have h4 : Tendsto (fun x => (∑ k ∈ Finset.univ.image key,
      weight ρ p k.1 k.2 x * coef p Q G k.1 k.2 0) +
        ∑ t, weight ρ p (Q t).s (Q t).b x * (x - p) * K t x) (𝓝[≠] p)
      (𝓝 ((∑ k ∈ Finset.univ.image key, if k = (0, 0) then coef p Q G 0 0 0 else 0) +
        ∑ t : κ, 0 * K t p)) := by
    refine (tendsto_finsetSum _ fun k _ => ?_).add (tendsto_finsetSum _ fun t _ =>
      (tendsto_weight_mul_sub hρ _ _).mul ((hK t).tendsto.mono_left nhdsWithin_le_nhds))
    obtain ⟨s, b⟩ := k
    by_cases hs : s = 0
    · subst hs
      by_cases hb : b = 0
      · subst hb
        simp [weight]
      · simp [h0 0 b 0 (.inr ⟨rfl, hb⟩), hb]
    · simpa [hs] using (tendsto_weight (p := p) hρ hs b).mul_const (coef p Q G s b 0)
  have h5 : (∑ k ∈ Finset.univ.image key, if k = (0, 0) then coef p Q G 0 0 0 else 0) +
      ∑ t : κ, 0 * K t p = coef p Q G 0 0 0 := by
    simp only [zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq']
    split_ifs with h6
    · rfl
    · refine (Finset.sum_eq_zero fun t _ => ite_eq_right fun h7 => h6 ?_).symm
      exact Finset.mem_image.2 ⟨t, Finset.mem_univ t, Prod.ext h7.1 h7.2.1⟩
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (h3 x hx).symm

/-- **The limit of a singular row on a solution.** The filter `l` is for example one side of `p`. -/
theorem Solution.tendsto_singular (hG : Solution e m G) (hp : 0 < p) (hρ : 0 < ρ) {l : Filter ℝ}
    (hl : l ≤ 𝓝[≠] p) {lam rho : ℝ → ι → ℝ} {u : ι → ℝ} {Q : κ → Term ι}
    (hlam : ∀ᶠ x in l, lam x = rho x + ∑ t, (Q t).val ρ p x) (hrho : Tendsto rho l (𝓝 u))
    (hQ : ∀ t, AnalyticAt ℝ (Q t).q p)
    (h0 : ∀ s b r, (1 ≤ r ∨ s = 0 ∧ b ≠ 0) → coef p Q G s b r = 0) :
    Tendsto (fun x => lam x ⬝ᵥ G x) l (𝓝 (u ⬝ᵥ G p + coef p Q G 0 0 0)) := by
  refine ((hG.tendsto_row hp (hl.trans nhdsWithin_le_nhds) hrho).add
    ((tendsto_terms hρ (hG.smooth p hp) hQ h0).mono_left hl)).congr' ?_
  filter_upwards [hlam] with x hx
  rw [hx, add_dotProduct, sum_dotProduct]

variable {D : RowData ι} {t₀ : ι → ℝ}

/-- **The end at a singular target.** The coefficients of the singular functions vanish on all
solutions with `Φ`, and the finite part is the row `t₀` up to a row `v` that is at most `η`. -/
theorem RowData.endOk_singular {rho : ℝ → ι → ℝ} {u v η : ι → ℝ} {Q : κ → Term ι}
    {Φ : (ι → ℝ) → Prop} (hp : 0 < D.p 0) (hρ : 0 < ρ)
    (hm : 0 < D.K → D.p 0 < D.p 1)
    (hlam : ∀ᶠ x in 𝓝[>] D.p 0, D.lam 0 x = rho x + ∑ t, (Q t).val ρ (D.p 0) x)
    (hrho : Tendsto rho (𝓝[>] D.p 0) (𝓝 u)) (hQ : ∀ t, AnalyticAt ℝ (Q t).q (D.p 0))
    (h0 : ∀ G, Solution e m G → Φ (G (D.p 0)) →
      ∀ s b r, (1 ≤ r ∨ s = 0 ∧ b ≠ 0) → coef (D.p 0) Q G s b r = 0)
    (hv : ∀ G, Solution e m G → Φ (G (D.p 0)) →
      t₀ ⬝ᵥ G (D.p 0) - (u ⬝ᵥ G (D.p 0) + coef (D.p 0) Q G 0 0 0) = v ⬝ᵥ G (D.p 0))
    (hη : ∀ i, |v i| ≤ η i) (hδ : η ⬝ᵥ D.bound 0 (D.p 0) ≤ D.δ 0) : D.EndOk e m t₀ Φ := by
  intro G hG hB hΦ
  refine ⟨_, hG.tendsto_singular hp hρ (nhdsWithin_mono _ fun x hx => ne_of_gt hx) hlam hrho hQ
    (h0 G hG hΦ), ?_⟩
  rw [hv G hG hΦ]
  exact (abs_dot_le hη (hB.left hG (Nat.zero_le _) hp hm)).trans hδ

/-- **A joint at a singular point.** The rows on both sides may have singular terms, which are
different on the two sides. The finite parts agree up to a row `v` that is at most `η`. -/
theorem RowData.jointOk_singular {k : ℕ} {rho rho' : ℝ → ι → ℝ} {u u' v η : ι → ℝ}
    {Q : κ → Term ι} {Q' : κ' → Term ι} (hp : 0 < D.p (k + 1)) (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hk : k + 1 ≤ D.K)
    (hm : k + 1 < D.K → D.p (k + 1) < D.p (k + 2))
    (hlam : ∀ᶠ x in 𝓝[<] D.p (k + 1), D.lam k x = rho x + ∑ t, (Q t).val ρ (D.p (k + 1)) x)
    (hrho : Tendsto rho (𝓝[<] D.p (k + 1)) (𝓝 u))
    (hQ : ∀ t, AnalyticAt ℝ (Q t).q (D.p (k + 1)))
    (h0 : ∀ G, Solution e m G →
      ∀ s b r, (1 ≤ r ∨ s = 0 ∧ b ≠ 0) → coef (D.p (k + 1)) Q G s b r = 0)
    (hlam' : ∀ᶠ x in 𝓝[>] D.p (k + 1),
      D.lam (k + 1) x = rho' x + ∑ t, (Q' t).val ρ' (D.p (k + 1)) x)
    (hrho' : Tendsto rho' (𝓝[>] D.p (k + 1)) (𝓝 u'))
    (hQ' : ∀ t, AnalyticAt ℝ (Q' t).q (D.p (k + 1)))
    (h0' : ∀ G, Solution e m G →
      ∀ s b r, (1 ≤ r ∨ s = 0 ∧ b ≠ 0) → coef (D.p (k + 1)) Q' G s b r = 0)
    (hv : ∀ G, Solution e m G → (u ⬝ᵥ G (D.p (k + 1)) + coef (D.p (k + 1)) Q G 0 0 0) -
      (u' ⬝ᵥ G (D.p (k + 1)) + coef (D.p (k + 1)) Q' G 0 0 0) = v ⬝ᵥ G (D.p (k + 1)))
    (hη : ∀ i, |v i| ≤ η i) (hδ : η ⬝ᵥ D.bound (k + 1) (D.p (k + 1)) ≤ D.δ (k + 1)) :
    D.JointOk e m k := by
  intro G hG hB
  refine ⟨_, _, hG.tendsto_singular hp hρ (nhdsWithin_mono _ fun x hx => ne_of_lt hx) hlam hrho hQ
    (h0 G hG), hG.tendsto_singular hp hρ' (nhdsWithin_mono _ fun x hx => ne_of_gt hx) hlam'
    hrho' hQ' (h0' G hG), ?_⟩
  rw [hv G hG]
  exact (abs_dot_le hη (hB.left hG hk hp hm)).trans hδ

end QED.FourLoop.Passage
