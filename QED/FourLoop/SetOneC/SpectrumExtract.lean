/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOne.DispSpectrum
public import QED.ChainProof.SetASpecTens
import Mathlib.Algebra.Polynomial.Roots

/-!
# The form factors of a covariant tensor from its components on a plane

A tensor function `W` which is covariant under reflections equals `F g - G k k`, with `F` and `G`
depending on `s = k²`, at every `k` with `s ≠ 0`. On the plane of the vectors
`k = ((λ - s / λ) / 2, (λ + s / λ) / 2, 0, 0)`, which have `k² = s`, the component `(2, 2)` equals
`F s`, and the sum of the four components in the plane equals `-λ² G s`.

If each component of `W` is a sum of products of components of `k` with functions of `s`, then these
values are Laurent polynomials in `λ`. Comparing coefficients expresses `F` and `G` through the
functions of `s` with explicit powers of `s`. `Laurent` records this information for one component,
and `Laurent.spectrum` gives the spectral representation of `W`. The momenta with `k² = 0` follow
by continuity.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology QED.WickModel QED.ChainPilot.Dispersion
open QED.ChainPilot.Spectral (Scalar)
open QED.ChainProof.SetASpec (SACov)
open QED.GradedProof.RPi4 (gkTensor)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {m₀ : ℝ}

/-- For `0 < ε ≤ 1` a sum of spectral densities is continuous in the square of the momentum. -/
theorem series_continuous {n : ℕ} {F : Scalar} (h : Series m₀ n F) {ε : ℝ} (hε : 0 < ε)
    (h1 : ε ≤ 1) : Continuous (F ε) := by
  induction h with
  | @atom Ω _ μ _ d r j hj =>
    unfold QED.ChainPilot.Spectral.power Density.val
    refine (by fun_prop : Continuous fun s : ℝ => (s : ℂ) ^ j).mul ?_
    obtain ⟨b, hb, hd⟩ := d.majorant
    obtain ⟨hm, hle⟩ := hd ε hε h1
    have hden : ∀ s t, ε ≤ ‖den (d.M t) (d.x t) ε s‖ := fun s t => by
      have h := Complex.abs_im_le_norm (den (d.M t) (d.x t) ε s)
      simpa [den, abs_of_pos hε] using h
    refine continuous_of_dominated (bound := fun t => b t * (ε ^ r)⁻¹)
      (fun s => (d.line_integrable r hε h1 s).aestronglyMeasurable) (fun s => ?_)
      (hb.mul_const _) ?_
    · filter_upwards [hle] with t ht
      rw [Density.line, norm_mul, norm_inv, norm_pow]
      exact mul_le_mul ht (inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le (hden s t) _))
        (by positivity) ((norm_nonneg _).trans ht)
    · refine Eventually.of_forall fun t => continuous_const.mul (Continuous.inv₀ ?_ fun s =>
        pow_ne_zero _ (norm_pos_iff.mp (hε.trans_le (hden s t))))
      unfold den vacuumPolarizationFeynmanMass
      fun_prop
  | add _ _ i j => exact i.add j
  | scale _ _ i => exact continuous_const.mul i
  | congr _ he i => exact (funext (he.1 ε hε h1) : _ = _) ▸ i

/-- A vector of square `s` in the plane of the components `0` and `1`. -/
def frame (l s : ℝ) : Fin 4 → ℝ := ![(l - s / l) / 2, (l + s / l) / 2, 0, 0]

theorem frame_dot {l : ℝ} (hl : l ≠ 0) (s : ℝ) : Minkowski.dot (frame l s) (frame l s) = s := by
  rw [Minkowski.dot_eq]
  simp only [frame, Matrix.cons_val]
  field_simp
  ring

/-- **One component on the plane.** The function is continuous in `k` and on the plane it is a
Laurent polynomial in `λ`, of which the coefficients of `λ⁰` and `λ²` are spectral sums with at
most two, respectively one, powers of `s`. -/
def Laurent (m₀ : ℝ) (B : ℝ → (Fin 4 → ℝ) → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 → Continuous (B ε)) ∧
  ∃ (D : ℕ) (q : ℝ → ℝ → Polynomial ℂ) (F G : Scalar), Series m₀ 2 F ∧ Series m₀ 1 G ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℝ, (q ε s).coeff D = F ε s ∧ (q ε s).coeff (D + 2) = G ε s ∧
      ∀ l : ℝ, l ≠ 0 → (l : ℂ) ^ D * B ε (frame l s) = (q ε s).eval (l : ℂ)

theorem Laurent.congr {B B' : ℝ → (Fin 4 → ℝ) → ℂ} (h : Laurent m₀ B)
    (he : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k, B ε k = B' ε k) : Laurent m₀ B' := by
  obtain ⟨hc, D, q, F, G, hF, hG, hq⟩ := h
  refine ⟨fun ε hε h1 => (funext (he ε hε h1) : B ε = B' ε) ▸ hc ε hε h1, D, q, F, G, hF, hG,
    fun ε hε h1 s => ⟨(hq ε hε h1 s).1, (hq ε hε h1 s).2.1, fun l hl => ?_⟩⟩
  rw [← he ε hε h1, (hq ε hε h1 s).2.2 l hl]

theorem Laurent.zero : Laurent m₀ fun _ _ => 0 :=
  ⟨fun _ _ _ => continuous_const, 0, fun _ _ => 0, _, _, Series.zero, Series.zero,
    fun _ _ _ _ => by simp⟩

theorem Laurent.times {B : ℝ → (Fin 4 → ℝ) → ℂ} (h : Laurent m₀ B) (c : ℂ) :
    Laurent m₀ fun ε k => c * B ε k := by
  obtain ⟨hc, D, q, F, G, hF, hG, hq⟩ := h
  refine ⟨fun ε hε h1 => continuous_const.mul (hc ε hε h1), D,
    fun ε s => Polynomial.C c * q ε s, _, _, hF.times c, hG.times c,
    fun ε hε h1 s => ⟨?_, ?_, fun l hl => ?_⟩⟩
  · rw [Polynomial.coeff_C_mul, (hq ε hε h1 s).1]
  · rw [Polynomial.coeff_C_mul, (hq ε hε h1 s).2.1]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, ← (hq ε hε h1 s).2.2 l hl]
    ring

theorem Laurent.add {B B' : ℝ → (Fin 4 → ℝ) → ℂ} (h : Laurent m₀ B) (h' : Laurent m₀ B') :
    Laurent m₀ fun ε k => B ε k + B' ε k := by
  obtain ⟨hc, D, q, F, G, hF, hG, hq⟩ := h
  obtain ⟨hc', D', q', F', G', hF', hG', hq'⟩ := h'
  refine ⟨fun ε hε h1 => (hc ε hε h1).add (hc' ε hε h1), D + D',
    fun ε s => q ε s * Polynomial.X ^ D' + q' ε s * Polynomial.X ^ D, _, _, hF.add hF',
    hG.add hG', fun ε hε h1 s => ⟨?_, ?_, fun l hl => ?_⟩⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow, add_comm D D',
      Polynomial.coeff_mul_X_pow, (hq ε hε h1 s).1, (hq' ε hε h1 s).1]
  · rw [Polynomial.coeff_add, show D + D' + 2 = D + 2 + D' by ring, Polynomial.coeff_mul_X_pow,
      show D + 2 + D' = D' + 2 + D by ring, Polynomial.coeff_mul_X_pow, (hq ε hε h1 s).2.1,
      (hq' ε hε h1 s).2.1]
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← (hq ε hε h1 s).2.2 l hl, ← (hq' ε hε h1 s).2.2 l hl]
    ring

theorem Laurent.sum {ι : Type*} (S : Finset ι) (B : ι → ℝ → (Fin 4 → ℝ) → ℂ)
    (h : ∀ i ∈ S, Laurent m₀ (B i)) : Laurent m₀ fun ε k => ∑ i ∈ S, B i ε k := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Laurent.zero (m₀ := m₀)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The components of the vectors of the plane, times `λ`, as polynomials in `λ`: each is
`u λ² + v s`. -/
theorem frame_comp (i : Fin 4) : ∃ u v : ℂ, ∀ l s : ℝ, l ≠ 0 →
    (l : ℂ) * (frame l s i : ℂ) = u * (l : ℂ) ^ 2 + v * s := by
  fin_cases i
  · refine ⟨1 / 2, -1 / 2, fun l s hl => ?_⟩
    have : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl
    simp only [frame, Fin.zero_eta, Matrix.cons_val]
    push_cast
    field_simp
    ring
  · refine ⟨1 / 2, 1 / 2, fun l s hl => ?_⟩
    have : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl
    simp only [frame, Fin.mk_one, Matrix.cons_val]
    push_cast
    field_simp
  · exact ⟨0, 0, fun l s _ => by simp [frame]⟩
  · exact ⟨0, 0, fun l s _ => by simp [frame]⟩

/-- A product of `n` components, times `λ ^ n`, is a sum of terms `λ ^ (2 j) s ^ (n - j)`. -/
theorem frame_prod {ι : Type*} (S : Finset ι) (I : ι → Fin 4) : ∃ c : ℕ → ℂ, ∀ l s : ℝ, l ≠ 0 →
    (l : ℂ) ^ S.card * ∏ p ∈ S, (frame l s (I p) : ℂ) =
      ∑ j ∈ Finset.range (S.card + 1), c j * (l : ℂ) ^ (2 * j) * (s : ℂ) ^ (S.card - j) := by
  classical
  choose u v huv using frame_comp
  refine ⟨fun j => (∑ T ∈ S.powersetCard j, (∏ p ∈ T, u (I p)) * ∏ p ∈ S \ T, v (I p)),
    fun l s hl => ?_⟩
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun p _ => huv (I p) l s hl, Finset.prod_add,
    ← Finset.sum_fiberwise_of_maps_to
      (g := Finset.card) (t := Finset.range (S.card + 1))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.powersetCard_eq_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨hT, hj⟩ := Finset.mem_filter.mp hT
    have hc : (S \ T).card = S.card - j := by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT), hj]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      hc, hj, ← pow_mul]
    ring
  · intro T hT
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT)))

/-- **A product of components times a function of the square.** -/
theorem Laurent.monomial {ι : Type*} (S : Finset ι) (I : ι → Fin 4) {h : Scalar}
    (hc : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Continuous (h ε))
    (h0 : ∀ j, 2 * j = S.card → ∃ F, Series m₀ 2 F ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℝ,
      (s : ℂ) ^ j * h ε s = F ε s)
    (h2 : ∀ j, 2 * j + 2 = S.card → ∃ G, Series m₀ 1 G ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℝ,
      (s : ℂ) ^ j * h ε s = G ε s) :
    Laurent m₀ fun ε k => (∏ p ∈ S, (k (I p) : ℂ)) * h ε (Minkowski.dot k k) := by
  classical
  obtain ⟨c, hcs⟩ := frame_prod S I
  have hF : ∃ F, Series m₀ 2 F ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℝ,
      (if 2 ∣ S.card then c (S.card / 2) * (s : ℂ) ^ (S.card - S.card / 2) * h ε s else 0) =
        F ε s := by
    split_ifs with hd
    · obtain ⟨j, hj⟩ := hd
      obtain ⟨F, hF, he⟩ := h0 j hj.symm
      refine ⟨_, hF.times (c (S.card / 2)), fun ε hε h1 s => ?_⟩
      rw [← he ε hε h1, show S.card - S.card / 2 = j by omega]
      ring
    · exact ⟨_, Series.zero, fun _ _ _ _ => rfl⟩
  have hG : ∃ G, Series m₀ 1 G ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℝ,
      (if 2 ∣ S.card ∧ 2 ≤ S.card then
        c (S.card / 2 + 1) * (s : ℂ) ^ (S.card - (S.card / 2 + 1)) * h ε s else 0) = G ε s := by
    split_ifs with hd
    · obtain ⟨⟨j, hj⟩, h3⟩ := hd
      obtain ⟨G, hG, he⟩ := h2 (j - 1) (by omega)
      refine ⟨_, hG.times (c (S.card / 2 + 1)), fun ε hε h1 s => ?_⟩
      rw [← he ε hε h1, show S.card - (S.card / 2 + 1) = j - 1 by omega]
      ring
    · exact ⟨_, Series.zero, fun _ _ _ _ => rfl⟩
  obtain ⟨F, hF, hF'⟩ := hF
  obtain ⟨G, hG, hG'⟩ := hG
  have hsum : ∀ (ε s : ℝ) (n : ℕ), (∑ j ∈ Finset.range (S.card + 1), Polynomial.C (c j *
      (s : ℂ) ^ (S.card - j) * h ε s) * Polynomial.X ^ (2 * j)).coeff n =
      if 2 ∣ n ∧ n / 2 ≤ S.card then c (n / 2) * (s : ℂ) ^ (S.card - n / 2) * h ε s else 0 := by
    intro ε s n
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hn
    · rw [Finset.sum_eq_single (n / 2)]
      · rw [ite_eq_left (by omega), mul_one]
      · intro j _ hj
        rw [ite_eq_right (by omega), mul_zero]
      · intro hj
        exact absurd (Finset.mem_range.mpr (by omega)) hj
    · refine Finset.sum_eq_zero fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [ite_eq_right (by omega), mul_zero]
  refine ⟨fun ε hε h1 => ?_, S.card, fun ε s => ∑ j ∈ Finset.range (S.card + 1),
    Polynomial.C (c j * (s : ℂ) ^ (S.card - j) * h ε s) * Polynomial.X ^ (2 * j), F, G, hF, hG,
    fun ε hε h1 s => ⟨?_, ?_, fun l hl => ?_⟩⟩
  · have hd : Continuous fun k : Fin 4 → ℝ => Minkowski.dot k k := by
      simp only [Minkowski.dot_eq]
      fun_prop
    exact (continuous_finsetProd _ fun p _ => by fun_prop).mul ((hc ε hε h1).comp hd)
  · rw [hsum, ← hF' ε hε h1]
    refine if_congr ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩ rfl rfl
  · rw [hsum, ← hG' ε hε h1, show (S.card + 2) / 2 = S.card / 2 + 1 by omega]
    exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  · beta_reduce
    rw [frame_dot hl, ← mul_assoc, hcs l s hl, Finset.sum_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- Two polynomials which agree at all nonzero real numbers are equal. -/
theorem poly_ext {p q : Polynomial ℂ} (h : ∀ l : ℝ, l ≠ 0 → p.eval (l : ℂ) = q.eval (l : ℂ)) :
    p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q ?_
  have h1 : ((fun l : ℝ => (l : ℂ)) '' Set.Ioi 0).Infinite :=
    (Set.Ioi_infinite 0).image ofReal_injective.injOn
  refine h1.mono ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l (Set.mem_Ioi.mp hl).ne'

/-- **The spectral representation of a covariant tensor** with the given components. -/
theorem Laurent.spectrum {P : Params} {W : Current}
    (hW : ∀ u v, Laurent (floor P) fun ε k => W ε k u v)
    (hcov : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → SACov (W ε)) : HasSpectrum P 1 W := by
  obtain ⟨_, D, q, F, _, hF, _, hq⟩ := hW 2 2
  obtain ⟨_, D', q', _, G, _, hG, hq'⟩ :=
    ((hW 0 0).add (hW 0 1)).add ((hW 1 0).add (hW 1 1))
  let U : Pair (floor P) 1 := ⟨F, fun ε s => -G ε s, hF, hG.neg⟩
  have hoff : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k, Minkowski.dot k k ≠ 0 → W ε k = U.tensor ε k := by
    intro ε hε h1 k hk
    set s := Minkowski.dot k k with hs
    obtain ⟨A, B, hAB⟩ := (hcov ε hε h1).exists_gk hk
    have hA : A = F ε s := by
      have h2 : q ε s = Polynomial.C A * Polynomial.X ^ D := by
        refine poly_ext fun l hl => ?_
        rw [← (hq ε hε h1 s).2.2 l hl]
        beta_reduce
        rw [hAB _ (frame_dot hl s)]
        simp only [gkTensor, frame, Minkowski.metric, Matrix.cons_val, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        simp [mul_comm]
      have h3 := (hq ε hε h1 s).1
      rw [h2] at h3
      simpa using h3
    have hB : B = G ε s := by
      have h2 : q' ε s = Polynomial.C B * Polynomial.X ^ (D' + 2) := by
        refine poly_ext fun l hl => ?_
        have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl
        rw [← (hq' ε hε h1 s).2.2 l hl]
        beta_reduce
        rw [hAB _ (frame_dot hl s)]
        simp only [gkTensor, frame, Minkowski.metric, Matrix.cons_val, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        simp
        field_simp
        ring
      have h3 := (hq' ε hε h1 s).2.1
      rw [h2] at h3
      simpa using h3
    funext u v
    rw [hAB k hs.symm, Pair.tensor_apply, ← hs, hA, hB]
    simp only [gkTensor, U]
    push_cast
    ring
  refine ⟨U, fun ε hε h1 k => ?_⟩
  have hgap : gap P 1 U ε k = U.tensor ε k := by
    funext u v
    simp [gap]
  rw [hgap]
  by_cases hk : Minkowski.dot k k = 0
  swap
  · exact hoff ε hε h1 k hk
  funext u v
  let e : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hdot : ∀ t : ℝ, Minkowski.dot (k + t • e) (k + t • e) = t * (2 * k 1 + t) := by
    intro t
    rw [Minkowski.dot_eq] at hk ⊢
    simp [e]
    linear_combination hk
  have hpath : Continuous fun t : ℝ => k + t • e := by fun_prop
  have hd : Continuous fun k : Fin 4 → ℝ => Minkowski.dot k k := by
    simp only [Minkowski.dot_eq]
    fun_prop
  have hFc := series_continuous hF hε h1
  have hGc := series_continuous hG hε h1
  have hU : Continuous fun k => U.tensor ε k u v := by
    simp only [Pair.tensor_apply, U]
    fun_prop
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t * (2 * k 1 + t) ≠ 0 := by
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ -(2 * k 1) := by
      by_cases h3 : k 1 = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [h3] using ht
      · exact eventually_nhdsWithin_of_eventually_nhds
          (isOpen_ne.mem_nhds (by simpa [eq_comm] using h3))
    filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
    exact mul_ne_zero ht0 fun h4 => ht (by linarith)
  have hl1 := (((hW u v).1 ε hε h1).comp hpath).tendsto 0
  have hl2 := (hU.comp hpath).tendsto 0
  have heq : (fun t : ℝ => U.tensor ε (k + t • e) u v) =ᶠ[𝓝[≠] 0]
      fun t => W ε (k + t • e) u v := by
    filter_upwards [hne] with t ht
    rw [hoff ε hε h1 _ (by rwa [hdot])]
  have := tendsto_nhds_unique (hl1.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    ((hl2.mono_left nhdsWithin_le_nhds).congr' heq)
  simpa using this

end

end QED.FourLoop.DressedLoop.Spectrum

end
