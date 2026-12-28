/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.HolNear

/-!
# Functions of real `(d, t)` with a holomorphic extension after multiplication by `(d - 4) ^ m`

`Ext l t₀ m f`: for `d` in the filter `l ≤ 𝓝 4` and for real `t` near `t₀`, the function
`(d - 4) ^ m f (d, t)` is the restriction of a function that is holomorphic near `(4, t₀)`.

* `Ext.of_isBigO`: if `f` is also `O((d - 4) ^ (-p))`, then `m` can be replaced by `p`. In
  particular a bounded `f` with `Ext l t₀ m f` has a holomorphic extension itself;
* `Ext.tendsto`: `f` with `Ext l t₀ 0 f` has a limit for `d → 4`, locally uniformly in `t`;
* `exists_limit`: if this holds at each `t₀ > 0`, then the limit is analytic on `(0, ∞)`;
* `exists_expansion`: the expansion in powers of `d - 4` with coefficients analytic on `(0, ∞)`.
-/

@[expose] public section

open Filter Topology Asymptotics Metric Set

namespace QED.DimReg

/-- `(d - 4) ^ m f (d, t)` has a holomorphic extension near `(4, t₀)`. -/
def Ext (l : Filter ℝ) (t₀ : ℝ) (m : ℕ) (f : ℝ × ℝ → ℂ) : Prop :=
  ∃ G, HolNear G t₀ ∧ ∀ᶠ x in l ×ˢ 𝓝 t₀, ((x.1 : ℂ) - 4) ^ m * f x = G (HolNear.cpt x)

namespace Ext

variable {l : Filter ℝ} {t₀ : ℝ} {m m' : ℕ} {f f' : ℝ × ℝ → ℂ}

theorem congr (h : Ext l t₀ m f) (hf : f =ᶠ[l ×ˢ 𝓝 t₀] f') : Ext l t₀ m f' := by
  obtain ⟨G, hG, h1⟩ := h
  refine ⟨G, hG, ?_⟩
  filter_upwards [h1, hf] with x h2 h3
  rw [← h3, h2]

theorem mono (h : Ext l t₀ m f) (hm : m ≤ m') : Ext l t₀ m' f := by
  obtain ⟨G, hG, h1⟩ := h
  refine ⟨fun p => (p.1 - 4) ^ (m' - m) * G p,
    (HolNear.left (f := fun d => (d - 4) ^ (m' - m)) (by fun_prop)).mul hG, ?_⟩
  filter_upwards [h1] with x h2
  rw [← h2, ← mul_assoc]
  change _ = ((x.1 : ℂ) - 4) ^ (m' - m) * _ * _
  rw [← pow_add, Nat.sub_add_cancel hm]

theorem of_hol {G : ℂ × ℂ → ℂ} (h : HolNear G t₀)
    (hf : ∀ᶠ x in l ×ˢ 𝓝 t₀, f x = G (HolNear.cpt x)) :
    Ext l t₀ 0 f :=
  ⟨G, h, hf.mono fun x h => by rw [pow_zero, one_mul, h]⟩

/-- A holomorphic function of the dimension. -/
theorem left {g : ℂ → ℂ} (h : ∀ᶠ d in 𝓝 (4 : ℂ), DifferentiableAt ℂ g d) :
    Ext l t₀ 0 fun x => g x.1 :=
  of_hol (.of_left h) (.of_forall fun _ => rfl)

/-- A holomorphic function of the parameter. -/
theorem right {g : ℂ → ℂ} (h : ∀ᶠ t in 𝓝 (t₀ : ℂ), DifferentiableAt ℂ g t) :
    Ext l t₀ 0 fun x => g x.2 :=
  of_hol (.of_right h) (.of_forall fun _ => rfl)

theorem const (c : ℂ) : Ext l t₀ 0 fun _ => c := of_hol (.const c) (.of_forall fun _ => rfl)

theorem zero : Ext l t₀ m fun _ => 0 := (const 0).mono (Nat.zero_le m)

theorem mul (h : Ext l t₀ m f) (h' : Ext l t₀ m' f') : Ext l t₀ (m + m') fun x => f x * f' x := by
  obtain ⟨G, hG, h1⟩ := h
  obtain ⟨G', hG', h1'⟩ := h'
  refine ⟨_, hG.mul hG', ?_⟩
  filter_upwards [h1, h1'] with x h2 h3
  rw [← h2, ← h3]
  ring

/-- The product with a function without a pole. -/
theorem mul_left (h : Ext l t₀ 0 f) (h' : Ext l t₀ m f') : Ext l t₀ m fun x => f x * f' x := by
  simpa only [zero_add] using h.mul h'

theorem add (h : Ext l t₀ m f) (h' : Ext l t₀ m f') : Ext l t₀ m fun x => f x + f' x := by
  obtain ⟨G, hG, h1⟩ := h
  obtain ⟨G', hG', h1'⟩ := h'
  refine ⟨_, hG.add hG', ?_⟩
  filter_upwards [h1, h1'] with x h2 h3
  rw [← h2, ← h3]
  ring

theorem sub (h : Ext l t₀ m f) (h' : Ext l t₀ m f') : Ext l t₀ m fun x => f x - f' x := by
  obtain ⟨G, hG, h1⟩ := h
  obtain ⟨G', hG', h1'⟩ := h'
  refine ⟨_, hG.sub hG', ?_⟩
  filter_upwards [h1, h1'] with x h2 h3
  rw [← h2, ← h3]
  ring

theorem list_sum {ι : Type*} (T : List ι) {f : ι → ℝ × ℝ → ℂ} (h : ∀ i ∈ T, Ext l t₀ m (f i)) :
    Ext l t₀ m fun x => (T.map fun i => f i x).sum := by
  induction T with
  | nil => simpa using zero
  | cons i T ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℂ} (h : ∀ i ∈ s, Ext l t₀ m (f i)) :
    Ext l t₀ m fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Functions without a pole have extensions of the inverse where the value at `(4, t₀)` is not
zero. -/
theorem inv {G : ℂ × ℂ → ℂ} (h : HolNear G t₀) (h0 : G (4, t₀) ≠ 0) :
    Ext l t₀ 0 fun x => (G (HolNear.cpt x))⁻¹ :=
  of_hol (h.inv h0) (.of_forall fun _ => rfl)

/-- **Division by a slack** `e + c (d - 4) / 2`. -/
theorem of_slack {e c : ℤ} (hc : e ≠ 0 ∨ c ≠ 0)
    (h : ∀ᶠ x in l ×ˢ 𝓝 t₀, ((e : ℂ) + c * (((x.1 : ℂ) - 4) / 2)) * f x = f' x)
    (hf : Ext l t₀ m f') (hl : l ≤ 𝓝 4) : Ext l t₀ (m + 1) f := by
  by_cases he : e = 0
  · have hc' : (c : ℂ) / 2 ≠ 0 :=
      div_ne_zero (by exact_mod_cast hc.resolve_left (not_not.2 he)) two_ne_zero
    obtain ⟨G, hG, h1⟩ := (const ((c : ℂ) / 2)⁻¹).mul_left hf
    refine ⟨G, hG, ?_⟩
    filter_upwards [h, h1] with x h2 h3
    have h5 : ((e : ℂ) + c * (((x.1 : ℂ) - 4) / 2)) * f x =
        (c : ℂ) / 2 * (((x.1 : ℂ) - 4) * f x) := by
      rw [he, Int.cast_zero]
      ring
    rw [← h3, ← h2, h5]
    rw [inv_mul_cancel_left₀ hc', pow_succ, mul_assoc]
  · have h0 : HolNear (fun p : ℂ × ℂ => (e : ℂ) + c * ((p.1 - 4) / 2)) t₀ :=
      .left (f := fun d => (e : ℂ) + c * ((d - 4) / 2)) (by fun_prop)
    have h1 : (fun p : ℂ × ℂ => (e : ℂ) + c * ((p.1 - 4) / 2)) (4, t₀) ≠ 0 := by simpa using he
    refine (((inv (l := l) h0 h1).mul_left hf).congr ?_).mono (Nat.le_succ m)
    filter_upwards [h, (HolNear.tendsto_cpt hl t₀).eventually (h0.cont.eventually_ne h1)]
      with x h2 h3
    rw [← h2]
    exact inv_mul_cancel_left₀ h3 _

/-! ### Bounded functions -/

/-- **The order of the pole decides.** -/
theorem of_isBigO [l.NeBot] (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) {p : ℕ} (h : Ext l t₀ m f)
    (hf : f =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p) : Ext l t₀ p f := by
  rcases le_total m p with hm | hm
  · exact h.mono hm
  obtain ⟨G, hG, h1⟩ := h
  have hne : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 t₀, (x.1 : ℂ) - 4 ≠ 0 :=
    (tendsto_fst.eventually h4).mono fun x h => sub_ne_zero.2 (by exact_mod_cast h)
  obtain ⟨G', hG', h2⟩ := hG.exists_div_pow hl h4 (m - p) (by
    refine (((isBigO_refl (fun x : ℝ × ℝ => ((x.1 : ℂ) - 4) ^ m) _).mul hf).congr' h1 ?_)
    filter_upwards [hne] with x hx
    rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ _ hx hm, div_eq_mul_inv])
  refine ⟨G', hG', ?_⟩
  filter_upwards [h1, (HolNear.tendsto_cpt hl t₀).eventually h2, hne] with x h3 h5 hx
  rw [← h3] at h5
  refine mul_left_cancel₀ (pow_ne_zero (m - p) hx) ?_
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm, h5]
  rfl

/-- A function without a pole has a limit. -/
theorem tendsto (hl : l ≤ 𝓝 4) {G : ℂ × ℂ → ℂ} (hG : HolNear G t₀)
    (h : ∀ᶠ x in l ×ˢ 𝓝 t₀, f x = G (HolNear.cpt x)) :
    Tendsto f (l ×ˢ 𝓝 t₀) (𝓝 (G (4, t₀))) :=
  (hG.cont.tendsto.comp (HolNear.tendsto_cpt hl t₀)).congr' (h.mono fun _ h => h.symm)

theorem isBigO_one (hl : l ≤ 𝓝 4) (h : Ext l t₀ 0 f) : f =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℂ) := by
  obtain ⟨G, hG, h1⟩ := h
  exact (tendsto hl hG (h1.mono fun x h => by rw [← h, pow_zero, one_mul])).isBigO_one ℂ

/-- The order `m` of the extension bounds the function. -/
theorem isBigO (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) (h : Ext l t₀ m f) :
    f =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ m := by
  have h1 : Ext l t₀ 0 fun x => ((x.1 : ℂ) - 4) ^ m * f x := by
    obtain ⟨G, hG, h1⟩ := h
    exact of_hol hG h1
  have h2 := (isBigO_refl (fun x : ℝ × ℝ => (((x.1 : ℂ) - 4)⁻¹) ^ m) (l ×ˢ 𝓝 t₀)).mul
    (h1.isBigO_one hl)
  refine h2.congr' ?_ (.of_forall fun x => mul_one _)
  filter_upwards [tendsto_fst.eventually h4] with x hx
  have h0 : (x.1 : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hx)
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]

/-! ### Real parts, derivatives in the parameter -/

theorem conj (h : Ext l t₀ m f) : Ext l t₀ m fun x => starRingEnd ℂ (f x) := by
  obtain ⟨G, hG, h1⟩ := h
  refine ⟨_, hG.conj, ?_⟩
  filter_upwards [h1] with x h2
  simp only [HolNear.cpt, Complex.conj_ofReal] at h2 ⊢
  rw [← h2]
  simp only [map_mul, map_pow, map_sub, Complex.conj_ofReal, Complex.conj_ofNat]

/-- The real part, as a complex number. -/
theorem re (h : Ext l t₀ m f) : Ext l t₀ m fun x => ((f x).re : ℂ) := by
  refine ((const (1 / 2)).mul_left (h.add h.conj)).congr (.of_forall fun x => ?_)
  beta_reduce
  rw [Complex.add_conj]
  push_cast
  ring

/-- **The derivatives in the parameter converge** to the derivative of the limit, for `d → 4`,
locally uniformly. -/
theorem tendsto_deriv (hl : l ≤ 𝓝 4) {G : ℂ × ℂ → ℂ} (hG : HolNear G t₀)
    (h : ∀ᶠ x in l ×ˢ 𝓝 t₀, f x = G (HolNear.cpt x)) :
    Tendsto (fun x : ℝ × ℝ => deriv (fun t : ℝ => f (x.1, t)) x.2) (l ×ˢ 𝓝 t₀)
      (𝓝 (deriv (fun t : ℝ => G (4, (t : ℂ))) t₀)) := by
  have h1 {d t : ℝ} (h2 : HolAt G ((d : ℂ), (t : ℂ))) :
      deriv (fun t : ℝ => G ((d : ℂ), (t : ℂ))) t = deriv (fun t => G ((d : ℂ), t)) (t : ℂ) :=
    (h2.right.hasDerivAt.comp_ofReal).deriv
  have h3 : deriv (fun t : ℝ => G (4, (t : ℂ))) t₀ = deriv (fun t => G (4, t)) (t₀ : ℂ) :=
    (hG.self_of_nhds.right.hasDerivAt.comp_ofReal).deriv
  rw [h3]
  refine (hG.tendsto_deriv.comp (HolNear.tendsto_cpt hl t₀)).congr' ?_
  have h4 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 t₀, ∀ᶠ t in 𝓝 x.2, f (x.1, t) = G (HolNear.cpt (x.1, t)) := by
    obtain ⟨u, hu, v, hv, h5⟩ := Filter.eventually_prod_iff.1 h
    exact Filter.eventually_prod_iff.2 ⟨u, hu, _, hv.eventually_nhds, fun hx _ hy =>
      hy.mono fun _ ht => h5 hx ht⟩
  filter_upwards [h4, (HolNear.tendsto_cpt hl t₀).eventually hG] with x h5 h6
  rw [Filter.EventuallyEq.deriv_eq h5]
  exact (h1 h6).symm

end Ext

/-! ### All parameters `t > 0` -/

section Global

variable {l : Filter ℝ} [l.NeBot] {f : ℝ × ℝ → ℂ}

/-- **The limit for `d → 4`** exists at each `t₀ > 0`, locally uniformly, and is analytic. It is
the value at `d = 4` of each holomorphic extension. -/
theorem exists_limit (hl : l ≤ 𝓝 4) (h : ∀ t₀ : ℝ, 0 < t₀ → Ext l t₀ 0 f) :
    ∃ g : ℝ → ℂ, AnalyticOnNhd ℝ g (Ioi 0) ∧
      (∀ t₀ : ℝ, 0 < t₀ → Tendsto f (l ×ˢ 𝓝 t₀) (𝓝 (g t₀))) ∧
      ∀ t₀ : ℝ, 0 < t₀ → ∀ G, HolNear G t₀ → (∀ᶠ x in l ×ˢ 𝓝 t₀, f x = G (HolNear.cpt x)) →
        ∀ᶠ t : ℝ in 𝓝 t₀, g t = G (4, (t : ℂ)) := by
  have h1 (t₀ : ℝ) (ht₀ : 0 < t₀) : ∃ v, Tendsto f (l ×ˢ 𝓝 t₀) (𝓝 v) := by
    obtain ⟨G, hG, h2⟩ := h t₀ ht₀
    exact ⟨_, Ext.tendsto hl hG (h2.mono fun x h => by rw [← h, pow_zero, one_mul])⟩
  choose! g hg using h1
  have h2 (t₀ : ℝ) (ht₀ : 0 < t₀) (G) (hG : HolNear G t₀)
      (h3 : ∀ᶠ x in l ×ˢ 𝓝 t₀, f x = G (HolNear.cpt x)) :
      ∀ᶠ t : ℝ in 𝓝 t₀, g t = G (4, (t : ℂ)) := by
    have h4 : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ᶠ x in l ×ˢ 𝓝 t, f x = G (HolNear.cpt x) := by
      obtain ⟨u, hu, v, hv, h5⟩ := Filter.eventually_prod_iff.1 h3
      filter_upwards [hv.eventually_nhds] with t ht
      exact Filter.eventually_prod_iff.2 ⟨u, hu, v, ht, h5⟩
    filter_upwards [h4, lt_mem_nhds ht₀, (Complex.continuous_ofReal.tendsto t₀).eventually
      hG.eventually] with t h5 h6 h7
    exact tendsto_nhds_unique (hg t h6) (Ext.tendsto hl h7 h5)
  refine ⟨g, fun t₀ ht₀ => ?_, hg, h2⟩
  obtain ⟨G, hG, h3⟩ := h t₀ ht₀
  have h4 := h2 t₀ ht₀ G hG (h3.mono fun x h => by rw [← h, pow_zero, one_mul])
  have h5 : AnalyticAt ℝ (fun t : ℝ => G (4, (t : ℂ))) t₀ :=
    (hG.analyticAt.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt t₀) rfl
  exact h5.congr (h4.mono fun _ h => h.symm)

/-- **The expansion in powers of `d - 4`** with coefficients that are analytic on `(0, ∞)`. The
remainder has a holomorphic extension again, so it is bounded and has a limit. -/
theorem exists_expansion (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4)
    (h : ∀ t₀ : ℝ, 0 < t₀ → Ext l t₀ 0 f) (n : ℕ) :
    ∃ (g : ℕ → ℝ → ℂ) (R : ℝ × ℝ → ℂ), (∀ k, AnalyticOnNhd ℝ (g k) (Ioi 0)) ∧
      (∀ t₀ : ℝ, 0 < t₀ → Ext l t₀ 0 R) ∧ ∀ x : ℝ × ℝ, x.1 ≠ 4 →
        f x = ∑ k ∈ Finset.range n, ((x.1 : ℂ) - 4) ^ k * g k x.2 + ((x.1 : ℂ) - 4) ^ n * R x := by
  induction n generalizing f with
  | zero => exact ⟨fun _ _ => 0, f, fun _ => analyticOnNhd_const, h, fun x _ => by simp⟩
  | succ n ih =>
    obtain ⟨g₀, hg, -, h2⟩ := exists_limit hl h
    let f₁ (x : ℝ × ℝ) : ℂ := ((x.1 : ℂ) - 4)⁻¹ * (f x - g₀ x.2)
    have hf (x : ℝ × ℝ) (hx : x.1 ≠ 4) : f x = g₀ x.2 + ((x.1 : ℂ) - 4) * f₁ x := by
      have h0 : (x.1 : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hx)
      simp only [f₁]
      rw [mul_inv_cancel_left₀ h0, add_sub_cancel]
    obtain ⟨g, R, h3, h5, h6⟩ := ih (f := f₁) fun t₀ ht₀ => by
      obtain ⟨G, hG, h3⟩ := h t₀ ht₀
      have h3' : ∀ᶠ x in l ×ˢ 𝓝 t₀, f x = G (HolNear.cpt x) :=
        h3.mono fun x h => by rw [← h, pow_zero, one_mul]
      have h7 : HolNear (fun p : ℂ × ℂ => G (4, p.2)) t₀ :=
        .of_right (f := fun t => G (4, t))
          (Complex.analyticAt_iff_eventually_differentiableAt.1 hG.analyticAt)
      obtain ⟨G', hG', h8⟩ := (hG.sub h7).exists_div (.of_forall fun t => sub_self _)
      refine .of_hol hG' ?_
      filter_upwards [h3', tendsto_snd.eventually (h2 t₀ ht₀ G hG h3'), tendsto_fst.eventually h4,
        (HolNear.tendsto_cpt hl t₀).eventually h8] with x h9 h10 h11 h12
      have h0 : (x.1 : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h11)
      simp only [f₁]
      rw [h9, h10]
      exact (congrArg _ h12).trans (inv_mul_cancel_left₀ h0 _)
    refine ⟨fun k => Nat.casesOn k g₀ g, R, fun k => ?_, h5, fun x hx => ?_⟩
    · cases k with
      | zero => exact hg
      | succ k => exact h3 k
    · rw [hf x hx, h6 x hx, Finset.sum_range_succ', mul_add, Finset.mul_sum]
      simp only [pow_succ', mul_assoc, pow_zero, one_mul]
      rw [← add_assoc, add_comm (g₀ x.2)]
      rfl

/-- **Bounded combinations.** `f` has at each `t₀ > 0` a holomorphic extension after multiplication
by some power of `d - 4`. If the real part of `f`, divided by `(d - 4) ^ k`, is bounded near each
`(4, t₀)`, then it has an expansion in powers of `d - 4` with coefficients that are analytic on
`(0, ∞)`, and the remainder has a limit. -/
theorem exists_expansion_re (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4)
    (h : ∀ t₀ : ℝ, 0 < t₀ → ∃ m, Ext l t₀ m f) {k : ℕ}
    (hb : ∀ t₀ : ℝ, 0 < t₀ → (fun x : ℝ × ℝ => (f x).re / (x.1 - 4) ^ k) =O[l ×ˢ 𝓝 t₀]
      fun _ => (1 : ℝ)) (n : ℕ) :
    ∃ (g : ℕ → ℝ → ℝ) (R : ℝ × ℝ → ℝ), (∀ i, AnalyticOnNhd ℝ (g i) (Ioi 0)) ∧
      (∀ t₀ : ℝ, 0 < t₀ → ∃ v, Tendsto R (l ×ˢ 𝓝 t₀) (𝓝 v)) ∧ ∀ x : ℝ × ℝ, x.1 ≠ 4 →
        (f x).re / (x.1 - 4) ^ k =
          ∑ i ∈ Finset.range n, (x.1 - 4) ^ i * g i x.2 + (x.1 - 4) ^ n * R x := by
  let F (x : ℝ × ℝ) : ℂ := (((f x).re / (x.1 - 4) ^ k : ℝ) : ℂ)
  have hF (t₀ : ℝ) (ht₀ : 0 < t₀) : Ext l t₀ 0 F := by
    obtain ⟨m, G, hG, h1⟩ := h t₀ ht₀
    obtain ⟨G', hG', h2⟩ := (show Ext l t₀ m f from ⟨G, hG, h1⟩).re
    refine Ext.of_isBigO (m := m + k) hl h4 ⟨G', hG', ?_⟩ ?_
    · filter_upwards [h2, tendsto_fst.eventually h4] with x h3 h5
      have h0 : (x.1 : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h5)
      rw [← h3]
      simp only [F]
      push_cast
      rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k h0)]
    · simp only [pow_zero]
      exact (Complex.isBigO_ofReal_left.2 (hb t₀ ht₀)).trans (isBigO_const_const _ one_ne_zero _)
  obtain ⟨g, R, h1, h2, h3⟩ := exists_expansion hl h4 hF n
  refine ⟨fun i t => (g i t).re, fun x => (R x).re, fun i t ht => ?_, fun t₀ ht₀ => ?_,
    fun x hx => ?_⟩
  · exact (Complex.reCLM.analyticAt _).comp (h1 i t ht)
  · obtain ⟨g', -, h5, -⟩ := exists_limit hl h2
    exact ⟨_, (Complex.continuous_re.tendsto _).comp (h5 t₀ ht₀)⟩
  · have h5 := congrArg Complex.re (h3 x hx)
    have h6 (i : ℕ) (z : ℂ) : (((x.1 : ℂ) - 4) ^ i * z).re = (x.1 - 4) ^ i * z.re := by
      rw [show ((x.1 : ℂ) - 4) ^ i = (((x.1 - 4) ^ i : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    simp only [F, Complex.ofReal_re, Complex.add_re, Complex.re_sum, h6] at h5
    exact h5

end Global

end QED.DimReg

end
