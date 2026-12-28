/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.HolExt

/-!
# The coefficients of the negative powers of `d - 4` vanish at all parameters or at none

A function with `Ext l t₀ m f` has near `t₀` an expansion in powers of `d - 4` that begins with
`(d - 4) ^ (-m)`, and the coefficients are analytic in the parameter.

* `Ext.of_frequently`: if `f` is bounded for `d → 4` at parameters that accumulate at `t₀`, each
  for itself, then the coefficients of the negative powers vanish near `t₀`, so `f` has a
  holomorphic extension;
* `Ext.isBigO_of_finite`: the case in which only finitely many parameters are left out.
-/

@[expose] public section

open Filter Topology Asymptotics Set

namespace QED.DimReg.Ext

variable {l : Filter ℝ} [l.NeBot] {t₀ : ℝ} {m : ℕ} {f : ℝ × ℝ → ℂ}

/-- **The poles at `d = 4` vanish** if `f` is bounded for `d → 4` at parameters that accumulate at
`t₀`. The bounds may depend on the parameter. -/
theorem of_frequently (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) (h : Ext l t₀ m f)
    (hb : ∃ᶠ t in 𝓝[≠] t₀, (fun d => f (d, t)) =O[l] fun _ => (1 : ℝ)) : Ext l t₀ 0 f := by
  induction m with
  | zero => exact h
  | succ m ih =>
    refine ih ?_
    obtain ⟨G, hG, h1⟩ := h
    have hd : Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) :=
      ((Complex.continuous_ofReal.sub continuous_const).tendsto' (4 : ℝ) (0 : ℂ)
        (by simp)).mono_left hl
    have h2 : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ᶠ d : ℝ in l,
        ((d : ℂ) - 4) ^ (m + 1) * f (d, t) = G ((d : ℂ), (t : ℂ)) := by
      obtain ⟨u, hu, v, hv, h5⟩ := Filter.eventually_prod_iff.1 h1
      exact hv.mono fun t ht => hu.mono fun d hd => h5 hd ht
    have h3 : ∀ᶠ t : ℝ in 𝓝 t₀, HolNear G t :=
      (Complex.continuous_ofReal.tendsto t₀).eventually hG.eventually
    -- the leading coefficient vanishes where `f` is bounded
    have h5 : ∃ᶠ t : ℝ in 𝓝[≠] t₀, G (4, (t : ℂ)) = 0 := by
      refine (hb.and_eventually ((h2.and h3).filter_mono nhdsWithin_le_nhds)).mono ?_
      rintro t ⟨a1, a2, a3⟩
      have b1 : Tendsto (fun d : ℝ => G ((d : ℂ), (t : ℂ))) l (𝓝 (G (4, (t : ℂ)))) := by
        refine a3.cont.tendsto.comp (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
        exact ((Complex.continuous_ofReal.tendsto' (4 : ℝ) (4 : ℂ) (by simp))).mono_left hl
      have b2 : Tendsto (fun d : ℝ => ((d : ℂ) - 4) ^ (m + 1) * f (d, t)) l (𝓝 0) := by
        have c1 : Tendsto (fun d : ℝ => ((d : ℂ) - 4) ^ (m + 1)) l (𝓝 0) := by
          simpa using hd.pow (m + 1)
        have c2 := (isLittleO_one_iff ℝ).2 c1
        exact (isLittleO_one_iff ℝ).1 (by simpa using c2.mul_isBigO a1)
      exact tendsto_nhds_unique b1 (b2.congr' a2)
    -- it is analytic, so it vanishes near `t₀`
    have h6 : ∀ᶠ t : ℂ in 𝓝 (t₀ : ℂ), G (4, t) = 0 := by
      refine hG.analyticAt.frequently_zero_iff_eventually_zero.1 ?_
      have h7 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
        Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => by
          simpa using ht
      exact h7.frequently h5
    obtain ⟨G', hG', h7⟩ := hG.exists_div h6
    refine ⟨G', hG', ?_⟩
    filter_upwards [h1, (HolNear.tendsto_cpt hl t₀).eventually h7, tendsto_fst.eventually h4]
      with x b1 b2 b3
    have h0 : (x.1 : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast b3)
    refine mul_left_cancel₀ h0 ?_
    rw [← mul_assoc, ← pow_succ', b1, b2]
    rfl

/-- Points outside a finite set accumulate everywhere. -/
theorem frequently_notMem {B : Set ℝ} (hB : B.Finite) {p : ℝ → Prop} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t ∉ B → p t) : ∃ᶠ t in 𝓝[≠] t₀, p t := by
  have h1 : ∀ᶠ t in 𝓝[≠] t₀, t ∉ B := by
    have h2 : (B \ {t₀})ᶜ ∈ 𝓝 t₀ :=
      (hB.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t h3 h4 h5
    exact h3 ⟨h5, h4⟩
  refine Eventually.frequently ?_
  filter_upwards [h1, nhdsWithin_le_nhds (lt_mem_nhds ht₀)] with t h3 h4
  exact h t h4 h3

/-- **Bounded outside a finite set, so bounded everywhere**, locally uniformly in the parameter. -/
theorem isBigO_of_finite (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) (h : Ext l t₀ m f)
    (ht₀ : 0 < t₀) {B : Set ℝ} (hB : B.Finite)
    (hb : ∀ t : ℝ, 0 < t → t ∉ B → (fun d => f (d, t)) =O[l] fun _ => (1 : ℝ)) :
    f =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℝ) :=
  ((h.of_frequently hl h4 (frequently_notMem hB ht₀ hb)).isBigO_one hl).trans
    (isBigO_const_const _ one_ne_zero _)

end QED.DimReg.Ext

end
