/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RadialEndpointProduct
public import QED.ThreeLoopE.SetEMastersI1RadialTransport
public import QED.ThreeLoopE.SetEMastersI1RadialWord
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Laurent-log expansions of radial word endpoints

Finite endpoints use affine substitutions. The right infinite endpoint
uses the reciprocal substitution and its induced finite sum of words.
Every rational coefficient stays meromorphic in the local coordinate.
-/

public section

open Set Filter Topology Polynomial
open scoped BigOperators

namespace QED.ThreeLoopE

private theorem i1Radial_meromorphic_polynomial {e : ℝ → ℝ} (he : MeromorphicAt e 0)
    (P : ℝ[X]) : MeromorphicAt (fun t => P.eval (e t)) 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, ← Pi.add_def] using hp.add hq
  | monomial n c =>
    simp only [eval_monomial]
    exact (MeromorphicAt.const c 0).mul (he.pow n)

private theorem i1Radial_meromorphic_coefficient (S : Finset ℝ) (W : I1RadialWord)
    {e : ℝ → ℝ} (he : MeromorphicAt e 0) :
    MeromorphicAt (fun t => W.numerator.eval (e t) / ∏ r ∈ S, (e t-r)^W.order r) 0 := by
  apply (i1Radial_meromorphic_polynomial he W.numerator).div
  induction S using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty]; exact MeromorphicAt.const 1 0
  | cons r S hr ih =>
    simp only [Finset.prod_cons]
    exact ((he.sub (MeromorphicAt.const r 0)).pow _).mul ih

private theorem i1Radial_expansion_linear_sum {R : ℝ → ℝ} (hR : MeromorphicAt R 0)
    {b a : ℝ} (hb : b ∈ Ioo (0 : ℝ) a) (L : List (ℝ × List ℝ))
    (hL : ∀ p ∈ L, ∀ r ∈ p.2, r ∉ Ioo (0 : ℝ) a) :
    i1RadialEndpointExpansion (fun t => R t * i1RadialLinearWords b L t) := by
  induction L with
  | nil => simpa only [i1RadialLinearWords, List.map_nil, List.sum_nil, mul_zero] using
      i1RadialEndpointExpansion.zero
  | cons p L ih =>
    have hp := i1RadialEndpointExpansion.mul_word hR hb p.2
      (hL p (List.mem_cons_self ..))
    apply ((hp.const_mul p.1).add (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))).congr
    apply Eventually.of_forall
    intro t
    simp only [i1RadialLinearWords, List.map_cons, List.sum_cons]
    ring

private theorem i1Radial_expansion_wordSum (S : Finset ℝ) (b : ℝ) (W : List I1RadialWord)
    (e : ℝ → ℝ) (h : ∀ a ∈ W, i1RadialEndpointExpansion (fun t => i1RadialWordEval S b a (e t))) :
    i1RadialEndpointExpansion (fun t => i1RadialWordSum S b W (e t)) := by
  induction W with
  | nil => exact i1RadialEndpointExpansion.zero
  | cons w W ih =>
    exact ((h w (List.mem_cons_self ..)).add
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))).congr
      (Eventually.of_forall fun t => (i1RadialWordSum_cons S b (e t) w W).symm)

/-- Expanding the word sum after an affine change gives the finite endpoint germ. -/
theorem i1RadialEndpointExpansion.affine_words (S : Finset ℝ) (W : List I1RadialWord)
    {l u b a e c : ℝ} (hc : c ≠ 0) (hb : b ∈ Ioo (0 : ℝ) a)
    (hmap : ∀ t ∈ Ioo (0 : ℝ) a, e+c*t ∈ Ioo l u)
    (hS : ∀ r ∈ S, r ∉ Ioo l u) (hW : ∀ w ∈ W, ∀ r ∈ w.letters, r ∈ S) :
    i1RadialEndpointExpansion (fun t => i1RadialWordSum S (e+c*b) W (e+c*t)) := by
  apply i1Radial_expansion_wordSum
  intro w hw
  let R (t : ℝ) := w.numerator.eval (e+c*t) / ∏ r ∈ S, (e+c*t-r)^w.order r
  let L := w.letters.map (fun r => (r-e)/c)
  have he : AnalyticAt ℝ (fun t : ℝ => e+c*t) 0 := by fun_prop
  have hR : MeromorphicAt R 0 := i1Radial_meromorphic_coefficient S w he.meromorphicAt
  have havoid (r : ℝ) (hr : r ∈ w.letters) := hS r (hW w hw r hr)
  have hL : ∀ r ∈ L, r ∉ Ioo (0 : ℝ) a := by
    intro r hr hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    apply havoid q hq
    have H := hmap _ hm
    have hq' : e+c*((q-e)/c)=q := by field_simp; ring
    rwa [hq'] at H
  apply (i1RadialEndpointExpansion.mul_word hR hb L hL).congr
  filter_upwards [Ioo_mem_nhdsGT (hb.1.trans hb.2)] with t ht
  simp only [i1RadialWordEval, R, L,
    i1RadialHyperlog_affine_word hc (hmap b hb) (hmap t ht) w.letters havoid]

private theorem i1RadialInvertWord_avoids_zero {u : ℝ} (hu : 0 < u)
    (w : List ℝ) (hw : ∀ r ∈ w, r ∉ Ioi u⁻¹) :
    ∀ p ∈ i1RadialInvertWord w, ∀ r ∈ p.2, r ∉ Ioo (0 : ℝ) u := by
  induction w with
  | nil => simp [i1RadialInvertWord]
  | cons a w ih =>
    have ih := ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))
    intro p hp
    simp only [i1RadialInvertWord, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      intro r hr
      exact (List.mem_cons.mp hr).elim
        (fun h => h ▸ fun hz => lt_irrefl _ hz.1) (ih q hq r)
    · by_cases h : a = 0
      · simp [h] at hp
      rw [ite_eq_right h] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · intro hz
        apply hw a (List.mem_cons_self ..)
        have h := (inv_lt_inv₀ hu hz.1).2 hz.2
        simpa only [mem_Ioi, inv_inv] using h
      · exact ih q hq r hr

/-- Reciprocal substitution gives the Laurent-log expansion at the right infinite endpoint. -/
theorem i1RadialEndpointExpansion.inverse_words (S : Finset ℝ) (W : List I1RadialWord)
    {b a : ℝ} (hb : b ∈ Ioo (0 : ℝ) a)
    (hS : ∀ r ∈ S, r ∉ Ioi a⁻¹) (hW : ∀ w ∈ W, ∀ r ∈ w.letters, r ∈ S) :
    i1RadialEndpointExpansion (fun t => i1RadialWordSum S b⁻¹ W t⁻¹) := by
  apply i1Radial_expansion_wordSum
  intro w hw
  let R (t : ℝ) := w.numerator.eval t⁻¹ / ∏ r ∈ S, (t⁻¹-r)^w.order r
  have hR : MeromorphicAt R 0 :=
    i1Radial_meromorphic_coefficient S w (MeromorphicAt.id (0 : ℝ)).inv
  have havoid (r : ℝ) (hr : r ∈ w.letters) := hS r (hW w hw r hr)
  have ha := hb.1.trans hb.2
  apply (i1Radial_expansion_linear_sum hR hb _ (i1RadialInvertWord_avoids_zero ha _ havoid)).congr
  filter_upwards [Ioo_mem_nhdsGT ha] with t ht
  have hlow : 0 < min t b / 2 := half_pos (lt_min ht.1 hb.1)
  have hb' : b ∈ Ioo (min t b / 2) a := ⟨by linarith [min_le_right t b, hb.1], hb.2⟩
  have ht' : t ∈ Ioo (min t b / 2) a := ⟨by linarith [min_le_left t b, ht.1], ht.2⟩
  have H := i1RadialHyperlog_inverse_word hlow hb' ht' w.letters
    (fun r hr hr' => havoid r hr hr'.1)
  simp only [i1RadialWordEval, R, H]

end QED.ThreeLoopE
