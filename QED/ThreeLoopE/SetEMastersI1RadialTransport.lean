/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RadialHyperlog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Transport to a finite scale endpoint

The finite endpoint uses a translation and a choice of orientation. At
infinite scale the reciprocal variable turns a nonzero letter into the
difference between its reciprocal and the zero letter.
-/

public section

open Set MeasureTheory
open scoped BigOperators

namespace QED.ThreeLoopE

private theorem i1RadialTail_continuous {l u b : ℝ} (hb : b ∈ Ioo l u) (w : List ℝ)
    (hw : ∀ a ∈ w, a ∉ Ioo l u) : ContinuousOn (i1RadialHyperlog b w) (Ioo l u) := by
  cases w with
  | nil => exact continuousOn_const
  | cons a t =>
    apply continuousOn_of_forall_continuousAt
    intro x hx
    exact (hasDerivAt_i1RadialHyperlog hb hx t hw).continuousAt

private theorem i1RadialConsKernel_continuous {l u b a : ℝ} (hb : b ∈ Ioo l u)
    (w : List ℝ) (hw : ∀ c ∈ a::w, c ∉ Ioo l u) :
    ContinuousOn (fun s => (s-a)⁻¹ * i1RadialHyperlog b w s) (Ioo l u) := by
  apply ContinuousOn.mul
  · exact (continuous_id.sub continuous_const).continuousOn.inv₀
      (fun s hs => sub_ne_zero.mpr (ne_of_mem_of_not_mem hs (hw a (List.mem_cons_self ..))))
  · exact i1RadialTail_continuous hb w (fun c hc => hw c (List.mem_cons_of_mem _ hc))

/-- The reciprocal parameter sends a logarithmic kernel to at most two kernels. -/
theorem i1RadialKernel_inv {x a : ℝ} (hx : x ≠ 0) (ha : x⁻¹ ≠ a) :
    (x⁻¹-a)⁻¹ * (-(x^2)⁻¹) = -x⁻¹ + if a = 0 then 0 else (x-a⁻¹)⁻¹ := by
  by_cases haz : a = 0
  · subst a
    simp only [sub_zero, inv_inv, ite_true, add_zero]
    field_simp
  · rw [ite_eq_right haz]
    have hn : x-a⁻¹ ≠ 0 := by
      intro h
      apply ha
      rw [sub_eq_zero.mp h, inv_inv]
    field_simp [hx,haz,sub_ne_zero.mpr ha,hn]
    have hb : 1-x*a ≠ 0 := by
      intro h
      apply ha
      rw [inv_eq_one_div]
      apply (div_eq_iff hx).2
      linarith
    rw [show x*a-1 = -(1-x*a) by ring]
    field_simp [hb]
    ring

/-- Transport the first letter to reciprocal scale at a positive finite pair of endpoints. -/
theorem i1RadialHyperlog_inv_cons {l u b x a : ℝ} (hl : 0 < l)
    (hb : b ∈ Ioo l u) (hx : x ∈ Ioo l u)
    (w : List ℝ) (hw : ∀ c ∈ a::w, c ∉ Ioo u⁻¹ l⁻¹) :
    i1RadialHyperlog b⁻¹ (a::w) x⁻¹ =
      ∫ t in b..x, (-t⁻¹ + if a = 0 then 0 else (t-a⁻¹)⁻¹) *
        i1RadialHyperlog b⁻¹ w t⁻¹ := by
  have H := ordConnected_Ioo.uIcc_subset hb hx
  have hmap (z : ℝ) (hz : z ∈ Ioo l u) : z⁻¹ ∈ Ioo u⁻¹ l⁻¹ := by
    exact ⟨inv_lt_inv₀ (hl.trans (hz.1.trans hz.2)) (hl.trans hz.1) |>.2 hz.2,
      inv_lt_inv₀ (hl.trans hz.1) hl |>.2 hz.1⟩
  let g (s : ℝ) := (s-a)⁻¹*i1RadialHyperlog b⁻¹ w s
  have hc : ContinuousOn g ((fun t : ℝ => t⁻¹) '' uIcc b x) := by
    exact (i1RadialConsKernel_continuous (hmap b hb) w hw).mono
      (fun _ hz => let ⟨z,hz',hz''⟩ := hz; hz'' ▸ hmap z (H hz'))
  have hder (t : ℝ) (ht : t ∈ uIcc b x) := hasDerivAt_inv (hl.trans (H ht).1).ne'
  have hd : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (uIcc b x) :=
    ((continuous_id.pow 2).continuousOn.inv₀
      (fun t ht => pow_ne_zero _ (hl.trans (H ht).1).ne')).neg
  change (∫ t in b⁻¹..x⁻¹, g t) = _
  rw [← intervalIntegral.integral_comp_mul_deriv' hder hd hc]
  apply intervalIntegral.integral_congr
  intro t ht
  have hne : t⁻¹ ≠ a := ne_of_mem_of_not_mem (hmap t (H ht)) (hw a (List.mem_cons_self ..))
  calc
    (g ∘ fun z : ℝ => z⁻¹) t * -(t^2)⁻¹ =
        ((t⁻¹-a)⁻¹ * -(t^2)⁻¹) * i1RadialHyperlog b⁻¹ w t⁻¹ := by
      unfold g
      simp only [Function.comp_apply]
      ring
    _ = _ := by rw [i1RadialKernel_inv (hl.trans (H ht).1).ne' hne]

/-- At a finite endpoint a translation and orientation simply shift the first letter. -/
theorem i1RadialHyperlog_affine_cons {l u b x a e c : ℝ} (hc : c ≠ 0)
    (hb : e+c*b ∈ Ioo l u) (hx : e+c*x ∈ Ioo l u) (w : List ℝ)
    (hw : ∀ z ∈ a::w, z ∉ Ioo l u) :
    i1RadialHyperlog (e+c*b) (a::w) (e+c*x) =
      ∫ t in b..x, (t-(a-e)/c)⁻¹ * i1RadialHyperlog (e+c*b) w (e+c*t) := by
  let g (s : ℝ) := (s-a)⁻¹ * i1RadialHyperlog (e+c*b) w s
  have H (t : ℝ) (ht : t ∈ uIcc b x) : e+c*t ∈ Ioo l u := by
    apply ordConnected_Ioo.uIcc_subset hb hx
    rcases le_total 0 c with h | h
    · have hmon : Monotone (fun z : ℝ => e+c*z) := fun _ _ hab =>
        add_le_add_right (mul_le_mul_of_nonneg_left hab h) e
      exact hmon.mapsTo_uIcc ht
    · have hanti : Antitone (fun z : ℝ => e+c*z) := fun _ _ hab =>
        add_le_add_right (mul_le_mul_of_nonpos_left hab h) e
      exact hanti.mapsTo_uIcc ht
  have hg : ContinuousOn g ((fun t : ℝ => e+c*t) '' uIcc b x) := by
    exact (i1RadialConsKernel_continuous hb w hw).mono
      (fun _ hz => let ⟨t,ht,ht'⟩ := hz; ht' ▸ H t ht)
  have hder (t : ℝ) (_ : t ∈ uIcc b x) : HasDerivAt (fun z => e+c*z) c t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).const_add e
  change (∫ t in (e+c*b)..(e+c*x), g t) = _
  rw [← intervalIntegral.integral_comp_mul_deriv' hder continuousOn_const hg]
  apply intervalIntegral.integral_congr
  intro t ht
  have hn : e+c*t-a ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem (H t ht) (hw a (List.mem_cons_self ..)))
  have he : e+c*t-a = c*(t-(a-e)/c) := by
    field_simp
    ring
  unfold g
  simp only [Function.comp_apply, he, mul_inv]
  field_simp [hc,show t-(a-e)/c ≠ 0 from fun z => hn (by rw [he,z,mul_zero])]


/-- Substitute an affine endpoint coordinate in all letters. -/
theorem i1RadialHyperlog_affine_word {l u b x e c : ℝ} (hc : c ≠ 0)
    (hb : e+c*b ∈ Ioo l u) (hx : e+c*x ∈ Ioo l u)
    (w : List ℝ) (hw : ∀ a ∈ w, a ∉ Ioo l u) :
    i1RadialHyperlog (e+c*b) w (e+c*x) =
      i1RadialHyperlog b (w.map (fun a => (a-e)/c)) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [i1RadialHyperlog_affine_cons hc hb hx w hw]
    simp only [List.map_cons]
    change _ = ∫ t in b..x, (t-(a-e)/c)⁻¹ * i1RadialHyperlog b (w.map _) t
    apply intervalIntegral.integral_congr
    intro t ht
    have H : e+c*t ∈ Ioo l u := by
      apply ordConnected_Ioo.uIcc_subset hb hx
      rcases le_total 0 c with h | h
      · have hm : Monotone (fun z : ℝ => e+c*z) := fun _ _ hab =>
          add_le_add_right (mul_le_mul_of_nonneg_left hab h) e
        exact hm.mapsTo_uIcc ht
      · have hm : Antitone (fun z : ℝ => e+c*z) := fun _ _ hab =>
          add_le_add_right (mul_le_mul_of_nonpos_left hab h) e
        exact hm.mapsTo_uIcc ht
    dsimp only
    rw [ih H (fun r hr => hw r (List.mem_cons_of_mem _ hr))]

/-- Expand reciprocal substitution in a word into a finite signed sum of words. -/
@[expose] noncomputable def i1RadialInvertWord : List ℝ → List (ℝ × List ℝ)
  | [] => [(1,[])]
  | a::w =>
    let L := i1RadialInvertWord w
    (L.map (fun p => (-p.1, 0::p.2))) ++
      (if a = 0 then [] else L.map (fun p => (p.1, a⁻¹::p.2)))

/-- Evaluate a finite weighted sum of normalized words. -/
@[expose] noncomputable def i1RadialLinearWords (b : ℝ) (L : List (ℝ × List ℝ)) (x : ℝ) : ℝ :=
  (L.map (fun p => p.1*i1RadialHyperlog b p.2 x)).sum

private theorem i1RadialInvertWord_avoids {l u : ℝ} (hl : 0 < l)
    (w : List ℝ) (hw : ∀ r ∈ w, r ∉ Ioo u⁻¹ l⁻¹) :
    ∀ p ∈ i1RadialInvertWord w, ∀ r ∈ p.2, r ∉ Ioo l u := by
  induction w with
  | nil =>
    simp [i1RadialInvertWord]
  | cons a w ih =>
    have htail : ∀ r ∈ w, r ∉ Ioo u⁻¹ l⁻¹ := fun r hr => hw r (List.mem_cons_of_mem _ hr)
    intro p hp
    simp only [i1RadialInvertWord, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact fun hz => (not_lt_of_ge hl.le) hz.1
      · exact ih htail q hq r hr
    · by_cases h : a = 0
      · simp [h] at hp
      rw [ite_eq_right h] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · intro hz
        have hia : a⁻¹ ∈ Ioo l u := hz
        apply hw a (List.mem_cons_self ..)
        have hmaps : (a⁻¹)⁻¹ ∈ Ioo u⁻¹ l⁻¹ :=
          ⟨(inv_lt_inv₀ (hl.trans (hia.1.trans hia.2)) (hl.trans hia.1)).2 hia.2,
            (inv_lt_inv₀ (hl.trans hia.1) hl).2 hia.1⟩
        simpa only [inv_inv] using hmaps
      · exact ih htail q hq r hr

private theorem i1RadialLinearWords_integral {l u b x a : ℝ} (hb : b ∈ Ioo l u)
    (hx : x ∈ Ioo l u) (ha : a ∉ Ioo l u)
    (L : List (ℝ × List ℝ)) (hL : ∀ p ∈ L, ∀ r ∈ p.2, r ∉ Ioo l u) :
    (∫ t in b..x, (t-a)⁻¹*i1RadialLinearWords b L t) =
      i1RadialLinearWords b (L.map (fun p => (p.1,a::p.2))) x := by
  have hh (t : ℝ) :
      i1RadialLinearWords b L t = ∑ i : Fin L.length, L[i.1].1*i1RadialHyperlog b L[i.1].2 t := by
    exact (Fin.sum_univ_fun_getElem _ _).symm
  simp_rw [hh, Finset.mul_sum]
  have hI (p : ℝ × List ℝ) (hp : p ∈ L) :
      IntervalIntegrable (fun t => (t-a)⁻¹*(p.1*i1RadialHyperlog b p.2 t)) volume b x := by
    have hc := (i1RadialConsKernel_continuous hb p.2 (a := a) (by
      intro r hr
      exact (List.mem_cons.mp hr).elim (fun h => h ▸ ha) (hL p hp r))).const_mul p.1
    have h' : ContinuousOn (fun t => (t-a)⁻¹*(p.1*i1RadialHyperlog b p.2 t)) (Ioo l u) := by
      convert hc using 1
      funext t
      ring
    exact (h'.mono (ordConnected_Ioo.uIcc_subset hb hx)).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum (fun i _ => hI L[i.1] (List.getElem_mem _))]
  unfold i1RadialLinearWords
  rw [List.map_map, ← Fin.sum_univ_fun_getElem L]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ t in b..x, (t-a)⁻¹*(L[i.1].1*i1RadialHyperlog b L[i.1].2 t)) =
    L[i.1].1 * i1RadialHyperlog b (a::L[i.1].2) x
  rw [show (fun t => (t-a)⁻¹ * (L[i.1].1*i1RadialHyperlog b L[i.1].2 t)) =
      (fun t => L[i.1].1*((t-a)⁻¹*i1RadialHyperlog b L[i.1].2 t)) by
    funext t
    ring]
  rw [intervalIntegral.integral_const_mul]
  rfl

/-- Substitution by the reciprocal scale in every letter, normalized at the reciprocal base. -/
theorem i1RadialHyperlog_inverse_word {l u b x : ℝ} (hl : 0 < l)
    (hb : b ∈ Ioo l u) (hx : x ∈ Ioo l u) (w : List ℝ)
    (hw : ∀ r ∈ w, r ∉ Ioo u⁻¹ l⁻¹) :
    i1RadialHyperlog b⁻¹ w x⁻¹ = i1RadialLinearWords b (i1RadialInvertWord w) x := by
  induction w generalizing x with
  | nil => simp [i1RadialInvertWord, i1RadialLinearWords, i1RadialHyperlog]
  | cons a w ih =>
    rw [i1RadialHyperlog_inv_cons hl hb hx w hw]
    have ht : ∀ r ∈ w, r ∉ Ioo u⁻¹ l⁻¹ := fun r hr => hw r (List.mem_cons_of_mem _ hr)
    rw [intervalIntegral.integral_congr (fun t hm =>
      congrArg (fun q => (-t⁻¹ + if a=0 then 0 else (t-a⁻¹)⁻¹)*q)
        (ih (ordConnected_Ioo.uIcc_subset hb hx hm) ht))]
    let L := i1RadialInvertWord w
    have hL := i1RadialInvertWord_avoids hl w ht
    have hz : (0 : ℝ) ∉ Ioo l u := fun h => (not_lt_of_ge hl.le) h.1
    have hc (r : ℝ) (hr : r ∉ Ioo l u) :
        IntervalIntegrable (fun t => (t-r)⁻¹*i1RadialLinearWords b L t) volume b x := by
      simp_rw [i1RadialLinearWords, ← Fin.sum_univ_fun_getElem L, Finset.mul_sum]
      refine (continuousOn_finsetSum (Finset.univ : Finset (Fin L.length)) ?_).intervalIntegrable
      intro i _
      have hc := (i1RadialConsKernel_continuous hb L[i.1].2 (a := r) (by
        intro j hj
        exact (List.mem_cons.mp hj).elim (fun h => h ▸ hr)
          (fun h => hL L[i.1] (List.getElem_mem _) j h))).const_mul L[i.1].1
      have h' : ContinuousOn (fun t => (t-r)⁻¹*(L[i.1].1*i1RadialHyperlog b L[i.1].2 t))
          (Ioo l u) := by
        convert hc using 1
        funext t
        ring
      exact h'.mono (ordConnected_Ioo.uIcc_subset hb hx)
    have hN :
        i1RadialLinearWords b (L.map (fun p => (-p.1,0::p.2))) x =
          -i1RadialLinearWords b (L.map (fun p => (p.1,0::p.2))) x := by
      induction L with
      | nil => simp [i1RadialLinearWords]
      | cons p L ih =>
        simp only [i1RadialLinearWords, List.map_cons, List.sum_cons, neg_mul] at ih ⊢
        rw [ih, neg_add]
    by_cases h : a = 0
    · simp only [h, ite_true, add_zero, i1RadialInvertWord, List.append_nil]
      change (∫ t in b..x, -t⁻¹*i1RadialLinearWords b L t) = _
      simp only [neg_mul]
      have H := i1RadialLinearWords_integral hb hx hz L hL
      simp only [sub_zero] at H
      rw [intervalIntegral.integral_neg, hN, H]
    · have ha : a⁻¹ ∉ Ioo l u := by
        intro hp
        apply hw a (List.mem_cons_self ..)
        have H : (a⁻¹)⁻¹ ∈ Ioo u⁻¹ l⁻¹ :=
          ⟨(inv_lt_inv₀ (hl.trans (hp.1.trans hp.2)) (hl.trans hp.1)).2 hp.2,
            (inv_lt_inv₀ (hl.trans hp.1) hl).2 hp.1⟩
        simpa only [inv_inv] using H
      simp only [i1RadialInvertWord, ite_eq_right h]
      change (∫ t in b..x, (-t⁻¹+(t-a⁻¹)⁻¹)*i1RadialLinearWords b L t) = _
      simp only [add_mul, neg_mul]
      rw [intervalIntegral.integral_add
        (by simpa only [sub_zero, Pi.neg_def] using (hc 0 hz).neg) (hc a⁻¹ ha),
        intervalIntegral.integral_neg]
      simp only [i1RadialLinearWords, List.map_append, List.sum_append]
      change _ = i1RadialLinearWords b (L.map (fun p => (-p.1,0::p.2))) x +
        i1RadialLinearWords b (L.map (fun p => (p.1,a⁻¹::p.2))) x
      have H := i1RadialLinearWords_integral hb hx hz L hL
      simp only [sub_zero] at H
      rw [hN, ← H, ← i1RadialLinearWords_integral hb hx ha L hL]
      rfl

end QED.ThreeLoopE
