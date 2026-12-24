/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Local
public import QED.ThreeLoopE.SetEI1Poles

/-!
# The principal value over `u` of a row of glued words

A row is `A / (u + c) ^ k * S u`, `k = 1, 2`, where `S` is a linear combination of words in `u`
glued at the increasing list `L` of positive roots. `h8V L k c w` is the contribution of the word
`w`, in the regularized values `gluesV 0 L` of glued words at infinity.

* `h8_pv_primitive`: the principal value from a primitive that is symmetric at the roots.
* `h8_row`: the principal value of a row at `a ∈ L`. At a root other than `a` that is a pole, `S`
  has to tend to `0`.
* `h8_rows`: sums of rows.
-/

@[expose] public section

open MeasureTheory Set Filter Real Topology QED.Polylog Polynomial

namespace QED.ThreeLoopE

variable {L w : List ℝ} {G φ : ℝ → ℝ} {a c r u v : ℝ} {k : ℕ}

/-! ### From a primitive -/

/-- **The principal value from a symmetric primitive.** -/
theorem h8_pv_primitive {c₀ c₁ : ℝ} (hL : (0 :: L).Pairwise (· < ·)) (ha : a ∈ L)
    (hc : ∀ u > 0, u ∉ L → ContinuousAt φ u)
    (hd : ∀ u > 0, u ∉ L → HasDerivAt G (φ u / u) u)
    (h0 : MwordReg (𝓝[>] 0) G 0) (h1 : MwordReg atTop G v) (hG : ∀ r ∈ L, H8Sym r G)
    (hw : ∀ r ∈ L, r ≠ a → H8Weak r fun u => φ u / u)
    (e0 : MwordReg (𝓝[>] 0) φ c₀) (e1 : MwordReg atTop φ c₁) : HasPVFP φ a v := by
  have hpos (r) (hr : r ∈ L) : 0 < r := List.rel_of_pairwise_cons hL hr
  have hfin : {u | u ∈ L}.Finite := L.finite_toSet
  set O : Set ℝ := Ioi 0 \ {u | u ∈ L} with hO
  have hOo : IsOpen O := isOpen_Ioi.sdiff hfin.isClosed
  have hco : ContinuousOn φ O := fun u hu => (hc u hu.1 hu.2).continuousWithinAt
  have hmφ : AEStronglyMeasurable ((Ioi 0).indicator φ) volume := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi]
    have e : volume.restrict (Ioi (0 : ℝ)) = volume.restrict O :=
      (Measure.restrict_congr_set (sdiff_null_ae_eq_self (hfin.measure_zero _))).symm
    rw [e]
    exact hco.aestronglyMeasurable hOo.measurableSet
  have hme : AEStronglyMeasurable (fun s => φ (exp s)) volume := by
    have hS' : (exp ⁻¹' {u | u ∈ L}).Finite := hfin.preimage exp_injective.injOn
    have h := (ContinuousOn.comp hco continuous_exp.continuousOn (s := (exp ⁻¹' {u | u ∈ L})ᶜ)
      fun s hs => ⟨exp_pos s, hs⟩).aestronglyMeasurable (μ := volume) hS'.measurableSet.compl
    have hr : volume.restrict (exp ⁻¹' {u | u ∈ L})ᶜ = volume :=
      Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 (hS'.measure_zero _))
    rwa [hr] at h
  have hnear (r) (hr : r ∈ L) : ∀ᶠ u in 𝓝[≠] r, 0 < u ∧ u ∉ L := by
    have h : ({y | y ∈ L} \ {r}).Finite := hfin.sdiff
    filter_upwards [nhdsWithin_le_nhds (h.isClosed.isOpen_compl.mem_nhds (by simp)),
      self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (hpos r hr))] with y h1 h2 h3
    exact ⟨h3, fun h4 => h1 ⟨h4, h2⟩⟩
  have hint (u) (hu : 0 < u) (hua : u ≠ a) : IntegrableAtFilter φ (𝓝 u) := by
    by_cases hr : u ∈ L
    · have h2 : H8Weak u ((Ioi 0).indicator φ) := by
        refine ((hw u hr hua).mul_sym (h8Sym_diff (f := id) differentiableAt_id)).congr ?_
        filter_upwards [hnear u hr] with x hx
        rw [indicator_of_mem (mem_Ioi.2 hx.1), id, div_mul_cancel₀ _ hx.1.ne']
      obtain ⟨T, hT, hi⟩ := h2.integrableAt hmφ
      refine ⟨T ∩ Ioi 0, inter_mem hT (Ioi_mem_nhds hu), ?_⟩
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, inter_comm] at hi
      exact hi
    · have h := hco.locallyIntegrableOn (μ := volume) hOo.measurableSet u ⟨hu, hr⟩
      rwa [hOo.nhdsWithin_eq ⟨hu, hr⟩] at h
  have h := h8_pv (S := {u | u ∈ L}) (hpos a ha) hfin (fun u hu _ hu' => hd u hu hu') h0 h1
    (fun r hr _ hra => (hw r hr hra).limit (hG r hr) ((hnear r hr).mono fun u hu =>
      hd u hu.1 hu.2)) ((hG a ha).jump (hpos a ha)) fun ε hε =>
        h8_fpable_pvCut (hpos a ha) hε hme hint e0 e1
  rwa [sub_zero] at h

/-! ### One word -/

/-- The value for a double pole, from the values `V` of words. -/
noncomputable def h8V2 (V : List ℝ → ℝ) (c : ℝ) : List ℝ → ℝ
  | [] => c⁻¹
  | x :: w => open Classical in
    if x = c then h8V2 V c w else (c - x)⁻¹ * (V (x :: w) - V (c :: w))

/-- **The value of a word** against `1 / (u + c) ^ k`, `k = 1, 2`. -/
noncomputable def h8V (L : List ℝ) (k : ℕ) (c : ℝ) (w : List ℝ) : ℝ :=
  if k = 1 then gluesV 0 L (c :: w) else h8V2 (gluesV 0 L) c w

/-- The primitive for a double pole, `0` at `0`. -/
noncomputable def h8P2 (L : List ℝ) (c : ℝ) : List ℝ → ℝ → ℝ
  | [], u => c⁻¹ - (u + c)⁻¹
  | x :: w, u => -(u + c)⁻¹ * mwordGlues 0 L (x :: w) u + open Classical in
    if x = c then h8P2 L c w u
    else (c - x)⁻¹ * (mwordGlues 0 L (x :: w) u - mwordGlues 0 L (c :: w) u)

/-- The primitive of a word. -/
noncomputable def h8P (L : List ℝ) (k : ℕ) (c : ℝ) (w : List ℝ) : ℝ → ℝ :=
  if k = 1 then mwordGlues 0 L (c :: w) else h8P2 L c w

/-- The poles allowed for the order `k`. -/
def H8Pole (L : List ℝ) (k : ℕ) (c : ℝ) : Prop := k = 1 ∧ H8Let L c ∨ k = 2 ∧ 0 < c

theorem h8_let_ne (hc : H8Let L c) (hu : 0 < u) (huL : u ∉ L) :
    u + c ≠ 0 := by
  rcases hc with h | h
  · linarith
  · intro e; exact huL (by convert h using 1; linarith)

theorem H8Pole.let (h : H8Pole L k c) : H8Let L c :=
  h.elim (·.2) fun h => .inl h.2.le

theorem h8P2_deriv (hL : (0 :: L).Pairwise (· < ·)) (hc : 0 < c) (hw : ∀ x ∈ w, H8Let L x)
    (hu : 0 < u) (huL : u ∉ L) :
    HasDerivAt (h8P2 L c w) (((u + c) ^ 2)⁻¹ * mwordGlues 0 L w u) u := by
  have hne : u + c ≠ 0 := by positivity
  have hi : HasDerivAt (fun u => (u + c)⁻¹) (-((u + c) ^ 2)⁻¹) u := by
    refine ((hasDerivAt_id u).add_const c).fun_inv hne |>.congr_deriv ?_
    simp [neg_div]
  induction w with
  | nil =>
    refine (hi.const_sub c⁻¹).congr_deriv ?_
    rw [h8_glues_nil hL]; ring
  | cons x w ih =>
    have hw' : ∀ y ∈ w, H8Let L y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have h1 := h8_glues_deriv hL hw hu huL
    have hx := h8_let_ne (hw x List.mem_cons_self) hu huL
    by_cases e : x = c
    · refine ((hi.neg.mul h1).add (ih hw')).congr_of_eventuallyEq
        (.of_forall fun y => by simp [h8P2, e]) |>.congr_deriv ?_
      rw [e]
      simp only [Pi.neg_apply]
      field_simp
      ring
    · have h2 := h8_glues_deriv hL (c := c) (w := w)
        (List.forall_mem_cons.2 ⟨.inl hc.le, hw'⟩) hu huL
      refine ((hi.neg.mul h1).add ((h1.sub h2).const_mul (c - x)⁻¹)).congr_of_eventuallyEq
        (.of_forall fun y => by simp [h8P2, e]) |>.congr_deriv ?_
      have e' : c - x ≠ 0 := sub_ne_zero.2 fun h => e h.symm
      simp only [Pi.neg_apply]
      field_simp
      ring

theorem h8_inv_diff (h : r + c ≠ 0) : DifferentiableAt ℝ (fun u => (u + c)⁻¹) r :=
  (differentiableAt_id.add_const c).inv h

theorem h8P2_sym (hL : (0 :: L).Pairwise (· < ·)) (hc : 0 < c) (hw : ∀ x ∈ w, H8Let L x)
    (hr : r ∈ L) : H8Sym r (h8P2 L c w) := by
  have hr0 : 0 < r := List.rel_of_pairwise_cons hL hr
  have hi := h8_inv_diff (r := r) (c := c) (by positivity)
  induction w with
  | nil => exact h8Sym_diff (hi.const_sub c⁻¹)
  | cons x w ih =>
    have hw' : ∀ y ∈ w, H8Let L y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have h1 := (h8Sym_diff hi.neg).mul (h8_glues_sym hL hw hr)
    by_cases e : x = c
    · simpa [h8P2, e] using h1.add (ih hw')
    · have h2 := h8_glues_sym hL (w := c :: w) (List.forall_mem_cons.2 ⟨.inl hc.le, hw'⟩) hr
      have h3 := (h8Sym_const r (c - x)⁻¹).mul
        ((h8_glues_sym hL hw hr).add ((h8Sym_const r (-1)).mul h2))
      simpa [h8P2, e, sub_eq_add_neg] using h1.add h3

theorem h8P2_zero (hL : (0 :: L).Pairwise (· < ·)) (hc : 0 < c) (hw : ∀ x ∈ w, H8Let L x) :
    MwordReg (𝓝[>] 0) (h8P2 L c w) 0 := by
  have hi : MwordReg (𝓝[>] 0) (fun u => (u + c)⁻¹) c⁻¹ := by
    simpa using mwordReg_pole_zero hc 1
  induction w with
  | nil => simpa [h8P2] using (mwordReg_const _ c⁻¹).sub hi
  | cons x w ih =>
    have hw' : ∀ y ∈ w, H8Let L y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have g1 : MwordReg (𝓝[>] 0) (mwordGlues 0 L (x :: w)) 0 := by simpa using h8_glues_reg hL hw
    have h1 := (hi.const_mul (-1)).mul g1
    by_cases e : x = c
    · simpa [h8P2, e] using h1.add (ih hw')
    · have g2 : MwordReg (𝓝[>] 0) (mwordGlues 0 L (c :: w)) 0 := by
        simpa using h8_glues_reg hL (w := c :: w) (List.forall_mem_cons.2 ⟨.inl hc.le, hw'⟩)
      simpa [h8P2, e] using h1.add ((g1.sub g2).const_mul (c - x)⁻¹)

theorem h8_glues_atTop (hL : (0 :: L).Pairwise (· < ·)) (hw : ∀ x ∈ w, H8Let L x) :
    MwordReg atTop (mwordGlues 0 L w) (gluesV 0 L w) :=
  (gluesCont hL).atTop w (h8_gluesP hL hw)

theorem h8_inv_atTop (c : ℝ) : MwordReg atTop (fun u => (u + c)⁻¹) 0 := by
  simpa using (mwordReg_pole_atTop le_rfl 0).comp_sub (-c)

theorem h8P2_atTop (hL : (0 :: L).Pairwise (· < ·)) (hc : 0 < c) (hw : ∀ x ∈ w, H8Let L x) :
    MwordReg atTop (h8P2 L c w) (h8V2 (gluesV 0 L) c w) := by
  have hi := h8_inv_atTop c
  induction w with
  | nil => simpa [h8P2, h8V2] using (mwordReg_const _ c⁻¹).sub hi
  | cons x w ih =>
    have hw' : ∀ y ∈ w, H8Let L y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have g1 := h8_glues_atTop hL hw
    have h1 := (hi.const_mul (-1)).mul g1
    by_cases e : x = c
    · simpa [h8P2, h8V2, e] using h1.add (ih hw')
    · have g2 := h8_glues_atTop hL (w := c :: w) (List.forall_mem_cons.2 ⟨.inl hc.le, hw'⟩)
      simpa [h8P2, h8V2, e] using h1.add ((g1.sub g2).const_mul (c - x)⁻¹)

/-! ### One row -/

/-- The linear combination `S` of glued words. -/
noncomputable def h8S (L : List ℝ) (S : List (ℝ × List ℝ)) (u : ℝ) : ℝ :=
  (S.map fun q => q.1 * mwordGlues 0 L q.2 u).sum

theorem h8_sum_deriv {β : Type*} (S : List β) {F : β → ℝ → ℝ} {F' : β → ℝ}
    (h : ∀ q ∈ S, HasDerivAt (F q) (F' q) u) :
    HasDerivAt (fun u => (S.map fun q => F q u).sum) (S.map F').sum u := by
  induction S with
  | nil => simpa using hasDerivAt_const u (0 : ℝ)
  | cons q S ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h q List.mem_cons_self).fun_add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- **One row.** The principal value at `a`, with finite parts at `0` and at `∞`, of
`A / (u + c) ^ k` times a combination of words glued at the roots `L`. If `-c` is a root other than
`a`, the combination has to tend to `0` there. -/
theorem h8_row (hL : (0 :: L).Pairwise (· < ·)) (ha : a ∈ L) (hc : H8Pole L k c) (A : ℝ)
    (S : List (ℝ × List ℝ)) (hS : ∀ q ∈ S, ∀ x ∈ q.2, H8Let L x)
    (hv : -c ∈ L → -c ≠ a → Tendsto (h8S L S) (𝓝[≠] (-c)) (𝓝 0)) :
    HasPVFP (fun u => u * (A / (u + c) ^ k * h8S L S u)) a
      (A * (S.map fun q => q.1 * h8V L k c q.2).sum) := by
  have hpos (r) (hr : r ∈ L) : 0 < r := List.rel_of_pairwise_cons hL hr
  have hsS (r) (hr : r ∈ L) : H8Sym r (h8S L S) :=
    h8Sym_sum S fun q hq => (h8Sym_const r q.1).mul (h8_glues_sym hL (hS q hq) hr)
  have hdw (w : List ℝ) (hw : ∀ x ∈ w, H8Let L x) (u) (hu : 0 < u) (huL : u ∉ L) :
      ContinuousAt (mwordGlues 0 L w) u := by
    cases w with
    | nil => exact continuousAt_const.congr (.of_forall fun u => (h8_glues_nil hL u).symm)
    | cons x w => exact (h8_glues_deriv hL hw hu huL).continuousAt
  have hcS (u) (hu : 0 < u) (huL : u ∉ L) : ContinuousAt (h8S L S) u :=
    tendsto_list_sum S fun q hq => (hdw q.2 (hS q hq) u hu huL).const_mul q.1
  have hS0 : MwordReg (𝓝[>] 0) (h8S L S) _ :=
    mwordReg_sum S fun q hq => (h8_glues_reg hL (hS q hq)).const_mul q.1
  have hS1 : MwordReg atTop (h8S L S) _ :=
    mwordReg_sum S fun q hq => (h8_glues_atTop hL (hS q hq)).const_mul q.1
  -- the primitive of one word
  have hP (q) (hq : q ∈ S) : (∀ u > 0, u ∉ L → HasDerivAt (h8P L k c q.2)
      (((u + c) ^ k)⁻¹ * mwordGlues 0 L q.2 u) u) ∧ MwordReg (𝓝[>] 0) (h8P L k c q.2) 0 ∧
      MwordReg atTop (h8P L k c q.2) (h8V L k c q.2) ∧ ∀ r ∈ L, H8Sym r (h8P L k c q.2) := by
    rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · have hw : ∀ x ∈ c :: q.2, H8Let L x := List.forall_mem_cons.2 ⟨hc, hS q hq⟩
      simp only [h8P, h8V, ↓reduceIte, pow_one]
      exact ⟨fun u hu huL => h8_glues_deriv hL hw hu huL, by simpa using h8_glues_reg hL hw,
        h8_glues_atTop hL hw, fun r hr => h8_glues_sym hL hw hr⟩
    · have hw := hS q hq
      simp only [h8P, h8V, OfNat.ofNat_ne_one, ↓reduceIte]
      exact ⟨fun u hu huL => h8P2_deriv hL hc hw hu huL, h8P2_zero hL hc hw,
        h8P2_atTop hL hc hw, fun r hr => h8P2_sym hL hc hw hr⟩
  have hne (u) (hu : 0 < u) (huL : u ∉ L) : u + c ≠ 0 := h8_let_ne hc.let hu huL
  have hinv : MwordReg atTop (fun u => ((u + c) ^ k)⁻¹ * u) (if k = 1 then 1 else 0) := by
    have h1 : MwordReg atTop (fun u => (u + c)⁻¹ * u) 1 := by
      have h := (mwordReg_const atTop 1).sub ((h8_inv_atTop c).const_mul c)
      rw [mul_zero, sub_zero] at h
      refine h.congr ?_
      filter_upwards [eventually_gt_atTop (-c)] with u hu
      have : u + c ≠ 0 := by linarith
      field_simp
      ring
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simpa using h1
    · have h := (h8_inv_atTop c).mul h1
      simp only [zero_mul] at h
      simp only [OfNat.ofNat_ne_one, ↓reduceIte]
      refine h.congr (.of_forall fun u => ?_)
      simp only [pow_two, mul_inv, mul_assoc]
  have hzero : ∃ b, MwordReg (𝓝[>] 0) (fun u => ((u + c) ^ k)⁻¹ * u) b := by
    by_cases h0 : c = 0
    · obtain ⟨rfl, -⟩ : k = 1 ∧ H8Let L c := hc.resolve_right fun h => h.2.ne' h0
      refine ⟨1, (mwordReg_const _ 1).congr ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      have : u ≠ 0 := ne_of_gt hu
      simp [h0, this]
    · have h1 : DifferentiableAt ℝ (fun u => ((u + c) ^ k)⁻¹ * u) 0 :=
        (((differentiableAt_id.add_const c).pow k).inv (by simpa using fun h => absurd h h0)).mul
          differentiableAt_id
      exact ⟨_, mwordReg_of_hasDerivAt h1.hasDerivAt⟩
  obtain ⟨b, hzero⟩ := hzero
  have ef (u : ℝ) : ((u + c) ^ k)⁻¹ * u * (A * h8S L S u) = u * (A / (u + c) ^ k * h8S L S u) := by
    ring
  refine h8_pv_primitive (G := fun u => A * (S.map fun q => q.1 * h8P L k c q.2 u).sum) hL ha
    (fun u hu huL => ?_) (fun u hu huL => ?_) ?_ ?_ (fun r hr => ?_) (fun r hr hra => ?_)
    ((hzero.mul (hS0.const_mul A)).congr (.of_forall ef))
    ((hinv.mul (hS1.const_mul A)).congr (.of_forall ef))
  · exact continuousAt_id.mul ((continuousAt_const.div ((continuousAt_id.add
      continuousAt_const).pow k) (pow_ne_zero _ (hne u hu huL))).mul (hcS u hu huL))
  · refine ((h8_sum_deriv S fun q hq => ((hP q hq).1 u hu huL).const_mul q.1).const_mul A)
      |>.congr_deriv ?_
    have e : (S.map fun q => q.1 * (((u + c) ^ k)⁻¹ * mwordGlues 0 L q.2 u)).sum =
        ((u + c) ^ k)⁻¹ * h8S L S u := by
      rw [h8S, ← List.sum_map_mul_left]
      exact congrArg _ (List.map_congr_left fun q _ => by ring)
    rw [e, mul_div_cancel_left₀ _ hu.ne']
    ring
  · have h := (mwordReg_sum S fun q hq => (hP q hq).2.1.const_mul q.1).const_mul A
    simpa using h
  · exact (mwordReg_sum S fun q hq => (hP q hq).2.2.1.const_mul q.1).const_mul A
  · exact (h8Sym_const r A).mul (h8Sym_sum S fun q hq =>
      (h8Sym_const r q.1).mul ((hP q hq).2.2.2 r hr))
  · have hr0 := hpos r hr
    have hloc : ∀ᶠ u in 𝓝[≠] r, 0 < u := nhdsWithin_le_nhds (lt_mem_nhds hr0)
    by_cases h : r + c = 0
    · -- the pole is the root `r`
      have hrc : -c = r := by linarith
      obtain ⟨rfl, -⟩ : k = 1 ∧ H8Let L c := hc.resolve_right fun h' => by linarith [h'.2]
      have h1 := (hsS r hr).div_weak (hrc ▸ hv (hrc ▸ hr) (hrc ▸ hra))
      refine (h1.mul_sym (h8Sym_const r A)).congr ?_
      filter_upwards [hloc] with u hu
      rw [mul_div_cancel_left₀ _ hu.ne', ← hrc, sub_neg_eq_add, pow_one]
      ring
    · have h1 : DifferentiableAt ℝ (fun u => A * ((u + c) ^ k)⁻¹) r :=
        (((differentiableAt_id.add_const c).pow k).inv (pow_ne_zero _ h)).const_mul A
      refine ((h8Sym_diff h1).mul (hsS r hr)).weak.congr ?_
      filter_upwards [hloc] with u hu
      rw [mul_div_cancel_left₀ _ hu.ne', div_eq_mul_inv]

/-- **A sum of rows** `(A, c, k, S)`. -/
theorem h8_rows (hL : (0 :: L).Pairwise (· < ·)) (ha : a ∈ L)
    (R : List (ℝ × ℝ × ℕ × List (ℝ × List ℝ))) (hR : ∀ ρ ∈ R, H8Pole L ρ.2.2.1 ρ.2.1)
    (hS : ∀ ρ ∈ R, ∀ q ∈ ρ.2.2.2, ∀ x ∈ q.2, H8Let L x)
    (hv : ∀ ρ ∈ R, -ρ.2.1 ∈ L → -ρ.2.1 ≠ a →
      Tendsto (h8S L ρ.2.2.2) (𝓝[≠] (-ρ.2.1)) (𝓝 0)) :
    HasPVFP (fun u => u * (R.map fun ρ => ρ.1 / (u + ρ.2.1) ^ ρ.2.2.1 * h8S L ρ.2.2.2 u).sum) a
      (R.map fun ρ => ρ.1 * (ρ.2.2.2.map fun q => q.1 * h8V L ρ.2.2.1 ρ.2.1 q.2).sum).sum := by
  simp only [← List.sum_map_mul_left (l := R)]
  exact hasPVFP_list (List.rel_of_pairwise_cons hL ha) R fun ρ hρ =>
    h8_row hL ha (hR ρ hρ) ρ.1 ρ.2.2.2 (hS ρ hρ) (hv ρ hρ)

end QED.ThreeLoopE

end
