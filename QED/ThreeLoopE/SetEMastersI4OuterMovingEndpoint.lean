/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterMovingParameter
public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalEndpoint
public import QED.ThreeLoopE.SetEMastersI4OuterTransportVariation

/-!
# Set (e), master I₄: the normalized moving-endpoint differential

At the midpoint the two reciprocal charts are related by reflection.
Their logarithmic gap derivatives agree. Chen transport therefore
gives the endpoint differential with the initial and final roots as
the two boundary letters.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- The normalized finite endpoint word of a moving reciprocal chart. -/
noncomputable def i4OuterMovingEndpoint (r : ℝ → α → ℝ) (a b : α) (w : List α) (y : ℝ) : ℝ :=
  i4OuterWordTransport (fun u z => i4OuterMovingWord r a u z (1 / 2))
    (fun u z => i4OuterMovingWord (fun t e => 1 - r t e) b u z (1 / 2)) [] w y

omit [DecidableEq α] in
private theorem i4_outer_gap_sum_congr_value {l : α → α → ℝ} {a b : α}
    {F G : List α → ℝ → ℝ} {x y : ℝ} (h : ∀ w, F w x = G w y) (w : List α) :
    i4OuterWordGapSum l a b F w x = i4OuterWordGapSum l a b G w y := by
  induction w generalizing F G b with
  | nil => rfl
  | cons c w ih =>
    simp only [i4OuterWordGapSum, h]
    rw [ih (b := c) (fun u => h (c :: u))]

private theorem i4_outer_moving_startgap_eq (r v : ℝ → α → ℝ) (a : α)
    (w : List α) (y t : ℝ) :
    i4OuterMovingVariation r v a w y t =
      i4OuterWordStartGapSum (i4OuterGapVariation (r y) (v y)) a
        (fun e => -v y e * (t - r y e)⁻¹) (fun u z => i4OuterMovingWord r a u z t) w y := by
  cases w with
  | nil => rfl
  | cons c w =>
    simp only [i4OuterMovingVariation, i4OuterWordVariation, i4OuterWordStartGapSum]
    congr 1
    refine i4_outer_gap_sum_congr_value ?_ w
    intro u
    rfl

omit [DecidableEq α] in
private theorem i4_outer_gap_variation_reflect (r v : α → ℝ) :
    i4OuterGapVariation (fun a => 1 - r a) (fun a => -v a) = i4OuterGapVariation r v := by
  funext a b
  unfold i4OuterGapVariation
  change (-v a - -v b) / ((1 - r a) - (1 - r b)) = _
  rw [show -v a - -v b = -(v a - v b) by ring,
    show (1 - r a) - (1 - r b) = -(r a - r b) by ring, neg_div_neg_eq]

theorem i4_outer_moving_endpoint_hasDerivAt {r v : ℝ → α → ℝ} {a b : α}
    {p q : ℝ}
    (hr : ∀ y ∈ Ioo p q, ∀ e, HasDerivAt (fun z => r z e) (v y e) y)
    (hv : ∀ e, ContinuousOn (fun y => v y e) (Ioo p q))
    (hinj : ∀ y ∈ Ioo p q, Function.Injective (r y))
    (ha : ∀ y ∈ Ioo p q, r y a = 0) (hva : ∀ y ∈ Ioo p q, v y a = 0)
    (hb : ∀ y ∈ Ioo p q, r y b = 1) (hvb : ∀ y ∈ Ioo p q, v y b = 0)
    (hno : ∀ y ∈ Ioo p q, ∀ e, r y e ∉ Ioo 0 1)
    (w : List α) {y : ℝ} (hy : y ∈ Ioo p q) :
    HasDerivAt (i4OuterMovingEndpoint r a b w)
      (i4OuterWordGapSum (i4OuterGapVariation (r y) (v y)) a b
        (i4OuterMovingEndpoint r a b) w y) y := by
  let r' := fun z e => 1 - r z e
  let v' := fun z e => -v z e
  let M := fun e => -v y e * ((1 / 2 : ℝ) - r y e)⁻¹
  let l := i4OuterGapVariation (r y) (v y)
  let F := fun w z => i4OuterMovingWord r a w z (1 / 2)
  let G := fun w z => i4OuterMovingWord r' b w z (1 / 2)
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hF (w : List α) : HasDerivAt (F w) (i4OuterWordStartGapSum l a M F w y) y :=
    (i4_outer_moving_word_hasDerivAt_param hr hv hinj ha hva hno w hy ht).congr_deriv
      (i4_outer_moving_startgap_eq r v a w y (1 / 2))
  have hr' (z : ℝ) (hz : z ∈ Ioo p q) (e : α) : HasDerivAt (fun u => r' u e) (v' z e) z :=
    (hr z hz e).const_sub 1
  have hinj' (z : ℝ) (hz : z ∈ Ioo p q) : Function.Injective (r' z) := fun _ _ h =>
    hinj z hz (sub_right_inj.mp h)
  have hno' (z : ℝ) (hz : z ∈ Ioo p q) (e : α) : r' z e ∉ Ioo 0 1 := by
    intro h
    change 1 - r z e ∈ Ioo (0 : ℝ) 1 at h
    exact hno z hz e ⟨by linarith [h.2], sub_pos.mp h.1⟩
  have hG (w : List α) : HasDerivAt (G w) (i4OuterWordStartGapSum l b M G w y) y := by
    have hg := i4_outer_moving_word_hasDerivAt_param (s := b) hr' (fun e => (hv e).neg) hinj'
      (fun z hz => by simp [r', hb z hz]) (fun z hz => by simp [v', hvb z hz])
      hno' w hy ht
    refine hg.congr_deriv ?_
    rw [i4_outer_moving_startgap_eq]
    change i4OuterWordStartGapSum (i4OuterGapVariation (r' y) (v' y)) b
      (fun e => -v' y e * ((1 / 2 : ℝ) - r' y e)⁻¹) G w y = _
    have hl : i4OuterGapVariation (r' y) (v' y) = l := i4_outer_gap_variation_reflect _ _
    have hm : (fun e => -v' y e * ((1 / 2 : ℝ) - r' y e)⁻¹) = M := by
      funext e
      dsimp only [r', v', M]
      rw [show (1 / 2 : ℝ) - (1 - r y e) = -(1 / 2 - r y e) by ring, inv_neg, neg_neg]
      ring
    rw [hl, hm]
  exact i4_outer_word_transport_endpoint_hasDerivAt hF hG w

omit [DecidableEq α] in
private theorem i4_endpoint_transport_congr_value {F G F' G' : List α → ℝ → ℝ} {x y : ℝ}
    (hF : ∀ w, F w x = F' w y) (hG : ∀ w, G w x = G' w y) (u w : List α) :
    i4OuterWordTransport F G u w x = i4OuterWordTransport F' G' u w y := by
  induction w generalizing u with
  | nil => simp only [i4OuterWordTransport, hF, hG]
  | cons a w ih => simp only [i4OuterWordTransport, hF, hG, ih]

theorem i4_outer_moving_endpoint_eq_reciprocal {r : ℝ → α → ℝ} {a b : α} {y : ℝ}
    (ha : r y a = 0) (hb : r y b = 1) (w : List α) :
    i4OuterMovingEndpoint r a b w y = i4ReciprocalEndpointWord (r y) a b w := by
  let F' := fun (u : List α) (_ : ℝ) => i4ReciprocalWord (r y) a b u (1 / 2)
  let G' := fun (u : List α) (_ : ℝ) => i4ReciprocalWord (r y) b a u (1 - 1 / 2)
  have he : i4ReciprocalEndpointWord (r y) a b w = i4OuterWordTransport F' G' [] w y := by
    unfold i4ReciprocalEndpointWord
    refine i4_endpoint_transport_congr_value (x := 1 / 2) (y := y) ?_ ?_ [] w
    · intro u
      rfl
    · intro u
      rfl
  rw [he, i4OuterMovingEndpoint]
  apply i4_endpoint_transport_congr_value
  · intro u
    have hK : i4ReciprocalKernel (r y) a b = fun e x => (x - r y e)⁻¹ := by
      funext e x
      simp only [i4ReciprocalKernel, i4ReciprocalCoordinate, ha, hb, sub_zero, div_one]
    simp only [F', i4OuterMovingWord, i4ReciprocalWord, hK]
  · intro u
    have hK : i4ReciprocalKernel (r y) b a = fun e x => (x - (1 - r y e))⁻¹ := by
      funext e x
      simp only [i4ReciprocalKernel, i4ReciprocalCoordinate, ha, hb,
        zero_sub, div_neg, div_one, neg_sub]
    simp only [G', i4OuterMovingWord, i4ReciprocalWord, hK,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]

end QED.ThreeLoopE

end
