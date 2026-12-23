/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayLimitSide
public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalCut

/-!
# Set (e), master I₄: the endpoint expansion of every sector word

In each of the four sectors the forward and the reversed anchored words
have an expansion at the cut one half. Their transport product is the
sector word, and the two model factors combine to the regularized
endpoint constants of the two-root alphabet.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

open QED.Polylog.HPL (Letter)

/-- The limiting positions of the roots seen from the start of a sector. -/
def I4ReciprocalSector.limitKind : I4ReciprocalSector → I4OuterRoot → I4LimKind
  | .zeroProd, .zero => .low
  | .zeroProd, .prod | .zeroProd, .left => .merge
  | .prodLeft, .prod => .low
  | .prodLeft, .left => .merge
  | .leftRight, .left | .leftRight, .prod | .leftRight, .zero => .low
  | .leftRight, .right | .leftRight, .one => .merge
  | .rightOne, .right => .low
  | .rightOne, .one => .merge
  | _, _ => .far

/-- The merging scales at the start of a sector. -/
def I4ReciprocalSector.startScales : I4ReciprocalSector → List (I4OuterRoot → I4LimKind)
  | .leftRight =>
    [fun | .left | .prod => .low | .zero => .merge | _ => .far,
      fun | .left => .low | .prod => .merge | _ => .far]
  | _ => []

/-- The merging scales at the end of a sector. -/
def I4ReciprocalSector.finishScales : I4ReciprocalSector → List (I4OuterRoot → I4LimKind)
  | .zeroProd => [fun | .prod => .low | .left => .merge | _ => .far]
  | .leftRight => [fun | .right => .low | .one => .merge | _ => .far]
  | _ => []

/-- Exchange of the two ends. -/
def I4LimKind.swap : I4LimKind → I4LimKind
  | .low => .merge
  | .merge => .low
  | .far => .far

/-- The logarithmic polynomial of a sector word, with regularized endpoint constants. -/
noncomputable def i4RayLimitPoly (j : I4ReciprocalSector) : List I4OuterRoot → Polynomial ℝ :=
  i4LimConv (i4LimRev (i4LimFold Letter.zero Letter.one 0 j.finishScales) [])
    (i4LimConv (i4LimPull Letter.zero Letter.one (fun e => C ((j.limitKind e).lowCoeff : ℝ))
        (fun e => C ((j.limitKind e).mergeCoeff : ℝ))
        fun u => C (i4OuterTwoRootEndpoint Letter.zero Letter.one u))
      (i4LimFold Letter.zero Letter.one 0 j.startScales))

private theorem i4_scale_ok_of_ratio {z N L : ℝ} {n : ℕ} (hL : 0 < L) (k : I4LimKind)
    (h : match k with
      | .low => N ≤ 0 ∧ -N ≤ 4 * z ^ (n + 2) * L
      | .merge => N ≤ 0 ∧ N + z ^ (n + 1) * L ≤ 4 * z ^ (n + 2) * L ∧
          -(N + z ^ (n + 1) * L) ≤ 4 * z ^ (n + 2) * L
      | .far => N ≤ -(z ^ n * L) ∨ L ≤ N) : k.ScaleOK z n (N / L) := by
  cases k with
  | low =>
    refine ⟨div_nonpos_of_nonpos_of_nonneg h.1 hL.le, ?_⟩
    rw [abs_div, abs_of_pos hL, abs_of_nonpos h.1, div_le_iff₀ hL]
    exact h.2
  | merge =>
    refine ⟨div_nonpos_of_nonpos_of_nonneg h.1 hL.le, ?_⟩
    rw [show N / L + z ^ (n + 1) = (N + z ^ (n + 1) * L) / L by field_simp, abs_div,
      abs_of_pos hL, div_le_iff₀ hL]
    exact abs_le'.mpr h.2
  | far =>
    refine h.imp (fun h => ?_) fun h => (one_le_div₀ hL).mpr h
    rw [div_le_iff₀ hL]
    linarith

private theorem i4_unit_ok_of_ratio {z N L : ℝ} (hz : 0 < z) (hL : 0 < L) (k : I4LimKind)
    (h : match k with
      | .low => N ≤ 0 ∧ -N ≤ 4 * z * L
      | .merge => L ≤ N ∧ N - L ≤ 4 * z * L
      | .far => L ≤ 4 * z * N ∨ L ≤ 4 * z * (-N)) : k.UnitOK z (N / L) := by
  cases k with
  | low =>
    refine ⟨div_nonpos_of_nonpos_of_nonneg h.1 hL.le, ?_⟩
    rw [abs_div, abs_of_pos hL, abs_of_nonpos h.1, div_le_iff₀ hL]
    exact h.2
  | merge =>
    refine ⟨(one_le_div₀ hL).mpr h.1, ?_⟩
    rw [div_sub_one hL.ne', div_le_iff₀ hL]
    exact h.2
  | far =>
    change 1 ≤ 4 * z * |N / L|
    rw [abs_div, abs_of_pos hL, ← mul_div_assoc, one_le_div₀ hL]
    rcases h with h | h
    · exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self N) (by linarith))
    · exact h.trans (mul_le_mul_of_nonneg_left (neg_le_abs N) (by linarith))

private theorem i4_avoid_of_ratio {z N L : ℝ} {n : ℕ} (hL : 0 < L)
    (h : N ≤ -(z ^ n * L) ∨ L ≤ N) : N / L ≤ -z ^ n ∨ 1 ≤ N / L :=
  i4_scale_ok_of_ratio hL .far h

/-- The coordinates from the end of a sector as ratios with positive denominator. -/
private theorem i4_finish_coordinate (r : I4OuterRoot → ℝ) (a b e : I4OuterRoot) :
    i4ReciprocalCoordinate r b a e = (r b - r e) / (r b - r a) := by
  rw [i4ReciprocalCoordinate, ← neg_div_neg_eq, neg_sub, neg_sub]

private theorem i4_sector_eventually : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo (0 : ℝ) (1 / 8) :=
  Ioo_mem_nhdsGT (by norm_num)

private theorem i4_sector_half {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 8)) : z ∈ Ioo (0 : ℝ) (1 / 2) :=
  ⟨hz.1, hz.2.trans (by norm_num)⟩

private theorem i4_sector_ends (j : I4ReciprocalSector) : j.start ≠ j.finish := by
  cases j <;> decide

private theorem i4_start_unit (j : I4ReciprocalSector) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 8))
    (e : I4OuterRoot) : (j.limitKind e).UnitOK z
      (i4ReciprocalCoordinate (I4OuterRoot.value z) j.start j.finish e) := by
  have hL := sub_pos.mpr (i4_outer_sector_start_lt_finish j (i4_sector_half hz))
  refine i4_unit_ok_of_ratio hz.1 hL _ ?_
  obtain ⟨h₀, h₁⟩ := hz
  have h₂ : 0 < z * z := mul_pos h₀ h₀
  have h₃ : z * z ≤ z / 8 := by nlinarith
  have h₄ : 0 < z * z * z := mul_pos h₂ h₀
  have h₅ : z * z * z ≤ z * z / 8 := by nlinarith
  cases j <;> cases e <;>
    simp only [I4ReciprocalSector.limitKind, I4ReciprocalSector.start, I4ReciprocalSector.finish,
      I4OuterRoot.value] <;>
    first
    | (refine ⟨?_, ?_⟩ <;> nlinarith)
    | (left; nlinarith)
    | (right; nlinarith)

private theorem i4_finish_unit (j : I4ReciprocalSector) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 8))
    (e : I4OuterRoot) : (j.limitKind e).swap.UnitOK z
      (i4ReciprocalCoordinate (I4OuterRoot.value z) j.finish j.start e) := by
  have hL := sub_pos.mpr (i4_outer_sector_start_lt_finish j (i4_sector_half hz))
  rw [i4_finish_coordinate]
  refine i4_unit_ok_of_ratio hz.1 hL _ ?_
  obtain ⟨h₀, h₁⟩ := hz
  have h₂ : 0 < z * z := mul_pos h₀ h₀
  have h₃ : z * z ≤ z / 8 := by nlinarith
  have h₄ : 0 < z * z * z := mul_pos h₂ h₀
  have h₅ : z * z * z ≤ z * z / 8 := by nlinarith
  cases j <;> cases e <;>
    simp only [I4ReciprocalSector.limitKind, I4ReciprocalSector.start, I4ReciprocalSector.finish,
      I4OuterRoot.value, I4LimKind.swap] <;>
    first
    | (refine ⟨?_, ?_⟩ <;> nlinarith)
    | (left; nlinarith)
    | (right; nlinarith)

private theorem i4_start_avoid (j : I4ReciprocalSector) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 8))
    (e : I4OuterRoot) (he : e ≠ j.start) :
    i4ReciprocalCoordinate (I4OuterRoot.value z) j.start j.finish e ≤ -z ^ j.startScales.length ∨
      1 ≤ i4ReciprocalCoordinate (I4OuterRoot.value z) j.start j.finish e := by
  have hL := sub_pos.mpr (i4_outer_sector_start_lt_finish j (i4_sector_half hz))
  refine i4_avoid_of_ratio hL ?_
  obtain ⟨h₀, h₁⟩ := hz
  have h₂ : 0 < z * z := mul_pos h₀ h₀
  have h₃ : z * z ≤ z / 8 := by nlinarith
  have h₄ : 0 < z * z * z := mul_pos h₂ h₀
  have h₅ : z * z * z ≤ z * z / 8 := by nlinarith
  cases j <;> cases e <;>
    simp only [I4ReciprocalSector.startScales, I4ReciprocalSector.start,
      I4ReciprocalSector.finish, I4OuterRoot.value, List.length_nil, List.length_cons, pow_zero,
      zero_add, Nat.reduceAdd, ne_eq, not_true_eq_false] at he ⊢ <;>
    first
    | (left; nlinarith)
    | (right; nlinarith)

private theorem i4_finish_avoid (j : I4ReciprocalSector) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 8))
    (e : I4OuterRoot) (he : e ≠ j.finish) :
    i4ReciprocalCoordinate (I4OuterRoot.value z) j.finish j.start e ≤ -z ^ j.finishScales.length ∨
      1 ≤ i4ReciprocalCoordinate (I4OuterRoot.value z) j.finish j.start e := by
  have hL := sub_pos.mpr (i4_outer_sector_start_lt_finish j (i4_sector_half hz))
  rw [i4_finish_coordinate]
  refine i4_avoid_of_ratio hL ?_
  obtain ⟨h₀, h₁⟩ := hz
  have h₂ : 0 < z * z := mul_pos h₀ h₀
  have h₃ : z * z ≤ z / 8 := by nlinarith
  have h₄ : 0 < z * z * z := mul_pos h₂ h₀
  have h₅ : z * z * z ≤ z * z / 8 := by nlinarith
  cases j <;> cases e <;>
    simp only [I4ReciprocalSector.finishScales, I4ReciprocalSector.start,
      I4ReciprocalSector.finish, I4OuterRoot.value, List.length_nil, List.length_cons, pow_zero,
      zero_add, pow_one, ne_eq, not_true_eq_false] at he ⊢ <;>
    first
    | (left; nlinarith)
    | (right; nlinarith)

private theorem i4_start_stages (j : I4ReciprocalSector) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 8)) :
    i4LimStagesOK z (i4ReciprocalCoordinate (I4OuterRoot.value z) j.start j.finish) 0
      j.startScales := by
  have hL := sub_pos.mpr (i4_outer_sector_start_lt_finish j (i4_sector_half hz))
  obtain ⟨h₀, h₁⟩ := hz
  have h₂ : 0 < z * z := mul_pos h₀ h₀
  have h₃ : z * z ≤ z / 8 := by nlinarith
  have h₄ : 0 < z * z * z := mul_pos h₂ h₀
  have h₅ : z * z * z ≤ z * z / 8 := by nlinarith
  have h₆ : 0 < z * z * z * z := mul_pos h₄ h₀
  have h₇ : z * z * z * z ≤ z * z * z / 8 := by nlinarith
  cases j
  · trivial
  · trivial
  · refine ⟨fun e => i4_scale_ok_of_ratio hL _ ?_, fun e => i4_scale_ok_of_ratio hL _ ?_, trivial⟩
    all_goals
      cases e <;>
        simp only [I4ReciprocalSector.start, I4ReciprocalSector.finish, I4OuterRoot.value,
          pow_zero, zero_add, Nat.reduceAdd, pow_succ, one_mul] <;>
        first
        | (refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
        | (refine ⟨?_, ?_⟩ <;> nlinarith)
        | (left; nlinarith)
        | (right; nlinarith)
  · trivial

private theorem i4_finish_stages (j : I4ReciprocalSector) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 8)) :
    i4LimStagesOK z (i4ReciprocalCoordinate (I4OuterRoot.value z) j.finish j.start) 0
      j.finishScales := by
  have hL := sub_pos.mpr (i4_outer_sector_start_lt_finish j (i4_sector_half hz))
  obtain ⟨h₀, h₁⟩ := hz
  have h₂ : 0 < z * z := mul_pos h₀ h₀
  have h₃ : z * z ≤ z / 8 := by nlinarith
  have h₄ : 0 < z * z * z := mul_pos h₂ h₀
  have h₅ : z * z * z ≤ z * z / 8 := by nlinarith
  have h₆ : 0 < z * z * z * z := mul_pos h₄ h₀
  have h₇ : z * z * z * z ≤ z * z * z / 8 := by nlinarith
  cases j
  case prodLeft => trivial
  case rightOne => trivial
  all_goals
    refine ⟨fun e => ?_, trivial⟩
    rw [i4_finish_coordinate]
    refine i4_scale_ok_of_ratio hL _ ?_
    cases e <;>
      simp only [I4ReciprocalSector.start, I4ReciprocalSector.finish, I4OuterRoot.value,
        pow_zero, zero_add, pow_succ, one_mul] <;>
      first
      | (refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
      | (refine ⟨?_, ?_⟩ <;> nlinarith)
      | (left; nlinarith)
      | (right; nlinarith)

private theorem i4_start_words (j : I4ReciprocalSector) (w : List I4OuterRoot) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun z => i4ReciprocalWord (I4OuterRoot.value z) j.start j.finish w (1 / 2))
      (i4LimConv (i4LimPull Letter.zero Letter.one (fun e => C ((j.limitKind e).lowCoeff : ℝ))
        (fun e => C ((j.limitKind e).mergeCoeff : ℝ))
        fun u => C (i4LimModel Letter.zero Letter.one u (1 / 2)))
        (i4LimFold Letter.zero Letter.one 0 j.startScales) w) := by
  refine i4_lim_side
    (r := fun z => i4ReciprocalCoordinate (I4OuterRoot.value z) j.start j.finish)
    (by decide) (by decide) (Eventually.of_forall fun z => by simp [i4ReciprocalCoordinate])
    ?_ j.startScales j.limitKind (i4_sector_eventually.mono fun z hz => i4_start_avoid j hz)
    (i4_sector_eventually.mono fun z hz => i4_start_stages j hz) ?_
    (i4_sector_eventually.mono fun z hz => i4_start_unit j hz) ?_ w
  · filter_upwards [i4_sector_eventually] with z hz t ht e w
    exact i4_reciprocal_word_hasDerivAt (i4_outer_half_root_injective (i4_sector_half hz))
      (i4_sector_ends j) (i4_outer_sector_chart_avoids j (i4_sector_half hz)) e w ht
  · cases j
    case leftRight => exact ⟨fun e => by cases e <;> rfl, fun e => by cases e <;> rfl, trivial⟩
    all_goals trivial
  · intro e
    cases j <;> cases e <;> rfl

private theorem i4_finish_words (j : I4ReciprocalSector) (w : List I4OuterRoot) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun z => i4ReciprocalWord (I4OuterRoot.value z) j.finish j.start w (1 / 2))
      (i4LimConv (i4LimPull Letter.one Letter.zero
        (fun e => C ((j.limitKind e).swap.lowCoeff : ℝ))
        (fun e => C ((j.limitKind e).swap.mergeCoeff : ℝ))
        fun u => C (i4LimModel Letter.one Letter.zero u (1 / 2)))
        (i4LimFold Letter.zero Letter.one 0 j.finishScales) w) := by
  refine i4_lim_side
    (r := fun z => i4ReciprocalCoordinate (I4OuterRoot.value z) j.finish j.start)
    (by decide) (by decide) (Eventually.of_forall fun z => by simp [i4ReciprocalCoordinate])
    ?_ j.finishScales (fun e => (j.limitKind e).swap)
    (i4_sector_eventually.mono fun z hz => i4_finish_avoid j hz)
    (i4_sector_eventually.mono fun z hz => i4_finish_stages j hz) ?_
    (i4_sector_eventually.mono fun z hz => i4_finish_unit j hz) ?_ w
  · filter_upwards [i4_sector_eventually] with z hz t ht e w
    have hi := i4_outer_half_root_injective (i4_sector_half hz)
    exact i4_reciprocal_word_hasDerivAt hi (i4_sector_ends j).symm
      (i4_reciprocal_coordinate_reverse_avoids hi (i4_sector_ends j)
        (i4_outer_sector_chart_avoids j (i4_sector_half hz))) e w ht
  · cases j
    case prodLeft => trivial
    case rightOne => trivial
    all_goals exact ⟨fun e => by cases e <;> rfl, trivial⟩
  · intro e
    cases j <;> cases e <;> rfl

private theorem i4_lim_pull_swap {α β R : Type*} [CommRing R] (b₀ b₁ : β) (p q : α → R)
    (f : List β → R) (w : List α) : i4LimPull b₁ b₀ q p f w = i4LimPull b₀ b₁ p q f w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => simp only [i4LimPull, ih, add_comm]

/-- **Endpoint expansion of the sector words.** Every normalized word of every reciprocal
sector has the logarithmic expansion with polynomial `i4RayLimitPoly j w` at the lower ray. -/
theorem i4_ray_limit_poly (j : I4ReciprocalSector) (w : List I4OuterRoot) :
    I4OuterLogExpansion (𝓝[>] 0) (i4OuterSectorGPL j w) (i4RayLimitPoly j w) := by
  have h := i4_lim_expansion_conv
    (i4_lim_expansion_rev (F := fun z u =>
      i4ReciprocalWord (I4OuterRoot.value z) j.finish j.start u (1 / 2)) (i4_finish_words j) [])
    (i4_start_words j) w
  have he : i4LimConv (i4LimRev (i4LimConv (i4LimPull Letter.one Letter.zero
        (fun e => C ((j.limitKind e).swap.lowCoeff : ℝ))
        (fun e => C ((j.limitKind e).swap.mergeCoeff : ℝ))
        fun u => C (i4LimModel Letter.one Letter.zero u (1 / 2)))
        (i4LimFold Letter.zero Letter.one 0 j.finishScales)) [])
      (i4LimConv (i4LimPull Letter.zero Letter.one (fun e => C ((j.limitKind e).lowCoeff : ℝ))
        (fun e => C ((j.limitKind e).mergeCoeff : ℝ))
        fun u => C (i4LimModel Letter.zero Letter.one u (1 / 2)))
        (i4LimFold Letter.zero Letter.one 0 j.startScales)) w = i4RayLimitPoly j w := by
    have hp : (fun e => C ((j.limitKind e).swap.lowCoeff : ℝ)) =
        fun e => C ((j.limitKind e).mergeCoeff : ℝ) := by
      funext e; cases j.limitKind e <;> rfl
    have hq : (fun e => C ((j.limitKind e).swap.mergeCoeff : ℝ)) =
        fun e => C ((j.limitKind e).lowCoeff : ℝ) := by
      funext e; cases j.limitKind e <;> rfl
    have hm (u : List Letter) : i4LimConv
        (i4LimRev (fun u => C (i4LimModel Letter.one Letter.zero u (1 / 2))) [])
        (fun u => C (i4LimModel Letter.zero Letter.one u (1 / 2))) u =
        C (i4OuterTwoRootEndpoint Letter.zero Letter.one u) := by
      rw [← i4_lim_model_transport (by decide) u (x := 1 / 2) (by norm_num),
        i4_lim_conv_hom (φ := C) (fun _ _ => C_add) (fun _ _ => C_mul)]
      congr 1
      funext v
      rw [i4_lim_rev_hom (φ := C) (fun _ => C_neg)]
      norm_num
    rw [_root_.funext (i4_lim_conv_rev _ _), hp, hq,
      _root_.funext (i4_lim_pull_swap Letter.zero Letter.one _ _ _),
      _root_.funext (i4_lim_pull_rev _ _ _ _ _), i4_lim_conv_assoc, i4RayLimitPoly]
    congr 1
    funext v
    rw [← i4_lim_conv_assoc, ← _root_.funext (i4_lim_pull_conv _ _ _ _ _ _), _root_.funext hm]
  rw [he] at h
  refine i4_outer_log_expansion_congr h ?_
  filter_upwards [i4_sector_eventually] with z hz
  rw [i4_outer_sector_gpl_eq_at_cut j (i4_sector_half hz) w (t := 1 / 2) (by norm_num),
    i4_lim_transport_eq]
  norm_num

/-- The endpoint expansion in the harmonic coordinate. -/
theorem i4_ray_limit_poly_half_map (j : I4ReciprocalSector) (w : List I4OuterRoot) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => i4OuterSectorGPL j w (i4OuterHalfMap x))
      (i4RayLimitPoly j w) :=
  i4_outer_log_expansion_half_map (i4_ray_limit_poly j w)

end QED.ThreeLoopE

end
