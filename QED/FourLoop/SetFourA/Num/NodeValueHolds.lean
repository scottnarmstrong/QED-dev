/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeShapeHolds
public import QED.FourLoop.SetFourA.Num.NodeValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The meaning of the value at a node

`nodeValue_yields`: unless it fails, `nodeValue` hands to its continuation two enclosures of numbers
whose difference is `48 π / 2 ^ n` times the closed form of the integrand. The computation uses the
powers of `exp (-2 x)` for `x ≥ 0` and those of `exp (2 x)` for `x ≤ 0`; `closed_of_powers` shows
that both give the same.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeValue
open Eval NodeSpan NodeParts NodeShape NodeSide NodeTable NodeForm NodeDilog NodePhoton
  NodeContract Finset

/-! ### The places of the table -/

theorem lanePoly_entry : ∀ i : Fin 6, ∀ j e : Fin 5, lanePoly (25 * i + (5 * j + e)) =
    if (e : ℕ) ≤ topPower i j then (table i j).getD (topPower i j - e) [] else [] := by
  decide +kernel

theorem evalTop_sum (r h t : ℝ) : ∀ (p : List Terms) (n : ℕ), p.length ≤ n + 1 →
    evalTop r h t n p = ∑ e ∈ range (n + 1), evalTerms (p.getD (n - e) []) r h * t ^ e
  | [], n, _ => by simp [evalTop, evalTerms]
  | c :: p, 0, hn => by
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hn)
    subst hp
    simp [evalTop]
  | c :: p, n + 1, hn => by
    have ih := evalTop_sum r h t p n (by simpa using hn)
    rw [sum_range_succ, evalTop, Nat.add_sub_cancel, ih, Nat.sub_self, List.getD_cons_zero,
      add_comm]
    congr 1
    refine sum_congr rfl fun e he => ?_
    rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp he)), List.getD_cons_succ]

theorem topPower_lt : ∀ i j, topPower i j < 5 := by decide

/-- The five powers of one entry of the table. -/
theorem lanes_sum (r h t : ℝ) (i : Fin 6) (j : Fin 5) :
    ∑ e ∈ range 5, laneValue r h (25 * i + (5 * j + e)) * t ^ e =
      evalTop r h t (topPower i j) (table i j) := by
  rw [evalTop_sum r h t _ _ (table_length i j)]
  have hlt := topPower_lt i j
  rw [← sum_subset (range_mono hlt) fun e he he' => ?_]
  · refine sum_congr rfl fun e he => ?_
    have he₁ := Nat.le_of_lt_succ (mem_range.mp he)
    have e₁ := lanePoly_entry i j ⟨e, by omega⟩
    rw [ite_eq_left he₁] at e₁
    rw [laneValue, e₁]
  · have he₁ : ¬ e ≤ topPower i j := fun h => he' (mem_range.mpr (Nat.lt_succ_of_le h))
    have e₁ := lanePoly_entry i j ⟨e, mem_range.mp he⟩
    rw [ite_eq_right he₁] at e₁
    rw [laneValue, e₁]
    simp [evalTerms]

theorem ofNat_val {n : ℕ} [NeZero n] (i : Fin n) : Fin.ofNat n (i : ℕ) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.2)

/-- The sum which the contraction computes, positive minus negative coefficients. -/
theorem table_sum (n : ℕ) (x r w c t : ℝ) {p : ℕ → ℝ} (hp : ∀ l < 5, p l = c * t ^ l) :
    (∑ i ∈ range 6, ∑ j ∈ range 5, ∑ l ∈ range 5, tableFactorAt n r w i (5 * j + l) *
        max (laneValue r (w * (2 + r * w)) (25 * i + (5 * j + l))) 0 *
          electronPart x r w (Fin.ofNat 6 i) * loopPart x r w (Fin.ofNat 5 j) * p l) -
      (∑ i ∈ range 6, ∑ j ∈ range 5, ∑ l ∈ range 5, tableFactorAt n r w i (5 * j + l) *
        max (-laneValue r (w * (2 + r * w)) (25 * i + (5 * j + l))) 0 *
          electronPart x r w (Fin.ofNat 6 i) * loopPart x r w (Fin.ofNat 5 j) * p l) =
      c / (r * (1 + r * w) * areaFactor r w * √(areaFactor r w)) / 2 ^ n *
        ∑ i, ∑ j, electronPart x r w i * loopPart x r w j * (rowFactor r w i * columnFactor r w j *
          evalTop r (w * (2 + r * w)) t (topPower i j) (table i j)) := by
  simp only [← sum_sub_distrib]
  rw [sum_range, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← lanes_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.mp hl
  have hm (a : ℝ) : max a 0 - max (-a) 0 = a := by
    rcases le_total 0 a with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  have hj : (5 * (j : ℕ) + l) / 5 = j := by omega
  rw [tableFactorAt, rowValue, columnValue, hj, ofNat_val, ofNat_val, hp l hl']
  generalize laneValue r (w * (2 + r * w)) (25 * i + (5 * j + l)) = a
  have := hm a
  linear_combination (1 / (r * (1 + r * w) * areaFactor r w * √(areaFactor r w)) * rowFactor r w i *
    columnFactor r w j / 2 ^ n * electronPart x r w i * loopPart x r w j * (c * t ^ l)) * this

/-! ### The powers of the scale -/

/-- The powers in the upper form are `t ^ l`, in the lower form `s ^ (4 - l)`. -/
noncomputable def powerAt (up : Bool) (x : ℝ) (l : ℕ) : ℝ :=
  if up then Real.exp (-2 * x) ^ l else Real.exp (2 * x) ^ (4 - l)

/-- The five powers, in the order of the exponents. -/
def powerSpans (P : ℕ) (S : Scale) : List Span :=
  @Bool.rec (fun _ => List Span)
    [(S.square.mul P S.square).mul P (S.square.mul P S.square),
      (S.square.mul P S.square).mul P S.square, S.square.mul P S.square, S.square, Span.one P]
    [Span.one P, S.square, S.square.mul P S.square, (S.square.mul P S.square).mul P S.square,
      (S.square.mul P S.square).mul P (S.square.mul P S.square)] S.up

theorem powerSpans_holds {P : ℕ} {S : Scale} {x : ℝ} (hS : S.Holds P x) :
    (powerSpans P S).length = 5 ∧
      ∀ l < 5, ((powerSpans P S).getD l ⟨0, 0⟩).Holds P (powerAt S.up x l) := by
  have hs := hS.square
  have o := Span.one_holds P
  unfold powerSpans powerAt
  cases hb : S.up <;> rw [hb] at hs
  · have t : S.square.Holds P (Real.exp (2 * x)) := hs
    have t₂ := t.mul t
    have t₃ := t₂.mul t
    have t₄ := t₂.mul t₂
    generalize Real.exp (2 * x) = s at *
    refine ⟨rfl, fun l hl => ?_⟩
    interval_cases l
    · refine Eq.mp (congrArg _ ?_) t₄; change _ = s ^ 4; ring
    · refine Eq.mp (congrArg _ ?_) t₃; change _ = s ^ 3; ring
    · refine Eq.mp (congrArg _ ?_) t₂; change _ = s ^ 2; ring
    · refine Eq.mp (congrArg _ ?_) t; change _ = s ^ 1; ring
    · refine Eq.mp (congrArg _ ?_) o; change _ = s ^ 0; ring
  · have t : S.square.Holds P (Real.exp (-2 * x)) := hs
    have t₂ := t.mul t
    have t₃ := t₂.mul t
    have t₄ := t₂.mul t₂
    generalize Real.exp (-2 * x) = s at *
    refine ⟨rfl, fun l hl => ?_⟩
    interval_cases l
    · refine Eq.mp (congrArg _ ?_) o; change _ = s ^ 0; ring
    · refine Eq.mp (congrArg _ ?_) t; change _ = s ^ 1; ring
    · refine Eq.mp (congrArg _ ?_) t₂; change _ = s ^ 2; ring
    · refine Eq.mp (congrArg _ ?_) t₃; change _ = s ^ 3; ring
    · refine Eq.mp (congrArg _ ?_) t₄; change _ = s ^ 4; ring

/-- The part after the photons with lists. -/
theorem tableNode_eq (C : Constants) (W : ℕ) {H : Shape} (hH : H.rows.length = 6) (S : Scale)
    (k : Span → Span → ℕ) (s₀ s₁ s₂ : Side) (e₀ e₁ e₂ G F : Span) :
    tableNode C W H S k s₀ s₁ s₂ e₀ e₁ e₂ G F (S.square.mul C.bits S.square) =
      contract C.bits W H.rows [s₀.electron, s₁.electron, s₂.electron, e₀, e₁, e₂]
        [G, s₀.loop, s₁.loop, s₂.loop, Span.one C.bits] (powerSpans C.bits S) fun q =>
          closeNode C.bits k F (bif S.up then (S.square.mul C.bits H.area).add H.square
            else H.area.add (S.square.mul C.bits H.square)) q.1 q.2 := by
  unfold tableNode powerSpans
  cases S.up <;> exact contractSix_eq _ _ hH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The denominator, in the upper and in the lower form. -/
noncomputable def denominatorAt (up : Bool) (x r w : ℝ) : ℝ :=
  if up then Real.exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2
  else areaFactor r w + Real.exp (2 * x) * (1 + r * w) ^ 2

/-- **Both forms give the closed form of the integrand.** -/
theorem closed_of_powers {x r w : ℝ} (hr : r ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1) (up : Bool)
    (n : ℕ) : (∑ i, photonClosed (sideLen x r w i)) / (if up then 1 else Real.exp x ^ 4) /
      (denominatorAt up x r w * denominatorAt up x r w) *
        ((∑ i ∈ range 6, ∑ j ∈ range 5, ∑ l ∈ range 5, tableFactorAt n r w i (5 * j + l) *
          max (laneValue r (w * (2 + r * w)) (25 * i + (5 * j + l))) 0 *
            electronPart x r w (Fin.ofNat 6 i) * loopPart x r w (Fin.ofNat 5 j) *
              powerAt up x l) -
        (∑ i ∈ range 6, ∑ j ∈ range 5, ∑ l ∈ range 5, tableFactorAt n r w i (5 * j + l) *
          max (-laneValue r (w * (2 + r * w)) (25 * i + (5 * j + l))) 0 *
            electronPart x r w (Fin.ofNat 6 i) * loopPart x r w (Fin.ofNat 5 j) *
              powerAt up x l)) = 48 * Real.pi / 2 ^ n * closed x r w := by
  have hd := areaFactor_pos hr hw
  have hg := Real.sqrt_pos.mpr hd
  have hr₀ := hr.1
  have hc : 0 < 1 + r * w := by have := mul_pos hr.1 hw.1; linarith
  have hπ := Real.pi_pos
  have ht₀ : 0 < Real.exp (-2 * x) := Real.exp_pos _
  have hs₀ : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hst : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by
    rw [← Real.exp_add, Real.exp_eq_one_iff]; ring
  rw [closed_eq hr hw, shapeFactor]
  cases up
  · have hx : Real.exp x ^ 4 = Real.exp (2 * x) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [table_sum n x r w (Real.exp (2 * x) ^ 4) (Real.exp (-2 * x)) fun l hl => ?_]
    · generalize (∑ i, ∑ j, electronPart x r w i * loopPart x r w j * (rowFactor r w i *
        columnFactor r w j * evalTop r (w * (2 + r * w)) (Real.exp (-2 * x)) (topPower i j)
          (table i j))) = T
      have e₁ : denominatorAt false x r w = Real.exp (2 * x) *
          (Real.exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2) := by
        change areaFactor r w + Real.exp (2 * x) * (1 + r * w) ^ 2 = _
        linear_combination (-areaFactor r w) * hst
      have h₀ : 0 < Real.exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2 := by positivity
      rw [e₁]
      change _ / Real.exp x ^ 4 / _ * _ = _
      rw [hx]
      generalize Real.exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2 = d at *
      generalize Real.exp (2 * x) = s at *
      field_simp
    · change Real.exp (2 * x) ^ (4 - l) = _
      have e₂ : Real.exp (2 * x) ^ 4 = Real.exp (2 * x) ^ (4 - l) * Real.exp (2 * x) ^ l := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [e₂, mul_assoc, ← mul_pow, hst, one_pow, mul_one]
  · rw [table_sum n x r w 1 (Real.exp (-2 * x)) fun l _ => by rw [one_mul]; rfl]
    generalize (∑ i, ∑ j, electronPart x r w i * loopPart x r w j * (rowFactor r w i *
      columnFactor r w j * evalTop r (w * (2 + r * w)) (Real.exp (-2 * x)) (topPower i j)
        (table i j))) = T
    have h₀ : 0 < Real.exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2 := by positivity
    change _ / 1 / ((Real.exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2) *
      (Real.exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2)) * _ = _
    generalize Real.exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2 = d at *
    field_simp

/-! ### The node -/

/-- **The value at a node.** -/
theorem nodeValue_yields {C : Constants} (hC : C.Valid) {W n : ℕ} {H : Shape} {S : Scale}
    {x r w : ℝ} (hr : r ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1) (hH : H.Holds C.bits W n r w)
    (hS : S.Holds C.bits x) (k : Span → Span → ℕ) (hk : nodeValue C W H S k ≠ 0) :
    ∃ (p m : Span) (a b : ℝ), p.Holds C.bits a ∧ m.Holds C.bits b ∧
      a - b = 48 * Real.pi / 2 ^ n * closed x r w ∧ nodeValue C W H S k = k p m := by
  unfold nodeValue anglesNode sumsNode at hk ⊢
  have hpos := ratioLen_pos hr hw
  obtain ⟨s₀, h₀, e₀⟩ := sideParts_yields hC hS (hpos 0) hH.d₀_in _ hk
  rw [e₀] at hk ⊢
  obtain ⟨s₁, h₁, e₁⟩ := sideParts_yields hC hS (hpos 1) hH.d₁_in _ hk
  rw [e₁] at hk ⊢
  obtain ⟨s₂, h₂, e₂⟩ := sideParts_yields hC hS (hpos 2) hH.d₂_in _ hk
  rw [e₂] at hk ⊢
  obtain ⟨E₀, h₃, e₃⟩ := angleRow_gives hC hr hw 0 hS hH.a₀_in hH.d₁_in hH.d₂_in h₁ h₂ _ hk
  rw [e₃] at hk ⊢
  obtain ⟨E₁, h₄, e₄⟩ := angleRow_gives hC hr hw 1 hS hH.a₁_in hH.d₂_in hH.d₀_in h₂ h₀ _ hk
  rw [e₄] at hk ⊢
  obtain ⟨E₂, h₅, e₅⟩ := angleRow_gives hC hr hw 2 hS hH.a₂_in hH.d₀_in hH.d₁_in h₀ h₁ _ hk
  rw [e₅] at hk ⊢
  have hs : ∀ i, (![s₀, s₁, s₂] i).Holds C.bits S.up x (sideLen x r w i) := by
    intro i; fin_cases i
    exacts [h₀, h₁, h₂]
  have ha : ∀ i, (![H.a₀, H.a₁, H.a₂] i).Holds C.bits r w i := by
    intro i; fin_cases i
    exacts [hH.a₀_in, hH.a₁_in, hH.a₂_in]
  obtain ⟨G, h₆, e₆⟩ := dilogSum_gives hC ha hs _ hk
  change dilogSum C H.a₀ H.a₁ H.a₂ s₀ s₁ s₂ _ = _ at e₆
  rw [e₆] at hk ⊢
  obtain ⟨F, h₇, e₇⟩ := photonSum_gives hC hr.1 hw.1.le hS hs _ hk
  change photonSum C S s₀ s₁ s₂ _ = _ at e₇
  rw [e₇] at hk ⊢
  obtain ⟨hu₁, hu₂⟩ := powerSpans_holds hS
  rw [tableNode_eq C W hH.length_in] at hk ⊢
  obtain ⟨q, ⟨h₉, h₁₀⟩, e₉⟩ := contract_yields (P := C.bits) (W := W) (rows := H.rows)
    (E := [s₀.electron, s₁.electron, s₂.electron, E₀, E₁, E₂])
    (V := [G, s₀.loop, s₁.loop, s₂.loop, Span.one C.bits]) hH.length_in rfl rfl hu₁
    (e := fun i => electronPart x r w (Fin.ofNat 6 i))
    (v := fun j => loopPart x r w (Fin.ofNat 5 j)) (p := powerAt S.up x) hH.rows_in
    (fun i hi => by
      interval_cases i
      exacts [h₀.electron, h₁.electron, h₂.electron, h₃, h₄, h₅])
    (fun j hj => by
      interval_cases j
      exacts [h₆, h₀.loop, h₁.loop, h₂.loop, Span.one_holds _]) hu₂ _ hk
  rw [e₉] at hk ⊢
  unfold closeNode at hk ⊢
  have hsq := hS.square
  have hd : (bif S.up then (S.square.mul C.bits H.area).add H.square
      else H.area.add (S.square.mul C.bits H.square)).Holds C.bits (denominatorAt S.up x r w) := by
    cases hb : S.up <;> rw [hb] at hsq
    · have hsq' : S.square.Holds C.bits (Real.exp (2 * x)) := hsq
      exact hH.area_in.add (hsq'.mul hH.square_in)
    · have hsq' : S.square.Holds C.bits (Real.exp (-2 * x)) := hsq
      exact (hsq'.mul hH.area_in).add hH.square_in
  obtain ⟨f, h₁₁, e₁₀⟩ := quotient_gives h₇ (hd.mul hd) _ hk
  rw [e₁₀]
  refine ⟨_, _, _, _, h₁₁.mul h₉, h₁₁.mul h₁₀, ?_, rfl⟩
  rw [← mul_sub]
  exact closed_of_powers hr hw S.up n

/-! ### The sum over the scales -/

theorem dropScale_sound {P d : ℕ} {S : Scale} {x : ℝ} (h : S.Holds (P + d) x) (k : Scale → ℕ) :
    ∃ T : Scale, T.Holds P x ∧ dropScale d S k = k T := by
  unfold dropScale
  simp only [bind_eq]
  exact ⟨⟨S.up, S.square.drop d, S.length.drop d, S.double.drop d⟩,
    ⟨h.sign, h.square.drop, h.length.drop, h.double.drop⟩, rfl⟩

/-- **The sum over the scales** `xs` of a shape. -/
theorem scaleSum_sound {C : Constants} (hC : C.Valid) {W n d : ℕ} {H : Shape} {r w : ℝ}
    (hr : r ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1) (hH : H.Holds C.bits W n r w)
    (k : Span → Span → ℕ) : ∀ (l : List Scale) (xs : List ℝ) (p m : Span) (a b : ℝ),
      List.Forall₂ (fun S x => S.Holds (C.bits + d) x) l xs → p.Holds C.bits a →
        m.Holds C.bits b → scaleSum C W d H k l p m ≠ 0 →
          ∃ (p' m' : Span) (a' b' : ℝ), p'.Holds C.bits a' ∧ m'.Holds C.bits b' ∧
            a' - b' = a - b + 48 * Real.pi / 2 ^ n * (xs.map fun x => closed x r w).sum ∧
              scaleSum C W d H k l p m = k p' m'
  | [], _, p, m, a, b, hl, hp, hm, _ => by
    cases hl
    exact ⟨p, m, a, b, hp, hm, by simp, rfl⟩
  | S :: l, _, p, m, a, b, hl, hp, hm, hk => by
    rcases hl with _ | ⟨hS, hl⟩
    rename_i x xs
    have e : scaleSum C W d H k (S :: l) p m = dropScale d S fun S => nodeValue C W H S fun p' m' =>
      bind (p.add p') fun p => bind (m.add m') fun m => scaleSum C W d H k l p m := rfl
    rw [e] at hk ⊢
    obtain ⟨T, hT, e₁⟩ := dropScale_sound hS (fun S => nodeValue C W H S fun p' m' =>
      bind (p.add p') fun p => bind (m.add m') fun m => scaleSum C W d H k l p m)
    rw [e₁] at hk ⊢
    obtain ⟨p₁, m₁, a₁, b₁, hp₁, hm₁, h₁, e₂⟩ := nodeValue_yields hC hr hw hH hT _ hk
    rw [e₂, bind_eq, bind_eq] at hk ⊢
    obtain ⟨p₂, m₂, a₂, b₂, hp₂, hm₂, h₂, e₃⟩ := scaleSum_sound hC hr hw hH k l xs _ _ _ _ hl
      (hp.add hp₁) (hm.add hm₁) hk
    refine ⟨p₂, m₂, a₂, b₂, hp₂, hm₂, ?_, e₃⟩
    rw [h₂, List.map_cons, List.sum_cons]
    linear_combination h₁

/-- The two ends in the number which `packValue` computes. -/
theorem packValue_sound {P z Q O M : ℕ} {c p m : Span} {γ a b : ℝ} (hc : c.Holds P (γ * 2 ^ z))
    (hp : p.Holds P a) (hm : m.Holds P b) (hk : packValue P z Q O M c p m ≠ 0) :
    ((packValue P z Q O M c p m % 2 ^ M : ℕ) : ℝ) ≤ γ * (a - b) * 2 ^ Q + O ∧
      γ * (a - b) * 2 ^ Q + O ≤ ((packValue P z Q O M c p m / 2 ^ M : ℕ) : ℝ) := by
  unfold packValue at hk ⊢
  obtain ⟨h₁, h₂⟩ := guard_ne hk
  rw [h₂] at hk ⊢
  simp only [bind_eq, force_eq] at hk ⊢
  obtain ⟨h₃, h₄⟩ := guard_ne hk
  rw [h₄]
  rw [Bool.and_eq_true] at h₃
  have hQ : Q ≤ P + z := Nat.le_of_ble_eq_true h₁
  have key {s : Span} {x : ℝ} (hs : s.Holds P x) :
      ((s.mul P c).drop (Nat.sub (Nat.add P z) Q)).Holds Q (γ * x) := by
    have h₅ : (s.mul P c).Holds (P + z) (γ * x) := by
      have h₆ := hs.mul hc
      have hz := Eval.two_pos z
      have e (n : ℕ) : scaled (P + z) n = scaled P n / 2 ^ z := by
        rw [scaled, scaled, pow_add, div_div]
      constructor
      · rw [e, div_le_iff₀ hz]
        exact h₆.lower.trans_eq (by ring)
      · rw [e, le_div_iff₀ hz]
        exact Eq.trans_le (by ring) h₆.upper
    exact holds_drop hQ h₅
  have hp' := holds_ends (key hp)
  have hm' := holds_ends (key hm)
  generalize (p.mul P c).drop (Nat.sub (Nat.add P z) Q) = p' at *
  generalize (m.mul P c).drop (Nat.sub (Nat.add P z) Q) = m' at *
  have h₅ : m'.hi ≤ O + p'.lo := Nat.le_of_ble_eq_true h₃.1
  have h₆ : O + p'.lo - m'.hi < 2 ^ M := Nat.le_of_ble_eq_true h₃.2
  have h₇ : m'.lo ≤ O + p'.hi := by
    have h₈ : (m'.lo : ℝ) ≤ m'.hi := hm'.1.trans hm'.2
    have h₉ : (p'.lo : ℝ) ≤ p'.hi := hp'.1.trans hp'.2
    have h₈ : m'.lo ≤ m'.hi := by exact_mod_cast h₈
    have h₉ : p'.lo ≤ p'.hi := by exact_mod_cast h₉
    omega
  have e : Nat.add (Nat.sub (Nat.add O p'.lo) m'.hi) (Nat.shiftLeft (Nat.sub (Nat.add O p'.hi)
      m'.lo) M) = O + p'.lo - m'.hi + (O + p'.hi - m'.lo) * 2 ^ M := by
    rw [left_eq]; rfl
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₆, Nat.add_mul_div_right _ _
    (Nat.two_pow_pos M), Nat.div_eq_of_lt h₆, zero_add, Nat.cast_sub h₅, Nat.cast_sub h₇]
  push_cast
  constructor <;> nlinarith [hp'.1, hp'.2, hm'.1, hm'.2]

/-- **The contribution of a shape.** -/
theorem shapeValue_sound {C : Constants} (hC : C.Valid) {D B W n z Q O M d : ℕ} {L : List Layer}
    {l : List Scale} {xs : List ℝ} {rs ys c : Span} {r y γ : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hy : y ∈ Set.Ioo 0 1) (h₁ : rs.Holds D r) (h₂ : ys.Holds D y) (hL : LayersHold D W r L)
    (hl : List.Forall₂ (fun S x => S.Holds (C.bits + d) x) l xs) (hc : c.Holds C.bits (γ * 2 ^ z))
    (hk : shapeValue C D B W n z Q O M d L l rs ys c ≠ 0) :
    ((shapeValue C D B W n z Q O M d L l rs ys c % 2 ^ M : ℕ) : ℝ) ≤
        γ * (48 * Real.pi / 2 ^ n * (xs.map fun x => closed x r (1 - y ^ 2)).sum) * 2 ^ Q + O ∧
      γ * (48 * Real.pi / 2 ^ n * (xs.map fun x => closed x r (1 - y ^ 2)).sum) * 2 ^ Q + O ≤
        ((shapeValue C D B W n z Q O M d L l rs ys c / 2 ^ M : ℕ) : ℝ) := by
  have hw : 1 - y ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨hy₀, hy₁⟩ := hy
    constructor <;> nlinarith
  have h0 : (⟨0, 0⟩ : Span).Holds C.bits 0 := ⟨by simp [scaled], by simp [scaled]⟩
  unfold shapeValue at hk ⊢
  obtain ⟨H, hH, e₁⟩ := shapeParts_yields hC hr hy h₁ h₂ hL _ hk
  rw [e₁] at hk ⊢
  obtain ⟨p, m, a, b, hp, hm, h₃, e₂⟩ := scaleSum_sound hC hr hw hH _ l xs _ _ _ _ hl h0 h0 hk
  rw [e₂] at hk ⊢
  rw [sub_zero, zero_add] at h₃
  rw [← h₃]
  exact packValue_sound hc hp hm hk

end QED.FourLoop.SetFourA.Num.NodeValue
end
