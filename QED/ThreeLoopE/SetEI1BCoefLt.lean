/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionEnds
public import QED.ThreeLoopE.SetEI1BEdgeLt
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# Side B, chart `lt`: the coefficients `h`, `κ` and their regularity

* `i1BLtH`, `i1BLt_lim_h`, `i1BLtH_reg`: the coefficients at `s → 0`, given by `i1CorrELt`;
* `i1BLtKap`, `i1BLt_lim_kap`, `i1BLtKap_reg`: the coefficients at `w → ∞`.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

/-! ### The prefactors -/

/-- The expansion of the density from those of the tables, when only row 2 survives. -/
theorem i1BLt_expansion {l : Filter ℝ} {s w : ℝ → ℝ} (b : ℝ → ℝ)
    (hb : ∀ F : ℝ → ℝ, (∀ᶠ x in l, |F x| ≤ b x) → I4OuterLogExpansion l F 0)
    (hs : ∀ᶠ x in l, 0 < s x ∧ 0 < w x ∧ s x ≤ b x * w x)
    {P1 P2 P3 P4 P5 : ℝ[X]}
    (h1 : I4OuterLogExpansion l (fun x => i1BLtT i1WB2Lt1 (s x) (w x)) P1)
    (h2 : I4OuterLogExpansion l (fun x => i1BLtT i1WB2Lt2 (s x) (w x)) P2)
    (h3 : I4OuterLogExpansion l (fun x => i1BLtT i1WB2Lt3 (s x) (w x)) P3)
    (h4 : I4OuterLogExpansion l (fun x => i1BLtT i1BLtA (s x) (w x)) P4)
    (h5 : I4OuterLogExpansion l (fun x => i1BLtT i1WB2Lt5 (s x) (w x)) P5) :
    I4OuterLogExpansion l (fun x => i1BLt (s x) (w x)) (C (1 / 12) * P2) := by
  have key (A : ℝ → ℝ → ℝ) (hA : ∀ s w, 0 < s → 0 < w → 0 ≤ A s w ∧ A s w ≤ s / w) :
      I4OuterLogExpansion l (fun x => A (s x) (w x)) 0 := by
    refine hb _ ?_
    filter_upwards [hs] with x ⟨h1, h2, h3⟩
    rw [abs_of_nonneg (hA _ _ h1 h2).1]
    exact (hA _ _ h1 h2).2.trans ((div_le_iff₀ h2).2 h3)
  have a1 := key (fun s w => s / (s + w)) fun s w hs hw =>
    ⟨by positivity, div_le_div_of_nonneg_left hs.le hw (by linarith)⟩
  have a3 := key (fun s w => s / ((s + w) * (1 + s + w))) fun s w hs hw =>
    ⟨by positivity, div_le_div_of_nonneg_left hs.le hw (by nlinarith [mul_pos hs hw])⟩
  have a4 := key (fun s w => s ^ 2 / (w * (s + w) * (1 + s + w))) fun s w hs hw =>
    ⟨by positivity, by
      rw [div_le_div_iff₀ (by positivity) hw]
      nlinarith [mul_pos hs hw, mul_pos (mul_pos hs hw) hs, mul_pos (mul_pos hs hw) hw,
        mul_pos (mul_pos hs hw) (mul_pos hs hs), mul_pos (mul_pos hs hw) (mul_pos hs hw),
        mul_pos (mul_pos hs hw) (mul_pos hw hw)]⟩
  have a5 := key (fun s w => s ^ 2 / ((1 + w) * (s + w) * (1 + s + w))) fun s w hs hw =>
    ⟨by positivity, by
      rw [div_le_div_iff₀ (by positivity) hw]
      nlinarith [mul_pos hs hw, mul_pos (mul_pos hs hw) hs, mul_pos (mul_pos hs hw) hw,
        mul_pos (mul_pos hs hw) (mul_pos hs hs), mul_pos (mul_pos hs hw) (mul_pos hs hw),
        mul_pos (mul_pos hs hw) (mul_pos hw hw), mul_pos hs hs]⟩
  have a2 := i4_outer_log_expansion_sub (i4_outer_log_expansion_const l 1)
    (i4_outer_log_expansion_mul_const a1 2)
  have h := i4_outer_log_expansion_mul_const (i4_outer_log_expansion_sub
    (i4_outer_log_expansion_add (i4_outer_log_expansion_add (i4_outer_log_expansion_add
      (i4_outer_log_expansion_mul a1 h1) (i4_outer_log_expansion_mul a2 h2))
      (i4_outer_log_expansion_mul a3 h3)) (i4_outer_log_expansion_mul a4 h4))
      (i4_outer_log_expansion_mul a5 h5)) (1 / 12)
  refine (i4_outer_log_expansion_congr h ?_).congr_poly (by simp)
  filter_upwards [hs] with x ⟨h1, h2, _⟩
  have : 0 < s x + w x := by linarith
  rw [i1BLt]
  have e : (w x - s x) / (s x + w x) = 1 - 2 * (s x / (s x + w x)) := by field_simp; ring
  rw [e]
  ring

theorem expansion_lim {l : Filter ℝ} {F : ℝ → ℝ} {P : ℝ[X]} (h : I4OuterLogExpansion l F P) :
    Tendsto (fun x => F x - P.eval (log x)) l (𝓝 0) := by simpa using h 0

theorem i1WB2SLt_pos {g : ℝ} (hg : 0 < g) (a : ℕ) (ha : a ≠ 0) : 0 < i1WB2SLt g a :=
  lt_of_lt_of_le (by positivity) (i1WB2SLt_ge hg a ha)

/-! ### The coefficients at `s → 0` -/

/-- The coefficient of `log s ^ k` for `s → 0`. -/
noncomputable def i1BLtH (k : ℕ) (w : ℝ) : ℝ :=
  i1CorrELt k (i1BG w) * ((2 * i1BG w + 1) / (2 * (i1BG w + 1)))

/-- The letters `1/2` and `1` have the other order in the tables of `i1CorrELt`. -/
def i1BSwap (c : I1TabTerm) : I1TabTerm := (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.map fun b =>
  if b = 0 then 0 else if b = 1 then 2 else 1)

theorem i1BSwap_sum (S : ℕ → ℝ) (T : List I1TabTerm) (s g : ℝ) :
    i1TabSum S i1WB2GGt (T.map i1BSwap) s g = i1TabSum S i1WB2GLt T s g := by
  have h : (i1WB2GGt ∘ fun b => if b = 0 then 0 else if b = 1 then 2 else 1) = i1WB2GLt := by
    funext b
    match b with
    | 0 => rfl
    | 1 => simp [i1WB2GGt, i1WB2GLt]
    | n + 2 => simp [i1WB2GGt, i1WB2GLt]
  simp only [i1TabSum, List.map_map, Function.comp_def, i1BSwap]
  simp only [← h, Function.comp_def]

/-- The tables of `i1CorrELt`. -/
def i1BLtHT : ℕ → List I1TabTerm
  | 0 => i1CorrELtT0_1
  | 1 => i1CorrELtT1_1
  | 2 => i1CorrELtT2_1
  | 3 => i1CorrELtT3_1
  | _ => []

theorem i1BLtH_check : ∀ k ∈ Finset.range 4, i1BZero 48 ((i1BTail k i1WB2Lt2).map i1BSwap ++
    (i1BLtHT k).map fun c => (-(k.factorial : ℤ) * c.1, c.2)) = true := by decide +kernel

theorem i1TabSum_int_mul (S G : ℕ → ℝ) (z : ℤ) (T : List I1TabTerm) (s g : ℝ) :
    i1TabSum S G (T.map fun c => (z * c.1, c.2)) s g = z * i1TabSum S G T s g := by
  simp only [i1TabSum, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  push_cast
  ring

theorem i1BLtH_eq {k : ℕ} (hk : k ∈ Finset.range 4) {w : ℝ} (hw : 0 < w) : i1BLtH k w =
    1 / 12 * ((k.factorial : ℝ)⁻¹ *
      i1TabSum (fun _ => 0) i1WB2GLt (i1BTail k i1WB2Lt2) 0 (i1BG w)) := by
  have h := i1BZero_sound (S := fun _ => 0) (G := i1WB2GGt) (s := 0) (g := i1BG w)
    (i1BLtH_check k hk)
  rw [i1TabSum_append, i1BSwap_sum, i1TabSum_int_mul] at h
  have hg := i1BG_pos hw
  have e : i1CorrELt k (i1BG w) = (i1BG w + 1) / (12 * i1BG w + 6) *
      i1TabSum (fun _ => 0) i1WB2GGt (i1BLtHT k) 0 (i1BG w) := by
    rw [Finset.mem_range] at hk
    interval_cases k <;> rfl
  rw [i1BLtH, e, eq_neg_of_add_eq_zero_left h]
  push_cast
  field_simp
  ring

theorem i1BLt_pow_bound : ∀ T ∈ [i1WB2Lt1, i1WB2Lt2, i1WB2Lt3, i1BLtA, i1WB2Lt5],
    ∀ c ∈ T, c.2.2.2.1.length < 8 ∧ c.2.2.2.2.length < 8 := by decide +kernel

theorem i1WB2Lt2_pow : ∀ c ∈ i1WB2Lt2, ((∀ a ∈ c.2.2.2.1, a = 0) → c.2.2.2.1.length < 4) ∧
    ((∀ a ∈ c.2.2.2.1, a = 0) → (∀ a ∈ c.2.2.2.2, a = 0) → c.2.2.2.2.length < 4) := by
  decide +kernel

/-- `CutLtBase.lim_h` for the chart `lt`. -/
theorem i1BLt_lim_h (w : ℝ) (hw : 0 < w) : Tendsto (fun s => i1BLt s w -
    (cutPoly 4 fun k => i1BLtH k w).eval (log s)) (𝓝[>] 0) (𝓝 0) := by
  have hg := i1BG_pos hw
  have ht (T : List I1TabTerm) (hT : T ∈ [i1WB2Lt1, i1WB2Lt2, i1WB2Lt3, i1BLtA, i1WB2Lt5]) :=
    i1TabSum_expansion_zero (S := i1WB2SLt (i1BG w)) (G := i1WB2GLt) rfl
      (fun a ha => i1WB2SLt_pos hg a ha) T (i1BG w) (K := 8) fun c hc k hk =>
        (i1BPow_some hk).2 ▸ (i1BLt_pow_bound T hT c hc).1
  have h2 := i1TabSum_expansion_zero (S := i1WB2SLt (i1BG w)) (G := i1WB2GLt) rfl
      (fun a ha => i1WB2SLt_pos hg a ha) i1WB2Lt2 (i1BG w) (K := 4) fun c hc k hk =>
        (i1BPow_some hk).2 ▸ (i1WB2Lt2_pow c hc).1 (i1BPow_some hk).1
  have h := i1BLt_expansion (s := fun s => s) (w := fun _ => w) (fun s => w⁻¹ * s ^ (1 : ℝ))
    (fun F hF => expansion_zero_of_bound one_pos hF) (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine ⟨hs, hw, le_of_eq ?_⟩
      rw [rpow_one]; field_simp) (ht _ (by simp)) h2 (ht _ (by simp)) (ht _ (by simp))
      (ht _ (by simp))
  refine (expansion_lim h).congr fun s => ?_
  congr 1
  simp only [eval_mul, eval_C, cutPoly_eval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => by rw [i1BLtH_eq hk hw]; ring

/-! ### The coefficients at `w → ∞` -/

/-- The coefficient of `log w ^ k` for `w → ∞`. -/
noncomputable def i1BLtKap (k : ℕ) (s : ℝ) : ℝ := 1 / 12 * ((-(1 / 2)) ^ k * (k.factorial : ℝ)⁻¹ *
  i1TabSum (fun _ => 0) i1WB2GLt (i1BTailG k i1WB2Lt2) s 1)

/-- `CutLtBase.lim_κ` for the chart `lt`. -/
theorem i1BLt_lim_kap (s : ℝ) (hs : 0 < s) : Tendsto (fun w => i1BLt s w -
    (cutPoly 4 fun k => i1BLtKap k s).eval (log w)) atTop (𝓝 0) := by
  have hz {c : I1TabTerm} {k : ℕ} (h : i1BPowG c = some k) :
      (∀ a ∈ c.2.2.2.1, a = 0) ∧ (∀ a ∈ c.2.2.2.2, a = 0) ∧ c.2.2.2.2.length = k := by
    unfold i1BPowG at h
    split_ifs at h with h1
    exact ⟨h1, i1BPow_some h⟩
  have ht (T : List I1TabTerm) (hT : T ∈ [i1WB2Lt1, i1WB2Lt2, i1WB2Lt3, i1BLtA, i1WB2Lt5]) :=
    i1BLtT_expansion_top T hs (K := 8) fun c hc k hk =>
      (hz hk).2.2 ▸ (i1BLt_pow_bound T hT c hc).2
  have h2 := i1BLtT_expansion_top i1WB2Lt2 hs (K := 4) fun c hc k hk =>
    (hz hk).2.2 ▸ (i1WB2Lt2_pow c hc).2 (hz hk).1 (hz hk).2.1
  have h := i1BLt_expansion (s := fun _ => s) (w := fun w => w) (fun w => s * w ^ (-1 : ℝ))
    (fun F hF => expansion_top_of_bound one_pos hF) (by
      filter_upwards [eventually_gt_atTop 0] with w hw
      refine ⟨hs, hw, le_of_eq ?_⟩
      rw [rpow_neg_one]; field_simp) (ht _ (by simp)) h2 (ht _ (by simp)) (ht _ (by simp))
      (ht _ (by simp))
  refine (expansion_lim h).congr fun w => ?_
  congr 1
  simp only [eval_mul, eval_C, cutPoly_eval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [i1BLtKap]; ring

/-- `CutLtBase.reg_κ` for the chart `lt`: polynomials in `log s`. -/
theorem i1BLtKap_reg (k : ℕ) : WexpReg fun T => i1BLtKap k (exp T) := by
  unfold i1BLtKap i1TabSum
  refine ((WexpReg.list_sum _ fun c _ => ?_).const_mul _).const_mul _
  have h : (fun T => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
      mword (c.2.2.2.1.map fun _ => (0 : ℝ)) (exp T) * mword (c.2.2.2.2.map i1WB2GLt) 1) =
      fun T => ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 * (c.2.2.2.1.length.factorial : ℝ)⁻¹ *
        mword (c.2.2.2.2.map i1WB2GLt) 1) * T ^ c.2.2.2.1.length := by
    funext T
    rw [mword_zeros (w := c.2.2.2.1.map fun _ => (0 : ℝ)) fun r hr => by simp_all, log_exp,
      List.length_map]
    ring
  rw [h]
  exact (WexpReg.id.pow _).const_mul _

end QED.ThreeLoopE

end
