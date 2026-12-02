/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxEndpoint
public import QED.Polylog.HPLRegular
import QED.ThreeLoopD.SetDMastersI15KValFourWVBase

/-!
# Harmonic expansion of a signed slice endpoint

The endpoint differential equation is triangular in word length. Integrating a
harmonic kernel prefixes its letter to the expansion of the shorter word. The
constant is fixed at parameter one by collapse of the moving kernels.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- Coefficients of the kernels at zero, one and minus one. -/
abbrev I15Hx4Weights := ℤ × ℤ × ℤ

/-- Apply the kernel weights at the parameter. -/
@[expose] noncomputable def i15Hx4WeightValue (q : I15Hx4Weights) (u : ℝ) : ℝ :=
  (q.1 : ℝ) * Letter.zero.kernel u + (q.2.1 : ℝ) * Letter.one.kernel u +
    (q.2.2 : ℝ) * Letter.negOne.kernel u

/-- The kernel weights of the upper boundary. -/
def i15Hx4UpperWeights : I15Hx4Letter → I15Hx4Weights
  | .zero | .one => (0, 0, 0)
  | .pos => (0, 1, 0)
  | .neg => (1, 1, 0)

/-- The kernel weights of the lower boundary before negation. -/
def i15Hx4LowerWeights : I15Hx4Letter → I15Hx4Weights
  | .zero | .one => (0, 0, 0)
  | .pos => (1, 1, 0)
  | .neg => (0, 1, 0)

/-- The kernel weights of the contact between two letters. -/
def i15Hx4ContactWeights : I15Hx4Letter → I15Hx4Letter → I15Hx4Weights
  | .zero, .pos | .pos, .zero | .one, .neg | .neg, .one => (1, 1, 0)
  | .zero, .neg | .neg, .zero | .one, .pos | .pos, .one => (0, 1, 0)
  | .pos, .neg | .neg, .pos => (0, 1, 1)
  | _, _ => (0, 0, 0)

/-- The outgoing weights of each position in a deletion. -/
def i15Hx4RightWeights (a : I15Hx4Letter) : List I15Hx4Letter → I15Hx4Weights
  | [] => i15Hx4LowerWeights a
  | b :: _ => i15Hx4ContactWeights a b

private theorem i15Hx4_weight_upper {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (a : I15Hx4Letter) :
    i15Hx4WeightValue (i15Hx4UpperWeights a) u = i15Hx4OffsetD u a * i15Hx4Kernel u a 1 := by
  rw [i15Hx4Kernel_eq_inv a hu, i15Hx4Upper_at_one hu]
  cases a <;> simp [i15Hx4WeightValue, i15Hx4UpperWeights]

private theorem i15Hx4_weight_lower {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (a : I15Hx4Letter) :
    i15Hx4WeightValue (i15Hx4LowerWeights a) u = i15Hx4Lower u a := by
  have h := i15Hx4Lower_kernel hu a
  change -i15Hx4Lower u a = _ at h
  cases a <;> simp [i15Hx4WeightValue, i15Hx4LowerWeights, Letter.kernel] at h ⊢ <;>
    linarith

private theorem i15Hx4_weight_right {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (w : List I15Hx4Letter) :
    i15Hx4WeightValue (i15Hx4RightWeights a w) u = i15Hx4Right u a w := by
  cases w with
  | nil => exact i15Hx4_weight_lower hu a
  | cons b v =>
    change i15Hx4WeightValue (i15Hx4ContactWeights a b) u = i15Hx4Contact u a b
    rw [i15Hx4Contact_kernel hu]
    cases a <;> cases b <;> simp [i15Hx4WeightValue, i15Hx4ContactWeights]

/-- Delete one letter, keeping the three kernel coefficients for each resulting word. -/
def i15Hx4WeightedDeletions (p : I15Hx4Weights) :
    List I15Hx4Letter → List (I15Hx4Weights × List I15Hx4Letter)
  | [] => []
  | a :: w =>
    let q := i15Hx4RightWeights a w
    ((p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2), w) ::
      (i15Hx4WeightedDeletions q w).map (fun cw => (cw.1, a :: cw.2))

private theorem i15Hx4_eval_deletions {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (p : I15Hx4Weights) (w : List I15Hx4Letter) :
    (i15Hx4WeightedDeletions p w).map (fun cw => (i15Hx4WeightValue cw.1 u, cw.2)) =
      i15Hx4Deletions u (i15Hx4WeightValue p u) w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    simp only [i15Hx4WeightedDeletions, i15Hx4Deletions, List.map_cons]
    congr 1
    · rw [← i15Hx4_weight_right hu]
      congr 1
      simp only [i15Hx4WeightValue, Int.cast_sub]
      ring
    · rw [← i15Hx4_weight_right hu, ← ih]
      simp only [List.map_map, Function.comp_def]

/-- The transport data for an endpoint word, omitting divergent deletions. -/
@[expose] def i15Hx4EndpointTerms : List I15Hx4Letter → List (I15Hx4Weights × List I15Hx4Letter)
  | [] => []
  | a :: w => (i15Hx4WeightedDeletions (i15Hx4UpperWeights a) (a :: w)).filter
      (fun cw => cw.2.head? != some .one)

private theorem i15Hx4_filter_prepend (a : I15Hx4Letter) (ha : a ≠ .one)
    (L : List (I15Hx4Weights × List I15Hx4Letter)) :
    (L.map fun cw => (cw.1, a :: cw.2)).filter (fun cw => cw.2.head? != some .one) =
      L.map (fun cw => (cw.1, a :: cw.2)) := by
  rw [List.filter_eq_self]
  intro cw hc
  obtain ⟨dw, _, rfl⟩ := List.mem_map.1 hc
  simpa using ha

private theorem i15Hx4_eval_endpointTerms {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (ha : a ≠ .one) (w : List I15Hx4Letter) :
    ((i15Hx4EndpointTerms (a :: w)).map
      (fun cw => i15Hx4WeightValue cw.1 u * i15Hx4Word u cw.2 1)).sum =
      i15Hx4Eval (i15Hx4Word u)
        (i15Hx4Deletions u (i15Hx4OffsetD u a * i15Hx4Kernel u a 1) (a :: w)) 1 := by
  rw [← i15Hx4_weight_upper hu, ← i15Hx4_eval_deletions hu]
  simp only [i15Hx4EndpointTerms, i15Hx4WeightedDeletions, i15Hx4Eval, List.map_map,
    Function.comp_def, List.filter_cons, i15Hx4_filter_prepend a ha]
  by_cases hw : w.head? = some .one
  · have hc : i15Hx4RightWeights a w = i15Hx4UpperWeights a := by
      cases w with
      | nil => simp at hw
      | cons b v =>
        have hb : b = .one := by simpa using hw
        subst b
        cases a <;> rfl
    simp [hc, hw, i15Hx4WeightValue]
  · simp [hw]

private theorem i15Hx4_weighted_length (p : I15Hx4Weights) (w : List I15Hx4Letter)
    (cw : I15Hx4Weights × List I15Hx4Letter) (hc : cw ∈ i15Hx4WeightedDeletions p w) :
    cw.2.length < w.length := by
  induction w generalizing p cw with
  | nil => simp [i15Hx4WeightedDeletions] at hc
  | cons a w ih =>
    simp only [i15Hx4WeightedDeletions, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨dw, hw, rfl⟩
    · exact Nat.lt_succ_self _
    · exact Nat.succ_lt_succ (ih _ _ hw)

private theorem i15Hx4_endpointTerms_mem {w : List I15Hx4Letter}
    {cw : I15Hx4Weights × List I15Hx4Letter} (hc : cw ∈ i15Hx4EndpointTerms w) :
    cw.2.length < w.length ∧ cw.2.head? ≠ some .one := by
  cases w with
  | nil => simp [i15Hx4EndpointTerms] at hc
  | cons a w =>
    have hh := List.mem_filter.1 hc
    exact ⟨i15Hx4_weighted_length _ _ _ hh.1, by simpa using hh.2⟩

/-- The integral of a smaller HPL expansion against an edge's harmonic kernels. -/
@[expose] noncomputable def i15Hx4HarmonicPrefix (q : I15Hx4Weights) (L : List (ℝ × List Letter)) :
    List (ℝ × List Letter) :=
  L.map (fun cw => ((q.1 : ℝ) * cw.1, .zero :: cw.2)) ++
    L.map (fun cw => ((q.2.1 : ℝ) * cw.1, .one :: cw.2)) ++
    L.map (fun cw => ((q.2.2 : ℝ) * cw.1, .negOne :: cw.2))

/-- The harmonic evaluation of a real linear combination. -/
@[expose] noncomputable def i15Hx4HarmonicEval (L : List (ℝ × List Letter)) (u : ℝ) : ℝ :=
  (L.map fun cw => cw.1 * hpl cw.2 u).sum

private theorem i15Hx4_harmonic_prefix {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (q : I15Hx4Weights) (L : List (ℝ × List Letter)) :
    HasDerivAt (i15Hx4HarmonicEval (i15Hx4HarmonicPrefix q L))
      (i15Hx4WeightValue q u * i15Hx4HarmonicEval L u) u := by
  have hs (b : Letter) (c : ℝ) :
      HasDerivAt (i15Hx4HarmonicEval (L.map fun cw => (c * cw.1, b :: cw.2)))
        (c * (b.kernel u * i15Hx4HarmonicEval L u)) u := by
    have h := (hasDerivAt_i15WV_hpl_prepend L b hu).const_mul c
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [i15Hx4HarmonicEval, List.map_map, Function.comp_def, mul_assoc]
    clear h
    induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, mul_add]
  have h := ((hs .zero q.1).add (hs .one q.2.1)).add (hs .negOne q.2.2)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [i15Hx4HarmonicPrefix, i15Hx4HarmonicEval, List.map_append, List.sum_append,
      Pi.add_apply]
  · unfold i15Hx4WeightValue
    ring

private theorem i15Hx4_harmonic_flatMap {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (D : List (I15Hx4Weights × List I15Hx4Letter))
    (E : List I15Hx4Letter → List (ℝ × List Letter)) :
    HasDerivAt (i15Hx4HarmonicEval (D.flatMap fun cw => i15Hx4HarmonicPrefix cw.1 (E cw.2)))
      ((D.map fun cw => i15Hx4WeightValue cw.1 u * i15Hx4HarmonicEval (E cw.2) u).sum) u := by
  induction D with
  | nil => exact hasDerivAt_const u 0
  | cons cw D ih =>
    have h := (i15Hx4_harmonic_prefix hu cw.1 (E cw.2)).add ih
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [i15Hx4HarmonicEval, List.flatMap_cons, List.map_append,
      List.sum_append, Pi.add_apply]

/-- The endpoint expansion, with a bound on the number of transport steps. -/
@[expose] noncomputable def i15Hx4HarmonicFuel :
    ℕ → List I15Hx4Letter → List (ℝ × List Letter)
  | 0, _ => [(1, [])]
  | n + 1, w =>
    let L := (i15Hx4EndpointTerms w).flatMap
      (fun cw => i15Hx4HarmonicPrefix cw.1 (i15Hx4HarmonicFuel n cw.2))
    let c := (w.map i15Hx4Sign).prod * hpl (w.map i15Hx4Harmonic) 1 -
      (L.map fun cw => cw.1 * hplReg cw.2).sum
    (c, []) :: L

/-- A convergent endpoint needs at most one transport step per letter. -/
@[expose] noncomputable def i15Hx4HarmonicExpansion (w : List I15Hx4Letter) :
    List (ℝ × List Letter) := i15Hx4HarmonicFuel w.length w

private theorem i15Hx4_harmonic_fuel {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (w : List I15Hx4Letter) (hw : w.head? ≠ some .one) (n : ℕ) (hn : w.length ≤ n) :
    i15Hx4Word u w 1 = i15Hx4HarmonicEval (i15Hx4HarmonicFuel n w) u := by
  induction n generalizing w u with
  | zero =>
    have hnil : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.mp hn)
    subst w
    simp [i15Hx4Word, i15Hx4HarmonicEval, i15Hx4HarmonicFuel]
  | succ n ih =>
    let D := i15Hx4EndpointTerms w
    let L := D.flatMap (fun cw => i15Hx4HarmonicPrefix cw.1 (i15Hx4HarmonicFuel n cw.2))
    have hbase := tendsto_i15Hx4Word_param_one_hpl w (x := 1) ⟨zero_lt_one, le_rfl⟩ (Or.inr hw)
    have hd (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun t => i15Hx4Word t w 1)
          ((D.map fun cw => i15Hx4WeightValue cw.1 v * i15Hx4Word v cw.2 1).sum) v := by
      cases w with
      | nil => exact hasDerivAt_const v 1
      | cons a t =>
        rw [show D = i15Hx4EndpointTerms (a :: t) from rfl,
          i15Hx4_eval_endpointTerms hv a (by simpa using hw)]
        exact hasDerivAt_i15Hx4Word_endpoint hv a (by simpa using hw) t
    have hl (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (i15Hx4HarmonicEval L)
          ((D.map fun cw => i15Hx4WeightValue cw.1 v * i15Hx4Word v cw.2 1).sum) v := by
      refine (i15Hx4_harmonic_flatMap hv D (i15Hx4HarmonicFuel n)).congr_deriv ?_
      congr 1
      apply List.map_congr_left
      intro cw hc
      obtain ⟨hc₁, hc₂⟩ := i15Hx4_endpointTerms_mem hc
      rw [ih hv cw.2 hc₂ (Nat.le_of_lt_succ (hc₁.trans_le hn))]
    have he := i15WV_eq_of_hasDerivAt_of_tendsto L hd hl hbase hu
    simpa only [i15Hx4HarmonicFuel, i15Hx4HarmonicEval, List.map_cons, List.sum_cons, hpl_nil,
      mul_one] using he

/-- Endpoint transport determines the HPL expansion throughout the open parameter interval. -/
theorem i15Hx4Word_endpoint_eq_harmonic {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (w : List I15Hx4Letter) (hw : w.head? ≠ some .one) :
    i15Hx4Word u w 1 = i15Hx4HarmonicEval (i15Hx4HarmonicExpansion w) u :=
  i15Hx4_harmonic_fuel hu w hw w.length le_rfl

end QED.ThreeLoopD
