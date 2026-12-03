/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6MovingHPLRegular
public import QED.ThreeLoopE.SetEMastersI6MovingPairForms
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Reduction of moving endpoints to fixed iterated integrals

The deletion formula is triangular in the word length. Integrating its
three fixed letters and fixing the integration constant at the collision
share gives a finite combination of fixed words.
-/

public section

open Set Real Filter Topology

namespace QED.ThreeLoopE

/-- A finite real linear combination of words. -/
abbrev I6WordCombination := List (ℝ × List I6MovingLetter)

/-- Terms of a scalar differential in the fixed alphabet. -/
abbrev I6FixedForms := List (ℚ × I6MovingLetter)

/-- A finite combination of endpoint deletions and their fixed differentials. -/
abbrev I6EndpointForms := List (I6FixedForms × List I6MovingLetter)

/-- The regularized value of a linear combination at the upper endpoint. -/
@[expose] noncomputable def i6WordCombinationReg (s : ℝ) (ws : I6WordCombination) : ℝ :=
  (ws.map fun c => c.1 * i6MovingReg s c.2).sum

/-- Prefix a fixed differential to every word and scale each coefficient. -/
@[expose] noncomputable def i6WordPrefix (q : ℚ) (a : I6MovingLetter)
    (ws : I6WordCombination) : I6WordCombination :=
  ws.map fun c => ((q : ℝ) * c.1, a :: c.2)

/-- The formal primitive of a word sum multiplied by a fixed form. -/
@[expose] noncomputable def i6PrimitiveForms (fs : I6FixedForms) (ws : I6WordCombination) :
    I6WordCombination :=
  fs.flatMap fun p => i6WordPrefix p.1 p.2 ws

/-- The formal primitive of the endpoint differential. -/
@[expose] noncomputable def i6EndpointPrimitive (F : List I6MovingLetter → I6WordCombination)
    (fs : I6EndpointForms) : I6WordCombination :=
  fs.flatMap fun p => i6PrimitiveForms p.1 (F p.2)

/-- The fixed-word expansion, with recursion fuel at least the word length. -/
@[expose] noncomputable def i6EndpointTransfer : ℕ → List I6MovingLetter → I6WordCombination
  | 0, _ => [(1, [])]
  | n + 1, w =>
    let P := i6EndpointPrimitive (i6EndpointTransfer n) (i6EndpointPairTerms I6MovingLetter.one w)
    (i6MovingHPL 1 w 1 - i6WordCombinationReg 1 P, []) :: P

private theorem i6_wordSum_append (s x : ℝ) (a b : I6WordCombination) :
    i6MovingWordSum s x (a ++ b) = i6MovingWordSum s x a + i6MovingWordSum s x b := by
  induction a with
  | nil => simp [i6MovingWordSum]
  | cons c cs ih =>
    obtain ⟨c,w⟩ := c
    simp only [List.cons_append, i6MovingWordSum, ih, add_assoc]

private theorem i6_hasDerivAt_wordPrefix {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (q : ℚ)
    (a : I6MovingLetter) (ws : I6WordCombination) :
    HasDerivAt (fun s => i6MovingWordSum 1 s (i6WordPrefix q a ws))
      ((q : ℝ) * a.kernel 1 s * i6MovingWordSum 1 s ws) s := by
  induction ws with
  | nil =>
    simp only [i6WordPrefix, List.map_nil, i6MovingWordSum, mul_zero]
    exact hasDerivAt_const _ _
  | cons c cs ih =>
    obtain ⟨c,w⟩ := c
    simp only [i6WordPrefix, List.map_cons, i6MovingWordSum] at ih ⊢
    refine (((i6_movingHPL_hasDerivAt_argument ⟨by norm_num,le_rfl⟩ hs a w).const_mul
      ((q : ℝ) * c)).fun_add ih).congr_deriv ?_
    ring

private theorem i6_hasDerivAt_primitiveForms {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (fs : I6FixedForms) (ws : I6WordCombination) :
    HasDerivAt (fun s => i6MovingWordSum 1 s (i6PrimitiveForms fs ws))
      (i6PairFormValue s fs * i6MovingWordSum 1 s ws) s := by
  induction fs with
  | nil =>
    simp only [i6PrimitiveForms, List.flatMap_nil, i6MovingWordSum, i6PairFormValue,
      List.map_nil, List.sum_nil, zero_mul]
    exact hasDerivAt_const _ _
  | cons c cs ih =>
    obtain ⟨q,a⟩ := c
    simp only [i6PrimitiveForms, List.flatMap_cons, i6_wordSum_append,
      i6PairFormValue, List.map_cons, List.sum_cons] at ih ⊢
    refine ((i6_hasDerivAt_wordPrefix hs q a ws).fun_add ih).congr_deriv ?_
    ring

private theorem i6_hasDerivAt_endpointPrimitive {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (F : List I6MovingLetter → I6WordCombination) (fs : I6EndpointForms)
    (h : ∀ p ∈ fs, p.1 ≠ [] → i6MovingWordSum 1 s (F p.2) = i6MovingHPL s p.2 1) :
    HasDerivAt (fun s => i6MovingWordSum 1 s (i6EndpointPrimitive F fs))
      (i6MovingWordSum s 1 (fs.map fun p => (i6PairFormValue s p.1,p.2))) s := by
  induction fs with
  | nil =>
    simp only [i6EndpointPrimitive, List.flatMap_nil, List.map_nil, i6MovingWordSum]
    exact hasDerivAt_const _ _
  | cons p ps ih =>
    obtain ⟨f,w⟩ := p
    have H := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [i6EndpointPrimitive, List.flatMap_cons, i6_wordSum_append,
      List.map_cons, i6MovingWordSum] at H ⊢
    refine ((i6_hasDerivAt_primitiveForms hs f (F w)).fun_add H).congr_deriv ?_
    by_cases hne : f = []
    · simp [hne, i6PairFormValue]
    · rw [h (f,w) List.mem_cons_self hne]

/-- Every admissible moving endpoint is the fixed word sum from the triangular differential. -/
theorem i6_endpointTransfer_eq (n : ℕ) (w : List I6MovingLetter) (hn : w.length ≤ n)
    (hw : w.head? ≠ some I6MovingLetter.one) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    i6MovingWordSum 1 s (i6EndpointTransfer n w) = i6MovingHPL s w 1 := by
  induction n generalizing w s with
  | zero =>
    have h : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp [h, i6EndpointTransfer, i6MovingWordSum, i6MovingHPL]
  | succ n ih =>
    let E := i6EndpointPrimitive (i6EndpointTransfer n)
      (i6EndpointPairTerms I6MovingLetter.one w)
    let F (y : ℝ) := i6MovingHPL y w 1
    let P (y : ℝ) := i6MovingWordSum 1 y E
    let U (y : ℝ) := F y - P y
    have hU (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt U 0 y := by
      have hF := i6_movingHPL_hasDerivAt_share_endpoint w hy hw
      have hP := i6_hasDerivAt_endpointPrimitive hy (i6EndpointTransfer n)
        (i6EndpointPairTerms I6MovingLetter.one w) (fun p hp hf => by
          have hlen := i6_endpointPairTerms_length _ _ p hp
          exact ih p.2 (by omega) (i6_endpointPairTerms_regular w hw p hp hf) hy)
      rw [i6_endpointPairTerms_eq hy] at hP
      simpa only [U, F, P, E, sub_self] using hF.fun_sub hP
    have hc (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : U y = U s :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz => (hU z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hU z hz).deriv) hy hs
    have hF : Tendsto F (𝓝[<] 1) (𝓝 (i6MovingHPL 1 w 1)) :=
      i6_movingHPL_tendsto_share_one w ⟨zero_lt_one, le_rfl⟩ (fun _ => hw)
    have hP : Tendsto P (𝓝[<] 1) (𝓝 (i6MovingHPL 1 w 1 - U s)) := by
      apply (hF.sub_const (U s)).congr'
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
      have he := hc y hy
      unfold U at he
      change F y - U s = P y
      linear_combination he
    have hv := i6_moving_wordSum_limit_eq_reg ⟨one_pos,le_rfl⟩ E hP
    change i6MovingHPL 1 w 1 - U s = i6WordCombinationReg 1 E at hv
    change (i6MovingHPL 1 w 1 - i6WordCombinationReg 1 E) * 1 + P s = F s
    unfold U at hv
    linear_combination hv

end QED.ThreeLoopE
