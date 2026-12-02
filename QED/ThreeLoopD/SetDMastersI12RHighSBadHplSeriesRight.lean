/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplSeriesLeft
public import QED.Polylog.HPLRegular
import QED.Polylog.HPLLowWeight
import QED.Polylog.ExtraIntegrals

/-!
# Set (d), master I₁₂: finite HPL expansion at one

Shuffle removes the leading ones. The remaining words have a
finite endpoint value, and integrating their regular derivative
from that value gives each successive power of the distance.
-/

public section

open Set Real Filter Asymptotics QED.Polylog QED.Polylog.HPL
open scoped Topology

namespace QED.ThreeLoopD

open Letter

/-- Integrate a regular leading letter with its finite endpoint constant. -/
@[expose] noncomputable def i12HSBadHplRightStep (n : ℕ)
    (F : List Letter → List I12HSBadPowerLogTerm) (w : List Letter) :
    List I12HSBadPowerLogTerm :=
  i12HSBadPowerLogConstant (hpl w 1) ::
    match w with
    | zero :: v => i12HSBadPowerLogGeomInt n (-1) 1 (F v)
    | negOne :: v => i12HSBadPowerLogGeomInt n (-1 / 2) (1 / 2) (F v)
    | _ => []

/-- Insert the logarithm factors of the endpoint shuffle expansion. -/
@[expose] noncomputable def i12HSBadHplRightShuffle
    (F : List Letter → List I12HSBadPowerLogTerm) (rs : List (ℚ × ℕ × List Letter)) :
    List I12HSBadPowerLogTerm :=
  rs.flatMap fun p =>
    (F p.2.2).map (I12HSBadPowerLogTerm.logScale ((p.1 : ℝ) * (-1) ^ p.2.1) p.2.1)

/-- Right HPL expansion through the indicated power of 1-x. -/
@[expose] noncomputable def i12HSBadHplRightSeries :
    ℕ → List Letter → List I12HSBadPowerLogTerm
  | 0, w => i12HSBadHplRightShuffle
      (i12HSBadHplRightStep 0 fun _ => []) (regExpandWord w)
  | n + 1, w => i12HSBadHplRightShuffle
      (i12HSBadHplRightStep (n + 1) (i12HSBadHplRightSeries n)) (regExpandWord w)

private theorem i12HSBad_hplRightStep_error (n : ℕ)
    (F : List Letter → List I12HSBadPowerLogTerm) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hF : ∀ w, (fun t => hpl w (1 - t) - i12HSBadPowerLogEval (F w) t)
      =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ - 1)))
    (w : List Letter) (hw : w.head? ≠ some one) :
    (fun t => hpl w (1 - t) - i12HSBadPowerLogEval (i12HSBadHplRightStep n F w) t)
      =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ)) := by
  cases w with
  | nil =>
    simp [i12HSBadHplRightStep, i12HSBadPowerLogEval, i12HSBadPowerLogConstant,
      I12HSBadPowerLogTerm.eval]
    exact isBigO_zero _ _
  | cons a w =>
    have ha : a ≠ one := by simpa using hw
    have hg := i12HSBad_hpl_right_isBigO w hδ₁
    have hf := (tendsto_hpl_one ha w).comp tendsto_one_sub_nhdsGT_zero
    have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun u => hpl (a :: w) (1 - u)) (a.kernel (1 - t) * hpl w (1 - t) * (-1)) t :=
      (hasDerivAt_hpl_cons a w ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩).comp t
        ((hasDerivAt_id' t).const_sub 1)
    cases a with
    | one => exact False.elim (ha rfl)
    | zero =>
      have hd' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          HasDerivAt (fun u => hpl (zero :: w) (1 - u))
            ((-1) / (1 - 1 * t) * hpl w (1 - t)) t := by
        refine (hd t ht).congr_deriv ?_
        simp [kernel_zero, div_eq_mul_inv]
      exact i12HSBadPowerLogGeom_approx n (-1) 1 (hpl (zero :: w) 1) _
        hδ hδ₁ hd' hg (hF w) hf
    | negOne =>
      have hd' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          HasDerivAt (fun u => hpl (negOne :: w) (1 - u))
            ((-1 / 2) / (1 - (1 / 2) * t) * hpl w (1 - t)) t := by
        refine (hd t ht).congr_deriv ?_
        have h₁ : 1 + (1 - t) = 2 * (1 - (1 / 2) * t) := by ring
        have h₂ : 1 - (1 / 2) * t ≠ 0 := by linarith [ht.2]
        rw [kernel_negOne, h₁]
        field_simp [h₂]
      exact i12HSBadPowerLogGeom_approx n (-1 / 2) (1 / 2) (hpl (negOne :: w) 1) _
        hδ hδ₁ hd' hg (hF w) hf

private theorem i12HSBad_powerLog_rightShuffle_eval (F : List Letter → List I12HSBadPowerLogTerm)
    (rs : List (ℚ × ℕ × List Letter)) (t : ℝ) :
    ((rs.map fun p => (p.1 : ℝ) * (-log t) ^ p.2.1 *
      (hpl p.2.2 (1 - t) - i12HSBadPowerLogEval (F p.2.2) t)).sum) =
      evalExp (-log t) (fun u => hpl u (1 - t)) rs -
        i12HSBadPowerLogEval (i12HSBadHplRightShuffle F rs) t := by
  induction rs with
  | nil => simp [evalExp, i12HSBadHplRightShuffle, i12HSBadPowerLogEval]
  | cons p rs ih =>
    simp only [List.map_cons, List.sum_cons]
    have he : i12HSBadHplRightShuffle F (p :: rs) =
        (F p.2.2).map (I12HSBadPowerLogTerm.logScale ((p.1 : ℝ) * (-1) ^ p.2.1) p.2.1) ++
          i12HSBadHplRightShuffle F rs := by simp [i12HSBadHplRightShuffle]
    rw [ih, he, i12HSBadPowerLogEval_append,
      i12HSBadPowerLogEval_logScale]
    change _ = (p.1 : ℝ) * (-log t) ^ p.2.1 * hpl p.2.2 (1 - t) +
      evalExp (-log t) (fun u => hpl u (1 - t)) rs - _
    rw [← neg_one_mul (log t), mul_pow]
    ring

private theorem i12HSBad_hplRightShuffle_error (n : ℕ) {δ η : ℝ} (hη : δ < η)
    (F : List Letter → List I12HSBadPowerLogTerm)
    (hf : ∀ w, w.head? ≠ some one →
      (fun t => hpl w (1 - t) - i12HSBadPowerLogEval (F w) t)
        =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + η))) (w : List Letter) :
    (fun t => hpl w (1 - t) - i12HSBadPowerLogEval
      (i12HSBadHplRightShuffle F (regExpandWord w)) t)
      =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ)) := by
  let a := fun (p : ℚ × ℕ × List Letter) (t : ℝ) =>
    (p.1 : ℝ) * (-log t) ^ p.2.1 * (hpl p.2.2 (1 - t) - i12HSBadPowerLogEval (F p.2.2) t)
  have he (p : ℚ × ℕ × List Letter) (hp : p ∈ regExpandWord w) :
      a p =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ)) := by
    have hlog := (i12HSBad_isBigO_log_pow p.2.1 (sub_pos.mpr hη)).const_mul_left
      ((p.1 : ℝ) * (-1) ^ p.2.1)
    have H := i12HSBad_isBigO_mul_rpow hlog (hf p.2.2 (head_ne_one_of_mem_regExpandWord _ hp))
    rw [show -(η - δ) + ((n : ℝ) + η) = (n : ℝ) + δ by ring] at H
    exact H.congr_left fun t => by
      unfold a
      rw [← neg_one_mul (log t), mul_pow]
      ring
  have hsum (rs : List (ℚ × ℕ × List Letter)) (h : ∀ p ∈ rs, p ∈ regExpandWord w) :
      (fun t => (rs.map (a · t)).sum) =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ)) := by
    induction rs with
    | nil => exact isBigO_zero _ _
    | cons p ps ih =>
      exact (he p (h p List.mem_cons_self)).add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  refine (hsum _ (fun _ hp => hp)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  rw [hpl_eq_regExpand w ht', hpl_one ht', sub_sub_cancel]
  exact i12HSBad_powerLog_rightShuffle_eval F _ t

/-- The right expansion has a remainder of order strictly higher than its truncation order. -/
theorem i12HSBad_hpl_right_series_error (n : ℕ) (w : List Letter) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) :
    (fun t => hpl w (1 - t) - i12HSBadPowerLogEval (i12HSBadHplRightSeries n w) t)
      =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ)) := by
  induction n generalizing w δ with
  | zero =>
    let η := (1 + δ) / 2
    have hη : δ < η := by unfold η; linarith
    have hη₀ : 0 < η := hδ.trans hη
    have hη₁ : η < 1 := by unfold η; linarith
    apply i12HSBad_hplRightShuffle_error 0 hη
    apply i12HSBad_hplRightStep_error 0 _ hη₀ hη₁
    intro w
    simpa [i12HSBadPowerLogEval] using i12HSBad_hpl_right_isBigO w hη₁
  | succ n ih =>
    let η := (1 + δ) / 2
    have hη : δ < η := by unfold η; linarith
    have hη₀ : 0 < η := hδ.trans hη
    have hη₁ : η < 1 := by unfold η; linarith
    apply i12HSBad_hplRightShuffle_error (n + 1) hη
    apply i12HSBad_hplRightStep_error (n + 1) _ hη₀ hη₁
    intro w
    convert ih w hη₀ hη₁ using 2
    push_cast
    ring

end QED.ThreeLoopD
