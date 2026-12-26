/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.ChordMonomials
public import QED.DimReg.Convergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A computable open convergence region for every covered chord family

For N parameters, the index vector w and dimension slope 6N give
absolute convergence on the open tube d.re = 6Nt, t > 0,
|ν.re - tw| < t/2 componentwise. No assertion at a divergent physical index
is implicit in this result.
-/

@[expose] public section

open Real Filter Set MeasureTheory QED.DimReg

namespace QED.OpenPilot

variable {N L E : ℕ}

noncomputable def boxExp (w : Fin N → ℕ) (t : ℝ) (ν : Fin N → ℂ)
    (T : Finset (Fin N)) (j : Fin N) : ℝ :=
  (ν j).re - 1 - t * (w j + if j ∈ T then (1:ℝ)/2 else -1/2)

theorem log_box_product (a : Fin N → ℝ) {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    log (∏ j, x j ^ a j) = ∑ j, a j * log (x j) := by
  rw [log_prod (fun j _ => (rpow_pos_of_pos (hx j) _).ne')]
  exact Finset.sum_congr rfl fun j _ => log_rpow (hx j) _

theorem box_log_slack (w : Fin N → ℕ) (ν : Fin N → ℂ) (t : ℝ)
    (T : Finset (Fin N)) (x : Fin N → ℝ) (hx : x ∈ box T) :
    (∑ j, boxExp w t ν T j * log (x j)) =
      (∑ j, ((ν j).re - 1) * log (x j)) -
      t * ((∑ j, (w j:ℝ) * log (x j)) + (∑ j, |log (x j)|) / 2) := by
  rw [Finset.sum_div,← Finset.sum_add_distrib, Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : x j ∈ boxSide T j := hx j (mem_univ j)
  unfold boxSide at hs
  unfold boxExp
  by_cases h : j ∈ T
  · rw [ite_eq_left h] at hs ⊢
    rw [abs_of_nonneg (log_nonneg (le_of_lt hs))]
    ring
  · rw [ite_eq_right h] at hs ⊢
    rw [abs_of_nonpos (log_nonpos hs.1.le hs.2)]
    ring

theorem lp_of_slack {G : (Fin N → ℝ) → ℝ} (hG : Measurable G)
    (hpos : ∀ x ∈ posOrthant N, 0 < G x) (w : Fin N → ℕ)
    (h : ∀ x ∈ posOrthant N, (∑ r, (w r:ℝ) * log (x r)) + (∑ r, |log (x r)|) / 2 ≤
      3 * (N:ℝ) * log (G x)) (ν : Fin N → ℂ) (d : ℂ) {t : ℝ}
    (ht : 0 < t) (hd : d.re = 6 * (N:ℝ) * t)
    (hν : ∀ j, |(ν j).re - t * (w j:ℝ)| < t/2) : LPConvergent G ν d := by
  refine lpConvergent_of_box_bound hG hpos ν d (fun _ => 1) (boxExp w t ν) ?_ ?_ ?_
  · intro T j hj
    rw [boxExp, ite_eq_right hj]
    linarith [(abs_lt.mp (hν j)).1]
  · intro T j hj
    rw [boxExp, ite_eq_left hj]
    linarith [(abs_lt.mp (hν j)).2]
  · intro T x hx
    have hxp := (mem_posOrthant (N := N)).mp hx.2
    have hgp := hpos x hx.2
    have hp (a : Fin N → ℝ) : 0 < ∏ j, x j ^ a j :=
      Finset.prod_pos fun j _ => rpow_pos_of_pos (hxp _) _
    rw [one_mul]
    apply (log_le_log_iff (mul_pos (hp _) (rpow_pos_of_pos hgp _)) (hp _)).mp
    rw [log_mul (hp _).ne' (rpow_pos_of_pos hgp _).ne',log_box_product _ hxp,
      log_rpow hgp, log_box_product _ hxp, box_log_slack w ν t T x hx.1,hd]
    linarith [mul_le_mul_of_nonneg_left (h x hx.2) ht.le]

variable {B : Incidence E L}

/-- A region of genuine absolute convergence for the graph polynomial in Lean. -/
theorem chord_converges (c : Cover B) (ν : Fin (L+E) → ℂ) (d : ℂ) {t : ℝ}
    (ht : 0 < t) (hd : d.re = 6 * ((L+E:ℕ):ℝ) * t)
    (hν : ∀ j, |(ν j).re - t * (weight c j:ℝ)| < t/2) :
    LPConvergent (graph B).toFamily.lpPoly ν d :=
  lp_of_slack (graph B).toFamily.continuous_lpPoly.measurable
    (fun _ hx => (graph B).lpPoly_toFamily_pos (routing B).spans hx)
    (weight c) (fun _ hx => log_slack c hx) ν d ht hd hν

end QED.OpenPilot
end
