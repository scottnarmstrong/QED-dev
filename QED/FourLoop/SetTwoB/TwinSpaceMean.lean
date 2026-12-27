/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGoals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Averages over the directions: finiteness, linearity and the use of a certificate
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
variable {s t : ℝ} {w : ℝ × ℝ × ℝ} {F G : Letters → ℂ}

theorem point_zero (s t : ℝ) (w : ℝ × ℝ × ℝ) : point s t w 0 = s := rfl
theorem point_one (s t : ℝ) (w : ℝ × ℝ × ℝ) : point s t w 1 = t := rfl

theorem lineA_re (s t : ℝ) (w : ℝ × ℝ × ℝ) : (lineA (point s t w)).re = s := by
  simp [lineA, point]

theorem lineB_re (s t : ℝ) (w : ℝ × ℝ × ℝ) : (lineB (point s t w)).re = t := by
  simp [lineB, point]

theorem lineA_ne (hs : 0 < s) (t : ℝ) (w : ℝ × ℝ × ℝ) : lineA (point s t w) ≠ 0 := fun h =>
  hs.ne' ((lineA_re s t w).symm.trans (by rw [h, Complex.zero_re]))

theorem lineB_ne (ht : 0 < t) (s : ℝ) (w : ℝ × ℝ × ℝ) : lineB (point s t w) ≠ 0 := fun h =>
  ht.ne' ((lineB_re s t w).symm.trans (by rw [h, Complex.zero_re]))

theorem direction_le (w : ℝ × ℝ × ℝ) :
    -1 ≤ cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2 := by
  nlinarith [sin_sq_add_cos_sq w.1, sin_sq_add_cos_sq w.2.1, sin_sq_add_cos_sq w.2.2,
    sq_nonneg (cos w.1 + cos w.2.1), sq_nonneg (sin w.1 + sin w.2.1 * cos w.2.2),
    mul_nonneg (sq_nonneg (sin w.2.1)) (sq_nonneg (sin w.2.2))]

theorem lineC_re (s t : ℝ) (w : ℝ × ℝ × ℝ) : (lineC (point s t w)).re =
    s + t + 2 * (√s * √t) * (cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2) := by
  simp only [lineC, point, Fin.isValue, Matrix.cons_val, Complex.add_re, Complex.ofReal_re]
  simp

theorem lineC_pos (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (w : ℝ × ℝ × ℝ) :
    0 < (lineC (point s t w)).re := by
  rw [lineC_re]
  have hd := direction_le w
  have hp : 0 ≤ √s * √t := by positivity
  have hq : 0 < (√s - √t) ^ 2 := by
    refine sq_pos_of_ne_zero (sub_ne_zero.mpr fun e => h ?_)
    rw [← sq_sqrt hs.le, ← sq_sqrt ht.le, e]
  nlinarith [sq_sqrt hs.le, sq_sqrt ht.le, mul_le_mul_of_nonneg_left hd hp]

theorem lineC_ne (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (w : ℝ × ℝ × ℝ) :
    lineC (point s t w) ≠ 0 := fun e =>
  (lineC_pos hs ht h w).ne' (by rw [e, Complex.zero_re])

theorem point_cont (s t : ℝ) (i : Fin 5) : Continuous fun w => point s t w i := by
  fin_cases i <;> simp only [point, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

theorem lineA_cont (s t : ℝ) : Continuous fun w => lineA (point s t w) :=
  (point_cont s t 0).add (point_cont s t 3)
theorem lineB_cont (s t : ℝ) : Continuous fun w => lineB (point s t w) :=
  (point_cont s t 1).add (point_cont s t 4)
theorem lineC_cont (s t : ℝ) : Continuous fun w => lineC (point s t w) :=
  ((((point_cont s t 0).add (point_cont s t 1)).add (point_cont s t 2)).add
    (point_cont s t 3)).add (point_cont s t 4)

theorem power_cont (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (i j k : ℤ) :
    Continuous fun w => power i j k (point s t w) :=
  (((lineA_cont s t).zpow₀ _ fun w => .inl (lineA_ne hs t w)).mul
    ((lineB_cont s t).zpow₀ _ fun w => .inl (lineB_ne ht s w))).mul
      ((lineC_cont s t).zpow₀ _ fun w => .inl (lineC_ne hs ht h w))

theorem rot_cont (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (o : Fin 6) (i j k : ℤ) :
    Continuous fun w => rot o i j k (point s t w) := by
  have h₀ := power_cont hs ht h i j k
  have h₁ := power_cont hs ht h (i + 1) j k
  have h₂ := power_cont hs ht h i (j + 1) k
  have h₃ := power_cont hs ht h i j (k + 1)
  have x₀ := point_cont s t 0
  have x₁ := point_cont s t 1
  have x₂ := point_cont s t 2
  have x₃ := point_cont s t 3
  have x₄ := point_cont s t 4
  fin_cases o <;> simp only [rot, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

theorem angles_compact : IsCompact angles := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem jacobian_cont : Continuous jacobian := by unfold jacobian; fun_prop

theorem mean_int (hf : Continuous fun w => F (point s t w)) :
    IntegrableOn (fun w => (jacobian w : ℂ) * F (point s t w)) angles :=
  ((Complex.continuous_ofReal.comp jacobian_cont).mul hf).continuousOn.integrableOn_compact
    angles_compact

theorem mean_add (hf : Continuous fun w => F (point s t w))
    (hg : Continuous fun w => G (point s t w)) :
    mean (fun x => F x + G x) s t = mean F s t + mean G s t := by
  simp only [mean, mul_add]
  rw [integral_add (mean_int hf) (mean_int hg), mul_add]

theorem mean_mul (c : ℂ) (F : Letters → ℂ) (s t : ℝ) :
    mean (fun x => c * F x) s t = c * mean F s t := by
  have h (w : ℝ × ℝ × ℝ) : (jacobian w : ℂ) * (c * F (point s t w)) =
      c * ((jacobian w : ℂ) * F (point s t w)) := by ring
  simp only [mean, h, integral_const_mul]
  ring

theorem mean_congr (h : ∀ w, F (point s t w) = G (point s t w)) : mean F s t = mean G s t := by
  simp only [mean, h]

/-- Averages of finite combinations. -/
theorem mean_list {ι : Type*} (L : List ι) (c : ι → ℂ) (f : ι → Letters → ℂ)
    (hf : ∀ i, Continuous fun w => f i (point s t w)) :
    (Continuous fun w => (L.map fun i => c i * f i (point s t w)).sum) ∧
      mean (fun x => (L.map fun i => c i * f i x).sum) s t =
        (L.map fun i => c i * mean (f i) s t).sum := by
  induction L with
  | nil => exact ⟨by simpa using continuous_const, by simp [mean]⟩
  | cons i L h =>
    have hi : Continuous fun w => c i * f i (point s t w) := continuous_const.mul (hf i)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨hi.add h.1, ?_⟩
    rw [mean_add (F := fun x => c i * f i x) (G := fun x => (L.map fun i => c i * f i x).sum)
      hi h.1, h.2, mean_mul]

theorem Ratio.eval_cast (q : Ratio) (s t : ℝ) :
    q.eval (s : ℂ) (t : ℂ) = ((q.eval s t : ℝ) : ℂ) := by
  have h (l : List (ℤ × ℕ × ℕ)) :
      (l.map fun r => (r.1 : ℂ) * (s : ℂ) ^ r.2.1 * (t : ℂ) ^ r.2.2).sum =
        (((l.map fun r => (r.1 : ℝ) * s ^ r.2.1 * t ^ r.2.2).sum : ℝ) : ℂ) := by
    induction l with
    | nil => simp
    | cons r l h => simp [h]
  simp only [Ratio.eval, h]
  push_cast
  rfl

theorem re_list {ι : Type*} (L : List ι) (c : ι → ℝ) (z : ι → ℂ) :
    ((L.map fun i => (c i : ℂ) * z i).sum).re = (L.map fun i => c i * (z i).re).sum := by
  induction L with
  | nil => simp
  | cons i L h => simp [h]

/-- The average of the integrand of a graph. -/
def level (G : List Term) (s t : ℝ) : ℝ := (mean (amp G) s t).re

/-- A certificate reduces the average of a graph to the listed averages. -/
theorem certified {G : List Term} {L : List ((ℤ × ℤ × ℤ) × Ratio)} {C : List Row}
    (hr : Rotations) (hc : Certificate G L C) (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    level G s t = reduced L average s t := by
  have hp (r : (ℤ × ℤ × ℤ) × Ratio) := power_cont hs ht h r.1.1 r.1.2.1 r.1.2.2
  have hq (r : Row) := rot_cont hs ht h r.op r.i r.j r.k
  have h₁ := mean_list L (fun r => ((r.2.eval s t : ℝ) : ℂ)) _ hp
  have h₂ := mean_list C (fun r => ((r.q.eval s t : ℝ) : ℂ)) _ hq
  have hz : (C.map fun r => ((r.q.eval s t : ℝ) : ℂ) * mean (rot r.op r.i r.j r.k) s t).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      rw [hr _ _ _ _ _ _ hs ht h, mul_zero]
  have he : mean (amp G) s t = mean (fun x =>
      (L.map fun r => ((r.2.eval s t : ℝ) : ℂ) * power r.1.1 r.1.2.1 r.1.2.2 x).sum +
        (C.map fun r => ((r.q.eval s t : ℝ) : ℂ) * rot r.op r.i r.j r.k x).sum) s t := by
    refine mean_congr fun w => ?_
    have hc' := hc (point s t w)
    simp only [point_zero, point_one, Ratio.eval_cast] at hc'
    refine hc' ?_ ?_ ?_ ?_ ?_ ?_ ?_ (lineA_ne hs t w) (lineB_ne ht s w) (lineC_ne hs ht h w)
    all_goals norm_cast
    all_goals first | exact sub_ne_zero.mpr h | positivity
  rw [level, he, mean_add h₁.1 h₂.1, h₁.2, h₂.2, hz, add_zero, re_list]
  rfl
end
end QED.ChainPilot.Twin.Space
end
