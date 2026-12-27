/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpacePair
public import QED.FourLoop.SetTwoB.TwinSpaceRimCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The certificate of the integrand at equal squares and at infinity

Together with the counterterms of the forms, the certificate of the integrand has finite limits at
`t = s` and at infinity. The difference of the two limits is a combination of fourteen functions of
`s`.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Rim
noncomputable section
open Tele Forms Ends Pair Large
variable {s t : ℝ} {f g : ℝ → ℝ}

/-! ### Expansions at infinity with terms of the second order -/

/-- The expansion `End` with the additional terms `v 5 t² + v 6 t² log t`. -/
def Far (f : ℝ → ℝ) (v : Fin 7 → ℝ) : Prop := Tendsto (fun t => f t - (v 5 * t ^ 2 +
  v 6 * (t ^ 2 * log t) + (v 0 * t + v 1 * (t * log t) + v 2 * log t ^ 2 + v 3 * log t + v 4)))
    atTop (𝓝 0)

theorem Far.add {v w : Fin 7 → ℝ} (hf : Far f v) (hg : Far g w) :
    Far (fun t => f t + g t) (v + w) := by
  have h := Tendsto.add hf hg
  rw [add_zero] at h
  refine h.congr fun t => ?_
  simp only [Pi.add_apply]; ring

theorem Far.smul {v : Fin 7 → ℝ} (hf : Far f v) (c : ℝ) : Far (fun t => c * f t) (c • v) := by
  have h := Tendsto.const_mul c hf
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem Far.congr {v w : Fin 7 → ℝ} (hf : Far f v) (h : ∀ᶠ t in atTop, g t = f t) (e : w = v) :
    Far g w := by
  subst e
  refine Tendsto.congr' ?_ hf
  filter_upwards [h] with t ht
  rw [ht]

theorem Far.limit {v : Fin 7 → ℝ} (hf : Far f v) (h₀ : v 0 = 0) (h₁ : v 1 = 0) (h₂ : v 2 = 0)
    (h₃ : v 3 = 0) (h₅ : v 5 = 0) (h₆ : v 6 = 0) : Tendsto f atTop (𝓝 (v 4)) := by
  have h := Tendsto.add_const (v 4) hf
  rw [zero_add] at h
  refine h.congr fun t => ?_
  rw [h₀, h₁, h₂, h₃, h₅, h₆]; ring

theorem far_of {v : Fin 5 → ℝ} (h : End f v) : Far f ![v 0, v 1, v 2, v 3, v 4, 0, 0] := by
  refine Tendsto.congr (fun t => ?_) h
  simp only [Matrix.cons_val]; ring

/-! ### The terms of higher order -/

theorem far_square : Far (fun t => t ^ 2) ![0, 0, 0, 0, 0, 1, 0] := by
  refine tendsto_const_nhds.congr fun t => ?_
  simp only [Matrix.cons_val]; ring

theorem far_root : Far (fun t => t * disc t) ![2, 0, 0, 0, -2, 1, 0] := by
  obtain ⟨c, h⟩ := stem_three
  have k := h.mul inv_small
  rw [mul_zero] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have q : disc t = t * stem t := disc_eq ht
  simp only [Matrix.cons_val]
  rw [q]; field_simp; ring

theorem far_angle : Far (fun t => t ^ 2 * angle t) ![2, 0, 0, 0, -3, 0, 1] := by
  obtain ⟨c, h⟩ := rest_three
  have k := h.mul inv_small
  rw [mul_zero] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have q : angle t = rest t + log t := angle_eq ht
  simp only [Matrix.cons_val]
  rw [q]; field_simp; ring

theorem far_arc : Far (fun t => t * arc t) ![2, 2, 0, -2, 1, 0, 1] := by
  obtain ⟨c, h⟩ := stem_three
  obtain ⟨c', h'⟩ := rest_three
  have i := inv_small
  have k := (((h.mul log_small).add ((stem_two.first.mul h').mul i)).add
    ((i.const_mul (-10)).add ((i.mul i).const_mul 6))).add
      (h.mul (((i.mul i).const_mul 2).sub (((i.mul i).mul i).const_mul 3)))
  simp only [mul_zero, add_zero, sub_zero] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have q : disc t = t * stem t := disc_eq ht
  have q' : angle t = rest t + log t := angle_eq ht
  simp only [Matrix.cons_val, arc]
  rw [q, q']; field_simp; ring

/-- The average of `1/(A C)`, multiplied by `t`. -/
theorem first_shift : Leads (fun s t => t * average 1 0 1 s t) phi (fun s => -phi s) :=
  .average_shift 1 (by norm_num) fun _ hs => ⟨coef_first hs, coef_first_next hs⟩

theorem kite_shift : Leads (fun s t => t * (t * average 1 1 1 s t)) phi kiteNext := by
  obtain ⟨A, h, a⟩ := kite_leads
  exact ⟨A, h, fun s hs => ⟨(a s hs).1, (a s hs).2.trans (coef_kite_next hs)⟩⟩

theorem second_shift : ∃ a, Leads (fun s t => t * (t * average 0 1 1 s t)) (fun _ => 1) a :=
  ⟨_, _, fun _ hs => ((Expandable.average hs 0 (j := 1) (k := 1) (by norm_num)).shift fun s => by
    rw [averageCoef_low 0 (by norm_num)]; rfl).shift fun s => by
      rw [averageCoef_low 0 (by norm_num)]; rfl,
    fun s hs => ⟨(averageCoef_lead hs 0 1 1).trans (averages.one s 1 hs one_pos), rfl⟩⟩

theorem kite_value (hs : 0 < s) : kiteCoef.val (root s) = kiteNext s := by
  simp only [kiteCoef, Coef.val, Rows.val₁, kiteNext, Matrix.cons_val]
  have h₁ := (point hs).hm
  field_simp; push_cast; ring

/-- The condition for a term with an expansion. -/
def farOk (m : Fin 12) (c : Fin 16) : Bool := (lateComb m c).isSome || endOk m c

theorem far_term (hs : 0 < s) (m : Fin 12) (c : Fin 16) (h : farOk m c = true) :
    Far (fun t => Tele.power m s t * comp c s t) fun i => value s (farComb m c i) := by
  have z := value_nil s
  have p := ratio_value hs
  have k := kite_value hs
  have l := later hs
  have arcs {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads (fun s t => t * f s t) a₀ a₁) :
      End (fun t => t * (f s t * Tele.arc t)) ![0, a₀ s, 0, a₁ s + 2 * a₀ s, 2 * a₀ s] :=
    (grows_end (grows_arc.mul h) hs).2.congr (l.mono fun t ht => by
      have := ht.2; field_simp) (by simp)
  have arcs' {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads (fun s t => t * (t * f s t)) a₀ a₁) :
      End (fun t => t * (f s t * Tele.arc t)) ![0, 0, 0, a₀ s, 0] :=
    (grows_end (grows_arc.mul h) hs).1.congr (l.mono fun t ht => by
      have := ht.2; field_simp) (by simp)
  by_cases e : (lateComb m c).isSome
  swap
  · have e' : lateComb m c = none := by simpa using e
    have o : endOk m c = true := by simpa [farOk, e'] using h
    refine (far_of (end_term hs m c o)).congr (.of_forall fun _ => rfl) ?_
    funext i
    simp only [farComb, e', Option.elim]
    fin_cases i <;> first | exact end_value hs m c _ | exact rfl
  have w : c = 0 ∧ m = 2 ∨ c = 1 ∧ m = 1 ∨ c = 2 ∧ m = 2 ∨ c = 3 ∧ m = 1 ∨ c = 7 ∧ m = 2 ∨
      c = 8 ∧ m = 2 ∨ c = 9 ∧ m = 2 ∨ c = 9 ∧ m = 3 ∨ c = 13 ∧ m = 1 ∨ c = 14 ∧ m = 1 ∨
      c = 15 ∧ m = 1 ∨ c = 15 ∧ m = 2 ∨ m = 5 ∨ m = 6 := by
    clear h l p k arcs arcs' z hs; revert m c; decide +kernel
  rcases w with h₁ | h₂ | h₃ | h₄ | h₅ | h₆ | h₇ | h₈ | h₉ | h₁₀ | h₁₁ | h₁₂ | h₁₃
  · obtain ⟨rfl, rfl⟩ := h₁
    refine far_square.congr (.of_forall fun t => mul_one _) ?_
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, value_num, z]
  · obtain ⟨rfl, rfl⟩ := h₂
    refine far_root.congr (.of_forall fun t => rfl) ?_
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, value_num, z]
  · obtain ⟨rfl, rfl⟩ := h₃
    refine far_angle.congr (.of_forall fun t => rfl) ?_
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, value_num, z]
  · obtain ⟨rfl, rfl⟩ := h₄
    refine far_arc.congr (.of_forall fun t => rfl) ?_
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, value_num, z]
  · obtain ⟨rfl, rfl⟩ := h₅
    refine (far_of (grows_end (.of_leads first_shift) hs).2).congr (.of_forall fun t => ?_) ?_
    · change t ^ 2 * average 1 0 1 s t = t * (t * average 1 0 1 s t); ring
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, value_num, value_times, z, p]
  · obtain ⟨rfl, rfl⟩ := h₆
    obtain ⟨a, j⟩ := second_shift
    refine (far_of (grows_end (.of_leads j) hs).1).congr (.of_forall fun t => ?_) ?_
    · change t ^ 2 * average 0 1 1 s t = t * (t * average 0 1 1 s t); ring
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, value_num, z]
  · obtain ⟨rfl, rfl⟩ := h₇
    refine (far_of (grows_end (.of_leads kite_shift) hs).1).congr (.of_forall fun t => ?_) ?_
    · change t ^ 2 * average 1 1 1 s t = t * (t * average 1 1 1 s t); ring
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, z, p]
  · obtain ⟨rfl, rfl⟩ := h₈
    refine (far_of (grows_end (.of_leads kite_shift) hs).2).congr (.of_forall fun t => ?_) ?_
    · change t ^ 3 * average 1 1 1 s t = t * (t * (t * average 1 1 1 s t)); ring
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, z, p, k]
  · obtain ⟨rfl, rfl⟩ := h₉
    refine (far_of (arcs first_shift)).congr (.of_forall fun t => rfl) ?_
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, value_num, value_times, z, p]
    ring
  · obtain ⟨rfl, rfl⟩ := h₁₀
    obtain ⟨a, j⟩ := second_shift
    refine (far_of (arcs' j)).congr (.of_forall fun t => rfl) ?_
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, value_num, z]
  · obtain ⟨rfl, rfl⟩ := h₁₁
    refine (far_of (arcs' kite_shift)).congr (.of_forall fun t => rfl) ?_
    funext i; fin_cases i <;> simp [farComb, lateComb, value_lone, z, p]
  · obtain ⟨rfl, rfl⟩ := h₁₂
    refine (far_of (arcs (f := fun s t => t * average 1 1 1 s t) kite_shift)).congr
      (.of_forall fun t => ?_) ?_
    · change t ^ 2 * (average 1 1 1 s t * arc t) = t * (t * average 1 1 1 s t * arc t); ring
    funext i; fin_cases i <;>
      simp [farComb, lateComb, value_lone, value_num, value_times, value_append, z, p, k]
  · have d : Tendsto _ _ _ := end_double hs (m := 4) (.inl rfl) c
    simp only [Pi.zero_apply, zero_mul, add_zero, sub_zero] at d
    have q : Tendsto (fun t => Tele.power m s t * comp c s t) atTop (𝓝 0) := by
      rcases h₁₃ with rfl | rfl
      · refine d.congr fun t => ?_
        change 1 / t * (1 / t * _) = 1 / t ^ 2 * _
        ring
      · have d' := inv_small.mul d
        rw [mul_zero] at d'
        refine d'.congr fun t => ?_
        change t⁻¹ * (1 / t * (1 / t * _)) = 1 / t ^ 3 * _
        ring
    refine q.congr fun t => ?_
    rcases h₁₃ with rfl | rfl <;> simp [farComb, lateComb, z]

theorem far_tail (hs : 0 < s) : ∀ l : List (Fin 16 × Fin 12 × Coef),
    (∀ r ∈ l, farOk r.2.1 r.1 = true) → Far (fun t => tailVal s t l)
      (Ends.total (root s) (fun m c i => value s (farComb m c i)) l)
  | [], _ => by
    refine tendsto_const_nhds.congr fun d => ?_
    simp [Tele.tailVal, Ends.total]
  | r :: l, h => ((far_term hs r.2.1 r.1 (h r (by simp))).smul (r.2.2.val (root s))).add
      (far_tail hs l fun q hq => h q (by simp [hq]))

end
end QED.ChainPilot.Twin.Space.Rim
end
