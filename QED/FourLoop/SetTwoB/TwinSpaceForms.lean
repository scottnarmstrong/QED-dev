/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceLead
public import QED.FourLoop.SetTwoB.TwinSpaceTele
public import QED.FourLoop.SetTwoB.TwinSpaceEdgeSecond
public import QED.FourLoop.SetTwoB.TwinSpaceEdgeLine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The finite parts of the forty forms

Each of the forty forms has at most a simple pole at `t = s` and an expansion with one logarithm at
infinity. Its finite part is differentiable in `s`, and the derivative is a combination of the
finite parts plus two boundary values of the certificate.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Forms
open Diag Pilot Large
open QED.ChainPilot.Twin.Space.Inner (Part)
variable {s t d s₀ : ℝ}

/-! ### The averages -/

theorem phi_cont : ContinuousOn phi (Ioi 0) := fun s hs => by
  have h₀ : 0 < s := hs
  have h₁ := AverageMean.disc_pos h₀
  have : ContinuousAt disc s := (Tele.disc_deriv h₀).continuousAt
  have h₂ : s + disc s ≠ 0 := by positivity
  unfold phi
  exact (continuousAt_const.div (continuousAt_id.add this) h₂).continuousWithinAt

theorem glide_cont (n : Fin 7) : ContinuousOn (fun z : ℝ × ℝ => glide n z.1 z.2) Diag.positive := by
  have j := joined_cont
  have p₁ : ContinuousOn (fun z : ℝ × ℝ => phi z.1) Diag.positive :=
    phi_cont.comp continuousOn_fst fun _ hz => hz.1
  have p₂ : ContinuousOn (fun z : ℝ × ℝ => phi z.2) Diag.positive :=
    phi_cont.comp continuousOn_snd fun _ hz => hz.2
  have q (z : ℝ × ℝ) (hz : z ∈ Diag.positive) : Flow.quad z.1 z.2 ≠ 0 := (Flow.quad_pos hz.1
      hz.2).ne'
  have c : Continuous fun z : ℝ × ℝ => Flow.quad z.1 z.2 := by unfold Flow.quad; fun_prop
  have n₁ (z : ℝ × ℝ) (hz : z ∈ Diag.positive) : 0 < z.1 := hz.1
  have n₂ (z : ℝ × ℝ) (hz : z ∈ Diag.positive) : 0 < z.2 := hz.2
  have j₀ := j 0
  have j₁ := j 1
  have j₃ := j 3
  have j₄ := j 4
  have j₅ := j 5
  have j₆ := j 6
  have c' := c.continuousOn (s := Diag.positive)
  fin_cases n <;> simp only [glide, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    fun_prop (disch := intro z hz; have := n₁ z hz; have := n₂ z hz; have := q z hz; positivity)

/-- The averages along the lines `t = s + d`. -/
theorem joined_glides (n : Fin 7) : Glides (joined n) (glide n) := by
  refine ⟨joined_cont n, glide_cont n, fun s d hs hd => ?_⟩
  have h : s < s + d := by linarith
  exact (Edge.line_deriv hs hd n).congr_deriv (glide_eq hs h n)

theorem flat_inv : Flat fun _ t => t⁻¹ := Flat.snd.inv fun _ _ _ ht => ht.ne'

theorem flat_quad : Flat fun s t => (Flow.quad s t)⁻¹ := by
  refine Flat.inv ?_ fun s t hs ht => (Flow.quad_pos hs ht).ne'
  have := (((Flat.fst.sub Flat.snd).pow 2).add ((Flat.fst.add Flat.snd).mul (.const 8))).add
    (.const 16)
  convert this using 3
  rw [Flow.quad]; ring

theorem flat_glide_one : Flat (glide 0) := by
  have h₀ := flat_one
  have h₁ := flat_two
  have h₃ := flat_right
  have k := (((((Flat.fst.sub (Flat.snd.mul (.const 3))).sub (.const 2)).neg.mul flat_inv).sub
    h₀).sub (((Flat.fst.add Flat.snd).add (.const 4)).mul h₁)).sub (h₃.mul (.const 3))
  convert (k.mul (Flat.fst.inv fun _ _ hs _ => hs.ne')).mul flat_inv using 3
  simp only [glide, div_eq_mul_inv, mul_inv]; ring

theorem flat_glide_two : Flat (glide 1) := by
  have h₀ := flat_one
  have h₁ := flat_two
  have h₃ := flat_right
  have a := Flat.fst
  have b := Flat.snd
  have k (x : ℝ) := Flat.const x
  have k₁ := (((((a.pow 2).sub ((a.mul b).mul (k 6))).add (a.mul (k 2))).sub (b.pow 2)).sub
    (b.mul (k 6))).sub (k 8)
  have k₂ := ((((((a.pow 2).sub ((a.mul b).mul (k 2))).add (a.mul (k 3))).add (b.pow 2)).add
    (b.mul (k 3))).sub (k 4)).mul h₀
  have k₃ := (((((((((a.pow 3).sub ((a.pow 2).mul b)).add ((a.pow 2).mul (k 7))).sub
    (a.mul (b.pow 2))).add ((a.mul b).mul (k 2))).add (a.mul (k 8))).add (b.pow 3)).add
      ((b.pow 2).mul (k 7))).add (b.mul (k 8))).sub (k 16) |>.mul h₁
  have k₄ := (((a.add b).add (k 4)).mul h₃).mul (k 3)
  have k₅ := ((((k₁.mul flat_inv).sub k₂).sub k₃).add k₄)
  convert ((k₅.mul (Flat.fst.inv fun _ _ hs _ => hs.ne')).mul flat_inv).mul flat_quad using 3
  simp only [glide, div_eq_mul_inv, mul_inv]; ring

theorem flat_glide_right : Flat (glide 3) := by
  have h₁ := flat_two
  have h₃ := flat_right
  have k := ((Flat.fst.add Flat.snd).mul (Flat.fst.inv fun _ _ hs _ => hs.ne')).mul flat_inv
  convert (k.sub (h₁.mul (.const 2))).sub (k.mul h₃) using 3
  simp only [glide, div_eq_mul_inv, mul_inv]; ring

/-! ### The sixteen functions -/

/-- The sixteen functions, continuous at `t = s`. -/
def whole (c : Fin 16) (s t : ℝ) : ℝ :=
  ![1, disc t, Tele.angle t, Tele.arc t, joined 0 s t, joined 1 s t, joined 3 s t, joined 4 s t,
    joined 5 s t, joined 6 s t, joined 0 s t * Tele.arc t, joined 1 s t * Tele.arc t,
    joined 3 s t * Tele.arc t, joined 4 s t * Tele.arc t, joined 5 s t * Tele.arc t,
    joined 6 s t * Tele.arc t] c

/-- The derivative of `arc`. -/
def arcD (t : ℝ) : ℝ := 1 + Tele.slope t * Tele.arc t

/-- The derivatives of the sixteen functions along the lines `t = s + d`. -/
def wholeD (c : Fin 16) (s t : ℝ) : ℝ :=
  ![0, Tele.slope t * disc t, 1 / disc t, arcD t, glide 0 s t, glide 1 s t, glide 3 s t,
    glide 4 s t, glide 5 s t, glide 6 s t, glide 0 s t * Tele.arc t + joined 0 s t * arcD t,
    glide 1 s t * Tele.arc t + joined 1 s t * arcD t,
    glide 3 s t * Tele.arc t + joined 3 s t * arcD t,
    glide 4 s t * Tele.arc t + joined 4 s t * arcD t,
    glide 5 s t * Tele.arc t + joined 5 s t * arcD t,
    glide 6 s t * Tele.arc t + joined 6 s t * arcD t] c

theorem whole_eq (hs : 0 < s) (h : s < t) (c : Fin 16) : Tele.comp c s t = whole c s t := by
  have j (n : Fin 7) : joined n s t = Flow.entry n s t :=
    (joined_eq hs (hs.trans h) h.ne n).symm
  simp only [whole, j]; rfl

theorem slope_deriv (ht : 0 < t) :
    HasDerivAt Tele.slope ((t * (t + 4) - (t + 2) * (2 * t + 4)) / (t * (t + 4)) ^ 2) t := by
  refine (((hasDerivAt_id' t).add_const 2).fun_div ((hasDerivAt_id' t).fun_mul
    ((hasDerivAt_id' t).add_const 4)) (by positivity)).congr_deriv ?_
  ring

theorem slope_cont : ContinuousOn Tele.slope (Ioi 0) := fun _ ht =>
  (slope_deriv ht).continuousAt.continuousWithinAt
theorem disc_cont : ContinuousOn disc (Ioi 0) := fun _ ht =>
  (Tele.disc_deriv ht).continuousAt.continuousWithinAt
theorem arc_cont : ContinuousOn Tele.arc (Ioi 0) := fun _ ht =>
  (Tele.arc_deriv ht).continuousAt.continuousWithinAt
theorem arcD_cont : ContinuousOn arcD (Ioi 0) := continuousOn_const.add (slope_cont.mul arc_cont)

theorem flat_arc : Flat fun _ t => Tele.arc t :=
  .second (fun _ ht => Tele.arc_deriv ht) arcD_cont

theorem flat_arcD : Flat fun _ t => arcD t := by
  refine .second (r' := fun t => (t * (t + 4) - (t + 2) * (2 * t + 4)) / (t * (t + 4)) ^ 2 *
    Tele.arc t + Tele.slope t * arcD t)
    (fun t ht => ((slope_deriv ht).fun_mul (Tele.arc_deriv ht)).const_add 1) ?_
  refine (ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
    arc_cont).add (slope_cont.mul arcD_cont)
  have : 0 < t := ht
  positivity

theorem glides_arc : Glides (fun _ t => Tele.arc t) fun _ t => arcD t :=
  .second (fun _ ht => Tele.arc_deriv ht) arcD_cont

theorem whole_glides (c : Fin 16) : Glides (whole c) (wholeD c) := by
  have j := joined_glides
  have p (n : Fin 7) := (j n).mul glides_arc
  fin_cases c
  · exact .second (r := fun _ => 1) (r' := fun _ => 0) (fun t _ => hasDerivAt_const t 1)
      continuousOn_const
  · exact .second (fun _ ht => Tele.disc_deriv ht) (slope_cont.mul disc_cont)
  · exact .second (fun _ ht => Tele.angle_deriv ht)
      (continuousOn_const.div disc_cont fun t ht => (AverageMean.disc_pos ht).ne')
  · exact glides_arc
  · exact j 0
  · exact j 1
  · exact j 3
  · exact j 4
  · exact j 5
  · exact j 6
  · exact p 0
  · exact p 1
  · exact p 3
  · exact p 4
  · exact p 5
  · exact p 6

/-! ### The expansions of the forty forms -/

/-- The coefficients of `1`, `1/t`, `log t` and `log t / t` in the forty forms at large `t`. -/
def head (k : Fin 40) (s : ℝ) : Fin 4 → ℝ :=
  ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![1, -(s + 2), 0, 0],
    ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 2, 1, 2], ![0, 2, 1, -(s + 2)],
    ![0, 2, 1, s + 2], 0, 0, 0, 0, 0, 0, 0, ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], 0, 0, 0,
    ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 2, 1, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], 0, 0,
    ![0, 2, 1, -(s + 2)], ![0, 2, 1, s + 2], ![0, 0, 0, phi s], 0, ![0, 0, 0, phi s], 0, 0, 0, 0] k

theorem root_value (ht : 0 < t) (p : ℝ) : p * disc t = √(1 + 4 * t⁻¹) * (t * p) := by
  rw [disc_eq ht]; ring

theorem arc_value (ht : 0 < t) (p : ℝ) : p * Tele.arc t = t⁻¹ * Tele.arc t * (t * p) := by
  field_simp

theorem arc_values (ht : 0 < t) (p a : ℝ) :
    p * (a * Tele.arc t) = t⁻¹ * Tele.arc t * (t * p) * a := by
  field_simp

theorem arc_shift (ht : 0 < t) (a : ℝ) :
    1 * (a * Tele.arc t) = t⁻¹ * Tele.arc t * (t * a) := by
  field_simp

local macro "head_tac" : tactic => `(tactic| (simp [head] <;> ring))

/-- The shift `a s` in the four powers `1/(t + a s)`. -/
theorem leads_power {m : Fin 12} (a b : ℝ)
    (h : ∀ s t, 0 < s → s < t → Tele.power m s t = (t + (a + b * s))⁻¹) :
    Leads (fun s t => t * Tele.power m s t) (fun _ => 1) (fun s => -(a + b * s)) ∧
      Leads (Tele.power m) (fun _ => 0) fun _ => 1 := by
  refine ⟨(Leads.ratio a b).congr fun s t hs ht => ?_, (Leads.inv.mul (Leads.ratio a b)
    (c₀ := fun _ => 0) (c₁ := fun _ => 1) (fun _ _ => by simp) (fun _ _ => by simp)).congr
      fun s t hs ht => ?_⟩
  · rw [h s t hs ht]
  · have : t ≠ 0 := (hs.trans ht).ne'
    rw [h s t hs ht]; field_simp

theorem form_grows (k : Fin 40) : Grows (Tele.form k) (fun s => head k s 0) (fun s => head k s 1)
    (fun s => head k s 2) fun s => head k s 3 := by
  obtain ⟨r₄, p₄⟩ := leads_power (m := 4) 0 0 fun s t _ _ => by
    simp [Tele.power]
  obtain ⟨r₇, p₇⟩ := leads_power (m := 7) 4 0 fun s t _ _ => by
    simp [Tele.power]
  obtain ⟨r₉, p₉⟩ := leads_power (m := 9) 4 1 fun s t _ _ => by
    change 1 / (s + t + 4) = _; rw [one_div]; congr 1; ring
  obtain ⟨r₁₀, p₁₀⟩ := leads_power (m := 10) 0 (-1) fun s t _ _ => by
    change 1 / (t - s) = _; rw [one_div]; congr 1; ring
  have r₈ : Leads (fun s t => t * Tele.power 8 s t) (fun _ => 0) fun _ => 1 :=
    (r₇.mul p₇ (c₀ := fun _ => 0) (c₁ := fun _ => 1) (fun _ _ => by simp)
      (fun _ _ => by simp)).congr fun s t hs ht => by
        have : 0 < t := hs.trans ht
        change t * (1 / (t + 4) ^ 2) = t * (1 / (t + 4)) * (1 / (t + 4))
        field_simp
  have o := leads_one
  have o' := leads_one_shift
  have w := leads_zero 0 (j := 0) (k := 2) (by norm_num)
  have r := leads_right
  have y := leads_first
  have y' := leads_zero 0 (j := 1) (k := 1) (by norm_num)
  have z := leads_zero 1 (j := 1) (k := 1) (by norm_num)
  have a := grows_arc
  have l := grows_angle
  fin_cases k
  · refine (Grows.of_leads p₄).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_one _
    all_goals head_tac
  · refine (Grows.of_leads p₇).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_one _
    all_goals head_tac
  · refine (Grows.of_leads p₉).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_one _
    all_goals head_tac
  · refine (Grows.of_leads p₁₀).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_one _
    all_goals head_tac
  · refine ((Grows.of_leads leads_root).mul r₉).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s
      _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact root_value (hs.trans ht) _
    all_goals head_tac
  · refine (l.mul p₄).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine (l.mul p₇).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine (l.mul p₉).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine (a.mul r₄).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_value (hs.trans ht) _
    all_goals head_tac
  · refine (a.mul r₉).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_value (hs.trans ht) _
    all_goals head_tac
  · refine (a.mul r₁₀).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_value (hs.trans ht) _
    all_goals head_tac
  · refine ((Grows.of_leads o).mul p₄).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads o).mul p₇).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads o).mul p₉).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads o).mul p₁₀).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads w).mul p₇).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads w).mul p₉).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads w).mul p₁₀).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads r).mul p₇).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads r).mul p₉).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads r).mul p₁₀).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads y).mul p₄).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine ((Grows.of_leads y).mul p₉).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact mul_comm _ _
    all_goals head_tac
  · refine (Grows.of_leads z).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact one_mul _
    all_goals head_tac
  · refine ((a.mul r₄).mul o).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₇).mul o).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine (a.mul o').congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_shift (hs.trans ht) _
    all_goals head_tac
  · refine ((a.mul r₉).mul o).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₁₀).mul o).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₉).mul w).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₁₀).mul w).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₉).mul r).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₁₀).mul r).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₄).mul y).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₈).mul y).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₉).mul y).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₄).mul y').congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₈).mul y').congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₉).mul y').congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac
  · refine ((a.mul r₄).mul z).congr (fun s t hs ht => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_) fun s _ => ?_
    · exact arc_values (hs.trans ht) _ _
    all_goals head_tac

/-! ### The finite parts -/

/-- The coefficients of `1` and `1/t`, as the first two members of a sequence. -/
def headA (k : Fin 40) (n : ℕ) (s : ℝ) : ℝ := if n = 0 then head k s 0 else head k s 1

/-- The coefficients of `log t` and `log t / t`, as the first two members of a sequence. -/
def headB (k : Fin 40) (n : ℕ) (s : ℝ) : ℝ := if n = 0 then head k s 2 else head k s 3

/-- The residue of a form at `t = s`. -/
def residue (k : Fin 40) (s : ℝ) : ℝ :=
  if (Tele.shape k).2 = 10 then whole (Tele.shape k).1 s s else 0

/-- The derivative of the residue. -/
def residueD (k : Fin 40) (s : ℝ) : ℝ :=
  if (Tele.shape k).2 = 10 then wholeD (Tele.shape k).1 s s else 0

/-- Other names for the coefficients at positive `s`. -/
theorem recoef {f : ℝ → ℝ → ℝ} {A B : ℕ → ℝ → ℝ} (h : Expandable s₀ f A)
    (hB : ∀ n s, 0 < s → B n s = A n s) : Expandable s₀ f B := by
  obtain ⟨U, K, M, hs, a⟩ := h
  have e (s : ℝ) (hs : s ∈ U) (n : ℕ) : B n =ᶠ[𝓝 s] A n := by
    filter_upwards [lt_mem_nhds (a.pos s hs)] with x hx using hB n x hx
  exact ⟨U, K, M, hs, a.isOpen, a.pos, a.one_le, a.nonneg,
    fun s hs n => by rw [hB n s (a.pos s hs)]; exact a.coef s hs n,
    fun s hs n => by rw [(e s hs n).deriv_eq]; exact a.coefS s hs n,
    fun s hs n => (a.diff s hs n).congr_of_eventuallyEq (e s hs n),
    fun s hs t ht => (a.sum s hs t ht).congr_fun fun n => by rw [hB n s (a.pos s hs)]⟩

theorem leads_named {f : ℝ → ℝ → ℝ} {a₀ a₁ : ℝ → ℝ} (h : Leads f a₀ a₁) (hs₀ : 0 < s₀) :
    ∃ A, Expandable s₀ f A ∧ A 0 = a₀ ∧ A 1 = a₁ := by
  obtain ⟨A, hA, a⟩ := h
  refine ⟨fun n => if n = 0 then a₀ else if n = 1 then a₁ else A n, recoef (hA s₀ hs₀) ?_, rfl, rfl⟩
  intro n s hs
  by_cases h₀ : n = 0
  · subst h₀; exact (a s hs).1.symm
  · by_cases h₁ : n = 1
    · subst h₁; exact (a s hs).2.symm
    · simp [h₀, h₁]

theorem form_grow (hs₀ : 0 < s₀) (k : Fin 40) : ∃ A B, Grow s₀ (Tele.form k) A B ∧
    tailVal A B = tailVal (headA k) (headB k) ∧ tailDs A B = tailDs (headA k) (headB k) := by
  obtain ⟨X, Y, hX, hY, e⟩ := form_grows k
  obtain ⟨A, hA, a₀, a₁⟩ := leads_named hX hs₀
  obtain ⟨B, hB, b₀, b₁⟩ := leads_named hY hs₀
  refine ⟨A, B, ⟨X, Y, hA, hB, e⟩, ?_, ?_⟩
  · funext s d; simp only [tailVal, a₀, a₁, b₀, b₁]; rfl
  · funext s d; simp only [tailDs, a₀, a₁, b₀, b₁]; rfl

/-- The powers without a pole at `t = s`. -/
theorem power_glides {m : Fin 12} (hm : m = 0 ∨ m = 4 ∨ m = 7 ∨ m = 8 ∨ m = 9) :
    Glides (Tele.power m) fun s t => Tele.powerFirst m s t + Tele.powerSecond m s t := by
  have n₁ (z : ℝ × ℝ) (hz : z ∈ Diag.positive) : 0 < z.1 := hz.1
  have n₂ (z : ℝ × ℝ) (hz : z ∈ Diag.positive) : 0 < z.2 := hz.2
  refine ⟨?_, ?_, fun s d hs hd => Tele.power_line hs hd m⟩ <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Tele.power, Tele.powerFirst, Tele.powerSecond, Matrix.cons_val] <;>
    fun_prop (disch := intro z hz; have := n₁ z hz; have := n₂ z hz; positivity)

theorem shape_power (k : Fin 40) : (Tele.shape k).2 = 10 ∨ (Tele.shape k).2 = 0 ∨
    (Tele.shape k).2 = 4 ∨ (Tele.shape k).2 = 7 ∨ (Tele.shape k).2 = 8 ∨
      (Tele.shape k).2 = 9 := by
  revert k; decide

/-- The functions which occur with a pole. -/
theorem shape_flat (k : Fin 40) (h : (Tele.shape k).2 = 10) :
    Flat (whole (Tele.shape k).1) ∧ Flat (wholeD (Tele.shape k).1) := by
  have a := flat_arc
  have a' := flat_arcD
  have x₀ := flat_one
  have x₁ := flat_two
  have x₃ := flat_right
  have y₀ := flat_glide_one
  have y₁ := flat_glide_two
  have y₃ := flat_glide_right
  have hk : k = 3 ∨ k = 10 ∨ k = 14 ∨ k = 17 ∨ k = 20 ∨ k = 28 ∨ k = 30 ∨ k = 32 := by
    revert k; decide
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.const 1, .const 0⟩
  · exact ⟨a, a'⟩
  · exact ⟨x₀, y₀⟩
  · exact ⟨x₁, y₁⟩
  · exact ⟨x₃, y₃⟩
  · exact ⟨x₀.mul a, (y₀.mul a).add (x₀.mul a')⟩
  · exact ⟨x₁.mul a, (y₁.mul a).add (x₁.mul a')⟩
  · exact ⟨x₃.mul a, (y₃.mul a).add (x₃.mul a')⟩

theorem grow_congr {f g : ℝ → ℝ → ℝ} {A B : ℕ → ℝ → ℝ} (h : Grow s₀ f A B)
    (hg : ∀ s t, 0 < s → s < t → g s t = f s t) : Grow s₀ g A B := by
  obtain ⟨X, Y, hX, hY, e⟩ := h
  exact ⟨X, Y, hX, hY, fun s t hs ht => by rw [hg s t hs ht, e s t hs ht]⟩

/-- **The forty forms are tame**, with explicit counterterms at `t = s` and at infinity. -/
theorem form_tamed (hs₀ : 0 < s₀) (k : Fin 40) :
    Tamed s₀ (fun s d => Tele.form k s (s + d)) (fun s d => Tele.formDrift k s (s + d))
      (residue k) (residueD k) (headA k) (headB k) := by
  obtain ⟨A, B, hg, e, e'⟩ := form_grow hs₀ k
  have line (s d : ℝ) (hs : 0 < s) (hd : 0 < d) := (Tele.telescope_line hs hd k).1
  have w := whole_glides (Tele.shape k).1
  have v {s t : ℝ} (hs : 0 < s) (h : s < t) := whole_eq hs h (Tele.shape k).1
  have done {f f' ρ ρ'} (h : Tamed s₀ f f' ρ ρ' A B) :
      Tamed s₀ f f' ρ ρ' (headA k) (headB k) := by
    unfold Tamed at h ⊢
    rwa [e, e'] at h
  refine done ?_
  rcases shape_power k with h | h
  · obtain ⟨f₁, f₂⟩ := shape_flat k h
    have r₁ : residue k = fun s => whole (Tele.shape k).1 s s := by
      funext s; rw [residue, ite_eq_left h]
    have r₂ : residueD k = fun s => wholeD (Tele.shape k).1 s s := by
      funext s; rw [residueD, ite_eq_left h]
    rw [r₁, r₂]
    refine (tamed_pole hs₀ w f₁ f₂ (grow_congr hg fun s t hs ht => ?_)).transfer
      (fun s d hs hd => ?_) line
    · rw [Tele.form, h, v hs ht]
      change _ = 1 / (t - s) * _
      ring
    · rw [Tele.form, h, v hs (by linarith)]
      change 1 / (s + d - s) * _ = _
      rw [add_sub_cancel_left]; ring
  · have h₁ : (Tele.shape k).2 ≠ 10 := by
      rcases h with h | h | h | h | h <;> rw [h] <;> decide
    have r₁ : residue k = fun _ => 0 := by funext s; rw [residue, ite_eq_right h₁]
    have r₂ : residueD k = fun _ => 0 := by funext s; rw [residueD, ite_eq_right h₁]
    rw [r₁, r₂]
    refine (tamed_smooth hs₀ ((power_glides h).mul w) (grow_congr hg fun s t hs ht => ?_)).transfer
      (fun s d hs hd => ?_) line
    · rw [Tele.form, v hs ht]
    · rw [Tele.form, v hs (by linarith)]

/-- `I` is the finite part of form `k` at `s`: the integral over `d = t - s > 0` without the
counterterm `residue k s * log d` at zero and `tailVal (headA k) (headB k) s d` at infinity. -/
def Finite (k : Fin 40) (s I : ℝ) : Prop :=
  Part (fun d => Tele.form k s (s + d)) (fun d => residue k s * log d)
    (tailVal (headA k) (headB k) s) I

/-- **All forty finite parts exist.** -/
theorem finite_exists (hs : 0 < s) (k : Fin 40) : ∃ I, Finite k s I :=
  (form_tamed hs k).exists_part.self_of_nhds

/-- The boundary function of relation `k` near `t = s`. -/
def startAt (k : Fin 40) (s d : ℝ) : ℝ := Tele.cert k s (s + d) - residueD k s * log d +
  ∑ j, Tele.matrix k j s * (residue j s * log d)

/-- The boundary function of relation `k` at infinity. -/
def endAt (k : Fin 40) (s d : ℝ) : ℝ := Tele.cert k s (s + d) - tailDs (headA k) (headB k) s d +
  ∑ j, Tele.matrix k j s * tailVal (headA j) (headB j) s d

/-- **The derivatives of the forty finite parts.** The derivative of `F k` is the combination of the
finite parts with the matrix of the relations, plus the limit of the boundary function at infinity,
minus its limit at `t = s`. -/
theorem finite_deriv (hs₀ : 0 < s₀) {F : Fin 40 → ℝ → ℝ} (hF : ∀ j s, 0 < s → Finite j s (F j s))
    (k : Fin 40) {g₀ g₁ : ℝ} (h₀ : Tendsto (startAt k s₀) (𝓝[>] 0) (𝓝 g₀))
    (h₁ : Tendsto (endAt k s₀) atTop (𝓝 g₁)) :
    HasDerivAt (F k) (∑ j, Tele.matrix k j s₀ * F j s₀ + g₁ - g₀) s₀ :=
  Tamed.deriv (fun j => form_tamed hs₀ j)
    (fun j => by filter_upwards [lt_mem_nhds hs₀] with s hs using hF j s hs) k
    (fun _ hd => (Tele.telescope_line hs₀ hd k).2) h₀ h₁

end Forms
end
end QED.ChainPilot.Twin.Space
end
