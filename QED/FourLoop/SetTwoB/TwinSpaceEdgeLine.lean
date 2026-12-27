/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceEdgeOuter
public import QED.FourLoop.SetTwoB.TwinSpaceEdgeSecond
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The derivatives of the averages along lines of constant difference

The derivatives of the averages in `s`, with `d = t - s` fixed, are the sums of the two partial
derivatives. The poles at `t = s` cancel in the sums, which are written out here as linear
combinations of the averages with coefficients that are regular at `d = 0`.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Edge
noncomputable section
open Diag

variable {K : Set ℝ} {s t d : ℝ}

/-- The pairs of different positive numbers. -/
def apart : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2}

theorem apart_open : IsOpen apart :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))

theorem apart_sub : apart ⊆ positive := fun _ hz => ⟨hz.1, hz.2.1⟩

/-- The partial derivatives of the averages are continuous in both squares off the diagonal. -/
theorem speed_cont (n : Fin 7) : ContinuousOn (fun z : ℝ × ℝ => Flow.speed n z.1 z.2) apart := by
  have a₁ := (average_cont 0 0).mono apart_sub
  have a₂ : ContinuousOn (fun z : ℝ × ℝ => average 0 0 2 z.1 z.2) apart :=
    (second_cont.mono apart_sub).congr fun z hz => second_eq hz.1 hz.2.1 hz.2.2
  have a₃ := (average_cont (-1) 0).mono apart_sub
  have a₄ := (average_cont 0 (-1)).mono apart_sub
  have a₅ := (average_cont 1 0).mono apart_sub
  have a₆ := (average_cont 0 1).mono apart_sub
  have a₇ := (average_cont 1 1).mono apart_sub
  have p₁ : ContinuousOn (fun z : ℝ × ℝ => phi z.1) apart :=
    phi_cont.comp continuousOn_fst fun _ hz => hz.1
  have p₂ : ContinuousOn (fun z : ℝ × ℝ => phi z.2) apart :=
    phi_cont.comp continuousOn_snd fun _ hz => hz.2.1
  have q : ContinuousOn (fun z : ℝ × ℝ => Flow.quad z.1 z.2) apart := by unfold Flow.quad; fun_prop
  have n₀ (z : ℝ × ℝ) (hz : z ∈ apart) : 0 < z.1 := hz.1
  have n₁ (z : ℝ × ℝ) (hz : z ∈ apart) : 0 < z.2 := hz.2.1
  have n₂ (z : ℝ × ℝ) (hz : z ∈ apart) : z.1 - z.2 ≠ 0 := sub_ne_zero.mpr hz.2.2
  have n₃ (z : ℝ × ℝ) (hz : z ∈ apart) : 0 < Flow.quad z.1 z.2 := Flow.quad_pos hz.1 hz.2.1
  fin_cases n
  · refine ContinuousOn.congr ?_ fun z hz => Flow.speedOne hz.1 hz.2.1
    fun_prop (disch := (intro z hz; have := n₀ z hz; have := n₁ z hz; have := n₂ z hz; positivity))
  · refine ContinuousOn.congr ?_ fun z hz => Flow.speedTwo hz.1 hz.2.1
    fun_prop (disch := (intro z hz; have := n₀ z hz; have := n₁ z hz; have := n₂ z hz
                        have := n₃ z hz; positivity))
  · refine ContinuousOn.congr ?_ fun z hz => Flow.speedLeft hz.1 hz.2.1
    fun_prop (disch := (intro z hz; have := n₀ z hz; have := n₁ z hz; have := n₂ z hz; positivity))
  · refine ContinuousOn.congr ?_ fun z hz => Flow.speedRight hz.1 hz.2.1
    fun_prop (disch := (intro z hz; have := n₀ z hz; have := n₁ z hz; have := n₂ z hz; positivity))
  · refine ContinuousOn.congr ?_ fun z hz => Flow.speedFirst hz.1 hz.2.1
    fun_prop (disch := (intro z hz; have := n₀ z hz; have := n₁ z hz; have := n₂ z hz; positivity))
  · refine ContinuousOn.congr ?_ fun z hz => Flow.speedSecond hz.1 hz.2.1
    fun_prop (disch := (intro z hz; have := n₀ z hz; have := n₁ z hz; have := n₂ z hz; positivity))
  · refine ContinuousOn.congr ?_ fun z hz => Flow.speedKite hz.1 hz.2.1
    fun_prop (disch := (intro z hz; have := n₀ z hz; have := n₁ z hz; have := n₂ z hz; positivity))

/-- The sum of the two partial derivatives at `t = s + d`. -/
def line (n : Fin 7) (s d : ℝ) : ℝ :=
  Flow.speed (Flow.mirror n) (s + d) s + Flow.speed n s (s + d)

/-- **The derivative along a line of constant difference** is the sum of the partial
derivatives. -/
theorem line_deriv (hs : 0 < s) (hd : 0 < d) (n : Fin 7) :
    HasDerivAt (fun s => joined n s (s + d)) (line n s d) s := by
  have hz : (s, s + d) ∈ apart := ⟨hs, by change 0 < s + d; positivity, by simp [hd.ne']⟩
  have hn := apart_open.mem_nhds hz
  have hL := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have c₂ := (speed_cont n).continuousAt hn
  have c₁ : ContinuousAt (fun z : ℝ × ℝ => Flow.speed (Flow.mirror n) z.2 z.1) (s, s + d) :=
    ((speed_cont (Flow.mirror n)).comp continuous_swap.continuousOn
      fun _ hz => ⟨hz.2.1, hz.1, hz.2.2.symm⟩).continuousAt hn
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (s, s + d)) (f := Flow.entry n)
    (f₁ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (Flow.speed (Flow.mirror n) b a))
    (f₂ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (Flow.speed n a b))
    (by filter_upwards [hn] with z hz using (Flow.flow_first hz.1 hz.2.1 hz.2.2 n).hasFDerivAt)
    (by filter_upwards [hn] with z hz using (Flow.flow_second hz.1 hz.2.1 hz.2.2 n).hasFDerivAt)
    (hL.continuousAt.comp (f := fun z : ℝ × ℝ => Flow.speed (Flow.mirror n) z.2 z.1) c₁)
    (hL.continuousAt.comp (f := fun z : ℝ × ℝ => Flow.speed n z.1 z.2) c₂)
  have hc : HasDerivAt (fun s : ℝ => (s, s + d)) (1, 1) s :=
    (hasDerivAt_id s).prodMk ((hasDerivAt_id s).add_const d)
  have k : HasDerivAt (fun s => Flow.entry n s (s + d)) (line n s d) s := by
    refine (h.hasFDerivAt.comp_hasDerivAt s hc).congr_deriv ?_
    simp [Function.HasUncurry.uncurry, ContinuousLinearMap.toSpanSingleton_apply, line]
  refine k.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hs] with x hx
  exact (joined_eq hx (by positivity) (by linarith : x < x + d).ne n).symm

/-! ### The sums written out -/

/-- The values of the averages at `(s, s + d)` and at `(s + d, s)`. -/
theorem values (hs : 0 < s) (hd : 0 < d) :
    average 0 0 1 s (s + d) = one s d ∧ average 0 0 2 s (s + d) = two s d ∧
    average (-1) 0 1 s (s + d) = right s d - d * (s + d)⁻¹ ∧
    average 0 (-1) 1 s (s + d) = right s d ∧ average 1 0 1 s (s + d) = outer s d ∧
    average 0 1 1 s (s + d) = inner s d ∧ average 1 1 1 s (s + d) = kite s d ∧
    average 0 0 1 (s + d) s = one s d ∧ average 0 0 2 (s + d) s = two s d ∧
    average (-1) 0 1 (s + d) s = right s d ∧
    average 0 (-1) 1 (s + d) s = right s d - d * (s + d)⁻¹ ∧
    average 1 0 1 (s + d) s = inner s d ∧ average 0 1 1 (s + d) s = outer s d ∧
    average 1 1 1 (s + d) s = kite s d := by
  have ht : 0 < s + d := by positivity
  have w (i j k : ℤ) := averages.swap i j k s (s + d) hs ht
  have e₁ : average 0 0 2 s (s + d) = two s d := second_eq hs ht (by linarith : s < s + d).ne
  have e₂ := left_eq hs hd
  rw [w, w, w, w, w, w, w]
  exact ⟨rfl, e₁, e₂, rfl, rfl, rfl, rfl, rfl, e₁, rfl, e₂, rfl, rfl, rfl⟩

theorem line_one (hs : 0 < s) (hd : 0 < d) : line 0 s d =
    (-res s d + (2 * s - d) * two s d - (2 * d + s ^ 2) * s⁻¹ * (s + d)⁻¹) *
      (s⁻¹ * (s + d)⁻¹) := by
  have ht : 0 < s + d := by positivity
  obtain ⟨e₀, e₁, e₂, e₃, -, -, -, f₀, f₁, f₂, f₃, -, -, -⟩ := values hs hd
  change Flow.speed 0 (s + d) s + Flow.speed 0 s (s + d) = _
  rw [Flow.speedOne ht hs, Flow.speedOne hs ht, e₀, e₁, e₂, e₃, f₀, f₁, f₂, f₃, one_eq,
    show s - (s + d) = -d by ring, show s + d - s = d by ring]
  field_simp
  ring

theorem line_two (hs : 0 < s) (hd : 0 < d) : line 1 s d =
    (-(d ^ 2 + 3 * d + 6 * s - 4) * res s d +
      (-d ^ 3 + 2 * d ^ 2 * s - 3 * d ^ 2 - 4 * d * s + 4 * d + 8 * s ^ 2 - 8 * s) * two s d +
      3 * (d ^ 2 + 4 * d + 8 * s) * right s d -
      (3 * d ^ 3 * s + 2 * d ^ 3 + 3 * d ^ 2 * s ^ 2 + 12 * d ^ 2 * s + 6 * d ^ 2 +
        35 * d * s ^ 2 + 12 * d * s - 8 * d + 24 * s ^ 3 + 4 * s ^ 2) * s⁻¹ * (s + d)⁻¹) *
      (s⁻¹ * (s + d)⁻¹ * (den s d)⁻¹) := by
  have ht : 0 < s + d := by positivity
  obtain ⟨e₀, e₁, e₂, e₃, -, -, -, f₀, f₁, f₂, f₃, -, -, -⟩ := values hs hd
  change Flow.speed 1 (s + d) s + Flow.speed 1 s (s + d) = _
  have hq := (den_pos hs hd.le).ne'
  have e : Flow.quad (s + d) s = den s d := by rw [Flow.quad, den]; ring
  rw [Flow.speedTwo ht hs, Flow.speedTwo hs ht, e₀, e₁, e₂, e₃, f₀, f₁, f₂, f₃, one_eq, e,
    quad_eq, show s - (s + d) = -d by ring, show s + d - s = d by ring]
  generalize den s d = q at *
  field_simp
  ring

theorem line_right (hs : 0 < s) (hd : 0 < d) : line 3 s d =
    -(2 * two s d) + (d + 2 * s) * (1 - right s d) * (s⁻¹ * (s + d)⁻¹) := by
  have ht : 0 < s + d := by positivity
  obtain ⟨e₀, e₁, e₂, e₃, -, -, -, f₀, f₁, f₂, f₃, -, -, -⟩ := values hs hd
  change Flow.speed 2 (s + d) s + Flow.speed 3 s (s + d) = _
  rw [Flow.speedLeft ht hs, Flow.speedRight hs ht, e₀, e₁, e₂, e₃, f₀, f₁, f₂, f₃, one_eq,
    show s - (s + d) = -d by ring, show s + d - s = d by ring]
  field_simp
  ring

/-- The symmetric polynomial in the equations of `outer`, `inner` and `kite`. -/
def even (s d : ℝ) : ℝ := d ^ 2 + 2 * d * s + 4 * d + 2 * s ^ 2 + 8 * s

theorem line_outer (hs : 0 < s) (hd : 0 < d) : line 4 s d =
    ((d ^ 2 + 2 * d * s + 3 * d + 2 * s ^ 2 + 6 * s - 4) * res s d -
      (4 * d ^ 2 * s + 3 * d ^ 2 + 8 * d * s ^ 2 + 22 * d * s + 12 * d + 8 * s ^ 3 +
        34 * s ^ 2 + 8 * s) * two s d - 3 * even s d * right s d - 2 * even s d * outer s d +
      (3 * d ^ 3 * s + 2 * d ^ 3 + 9 * d ^ 2 * s ^ 2 + 16 * d ^ 2 * s + 6 * d ^ 2 +
        12 * d * s ^ 3 + 40 * d * s ^ 2 + 12 * d * s - 8 * d + 6 * s ^ 4 + 25 * s ^ 3 +
        4 * s ^ 2) * s⁻¹ * (s + d)⁻¹) * (s⁻¹ * (s + 4)⁻¹ * rim s d) - phi s * rim s d := by
  have ht : 0 < s + d := by positivity
  obtain ⟨e₀, e₁, e₂, e₃, e₄, -, -, f₀, f₁, f₂, f₃, -, f₅, -⟩ := values hs hd
  change Flow.speed 5 (s + d) s + Flow.speed 4 s (s + d) = _
  rw [Flow.speedSecond ht hs, Flow.speedFirst hs ht, e₀, e₁, e₂, e₃, e₄, f₀, f₁, f₂, f₃, f₅,
    one_eq, rim, even, show s - (s + d) = -d by ring, show s + d - s = d by ring]
  field_simp
  ring

theorem line_inner (hs : 0 < s) (hd : 0 < d) : line 5 s d =
    ((d ^ 2 + 2 * d * s + 3 * d + 2 * s ^ 2 + 6 * s - 4) * res s d -
      (4 * d ^ 2 * s + 3 * d ^ 2 + 8 * d * s ^ 2 + 22 * d * s + 12 * d + 8 * s ^ 3 +
        34 * s ^ 2 + 8 * s) * two s d - 3 * even s d * right s d - 2 * even s d * inner s d +
      (3 * d ^ 3 * s + 2 * d ^ 3 + 9 * d ^ 2 * s ^ 2 + 18 * d ^ 2 * s + 6 * d ^ 2 +
        12 * d * s ^ 3 + 44 * d * s ^ 2 + 20 * d * s - 8 * d + 6 * s ^ 4 + 25 * s ^ 3 +
        4 * s ^ 2) * s⁻¹ * (s + d)⁻¹) * (s⁻¹ * (s + 4)⁻¹ * rim s d) -
      phi (s + d) * (s⁻¹ * (s + 4)⁻¹) := by
  have ht : 0 < s + d := by positivity
  obtain ⟨e₀, e₁, e₂, e₃, -, e₅, -, f₀, f₁, f₂, f₃, f₄, -, -⟩ := values hs hd
  change Flow.speed 4 (s + d) s + Flow.speed 5 s (s + d) = _
  rw [Flow.speedFirst ht hs, Flow.speedSecond hs ht, e₀, e₁, e₂, e₃, e₅, f₀, f₁, f₂, f₃, f₄,
    one_eq, rim, even, show s - (s + d) = -d by ring, show s + d - s = d by ring]
  field_simp
  ring

theorem line_kite (hs : 0 < s) (hd : 0 < d) : line 6 s d =
    (-(-d ^ 2 + 5 * d + 10 * s + 36) * res s d +
      (-4 * d ^ 2 * s - 3 * d ^ 2 + 16 * d * s + 12 * d + 36 * s ^ 2 + 168 * s + 96) * two s d +
      3 * (-d ^ 2 + 4 * d + 8 * s + 32) * right s d -
      even s d * (outer s d + inner s d + phi s * phi (s + d)) -
      (-3 * d ^ 3 * s - 2 * d ^ 3 - 3 * d ^ 2 * s ^ 2 + 11 * d ^ 2 * s + 10 * d ^ 2 +
        37 * d * s ^ 2 + 124 * d * s + 72 * d + 26 * s ^ 3 + 116 * s ^ 2 + 48 * s) * s⁻¹ *
        (s + d)⁻¹) * (s⁻¹ * (s + 4)⁻¹ * hub s d) -
      (d + 2 * s) * (s⁻¹ * (s + d)⁻¹) * kite s d + phi s * ((d + 4) * s⁻¹ * hub s d) -
      phi (s + d) * ((d - 4) * (s⁻¹ * (s + d)⁻¹ * (s + 4)⁻¹ * (d + 2 * s + 4)⁻¹)) := by
  have ht : 0 < s + d := by positivity
  obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆, f₀, f₁, f₂, f₃, f₄, f₅, f₆⟩ := values hs hd
  change Flow.speed 6 (s + d) s + Flow.speed 6 s (s + d) = _
  rw [Flow.speedKite ht hs, Flow.speedKite hs ht, e₀, e₁, e₂, e₃, e₄, e₅, e₆, f₀, f₁, f₂, f₃, f₄,
    f₅, f₆, one_eq, hub, rim, even, show s - (s + d) = -d by ring, show s + d - s = d by ring,
    show s + d + s + 4 = d + 2 * s + 4 by ring, show s + (s + d) + 4 = d + 2 * s + 4 by ring]
  field_simp
  ring

end
end QED.ChainPilot.Twin.Space.Edge
end
