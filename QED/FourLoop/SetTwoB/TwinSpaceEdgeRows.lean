/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceEdgeLine
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The differential equations of the averages at equal squares

The constant `1`, the values at `t = s` of the averages of `1/C²`, `B/C`, `1/(A C)`, `1/(B C)` and
`1/(A B C)`, and the coefficient `bend` of the second order satisfy a linear system of differential
equations in `s`. Together with the products of these seven functions with
`L = 2 arsinh (√s / 2)` they satisfy a system of fourteen equations.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Edge
noncomputable section
open Diag

variable {K : Set ℝ} {s d : ℝ}

/-- The seven functions: the constant `1`, the averages of `1/C²`, `B/C`, `1/(A C)`, `1/(B C)` and
`1/(A B C)` at `t = s`, and the coefficient of `(t - s)²` for the average of `1/C`. -/
def edge (k : Fin 7) (s : ℝ) : ℝ :=
  ![1, joined 1 s s, joined 3 s s, joined 4 s s, joined 5 s s, joined 6 s s, bend s] k

/-- The coefficients of the system for the seven functions. -/
def edgeRow (s : ℝ) : Fin 7 → Fin 7 → ℝ :=
  ![![0, 0, 0, 0, 0, 0, 0],
    ![-(6 * s + 1) / (4 * s ^ 2 * (s + 1)), (s - 1) / (2 * s * (s + 1)), 3 / (2 * s * (s + 1)),
      0, 0, 0, 0],
    ![2 / s, -2, -2 / s, 0, 0, 0, 0],
    ![(6 * s + 1) / (s ^ 2 * (s + 4)) - phi s / (s * (s + 4)), -2 * (4 * s + 1) / (s * (s + 4)),
      -6 / (s * (s + 4)), -4 / (s * (s + 4)), 0, 0, 0],
    ![(6 * s + 1) / (s ^ 2 * (s + 4)) - phi s / (s * (s + 4)), -2 * (4 * s + 1) / (s * (s + 4)),
      -6 / (s * (s + 4)), 0, -4 / (s * (s + 4)), 0, 0],
    ![-(13 * s + 6) / (s ^ 3 * (s + 2) * (s + 4)) + 4 * phi s / (s ^ 2 * (s + 2) * (s + 4)) -
        phi s ^ 2 / (s * (s + 2) * (s + 4)), 6 * (3 * s + 2) / (s ^ 2 * (s + 2) * (s + 4)),
      12 / (s ^ 2 * (s + 2) * (s + 4)), -1 / (s * (s + 2) * (s + 4)),
      -1 / (s * (s + 2) * (s + 4)), -2 / s, 0],
    ![-(6 * s ^ 2 - 25 * s + 6) / (32 * s ^ 4 * (s + 1)),
      (3 * s ^ 2 - 7 * s + 6) / (16 * s ^ 3 * (s + 1)), 3 * (s - 6) / (16 * s ^ 3 * (s + 1)),
      0, 0, 0, -5 / (2 * s)]]

/-- The right side of the system for the seven functions. -/
def edgeRate (k : Fin 7) (s : ℝ) : ℝ := ∑ j, edgeRow s k j * edge j s

/-- The derivative at `t = s` of the average of `1/C`. -/
def rateOne (s : ℝ) : ℝ := 2 / s * twoAt s - 1 / s ^ 2

/-! ### Limits of the derivatives -/

theorem disc_deriv (hs : 0 < s) : HasDerivAt disc ((s + 2) / disc s) s := by
  have hp : 0 < s ^ 2 + 4 * s := by positivity
  refine (((hasDerivAt_pow 2 s).add ((hasDerivAt_id s).const_mul 4)).sqrt hp.ne').congr_deriv ?_
  have hd := AverageMean.disc_pos hs
  change _ / (2 * disc s) = _
  field_simp
  push_cast
  ring

theorem phi_deriv (hs : 0 < s) :
    HasDerivAt phi (-(phi s ^ 2 * (1 + (s + 2) / disc s) / 2)) s := by
  have hd := AverageMean.disc_pos hs
  have h : s + disc s ≠ 0 := by positivity
  refine ((hasDerivAt_const s 2).fun_div ((hasDerivAt_id s).add (disc_deriv hs)) h).congr_deriv ?_
  rw [phi]
  simp only [Pi.add_apply, id_eq]
  field_simp
  ring

theorem phi_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K (fun s d => phi (s + d)) phi := by
  have hm : MapsTo (fun z : ℝ × ℝ => z.1 + z.2) (K ×ˢ Icc 0 1) (Ioi 0) := fun _ hz =>
    add_pos_of_pos_of_nonneg (hp hz.1) hz.2.1
  have hc : ContinuousOn (fun s => -(phi s ^ 2 * (1 + (s + 2) / disc s) / 2)) (Ioi 0) := by
    have h₁ := phi_cont
    have h₂ : ContinuousOn (fun s => (s + 2) / disc s) (Ioi 0) :=
      ContinuousOn.div (by fun_prop) disc_cont.continuousOn fun s hs =>
        (AverageMean.disc_pos hs).ne'
    fun_prop
  have k := rise (F := fun s d => phi (s + d)) (K := K) (e := fun _ => 1)
    (F' := fun s d => -(phi (s + d) ^ 2 * (1 + (s + d + 2) / disc (s + d)) / 2))
    (fun s hs => phi_cont.comp (f := fun d => s + d) (by fun_prop) fun d hd =>
      add_pos_of_pos_of_nonneg (hp hs) hd.1)
    (fun s hs d hd _ => (phi_deriv (add_pos (hp hs) hd)).comp_const_add s d)
    (fun _ _ _ _ _ => le_rfl)
    (Small.of_cont hK (hc.comp (f := fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop) hm))
  exact ⟨phi_edge hK hp, (k.scale fun d _ _ => (mul_one d).le).congr
    fun s _ d _ _ => by rw [add_zero]⟩

theorem plus_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) : Flat K (fun s d => (a * d + b * s + c)⁻¹) fun s => (b * s + c)⁻¹ := by
  have h : Flat K (fun s d => a * d + b * s + c) fun s => b * s + c :=
    (((Flat.const a).mul Flat.var).add (Flat.param (poly_size hK (F := fun s _ => b * s + c)
      (by fun_prop)))).congr (fun _ _ _ _ _ => by ring) fun _ _ => by ring
  refine h.inv (inv_size hK (by fun_prop) fun s hs d hd => ?_)
    (inv_size hK (F := fun s _ => b * s + c) (by fun_prop) fun s hs _ _ => ?_)
    (fun s hs d hd _ => ?_) fun s hs => ?_
  all_goals
    have : 0 < s := hp hs
    positivity

theorem rim_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K rim fun s => s⁻¹ * (s + 4)⁻¹ :=
  ((shift_jet hK hp).flat.mul (plus_flat hK hp zero_le_one zero_le_one four_pos)).congr
    (fun s _ d _ _ => by rw [rim]; congr 2; ring) fun _ _ => by rw [one_mul]

theorem far_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Flat K (fun s d => (d + 2 * s + 4)⁻¹) fun s => (2 * s + 4)⁻¹ :=
  (plus_flat hK hp zero_le_one zero_le_two four_pos).congr
    (fun s _ d _ _ => by rw [one_mul]) fun _ _ => rfl

theorem hub_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Flat K hub fun s => s⁻¹ * (s + 4)⁻¹ * (2 * s + 4)⁻¹ :=
  (rim_flat hK hp).mul (far_flat hK hp)

theorem four_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Flat K (fun s _ => (s + 4)⁻¹) fun s => (s + 4)⁻¹ :=
  Flat.param (inv_size hK (F := fun s _ => s + 4) (by fun_prop)
    fun s hs _ _ => by have : 0 < s := hp hs; positivity)

/-! The derivatives along lines of constant difference differ from their values at `t = s` by at
most a constant times `d`, uniformly on compact sets. -/

theorem line_one_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K (line 0) (rateOne) := by
  have h₁ : Flat K two fun s => joined 1 s s := two_flat hK hp
  have hr := res_flat hK hp
  have hT := (shift_jet hK hp).flat
  have hi : Flat K (fun s _ => s⁻¹) fun s => s⁻¹ := Flat.param (param_size hK hp)
  apply Flat.congr (hF := fun s hs d hd _ => line_one (hp hs) hd)
  · repeat' first
      | assumption
      | exact Flat.param (poly_size hK (by fun_prop))
      | exact Flat.var
      | apply Flat.sub
      | apply Flat.add
      | apply Flat.mul
      | apply Flat.neg
  · intro s hs
    have h : 0 < s := hp hs
    simp only [rateOne, twoAt]
    field_simp
    ring

theorem line_two_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K (line 1) (edgeRate 1) := by
  have h₁ : Flat K two fun s => joined 1 s s := two_flat hK hp
  have h₃ : Flat K right fun s => joined 3 s s := right_flat hK hp
  have hr := res_flat hK hp
  have hT := (shift_jet hK hp).flat
  have hQ := (den_jet hK hp).flat
  have hi : Flat K (fun s _ => s⁻¹) fun s => s⁻¹ := Flat.param (param_size hK hp)
  apply Flat.congr (hF := fun s hs d hd _ => line_two (hp hs) hd)
  · repeat' first
      | assumption
      | exact (Jet.high _).flat
      | exact Flat.param (poly_size hK (by fun_prop))
      | exact Flat.var
      | apply Flat.sub
      | apply Flat.add
      | apply Flat.mul
      | apply Flat.neg
  · intro s hs
    have h : 0 < s := hp hs
    simp only [edgeRate, Fin.sum_univ_seven, edgeRow, edge, Matrix.cons_val]
    field_simp
    ring

theorem line_right_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K (line 3) (edgeRate 2) := by
  have h₁ : Flat K two fun s => joined 1 s s := two_flat hK hp
  have h₃ : Flat K right fun s => joined 3 s s := right_flat hK hp
  have hT := (shift_jet hK hp).flat
  have hi : Flat K (fun s _ => s⁻¹) fun s => s⁻¹ := Flat.param (param_size hK hp)
  apply Flat.congr (hF := fun s hs d hd _ => line_right (hp hs) hd)
  · repeat' first
      | assumption
      | exact Flat.param (poly_size hK (by fun_prop))
      | exact Flat.var
      | apply Flat.sub
      | apply Flat.add
      | apply Flat.mul
      | apply Flat.neg
  · intro s hs
    have h : 0 < s := hp hs
    simp only [edgeRate, Fin.sum_univ_seven, edgeRow, edge, Matrix.cons_val]
    field_simp
    ring

theorem line_outer_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K (line 4) (edgeRate 3) := by
  have h₁ : Flat K two fun s => joined 1 s s := two_flat hK hp
  have h₃ : Flat K right fun s => joined 3 s s := right_flat hK hp
  have h₄ : Flat K outer fun s => joined 4 s s := outer_flat hK hp
  have hr := res_flat hK hp
  have hT := (shift_jet hK hp).flat
  have hW := rim_flat hK hp
  have hE : Flat K even fun s => 2 * s ^ 2 + 8 * s := by
    unfold even
    exact (((((Jet.high 0).flat.add ((Flat.param (poly_size hK (F := fun s _ => 2 * s)
      (by fun_prop))).mul Flat.var)).add ((Flat.const 4).mul Flat.var)).add
        (Flat.param (poly_size hK (F := fun s _ => 2 * s ^ 2 + 8 * s) (by fun_prop))))).congr
          (fun _ _ _ _ _ => by ring) fun _ _ => by ring
  have hi : Flat K (fun s _ => s⁻¹) fun s => s⁻¹ := Flat.param (param_size hK hp)
  have h4 := four_flat hK hp
  have hf : Flat K (fun s _ => phi s) phi := Flat.param (phi_edge hK hp)
  apply Flat.congr (hF := fun s hs d hd _ => line_outer (hp hs) hd)
  · repeat' first
      | assumption
      | exact (Jet.high _).flat
      | exact Flat.param (poly_size hK (by fun_prop))
      | exact Flat.var
      | apply Flat.sub
      | apply Flat.add
      | apply Flat.mul
  · intro s hs
    have h : 0 < s := hp hs
    simp only [edgeRate, Fin.sum_univ_seven, edgeRow, edge, Matrix.cons_val]
    field_simp
    ring

theorem line_inner_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K (line 5) (edgeRate 4) := by
  have h₁ : Flat K two fun s => joined 1 s s := two_flat hK hp
  have h₃ : Flat K right fun s => joined 3 s s := right_flat hK hp
  have h₅ : Flat K inner fun s => joined 5 s s := inner_flat hK hp
  have hr := res_flat hK hp
  have hT := (shift_jet hK hp).flat
  have hW := rim_flat hK hp
  have hE : Flat K even fun s => 2 * s ^ 2 + 8 * s := by
    unfold even
    exact (((((Jet.high 0).flat.add ((Flat.param (poly_size hK (F := fun s _ => 2 * s)
      (by fun_prop))).mul Flat.var)).add ((Flat.const 4).mul Flat.var)).add
        (Flat.param (poly_size hK (F := fun s _ => 2 * s ^ 2 + 8 * s) (by fun_prop))))).congr
          (fun _ _ _ _ _ => by ring) fun _ _ => by ring
  have hi : Flat K (fun s _ => s⁻¹) fun s => s⁻¹ := Flat.param (param_size hK hp)
  have h4 := four_flat hK hp
  have hg := phi_flat hK hp
  apply Flat.congr (hF := fun s hs d hd _ => line_inner (hp hs) hd)
  · repeat' first
      | assumption
      | exact (Jet.high _).flat
      | exact Flat.param (poly_size hK (by fun_prop))
      | exact Flat.var
      | apply Flat.sub
      | apply Flat.add
      | apply Flat.mul
  · intro s hs
    have h : 0 < s := hp hs
    simp only [edgeRate, Fin.sum_univ_seven, edgeRow, edge, Matrix.cons_val]
    field_simp
    ring

theorem line_kite_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K (line 6) (edgeRate 5) := by
  have h₁ : Flat K two fun s => joined 1 s s := two_flat hK hp
  have h₃ : Flat K right fun s => joined 3 s s := right_flat hK hp
  have h₄ : Flat K outer fun s => joined 4 s s := outer_flat hK hp
  have h₅ : Flat K inner fun s => joined 5 s s := inner_flat hK hp
  have h₆ : Flat K kite fun s => joined 6 s s := kite_flat hK hp
  have hr := res_flat hK hp
  have hT := (shift_jet hK hp).flat
  have hH := hub_flat hK hp
  have hF := far_flat hK hp
  have hE : Flat K even fun s => 2 * s ^ 2 + 8 * s := by
    unfold even
    exact (((((Jet.high 0).flat.add ((Flat.param (poly_size hK (F := fun s _ => 2 * s)
      (by fun_prop))).mul Flat.var)).add ((Flat.const 4).mul Flat.var)).add
        (Flat.param (poly_size hK (F := fun s _ => 2 * s ^ 2 + 8 * s) (by fun_prop))))).congr
          (fun _ _ _ _ _ => by ring) fun _ _ => by ring
  have hi : Flat K (fun s _ => s⁻¹) fun s => s⁻¹ := Flat.param (param_size hK hp)
  have h4 := four_flat hK hp
  have hf : Flat K (fun s _ => phi s) phi := Flat.param (phi_edge hK hp)
  have hg := phi_flat hK hp
  apply Flat.congr (hF := fun s hs d hd _ => line_kite (hp hs) hd)
  · repeat' first
      | assumption
      | exact (Jet.high _).flat
      | exact Flat.param (poly_size hK (by fun_prop))
      | exact Flat.var
      | apply Flat.sub
      | apply Flat.add
      | apply Flat.mul
      | apply Flat.neg
  · intro s hs
    have h : 0 < s := hp hs
    simp only [edgeRate, Fin.sum_univ_seven, edgeRow, edge, Matrix.cons_val]
    field_simp
    ring

/-- An average at equal squares is differentiable if its derivatives along the lines of constant
difference have a locally uniform limit. -/
theorem joined_edge_deriv {n : Fin 7} {r : ℝ → ℝ}
    (h : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → Flat K (line n) r) (hs : 0 < s) :
    HasDerivAt (fun s => joined n s s) (r s) s := by
  have he : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine limit_deriv (F := fun s d => joined n s (s + d)) (F' := line n) he
    (fun s hs d hd _ => line_deriv hs hd n) (fun s hs => ?_) (fun K hK hp => (h K hK hp).near) hs
  have k := ((all_flat (K := {s}) isCompact_singleton (by simpa using hs) n).near.limit he
    rfl).add_const (joined n s s)
  simpa using k

theorem one_edge_deriv (hs : 0 < s) : HasDerivAt (fun s => joined 0 s s) (rateOne s) s :=
  joined_edge_deriv (fun _ hK hp => line_one_flat hK hp) hs

theorem two_edge_deriv (hs : 0 < s) : HasDerivAt twoAt (edgeRate 1 s) s :=
  joined_edge_deriv (fun _ hK hp => line_two_flat hK hp) hs

theorem right_edge_deriv (hs : 0 < s) : HasDerivAt rightAt (edgeRate 2 s) s :=
  joined_edge_deriv (fun _ hK hp => line_right_flat hK hp) hs

end
end QED.ChainPilot.Twin.Space.Edge
end
