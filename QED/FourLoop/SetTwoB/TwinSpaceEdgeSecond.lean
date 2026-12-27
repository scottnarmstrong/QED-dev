/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceEdge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The averages near equal squares, second order

At `t = s + d` the averages of `1/C`, `1/C²` and `B/C` have expansions in `1`, `d`, `d² log d` and
`d²`, with an error of the size `d³ (1 - log d)`, uniformly for `s` in a compact set. The
coefficients are linear in the values of the averages of `1/C²` and `B/C` at `t = s` and in one new
function `bend`, the coefficient of `d²` for the average of `1/C`.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Edge
noncomputable section
open Diag

variable {K : Set ℝ} {s d : ℝ}

/-- The average of `1/C²` at `t = s`. -/
def twoAt (s : ℝ) : ℝ := joined 1 s s

/-- The average of `B/C` at `t = s`. -/
def rightAt (s : ℝ) : ℝ := joined 3 s s

/-- Minus the coefficient of `d` in the simple pole. -/
def beta (s : ℝ) : ℝ := 2 * twoAt s - (s - 4) / (2 * s ^ 2)

/-- The coefficient of `d² log d` in the simple pole. -/
def gamma (s : ℝ) : ℝ :=
  -(3 * (s + 1) / (4 * s)) * twoAt s - 3 / (4 * s) * rightAt s + 3 * (2 * s + 1) / (8 * s ^ 2)

/-- The coefficient of `d` for the average of `1/C`. -/
def tiltOne (s : ℝ) : ℝ := twoAt s / s - 1 / (2 * s ^ 2)

/-- The coefficient of `d` for the average of `1/C²`. -/
def tiltTwo (s : ℝ) : ℝ := (s - 1) / (4 * s * (s + 1)) * twoAt s +
  3 / (4 * s * (s + 1)) * rightAt s - (8 * s + 3) / (8 * s ^ 2 * (s + 1))

/-- The coefficient of `d` for the average of `B/C`. -/
def tiltRight (s : ℝ) : ℝ := -twoAt s - rightAt s / s + 3 / (2 * s)

/-! ### First order with an error of second order -/

theorem res_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K res fun _ => 0 :=
  ⟨Small.const 0, (res_first hK hp).congr fun _ _ _ _ _ => sub_zero _⟩

theorem shift_jet (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Jet K (fun s d => (s + d)⁻¹) (fun s => s⁻¹) fun s => -(s⁻¹ * s⁻¹) := by
  have h : Jet K (fun s d => s + d) (fun s => s) fun _ => 1 :=
    ((Jet.param (poly_size hK (F := fun s _ => s) (by fun_prop))).add Jet.var).congr
      (fun _ _ _ _ _ => rfl) (fun _ _ => (add_zero _).symm) fun _ _ => (zero_add _).symm
  exact (h.inv (shift_size hK hp) (param_size hK hp) (fun s hs d hd _ => (add_pos (hp hs) hd).ne')
    fun s hs => (hp hs).ne').congr (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => by ring

theorem den_jet (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Jet K (fun s d => (den s d)⁻¹) (fun s => (16 * s + 16)⁻¹)
      fun s => -(8 * ((16 * s + 16)⁻¹ * (16 * s + 16)⁻¹)) := by
  have h₀ : Jet K (fun s _ => 16 * s + 16) (fun s => 16 * s + 16) fun _ => 0 :=
    Jet.param (poly_size hK (F := fun s _ => 16 * s + 16) (by fun_prop))
  have h : Jet K den (fun s => 16 * s + 16) fun _ => 8 :=
    ((Jet.var.pow.add ((Jet.const 8).mul Jet.var)).add h₀).congr
      (fun s _ d _ _ => by rw [den]; ring) (fun _ _ => by ring) fun _ _ => by ring
  have i (s : ℝ) (hs : s ∈ K) : 16 * s + 16 ≠ 0 := by have : 0 < s := hp hs; positivity
  exact (h.inv (den_size hK hp) (inv_size hK (F := fun s _ => 16 * s + 16) (by fun_prop)
    fun s hs _ _ => i s hs) (fun s hs d hd _ => (den_pos (hp hs) hd.le).ne') i).congr
      (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => by ring

/-- The second power of `d` and higher ones have no terms of first order. -/
theorem Jet.high (n : ℕ) : Jet K (fun _ d => d ^ (n + 2)) (fun _ => 0) fun _ => 0 :=
  ⟨Small.const 0, Small.const 0, (small_sq.mul_one
    (Small.self (e := 1) (f := fun d => d ^ n) fun d h h' => by
      rw [abs_of_nonneg (pow_nonneg h.le n)]; exact pow_le_one₀ h.le h')).congr
        fun _ _ _ _ _ => by ring⟩

theorem restPole_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K restPole beta := by
  have h₂ := two_flat hK hp
  have h₃ := right_flat hK hp
  have hr := res_flat hK hp
  have hT := (shift_jet hK hp).flat
  have hQ := (den_jet hK hp).flat
  have hi : Flat K (fun s _ => s⁻¹) fun s => s⁻¹ := Flat.param (param_size hK hp)
  unfold restPole
  apply Flat.congr (hF := fun _ _ _ _ _ => rfl)
  · repeat' first
      | exact h₂
      | exact h₃
      | exact hr
      | exact hT
      | exact hQ
      | exact hi
      | exact (Jet.high _).flat
      | exact Flat.param (poly_size hK (by fun_prop))
      | exact Flat.var
      | apply Flat.sub
      | apply Flat.add
      | apply Flat.mul
  · intro s hs
    have h : 0 < s := hp hs
    simp only [beta, twoAt]
    field_simp
    ring

theorem beta_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 fun s _ => beta s :=
  (restPole_flat hK hp).bound

/-- The simple pole up to second order. -/
theorem res_jet (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Jet K res (fun _ => 0) fun s => -beta s := by
  have h := round_two (F := fun s d => res s d + beta s * d)
    (G := fun s d => restPole s d - beta s) (K := K) (fun s hs d hd _ => by
      refine ((res_deriv (hp hs) hd).add ((hasDerivAt_id d).const_mul (beta s))).congr_deriv ?_
      field_simp
      ring)
    ((res_size hK hp).add ((beta_size hK hp).mul_one (Small.var.scale fun _ _ h => h)))
    (restPole_flat hK hp).near
  exact ⟨Small.const 0, (beta_size hK hp).neg, h.congr fun _ _ _ _ _ => by ring⟩

/-- Division by `d`. -/
theorem Small.quotient {e e' : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (h : Small K e F)
    (he : ∀ d, 0 < d → e d = d * e' d) : Small K e' fun s d => F s d * d⁻¹ := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun s hs d h₀ h₁ => ?_⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr h₀), ← div_eq_mul_inv, div_le_iff₀ h₀]
  exact (h s hs d h₀ h₁).trans_eq (by rw [he d h₀]; ring)

theorem quotient_near (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Small K (fun d => d * ell d) fun s d => res s d * d⁻¹ + beta s :=
  ((res_jet hK hp).near.quotient (e' := fun d => d * ell d) fun _ _ => by ring).congr
    fun s _ d hd _ => by field_simp; ring

theorem scale_first : ∀ d : ℝ, 0 < d → d ≤ 1 → d ≤ d * ell d := fun _ h h' =>
  le_mul_of_one_le_right h.le (ell_one h h')

/-- Integration of a derivative which is known up to the order `d (1 - log d)`. -/
theorem jet_of {n : Fin 7} (hK : IsCompact K) (hp : K ⊆ Ioi 0) {G : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hd : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → HasDerivAt (fun d => joined n s (s + d)) (G s d) d)
    (hS : Small K 1 fun s _ => S s) (h : Small K (fun d => d * ell d) fun s d => G s d - S s) :
    Jet K (fun s d => joined n s (s + d)) (fun s => joined n s s) S := by
  have k := rise (F := fun s d => joined n s (s + d) - S s * d) (F' := fun s d => G s d - S s)
    (K := K) (fun s hs => (joined_unit (hp hs) n).sub (by fun_prop))
    (fun s hs d h₀ h₁ => ((hd s hs d h₀ h₁).sub ((hasDerivAt_id d).const_mul (S s))).congr_deriv
      (by ring)) (e := fun d => d * ell d) (by simpa using mono_ell 0) h
  exact ⟨joined_edge hK hp n, hS, (k.scale (e' := fun d => d ^ 2 * ell d)
    fun d _ _ => (by ring : d * (d * ell d) = _).le).congr fun s _ d _ _ => by
      rw [add_zero]; ring⟩

theorem restOne_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Flat K restOne fun s => (3 * twoAt s + (2 - s) * s⁻¹ * s⁻¹) * s⁻¹ :=
  (((Flat.const 3).mul (two_flat hK hp)).add (((Flat.param (poly_size hK (by fun_prop))).mul
    (Flat.param (param_size hK hp))).mul (shift_jet hK hp).flat)).mul (shift_jet hK hp).flat

theorem restRight_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Flat K restRight fun s => twoAt s - rightAt s * s⁻¹ + (s + 2) * s⁻¹ * s⁻¹ :=
  ((two_flat hK hp).sub ((right_flat hK hp).mul (shift_jet hK hp).flat)).add
    (((Flat.param (poly_size hK (by fun_prop))).mul (Flat.param (param_size hK hp))).mul
      (shift_jet hK hp).flat)

theorem one_jet (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Jet K one (fun s => joined 0 s s) tiltOne := by
  have hT := (shift_jet hK hp).flat
  have hR := restOne_flat hK hp
  have hb := beta_size hK hp
  have e (s : ℝ) (hs : s ∈ K) : tiltOne s =
      -beta s * s⁻¹ + (3 * twoAt s + (2 - s) * s⁻¹ * s⁻¹) * s⁻¹ := by
    have h : 0 < s := hp hs
    rw [tiltOne, beta]; field_simp; ring
  refine jet_of hK hp (fun s hs d hd _ => one_deriv (hp hs) hd)
    (((hb.neg.mul_one hT.bound).add hR.bound).congr fun s hs _ _ _ => e s hs)
    ((((quotient_near hK hp).mul_one hT.size).add (((hb.neg.one_mul hT.near).add hR.near).scale
      scale_first)).congr fun s hs d _ _ => ?_)
  rw [e s hs]; ring

theorem right_jet (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Jet K right (fun s => joined 3 s s) tiltRight := by
  have hR := restRight_flat hK hp
  have hb := beta_size hK hp
  have e (s : ℝ) (hs : s ∈ K) : tiltRight s =
      -beta s + (twoAt s - rightAt s * s⁻¹ + (s + 2) * s⁻¹ * s⁻¹) := by
    have h : 0 < s := hp hs
    rw [tiltRight, beta]; field_simp; ring
  refine jet_of hK hp (fun s hs d hd _ => right_deriv (hp hs) hd)
    ((hb.neg.add hR.bound).congr fun s hs _ _ _ => e s hs)
    (((quotient_near hK hp).add (hR.near.scale scale_first)).congr fun s hs d _ _ => ?_)
  rw [e s hs]; ring

theorem four_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 fun s _ => (4 * (s + 1))⁻¹ :=
  inv_size hK (F := fun s _ => 4 * (s + 1)) (by fun_prop)
    fun s hs _ _ => by have : 0 < s := hp hs; positivity

theorem edge_zero (hs : 0 < s) :
    joined 0 s s + 4 * (s + 1) * twoAt s + 3 * rightAt s - (3 * s + 2) / s = 0 := pole_zero hs

theorem two_jet (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Jet K two twoAt tiltTwo := by
  have hr := res_jet hK hp
  have h₁ := one_jet hK hp
  have h₃ := right_jet hK hp
  have i := four_size hK hp
  have e (s : ℝ) (hs : s ∈ K) :
      tiltTwo s = (-beta s - tiltOne s - 3 * tiltRight s) * (4 * (s + 1))⁻¹ := by
    have h : 0 < s := hp hs
    rw [tiltTwo, tiltOne, tiltRight, beta]; field_simp; ring
  refine ⟨joined_edge hK hp 1, (((hr.bound₁.sub h₁.bound₁).sub ((Small.const 3).mul_one
    h₃.bound₁)).mul_one i).congr fun s hs _ _ _ => e s hs, (((hr.near.sub h₁.near).sub
      ((Small.const 3).one_mul h₃.near)).mul_one i).congr fun s hs d _ _ => ?_⟩
  have h : 0 < s := hp hs
  have e₁ := res_eq s d
  have e₂ := edge_zero h
  have e₃ : tiltTwo s * (4 * (s + 1)) = -beta s - tiltOne s - 3 * tiltRight s := by
    rw [e s hs, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  rw [rightAt] at e₂
  rw [← div_eq_mul_inv, eq_div_iff (by positivity)]
  linear_combination -e₁ - e₂ - d * e₃

/-! ### Second order -/

/-- The expansion `F s d = A₀ s + A₁ s * d + V s * d² log d + A₂ s * d²` up to an error of the size
`d³ (1 - log d)`. -/
def Full (K : Set ℝ) (F : ℝ → ℝ → ℝ) (A₀ A₁ V A₂ : ℝ → ℝ) : Prop :=
  Small K (fun d => d ^ 3 * ell d) fun s d =>
    F s d - (A₀ s + A₁ s * d + V s * (d ^ 2 * log d) + A₂ s * d ^ 2)

/-- The coefficient of `d²` is a limit. -/
theorem Full.limit {F : ℝ → ℝ → ℝ} {A₀ A₁ V A₂ : ℝ → ℝ} (h : Full K F A₀ A₁ V A₂) (hs : s ∈ K) :
    Tendsto (fun d => (F s d - (A₀ s + A₁ s * d + V s * (d ^ 2 * log d))) / d ^ 2) (𝓝[>] 0)
      (𝓝 (A₂ s)) := by
  have k := ((h.quotient (e' := fun d => d ^ 2 * ell d) fun _ _ => by ring).quotient
    (e' := fun d => d ^ (0 + 1) * ell d) fun _ _ => by ring).limit (scale_limit 0) hs
  have k' := k.add_const (A₂ s)
  rw [zero_add] at k'
  refine k'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have : d ≠ 0 := (mem_Ioi.mp hd).ne'
  field_simp
  ring

/-- Integration of a derivative which is known up to the order `d² (1 - log d)`. -/
theorem full_of {n : Fin 7} (hp : K ⊆ Ioi 0) {G : ℝ → ℝ → ℝ} {S W S₁ : ℝ → ℝ}
    (hd : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → HasDerivAt (fun d => joined n s (s + d)) (G s d) d)
    (h : Small K (fun d => d ^ 2 * ell d) fun s d => G s d - (S s + W s * (d * log d) + S₁ s * d)) :
    Full K (fun s d => joined n s (s + d)) (fun s => joined n s s) S (fun s => W s / 2)
      fun s => S₁ s / 2 - W s / 4 := by
  have k := rise (F := fun s d => joined n s (s + d) - (S s * d + W s * (d * (d * log d) / 2 -
      d ^ 2 / 4) + S₁ s * (d ^ 2 / 2)))
    (F' := fun s d => G s d - (S s + W s * (d * log d) + S₁ s * d))
    (K := K) (fun s hs => (joined_unit (hp hs) n).sub (Continuous.continuousOn (by
      have := continuous_mul_log
      fun_prop)))
    (fun s hs d h₀ h₁ => by
      have l := (hasDerivAt_id d).mul ((hasDerivAt_id d).mul (hasDerivAt_log h₀.ne'))
      have q := hasDerivAt_pow 2 d
      refine ((hd s hs d h₀ h₁).sub ((((hasDerivAt_id d).const_mul (S s)).add
        (((l.div_const 2).sub (q.div_const 4)).const_mul (W s))).add
          ((q.div_const 2).const_mul (S₁ s)))).congr_deriv ?_
      simp only [id_eq, Pi.mul_apply]
      push_cast
      field_simp
      ring) (mono_ell 1) h
  exact (k.scale (e' := fun d => d ^ 3 * ell d) fun d _ _ =>
    (by ring : d * (d ^ (1 + 1) * ell d) = _).le).congr fun s _ d _ _ => by
      simp only [add_zero]; ring

theorem restPole_jet (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Jet K restPole beta gamma := by
  have h₂ := two_jet hK hp
  have h₃ := right_jet hK hp
  have hr := res_jet hK hp
  have hT := shift_jet hK hp
  have hQ := den_jet hK hp
  have hi : Jet K (fun s _ => s⁻¹) (fun s => s⁻¹) fun _ => 0 := Jet.param (param_size hK hp)
  unfold restPole
  apply Jet.congr (hF := fun _ _ _ _ _ => rfl)
  · repeat' first
      | exact h₂
      | exact h₃
      | exact hr
      | exact hT
      | exact hQ
      | exact hi
      | exact Jet.high _
      | exact Jet.param (poly_size hK (by fun_prop))
      | exact Jet.var
      | apply Jet.sub
      | apply Jet.add
      | apply Jet.mul
  · intro s hs
    have h : 0 < s := hp hs
    simp only [beta]
    field_simp
    ring
  · intro s hs
    have h : 0 < s := hp hs
    have e : joined 3 s s = rightAt s := rfl
    simp only [gamma, beta, tiltTwo, tiltRight, e]
    field_simp
    ring

/-- The simple pole up to third order, with a new coefficient of `d²`. -/
theorem res_full (hK : IsCompact K) (hp : K ⊆ Ioi 0) : ∃ c : ℝ → ℝ,
    Small K 1 (fun s _ => c s) ∧ Full K res (fun _ => 0) (fun s => -beta s) gamma c := by
  have hj := restPole_jet hK hp
  have hb := beta_size hK hp
  obtain ⟨c, hc, h⟩ := settle (K := K)
    (F := fun s d => (res s d + beta s * d) / d ^ 2 - gamma s * log d)
    (F' := fun s d => (restPole s d - (beta s + gamma s * d)) * d⁻¹ * d⁻¹)
    (fun s hs d hd _ => by
      have r : HasDerivAt (fun d => res s d + beta s * d)
          (2 * (res s d + beta s * d) / d + (restPole s d - beta s)) d := by
        refine ((res_deriv (hp hs) hd).add ((hasDerivAt_id d).const_mul (beta s))).congr_deriv ?_
        field_simp
        ring
      refine ((quotient_deriv hd r).sub
        ((hasDerivAt_log hd.ne').const_mul (gamma s))).congr_deriv ?_
      field_simp
      ring)
    (by
      obtain ⟨C, hC, h⟩ := (res_size hK hp).add hb
      refine ⟨C, hC, fun s hs d _ _ => ?_⟩
      simpa using h s hs 1 one_pos le_rfl)
    ((hj.near.quotient (e' := fun d => d * ell d) fun _ _ => by ring).quotient
      (e' := ell) fun _ _ => rfl)
  refine ⟨c, hc, ((h.mul (Small.self (e := fun d => d ^ 2) (f := fun d => d ^ 2) fun d _ _ =>
    (abs_of_nonneg (sq_nonneg d)).le)).scale fun d _ _ => (by ring : _ = d ^ 3 * ell d).le).congr
      fun s _ d hd _ => ?_⟩
  field_simp
  ring

/-- The coefficient of `d²` for the average of `1/C`. -/
def bend (s : ℝ) : ℝ := limUnder (𝓝[>] 0) fun d =>
  (one s d - (joined 0 s s + tiltOne s * d + gamma s / (2 * s) * (d ^ 2 * log d))) / d ^ 2

/-- The coefficient of `d²` for the average of `1/C²`. -/
def bendTwo (s : ℝ) : ℝ :=
  -bend s / 4 - (3 * s + 19) / (32 * s * (s + 1)) * twoAt s -
    3 * (s + 8) / (32 * s ^ 2 * (s + 1)) * rightAt s +
      (6 * s ^ 2 + 75 * s + 32) / (64 * s ^ 3 * (s + 1))

/-- The coefficient of `d²` for the average of `B/C`. -/
def bendRight (s : ℝ) : ℝ :=
  s * bend s + (3 * s + 5) / (4 * s * (s + 1)) * twoAt s +
    (s + 4) / (4 * s ^ 2 * (s + 1)) * rightAt s - (8 * s + 13) / (8 * s ^ 2 * (s + 1))

/-- The coefficient of `d²` for the simple pole. -/
def bendPole (s : ℝ) : ℝ :=
  2 * s * bend s - (3 * s ^ 2 + 4 * s - 11) / (8 * s * (s + 1)) * twoAt s -
    3 * (s + 7) / (8 * s * (s + 1)) * rightAt s +
      (6 * s ^ 3 + 33 * s ^ 2 + 29 * s + 32) / (16 * s ^ 3 * (s + 1))

theorem Full.congr {F : ℝ → ℝ → ℝ} {A₀ A₁ V A₂ B₀ B₁ W B₂ : ℝ → ℝ} (h : Full K F A₀ A₁ V A₂)
    (h₀ : ∀ s ∈ K, B₀ s = A₀ s) (h₁ : ∀ s ∈ K, B₁ s = A₁ s) (hV : ∀ s ∈ K, W s = V s)
    (h₂ : ∀ s ∈ K, B₂ s = A₂ s) : Full K F B₀ B₁ W B₂ :=
  Small.congr h fun s hs d _ _ => by rw [h₀ s hs, h₁ s hs, hV s hs, h₂ s hs]

/-- **Second order near equal squares**, uniformly on compact sets. -/
theorem second_order (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Full K res (fun _ => 0) (fun s => -beta s) gamma bendPole ∧
    Full K one (fun s => joined 0 s s) tiltOne (fun s => gamma s / (2 * s)) bend ∧
    Full K two twoAt tiltTwo (fun s => -gamma s / (8 * s)) bendTwo ∧
    Full K right rightAt tiltRight (fun s => gamma s / 2) bendRight := by
  obtain ⟨c, hc, hr⟩ := res_full hK hp
  have hT := shift_jet hK hp
  have hi : Jet K (fun s _ => s⁻¹) (fun s => s⁻¹) fun _ => 0 := Jet.param (param_size hK hp)
  have h₂ := two_jet hK hp
  have h₃ := right_jet hK hp
  have hb := beta_size hK hp
  have hg : Small K 1 fun s _ => gamma s := (restPole_jet hK hp).bound₁
  -- the quotient by `d`
  have hD : Small K (fun d => d ^ 2 * ell d) fun s d =>
      res s d * d⁻¹ - (-beta s + gamma s * (d * log d) + c s * d) :=
    (Small.quotient (e' := fun d => d ^ 2 * ell d) hr fun _ _ => by ring).congr
      fun s _ d hd _ => by field_simp; ring
  -- the average of `1/C`
  have jO : Jet K restOne (fun s => (3 * twoAt s + (2 - s) * s⁻¹ * s⁻¹) * s⁻¹) fun s =>
      (3 * tiltTwo s - (2 - s) * s⁻¹ * (s⁻¹ * s⁻¹)) * s⁻¹ -
        (3 * twoAt s + (2 - s) * s⁻¹ * s⁻¹) * (s⁻¹ * s⁻¹) :=
    ((((Jet.const 3).mul h₂).add (((Jet.param (poly_size hK (by fun_prop))).mul hi).mul hT)).mul
      hT).congr (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => by ring
  have hO := full_of (n := 0) hp (fun s hs d hd _ => one_deriv (hp hs) hd)
    (S := fun s => -beta s * s⁻¹ + (3 * twoAt s + (2 - s) * s⁻¹ * s⁻¹) * s⁻¹)
    (W := fun s => gamma s * s⁻¹)
    (S₁ := fun s => c s * s⁻¹ + beta s * (s⁻¹ * s⁻¹) +
      ((3 * tiltTwo s - (2 - s) * s⁻¹ * (s⁻¹ * s⁻¹)) * s⁻¹ -
        (3 * twoAt s + (2 - s) * s⁻¹ * s⁻¹) * (s⁻¹ * s⁻¹)))
    (((((hD.mul_one hT.size).add (hb.neg.one_mul hT.near)).add jO.near).add
      ((((hg.one_mul ((Small.self (e := fun d => ell d) (f := log) fun d h h' =>
        log_ell h h').mul (Small.var.mul hT.flat.near))).scale (e' := fun d => d ^ 2 * ell d)
          fun d _ _ => (by ring : ell d * (d * d) = _).le)).add
        (hc.one_mul ((Small.var.mul hT.flat.near).scale (e' := fun d => d ^ 2 * ell d)
          fun d h h' => by
            rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg d) (ell_one h h'))))).congr
      fun s _ d _ _ => by ring)
  have e₁ (s : ℝ) (hs : s ∈ K) : tiltOne s =
      -beta s * s⁻¹ + (3 * twoAt s + (2 - s) * s⁻¹ * s⁻¹) * s⁻¹ := by
    have h : 0 < s := hp hs
    rw [tiltOne, beta]; field_simp; ring
  have hO' := hO.congr (B₀ := fun s => joined 0 s s) (B₁ := tiltOne)
    (W := fun s => gamma s / (2 * s)) (fun _ _ => rfl) e₁
    (fun s hs => by have h : 0 < s := hp hs; field_simp) fun _ _ => rfl
  have hq (s : ℝ) (hs : s ∈ K) := (hO'.limit hs).limUnder_eq
  have hO₂ : Full K one (fun s => joined 0 s s) tiltOne (fun s => gamma s / (2 * s)) bend :=
    hO'.congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hq
  have hcq (s : ℝ) (hs : s ∈ K) : bendPole s = c s := by
    have h : 0 < s := hp hs
    have e : bend s = _ := hq s hs
    rw [bendPole, e]
    simp only [beta, gamma, tiltTwo]
    field_simp
    ring
  have hr' : Full K res (fun _ => 0) (fun s => -beta s) gamma bendPole :=
    hr.congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hcq
  -- the average of `B/C`
  have jR : Jet K restRight (fun s => twoAt s - rightAt s * s⁻¹ + (s + 2) * s⁻¹ * s⁻¹) fun s =>
      tiltTwo s - (tiltRight s * s⁻¹ - rightAt s * (s⁻¹ * s⁻¹)) -
        (s + 2) * s⁻¹ * (s⁻¹ * s⁻¹) :=
    ((h₂.sub (h₃.mul hT)).add (((Jet.param (poly_size hK (by fun_prop))).mul hi).mul hT)).congr
      (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => by simp only [rightAt]; ring
  have hR := full_of (n := 3) hp (fun s hs d hd _ => right_deriv (hp hs) hd)
    (S := fun s => -beta s + (twoAt s - rightAt s * s⁻¹ + (s + 2) * s⁻¹ * s⁻¹))
    (W := gamma) (S₁ := fun s => c s + (tiltTwo s - (tiltRight s * s⁻¹ -
      rightAt s * (s⁻¹ * s⁻¹)) - (s + 2) * s⁻¹ * (s⁻¹ * s⁻¹)))
    ((hD.add jR.near).congr fun s _ d _ _ => by ring)
  have hR' : Full K right rightAt tiltRight (fun s => gamma s / 2) bendRight := by
    refine hR.congr (fun _ _ => rfl) (fun s hs => ?_) (fun _ _ => rfl) fun s hs => ?_
    · have h : 0 < s := hp hs
      rw [tiltRight, beta]; field_simp; ring
    · have h : 0 < s := hp hs
      simp only [← hcq s hs, bendPole, bendRight, gamma, tiltTwo, tiltRight]
      field_simp
      ring
  refine ⟨hr', hO₂, ?_, hR'⟩
  -- the average of `1/C²`
  refine Small.congr (((Small.sub hr' hO₂).sub ((Small.const 3).one_mul hR')).mul_one
    (four_size hK hp)) fun s hs d _ _ => ?_
  have h : 0 < s := hp hs
  have r₁ := res_eq s d
  have r₂ := edge_zero h
  rw [← div_eq_mul_inv, eq_div_iff (by positivity), r₁]
  have r₃ : joined 0 s s = -(4 * (s + 1) * twoAt s) - 3 * rightAt s + (3 * s + 2) / s := by
    linarith
  beta_reduce
  rw [r₃]
  simp only [bendPole, bendTwo, bendRight, tiltOne, tiltTwo, tiltRight, beta]
  field_simp
  ring

/-- **Second order near equal squares, for one `s`.** The differences of the averages of `1/C`,
`1/C²` and `B/C` from their expansions up to `d² log d`, divided by `d²`, have the limits `bend`,
`bendTwo` and `bendRight`. -/
theorem second_limits (hs : 0 < s) :
    Tendsto (fun d => (average 0 0 1 s (s + d) - (average 0 0 1 s s + tiltOne s * d +
      gamma s / (2 * s) * (d ^ 2 * log d))) / d ^ 2) (𝓝[>] 0) (𝓝 (bend s)) ∧
    Tendsto (fun d => (average 0 0 2 s (s + d) - (second s s + tiltTwo s * d +
      -gamma s / (8 * s) * (d ^ 2 * log d))) / d ^ 2) (𝓝[>] 0) (𝓝 (bendTwo s)) ∧
    Tendsto (fun d => (average 0 (-1) 1 s (s + d) - (average 0 (-1) 1 s s + tiltRight s * d +
      gamma s / 2 * (d ^ 2 * log d))) / d ^ 2) (𝓝[>] 0) (𝓝 (bendRight s)) := by
  obtain ⟨-, h₁, h₂, h₃⟩ := second_order (K := {s}) isCompact_singleton (by simpa using hs)
  refine ⟨h₁.limit rfl, (h₂.limit rfl).congr' ?_, h₃.limit rfl⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  rw [second_eq hs (by positivity) (by linarith : s < s + d).ne]
  rfl

end
end QED.ChainPilot.Twin.Space.Edge
end
