/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceEdge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All averages near equal squares, first order

The averages of `1/(A C)`, `1/(B C)` and `1/(A B C)` have derivatives in `d = t - s` of the same
form as the average of `1/C`: the simple pole times a bounded function, and a bounded rest. Hence
all seven averages differ from their values at `t = s` by at most a constant times `d`, uniformly
for `s` in a compact set.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Edge
noncomputable section
open Diag

variable {K : Set ℝ} {s d : ℝ}

/-- The average of `1/(A C)`, of `1/(B C)` and of `1/(A B C)` at `t = s + d`. -/
def outer (s d : ℝ) : ℝ := joined 4 s (s + d)

@[inherit_doc outer]
def inner (s d : ℝ) : ℝ := joined 5 s (s + d)

@[inherit_doc outer]
def kite (s d : ℝ) : ℝ := joined 6 s (s + d)

theorem one_eq (s d : ℝ) :
    one s d = res s d - 4 * (s + 1) * two s d - 3 * right s d + (3 * s + 2) / s := by
  rw [res_eq]; ring

/-- The common factor in the equations of `outer` and `inner`. -/
def rim (s d : ℝ) : ℝ := (s + d)⁻¹ * (s + d + 4)⁻¹

/-- The part of the derivative of `outer` without a pole. -/
def restOuter (s d : ℝ) : ℝ :=
  (-(4 * s - 1) * two s d - 3 * right s d - 2 * outer s d - phi s +
    (3 * d * s + 2 * d + 3 * s ^ 2 + s + 2) * s⁻¹ * (s + d)⁻¹) * rim s d

theorem outer_deriv (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (outer s) (res s d * d⁻¹ * ((d + 1) * rim s d) + restOuter s d) d := by
  have ht : 0 < s + d := by positivity
  refine (joined_deriv hs hd 4).congr_deriv ?_
  have e₀ : average 0 0 1 s (s + d) = one s d := rfl
  have e₁ : average 0 0 2 s (s + d) = two s d := second_eq hs ht (by linarith : s < s + d).ne
  have e₃ : average 0 (-1) 1 s (s + d) = right s d := rfl
  have e₄ : average 1 0 1 s (s + d) = outer s d := rfl
  rw [Flow.speedFirst hs ht, left_eq hs hd, e₀, e₁, e₃, e₄, one_eq, restOuter, rim,
    show s - (s + d) = -d by ring]
  field_simp
  ring

/-- The part of the derivative of `inner` without a pole. -/
def restInner (s d : ℝ) : ℝ :=
  (-(4 * s - 1) * two s d - 3 * right s d - 2 * inner s d +
    (3 * d * s + 2 * d + 3 * s ^ 2 - s + 2) * s⁻¹ * (s + d)⁻¹) * rim s d

theorem inner_deriv (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (inner s) (res s d * d⁻¹ * ((d + 1) * rim s d) + restInner s d) d := by
  have ht : 0 < s + d := by positivity
  refine (joined_deriv hs hd 5).congr_deriv ?_
  have e₀ : average 0 0 1 s (s + d) = one s d := rfl
  have e₁ : average 0 0 2 s (s + d) = two s d := second_eq hs ht (by linarith : s < s + d).ne
  have e₃ : average 0 (-1) 1 s (s + d) = right s d := rfl
  have e₄ : average 0 1 1 s (s + d) = inner s d := rfl
  rw [Flow.speedSecond hs ht, left_eq hs hd, e₀, e₁, e₃, e₄, one_eq, restInner, rim,
    show s - (s + d) = -d by ring]
  field_simp
  ring

/-- The common factor in the equation of `kite`. -/
def hub (s d : ℝ) : ℝ := rim s d * (d + 2 * s + 4)⁻¹

/-- The part of the derivative of `kite` without a pole. -/
def restKite (s d : ℝ) : ℝ :=
  ((4 * d * s + 5 * d + 22 * s + 20) * s⁻¹ * two s d + 3 * (d + 4) * s⁻¹ * right s d -
    outer s d - inner s d - phi s * phi (s + d) - phi s -
    (3 * d ^ 2 * s + 2 * d ^ 2 + 3 * d * s ^ 2 + 14 * d * s + 6 * d + 14 * s ^ 2 + 4 * s - 8) *
      s⁻¹ * s⁻¹ * (s + d)⁻¹) * hub s d - (s + d)⁻¹ * kite s d +
    phi (s + d) * (s⁻¹ * (s + d)⁻¹ * (d + 2 * s + 4)⁻¹)

theorem kite_deriv (hs : 0 < s) (hd : 0 < d) : HasDerivAt (kite s)
    (res s d * d⁻¹ * ((-d ^ 2 - 3 * d + 2 * s + 4) * s⁻¹ * hub s d) + restKite s d) d := by
  have ht : 0 < s + d := by positivity
  refine (joined_deriv hs hd 6).congr_deriv ?_
  have e₀ : average 0 0 1 s (s + d) = one s d := rfl
  have e₁ : average 0 0 2 s (s + d) = two s d := second_eq hs ht (by linarith : s < s + d).ne
  have e₃ : average 0 (-1) 1 s (s + d) = right s d := rfl
  have e₄ : average 1 0 1 s (s + d) = outer s d := rfl
  have e₅ : average 0 1 1 s (s + d) = inner s d := rfl
  have e₆ : average 1 1 1 s (s + d) = kite s d := rfl
  rw [Flow.speedKite hs ht, left_eq hs hd, e₀, e₁, e₃, e₄, e₅, e₆, one_eq, restKite, hub, rim,
    show s - (s + d) = -d by ring, show s + (s + d) + 4 = d + 2 * s + 4 by ring]
  field_simp
  ring

/-! ### Bounds -/

theorem disc_cont : Continuous disc := by unfold disc; fun_prop

theorem phi_cont : ContinuousOn phi (Ioi 0) := by
  unfold phi
  exact continuousOn_const.div (continuousOn_id.add disc_cont.continuousOn) fun s hs =>
    (add_pos hs (AverageMean.disc_pos hs)).ne'

theorem phi_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 fun s d => phi (s + d) :=
  Small.of_cont hK (phi_cont.comp (f := fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop) fun _ hz =>
    add_pos_of_pos_of_nonneg (hp hz.1) hz.2.1)

theorem phi_edge (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 fun s _ => phi s :=
  Small.of_param hK (phi_cont.mono hp)

theorem rim_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 rim :=
  (shift_size hK hp).mul_one (inv_size hK (F := fun s d => s + d + 4) (by fun_prop)
    fun _ hs _ hd => by have := hp hs; simp only [mem_Ioi] at this; positivity)

theorem far_size (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Small K 1 fun s d => (d + 2 * s + 4)⁻¹ :=
  inv_size hK (F := fun s d => d + 2 * s + 4) (by fun_prop)
    fun _ hs _ hd => by have := hp hs; simp only [mem_Ioi] at this; positivity

theorem outer_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K outer fun s => joined 4 s s := by
  have h₁ : Small K 1 two := joined_size hK hp 1
  have h₃ : Small K 1 right := joined_size hK hp 3
  have h₄ : Small K 1 outer := joined_size hK hp 4
  refine flat_of hK hp (fun _ hs _ hd _ => outer_deriv (hp hs) hd)
    (((quotient_size hK hp).mul_one ((poly_size hK (by fun_prop)).mul_one (rim_size hK hp))).add
      ((((((poly_size hK (by fun_prop)).mul_one h₁).sub ((Small.const 3).mul_one h₃)).sub
        ((Small.const 2).mul_one h₄)).sub (phi_edge hK hp)).add
          (((poly_size hK (by fun_prop)).mul_one (param_size hK hp)).mul_one
            (shift_size hK hp)) |>.mul_one (rim_size hK hp)))

theorem inner_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K inner fun s => joined 5 s s := by
  have h₁ : Small K 1 two := joined_size hK hp 1
  have h₃ : Small K 1 right := joined_size hK hp 3
  have h₄ : Small K 1 inner := joined_size hK hp 5
  refine flat_of hK hp (fun _ hs _ hd _ => inner_deriv (hp hs) hd)
    (((quotient_size hK hp).mul_one ((poly_size hK (by fun_prop)).mul_one (rim_size hK hp))).add
      (((((poly_size hK (by fun_prop)).mul_one h₁).sub ((Small.const 3).mul_one h₃)).sub
        ((Small.const 2).mul_one h₄)).add (((poly_size hK (by fun_prop)).mul_one
          (param_size hK hp)).mul_one (shift_size hK hp)) |>.mul_one (rim_size hK hp)))

theorem kite_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) : Flat K kite fun s => joined 6 s s := by
  have h₁ : Small K 1 two := joined_size hK hp 1
  have h₃ : Small K 1 right := joined_size hK hp 3
  have h₄ : Small K 1 outer := joined_size hK hp 4
  have h₅ : Small K 1 inner := joined_size hK hp 5
  have h₆ : Small K 1 kite := joined_size hK hp 6
  have hH : Small K 1 hub := (rim_size hK hp).mul_one (far_size hK hp)
  have i := param_size hK hp
  have hT := shift_size hK hp
  have f := phi_edge hK hp
  have g := phi_size hK hp
  have k₁ := (((poly_size hK (F := fun s d => 4 * d * s + 5 * d + 22 * s + 20)
    (by fun_prop)).mul_one i).mul_one h₁).add
      (((poly_size hK (F := fun _ d => 3 * (d + 4)) (by fun_prop)).mul_one i).mul_one h₃)
  have k₂ := (((poly_size hK (F := fun s d => 3 * d ^ 2 * s + 2 * d ^ 2 + 3 * d * s ^ 2 +
    14 * d * s + 6 * d + 14 * s ^ 2 + 4 * s - 8) (by fun_prop)).mul_one i).mul_one i).mul_one hT
  have hr : Small K 1 restKite :=
    ((((((((k₁.sub h₄).sub h₅).sub (f.mul_one g)).sub f).sub k₂).mul_one hH).sub
      (hT.mul_one h₆)).add (g.mul_one ((i.mul_one hT).mul_one (far_size hK hp))))
  exact flat_of hK hp (fun _ hs _ hd _ => kite_deriv (hp hs) hd)
    (((quotient_size hK hp).mul_one (((poly_size hK (by fun_prop)).mul_one i).mul_one hH)).add hr)

/-- The averages of `A/C` and `B/C` have the same value at `t = s`. -/
theorem left_edge (hs : 0 < s) : joined 2 s s = joined 3 s s :=
  averages.swap (-1) 0 1 s s hs hs

theorem left_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) :
    Flat K (fun s d => joined 2 s (s + d)) fun s => joined 2 s s :=
  ⟨joined_edge hK hp 2, ((right_flat hK hp).near.sub (Small.var.mul_one (shift_size hK hp))).congr
    fun s hs d hd _ => by
      have e : joined 2 s (s + d) = right s d - d * (s + d)⁻¹ := left_eq (hp hs) hd
      rw [e, left_edge (hp hs)]; ring⟩

/-- **First order near equal squares** for all seven averages, uniformly on compact sets. -/
theorem all_flat (hK : IsCompact K) (hp : K ⊆ Ioi 0) (n : Fin 7) :
    Flat K (fun s d => joined n s (s + d)) fun s => joined n s s := by
  fin_cases n
  · exact one_flat hK hp
  · exact two_flat hK hp
  · exact left_flat hK hp
  · exact right_flat hK hp
  · exact outer_flat hK hp
  · exact inner_flat hK hp
  · exact kite_flat hK hp

/-- **First order near equal squares** for all seven averages: near every `s₀ > 0` they differ
from their values at `t = s` by at most a constant times `t - s`. -/
theorem close_all {s₀ : ℝ} (hs₀ : 0 < s₀) (n : Fin 7) :
    ∃ U ∈ 𝓝 s₀, ∃ C, ∀ s ∈ U, ∀ d, 0 < d → d ≤ 1 →
      |joined n s (s + d) - joined n s s| ≤ C * d := by
  obtain ⟨C, -, h⟩ := (all_flat (K := Icc (s₀ / 2) (2 * s₀)) isCompact_Icc
    (fun s hs => (half_pos hs₀).trans_le hs.1) n).near
  exact ⟨Icc (s₀ / 2) (2 * s₀), Icc_mem_nhds (half_lt_self hs₀) (by linarith), C, h⟩

end
end QED.ChainPilot.Twin.Space.Edge
end
