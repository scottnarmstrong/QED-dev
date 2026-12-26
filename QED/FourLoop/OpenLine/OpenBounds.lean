/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.QuadraticBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A diagonal bound for on-shell open-line families

Route the photon momenta independently along the chords of the electron line.
A massive propagator carries p minus a subset of those momenta, so every massive row
has entries zero or one. Each photon row is a unit vector. In these coordinates
F/U lies between the largest of the L individual scales βⱼ²/Aⱼⱼ and their sum.
This is a two-sided bound on the positive parameter orthant at zero transfer.
It is independent of the ordering of the chords and also permits repeated rows.
-/

@[expose] public section

open Matrix MvPolynomial QED.DimReg

namespace QED.OpenPilot

variable {L N : ℕ}

structure OpenRouting (g : OnShellGraph N L) : Prop where
  spans : ∀ j, ∃ i, g.v i = Pi.single j 1
  electron : ∀ i, g.massive i = true → ∀ j, g.v i j = 0 ∨ g.v i j = 1
  photon : ∀ i, g.massive i = false → ∃ j, g.v i = Pi.single j 1

noncomputable def rowCap (massive : Bool) (v : ℤ) (t : ℝ) :=
  let r : ℝ := if massive then v else 0
  r * gain t - ((v:ℝ)^2-r)*t^2

theorem row_bound (y : Fin L → ℝ) (m : Bool) (v : Fin L → ℤ)
    (hE : m = true → ∀ j, v j = 0 ∨ v j = 1)
    (hP : m = false → ∃ j, v = Pi.single j 1) :
    (if m then 2 * (∑ j, (v j:ℝ) * y j) else 0) - (∑ j, (v j:ℝ) * y j)^2 ≤
      ∑ j, rowCap m (v j) (y j) := by
  cases m with
  | false =>
    obtain ⟨j,rfl⟩ := hP rfl
    have he : ∑ i, (((Pi.single j 1 : Fin L → ℤ) i):ℝ) * y i = y j := by simp [Pi.single_apply]
    rw [he,Finset.sum_eq_single j]
    · simp [rowCap]
    · intro k _ hk
      simp [rowCap,hk]
    · simp
  | true =>
    refine (gain_lower _).trans ((gain_sum Finset.univ (fun j => (v j:ℝ) * y j)).trans_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hE rfl j with h|h
    · simp [rowCap,h,gain]
    · simp [rowCap,h]

variable (g : OnShellGraph N L)

theorem score_rows (x : Fin N → ℝ) (y : Fin L → ℝ) :
    score (g.evalA x) (g.evalβ x) y =
      ∑ i, x i * ((if g.massive i then 2 * (∑ j, (g.v i j:ℝ) * y j) else 0) -
        (∑ j, (g.v i j:ℝ) * y j)^2) := by
  simp only [score, g.dotProduct_evalA_mulVec, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [dotProduct,OnShellGraph.evalβ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : g.massive i
  · simp
  · simp only [ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem rowCap_sum (x : Fin N → ℝ) (y : Fin L → ℝ) :
    (∑ i, x i * ∑ j, rowCap (g.massive i) (g.v i j) (y j)) =
    ∑ j, (g.evalβ x j * gain (y j) - (g.evalA x j j - g.evalβ x j) * (y j)^2) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [OnShellGraph.evalβ,OnShellGraph.evalA, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : g.massive i <;> simp [rowCap] <;> ring

theorem diag_beta (hr : OpenRouting g) {x : Fin N → ℝ} (hx : x ∈ posOrthant N)
    (j : Fin L) : g.evalβ x j ≤ g.evalA x j j := by
  rw [mem_posOrthant] at hx
  refine Finset.sum_le_sum fun i _ => ?_
  cases h : g.massive i with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact mul_nonneg (hx i).le (mul_self_nonneg _)
  | true =>
    rcases hr.electron i h j with h1|h1 <;> simp [h1]

/-- The scale for photon j is the square of the sum of massive parameters
carrying j, divided by that sum plus the associated photon parameters. -/
noncomputable def scale (x : Fin N → ℝ) (j : Fin L) :=
  (g.evalβ x j)^2 / g.evalA x j j

theorem score_upper (hr : OpenRouting g) {x : Fin N → ℝ} (hx : x ∈ posOrthant N)
    (y : Fin L → ℝ) :
    score (g.evalA x) (g.evalβ x) y ≤ ∑ j, scale g x j := by
  have hp := g.posDef_evalA hr.spans hx
  have hxp := (mem_posOrthant (N := N)).mp hx
  rw [score_rows]
  refine le_trans ?_ (le_trans (rowCap_sum g x y).le ?_)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (row_bound y _ _ (hr.electron i) (hr.photon i)) (hxp i).le
  · exact Finset.sum_le_sum fun j _ => gain_cap (diag_beta g hr hx j) hp.diag_pos (y j)

/-- One-factor estimates in the project's own on-shell Symanzik convention. -/
theorem sandwich (hr : OpenRouting g) {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    (∀ j, scale g x j ≤ eval x g.symF / eval x g.symU) ∧
      eval x g.symF / eval x g.symU ≤ ∑ j, scale g x j := by
  have hp := g.posDef_evalA hr.spans hx
  rw [ratio_formula g hr.spans hx]
  refine ⟨coordinate hp _, ?_⟩
  rw [← attained hp]
  exact score_upper g hr hx _

theorem sum_comparison (hr : OpenRouting g) {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    (∑ j, scale g x j) ≤ L * (eval x g.symF / eval x g.symU) ∧
      eval x g.symF / eval x g.symU ≤ ∑ j, scale g x j := by
  obtain ⟨h,h'⟩ := sandwich g hr hx
  exact ⟨by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j), h'⟩

end QED.OpenPilot

end
