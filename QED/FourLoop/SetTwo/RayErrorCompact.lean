/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.AxisCompactSum
public import QED.FourLoop.SetTwo.RayErrorLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A compact Lipschitz rate for independent photon cutoffs
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

/-- The IR and UV errors may be removed independently. The reciprocal diagonal
enters only as a way to identify the already defined limit. -/
theorem compact (w : Config P Φ rep m) {S : ℝ} (hS : 0 < S) :
    ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ ∀ a b : ℝ, 0 < a → a ≤ 1 → 1 ≤ b →
      ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
        ‖remainder Φ rep P.e a b x - remainder Φ rep P.e a b y‖ ≤
          (L*a^(1/4:ℝ) + H*(b⁻¹)^(1/2:ℝ))*|x-y| := by
  obtain ⟨L,H,hL,hH,hlo,hhi⟩ := Axis.ends w hS
  refine ⟨L,H,hL,hH,fun a b ha ha1 hb x hx y hy => ?_⟩
  have hb0 := one_pos.trans_le hb
  let D := fun l r => subQ Φ rep P.e l r x - subQ Φ rep P.e l r y
  have addD : ∀ u v z, 0 < u → 0 < v → 0 < z → D u z = D u v + D v z := by
    intro u v z hu hv hz
    simp only [D, diff]
    exact Axis.joinQ w hx.1 hy.1 hu hv hz
  have ht : Tendsto (fun t : ℝ => D t⁻¹ t - D a b) atTop
      (𝓝 (asmPolLim Φ rep P.e x - asmPolLim Φ rep P.e y - D a b)) :=
    ((diag w hx.1).sub (diag w hy.1)).sub_const _
  have heq : remainder Φ rep P.e a b x - remainder Φ rep P.e a b y =
      -(asmPolLim Φ rep P.e x - asmPolLim Φ rep P.e y - D a b) := by
    unfold remainder D
    ring
  rw [heq, norm_neg]
  refine le_of_tendsto ht.norm ?_
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop a⁻¹] with t hbt hat
  have ht0 := hb0.trans_le hbt
  have hi := inv_pos.mpr ht0
  have hi' : t⁻¹ ≤ a := (inv_le_comm₀ ht0 ha).2 hat
  have hsplit : D t⁻¹ t - D a b = D t⁻¹ a + D b t := by
    rw [addD _ a _ hi ha ht0, addD _ b _ ha hb0 ht0]
    ring
  change ‖D t⁻¹ t - D a b‖ ≤ _
  rw [hsplit, add_mul]
  simp only [D, diff]
  exact norm_add_le_of_le (hlo _ _ hi hi' ha1 x hx y hy) (hhi _ _ hb hbt x hx y hy)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
