/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignIndex
public import QED.FourLoop.SetOne.MixOriginal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-row proof obligations and the assembler for the original energy-first integrals
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open QED.TwoLoop

def integrand (r : RepC N) (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4)
    (ℓ : Fin (loopCount r.rep) → Momentum) : ℂ :=
  (((2 * Real.pi) ^ (4 * loopCount r.rep) : ℝ) : ℂ)⁻¹ *
    Graded.regulatedAmplitude P (flavors P) D r.rep r.grad (fun _ => p) (fun _ => p'-p)
      (lineMomentum₂ r.rep (fun _ => p') (fun _ => p) (fun _ => p'-p) ℓ)
      (fun _ => a) (fun _ => b) (fun _ => μ)

abbrev Response := Params → Ct → Momentum → Momentum → Fin 4 → Fin 4 → Fin 4 → ℂ

def Regular (E : Entry N) : Prop :=
  ∀ {P : Params} {D : Ct}, Mixed.PositiveData P D →
    ∀ (p' p : Momentum) (μ a b : Fin 4),
    jointEnergyFirstIntegrable (loopCount E.row.rep) (integrand E.row P D p' p μ a b)

def Evaluation (E : Entry N) (f : Response) : Prop :=
  ∀ {P : Params} {D : Ct}, Mixed.PositiveData P D →
    ∀ (p' p : Momentum) (μ a b : Fin 4),
    Mixed.signed P D p' p μ a b E.row = f P D p' p μ a b

structure Bridge (E : Entry N) (f : Response) : Prop where
  regular : Regular E
  eval : Evaluation E f

abbrev Loops (E : Entry N) := Fin (loopCount E.row.rep)
abbrev BasisChange (E : Entry N) := Matrix (Loops E) (Loops E) ℤ

/-- Supply the shifted integrand with its two integrability proofs, and
evaluate its *signed* integral. The overall factor 1/i stays in the assembler. -/
theorem via_basis {E : Entry N} {f : Response}
    (M H : BasisChange E) (hM : M * H = 1) (shift : Momentum → Momentum → Loops E → Momentum)
    (F : Params → Ct → Momentum → Momentum → Fin 4 → Fin 4 → Fin 4 →
      (Loops E → Momentum) → ℂ)
    (hr : ∀ {P : Params} {D : Ct}, Mixed.PositiveData P D →
      ∀ p' p μ a b ℓ, integrand E.row P D p' p μ a b
        ((fun i => ∑ j, M i j • ℓ j) + shift p' p) = F P D p' p μ a b ℓ)
    (hi : ∀ {P : Params} {D : Ct}, Mixed.PositiveData P D →
      ∀ p' p μ a b, jointEnergyFirstIntegrable (loopCount E.row.rep) (F P D p' p μ a b))
    (hv : ∀ {P : Params} {D : Ct}, Mixed.PositiveData P D →
      ∀ p' p μ a b, (E.sign:ℂ) * jointEnergyFirstIntegral
        (loopCount E.row.rep) (F P D p' p μ a b) = f P D p' p μ a b) :
    Bridge E f := by
  constructor
  · intro P D hp p' p μ a b
    apply Mixed.undo M H hM (shift p' p)
    simp only [hr hp]
    exact hi hp _ _ _ _ _
  · intro P D hp p' p μ a b
    have hd : M.det * H.det = 1 := by rw [← Matrix.det_mul,hM,Matrix.det_one]
    have hu : IsUnit M.det := ⟨⟨_,H.det,hd,(mul_comm ..).trans hd⟩,rfl⟩
    change (fermionSign E.row.rep:ℂ) * jointEnergyFirstIntegral _
      (integrand E.row P D p' p μ a b) = _
    rw [E.actual,← JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add _
      (integrand E.row P D p' p μ a b) M hu (shift p' p)]
    simp only [hr hp,hv hp]

variable (T : Roster) {P : Params} {D : Ct} {g : Graded.Grading κ}

theorem all_regular (h : ∀ n, ∀ E ∈ T.rows n, Regular E) (hp : Mixed.PositiveData P D)
    (hc : selects T C g) {pOut pIn kIn : Fin 1 → Momentum} (hmom : pOut 0 = pIn 0 + kIn 0)
    (αOut βIn μ : Fin 1 → Fin 4) :
    jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        Graded.regulatedAmplitude P (flavors P) D C g pIn kIn
          (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ := by
  obtain ⟨E,he,π,hκ,rfl,rfl⟩ := hc
  refine jointEnergyFirstIntegrable_relabelK_graded (flavors P) P D π hκ E.irreducible E.row.grad
    (by simpa using hmom) _ _ _ ?_
  have hh := h _ E he hp (pOut 0) (pIn 0) (μ 0) (αOut 0) (βIn 0)
  have hk : pOut 0 - pIn 0 = kIn 0 := by rw [hmom];abel
  have u {T : Type} (v : Fin 1 → T) : (fun _ : Fin 1 => v 0) = v := by
    funext i
    rw [Subsingleton.elim i 0]
  unfold integrand at hh
  simp only [hk,u] at hh
  exact hh

theorem assembled {j : Job} (hj : j ≠ .unassigned) (hv : j ≠ .V)
    (f : ∀ n, Entry n → Response)
    (h : ∀ n, ∀ E ∈ (only T j).rows n, Bridge E (f n E))
    (hp : Mixed.PositiveData P D) (p' p : Momentum) (μ a b : Fin 4) :
    raw (lookup T) j P D p' p P.ε μ a b =
    (1 / I) * ∑ n ∈ Finset.range 10, (((only T j).rows n).map fun E => f n E P D p' p μ a b).sum := by
  rw [by_rows T hj hv,signed,Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro E he
  rw [← (h n E he).eval hp,Mixed.signed,E.actual]


end Campaign

end
end QED.OrderNine
end
