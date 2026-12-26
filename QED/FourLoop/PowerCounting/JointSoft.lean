/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointMirror
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# At fixed regulators covariance reduces the Pauli projection to the rest derivative
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
variable {r : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
variable {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}
variable {g : Grading κ} {θ : Shift (n C)}
variable {k : ℕ} {u' v : Data r → Vec}
open Network
open QED.GradedProof.X1D (pairY)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof QED.ChainProof.SetEFixed QED.ChainProof.SetECtSmooth
open QED.TwoLoop.LimitCovariance QED.Dirac QED.ChainProof.SetECtNumLink
open Matrix

theorem link (hp : Regulated P) (hd : OrderNine.lower P D) :
    LinkDiff P.m (total0 P D) := by
  intro μ i j
  let W : Vec × Vec → Data 2 := fun x => pairY x.1 x.2
  let x := (restMomentum P.m,restMomentum P.m)
  have hw : DifferentiableAt ℝ W x := by
    apply differentiableAt_pi.mpr
    intro s
    fin_cases s
    · exact differentiableAt_fst
    · exact differentiableAt_snd
  exact (pair hp hd (fun C _ => IsOnePI C) le_rfl (fun _ _ _ h => h)
    (x:=W x) (at_rest hp) μ i j).comp x hw

theorem pauli (hp : Regulated P) (hd : OrderNine.lower P D) (h : Transforms P D) :
    Tendsto (CovFamily.pauliAtCanonical (OrderNine.limit P D) P.e P.m) (𝓝[>] 0)
      (𝓝 ((P.e:ℂ)⁻¹ * linkProj P.m (total0 P D))) :=
  tendsto_pauliAtCanonical_linkProj ((covariance hp hd).mpr h) (link hp hd)
    (.of_forall fun _ hs => Network.on_shell hp hd hs)

def normalization (P : Params) : ℂ := 256 * (Real.pi:ℂ)^8 / (P.e:ℂ)^8

def soft (P : Params) (D : Ct) :=
  normalization P * ((P.e:ℂ)⁻¹ * linkProj P.m (total0 P D))

theorem close (hp : Regulated P) (hd : OrderNine.lower P D) (h : Transforms P D)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q > 0, ∀ p' p, OrderNine.shell P.m Q p' p → ∀ V, OrderNine.limit P D p' p V →
      (∃ F, QED.OneLoop.IsFormFactorPair P.e P.m p' p V F) ∧
      ∀ F, QED.OneLoop.IsFormFactorPair P.e P.m p' p V F →
        ‖observable P F - soft P D‖ < η := by
  have hc := (covariance hp hd).mpr h
  have hN : 0 < ‖normalization P‖ := by
    have he := hp.he
    unfold normalization
    simp only [norm_pos_iff]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr
      Real.pi_ne_zero))) (pow_ne_zero _ (ofReal_ne_zero.mpr he))
  obtain ⟨Q,hQ,hu⟩ := hc.uniform_of_tendsto P.e (pauli hp hd h) (η/‖normalization P‖)
    (div_pos hη hN)
  refine ⟨Q,hQ,fun p' p hs V hv => ?_⟩
  have ht : IsPairQ P.m p' p := ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1⟩
  refine ⟨(form_factors hp hd h ht hv).exists,fun F hF => ?_⟩
  have he : F.2 = QED.OneLoop.formFactorProj₂ P.e P.m p' p V := by
    rw [QED.OneLoop.eq_formFactorProj_of_isFormFactorPair hp.he hp.hm.ne' hs.1 hs.2.1
      hs.2.2.2.2.1 hF]
  have hh := hu p' p ht hs.2.2.2.2.2 V hv
  rw [show observable P F = normalization P * F.2 by rw [observable,normalization,div_mul_eq_mul_div],
    soft,← mul_sub,norm_mul,he,mul_comm]
  exact (lt_div_iff₀ hN).mp hh

end
end QED.PowerCounting.Joint
end
