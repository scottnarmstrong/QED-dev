/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedSum

/-!
# Correct sign and normalization before either stage of integration
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real
open Mixed (realize localVertex ctTerm node siteTerm spinTerm light internalTerm pieceTerm norm inner)
open QED.TwoLoop QED.ChainProof.SetANest
open Mixed (weight)

noncomputable def raw (P : Params) (D : Ct) (H : Host) (p' p : Momentum) (t : Ends)
    (ℓ : Fin H.l → Momentum) :=
  ∑ d, norm H.s * onHost P D H p' p ℓ t d *
    ∏ i, I * inner P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i)

theorem by_flavor (G : (i : Fin H.r) → Colors (H.A i) → ℂ) :
    (∑ x : Paint H, ∏ i, G i (colors x i)) = ∏ i, ∑ f, G i f := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry (fun (i : Fin H.r) (_ : Fin (H.A i).n) => Fields))
    _ _ (fun _ => rfl)

theorem remove_I (P : Params) (D : Ct) (A : Piece) (k : Momentum) (q : Fin A.d → Momentum)
    (a : Duo) :
    I * inner P D A k q a =
      (-1:ℂ)^A.n * norm A.d * ∑ f, weight P f * ∑ s, pieceTerm P D A k q a f s := by
  unfold Mixed.inner
  field_simp

namespace Valid
variable (h : Valid X gr)
include h

theorem signs : (fermionSign C : ℂ) = ∏ i, (-1:ℂ)^(H.A i).n := by
  rw [h.sign]
  push_cast
  rfl

theorem normalization : Mixed.norm H.l = Mixed.norm H.s * ∏ i, Mixed.norm (H.A i).d := by
  rw [h.count]
  unfold Mixed.norm
  push_cast
  rw [mul_add,pow_add,Finset.mul_sum,mul_inv,← Finset.prod_pow_eq_pow_sum,Finset.prod_inv_distrib]

theorem integrand (hw : Wired H) (P : Params) (D : Ct) (p' p : Momentum)
    (t : Ends) (ℓ : Fin H.l → Momentum) :
    (fermionSign C : ℂ) *
        routedIntegrand P (flavors P) D C gr H.l (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ)
          (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      raw P D H p' p t ℓ := by
  classical
  rw [routedIntegrand,Graded.regulatedAmplitude,h.sum_flav,h.signs]
  change _ * (Mixed.norm H.l * _) = _
  simp only [h.normalization,h.amplitude P D _ p' p ℓ t hw,h.weights,raw,remove_I]
  conv_lhs => arg 2;arg 2;arg 2;ext;rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let F := fun (i : Fin H.r) (f : Colors (H.A i)) =>
    weight P f * ∑ w, pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i) f w
  have e : (∑ x : Paint H, (∏ i, weight P (colors x i)) *
      (onHost P D H p' p ℓ t d * ∏ i, ∑ w, pieceTerm P D (H.A i) (feed H p' p ℓ i)
        (pickLoop H ℓ i) (d.2 i) (colors x i) w)) =
      onHost P D H p' p ℓ t d * ∏ i, ∑ f, F i f := by
    rw [← by_flavor,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (∏ i, F i (colors x i)) = _ from Finset.prod_mul_distrib]
    ring
  simp only [← show ∀ (x : Paint H) (i : Fin H.r), colors x i = fun j => x ⟨i,j⟩ from
    fun _ _ => rfl,e]
  simp only [F,Finset.prod_mul_distrib]
  ring

theorem value (hw : Wired H) (ha : Conserved X) (hi : Invertible X) (P : Params) (D : Ct)
    (p' p : Momentum) (t : Ends) :
    (fermionSign C : ℂ) *
      Graded.contractionValue P (flavors P) D C gr (fun _ => p') (fun _ => p) (fun _ => p'-p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      jointEnergyFirstIntegral H.l (raw P D H p' p t) := by
  rw [contractionValue_eq_of_routing P _ _ C gr h.loops (h.mom p' p)
    (h.conserved ha p' p) (matrix X) hi.unit (offset X p' p) (h.map p' p), Spectral.Path.pull_const]
  exact congrArg (jointEnergyFirstIntegral _) (funext (h.integrand hw P D p' p t))
end Valid

end QED.ChainPilot.Marked
end
