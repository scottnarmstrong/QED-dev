/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixLights

/-!
# The pointwise equality before energy integration, with all signs and normalizations
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest
open Spectral.Path (op)

theorem norm_split (m n : ℕ) : norm (m+n+1) = norm 1 * norm m * norm n := by
  unfold norm
  rw [mul_add,mul_add,pow_add,pow_add]
  simp only [ofReal_mul]
  ring

theorem flavors_split (f : Colors A → ℂ) (g : Colors B → ℂ) (z : ℂ) :
    (∑ x : Paint A B, z * f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) =
    z * (∑ y, f y) * (∑ y, g y) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin A.n) (Fin B.n) Fields).symm.sum_comp,
    Fintype.sum_prod_type]
  conv_rhs => lhs;rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum];rfl

theorem amplitudes_mul (na nb v m n w y q r u z : ℂ) :
    na * nb * (v * m * n * (w * y * (q * r * u * z))) =
    v * q * (I^2*r) * (na * (1/I) * m) * (nb * (1/I) * n) *
      (w * u) * (y * z) := by
  field_simp

namespace Valid
variable (h : Valid X gr)
include h

theorem signs : (fermionSign C : ℂ) = (-1:ℂ)^A.n * (-1:ℂ)^B.n := by
  rw [h.sign]
  push_cast
  rfl

theorem integrand (P : Params) (D : Ct) (p' p : Momentum)
    (t : Ends) (ℓ : Fin (L A B) → Momentum) :
    (fermionSign C : ℂ) *
        routedIntegrand P (flavors P) D C gr (L A B) (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ)
          (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      raw P D A B p' p t ℓ := by
  classical
  rw [routedIntegrand,Graded.regulatedAmplitude,h.sum_flav,h.signs]
  have he : ((((2*π)^(4*L A B)):ℝ):ℂ)⁻¹ = norm 1 * norm A.d * norm B.d :=
    norm_split A.d B.d
  simp only [h.amplitude,h.weights,he,raw]
  rw [Finset.mul_sum,Finset.mul_sum]
  conv_lhs => arg 2; ext; rw [Finset.mul_sum,Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let a : Colors A → ℂ := fun f =>
    weight P f * ∑ s, pieceTerm P D A (ℓ 0) (qa ℓ) d.2.1 f s
  let b : Colors B → ℂ := fun f =>
    weight P f * ∑ s, pieceTerm P D B (ℓ 0) (qb ℓ) d.2.2 f s
  let z := outer P p' p (ℓ 0) t d * ((-1:ℂ)^A.n * (1/I) * norm A.d) *
    ((-1:ℂ)^B.n * (1/I) * norm B.d)
  trans z * (∑ f, a f) * (∑ f, b f)
  · rw [← flavors_split]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold a b z outer
    exact amplitudes_mul ..
  · unfold inner z a b
    ring

theorem value (ha : Aligned X) (hi : Invertible X) (P : Params) (D : Ct)
    (p' p : Momentum) (t : Ends) :
    (fermionSign C : ℂ) *
      Graded.contractionValue P (flavors P) D C gr (fun _ => p') (fun _ => p) (fun _ => p'-p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      jointEnergyFirstIntegral (L A B) (raw P D A B p' p t) := by
  rw [contractionValue_eq_of_routing P _ _ C gr h.loops (h.mom p' p)
    (h.conserved ha p' p) (matrix X) hi.unit (offset X p' p) (h.map p' p), Spectral.Path.pull_const]
  exact congrArg (jointEnergyFirstIntegral _) (funext (h.integrand P D p' p t))
end Valid

end QED.ChainPilot.Mixed
end
