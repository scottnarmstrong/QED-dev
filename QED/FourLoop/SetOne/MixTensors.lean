/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixMatch
public import QED.FourLoop.SetOne.MixJoint

/-!
# Recombining the six photon indices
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

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open Spectral (Tensor prop sandwich)
open Spectral.Path (op)
open Spectral (spinor)

theorem mul_coeff (e n a x y z b c : ℂ) :
    n * ((I*e)^3 * (1/I)^2*a) * (I^2 * ((1/I*x)*((1/I)*y)*((1/I)*z))) * b * c =
      ((I*e)^3*(1/I)^3*n) * (x * (b*y*c) * z * a) := by
  field_simp

noncomputable def entry (P : Params) (p' p k : Momentum) (t : Ends) (U : Tensor) :=
  vertexChain P.e t.2.2 (electronPropagator P.m P.ε (p'+k)) (electronPropagator P.m P.ε (p+k))
    U t.1 t.2.1

theorem combine_eq (P : Params) (p' p k : Momentum) (t : Ends) (U V : Tensor) :
    (∑ d : Keys, outer P p' p k t d * U d.2.1.1 d.2.1.2 * V d.2.2.1 d.2.2.2) =
    entry P p' p k t (combine (prop P P.ε k) U V) := by
  simp only [entry,vertexChain,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    combine,sandwich,Spectral.join,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  unfold outer links op Spectral.spinor
  rw [light_comm P k d v, sub_neg_eq_add,sub_neg_eq_add]
  exact mul_coeff ..

theorem entry_add (P : Params) (p' p k : Momentum) (t : Ends) (U V : Tensor) :
    entry P p' p k t (U+V) = entry P p' p k t U + entry P p' p k t V := by
  simp only [entry,vertexChain,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Pi.add_apply,
    add_mul,Finset.sum_add_distrib,mul_add]

theorem orders (x y : Piece → ℂ) (z : ℂ) :
    (∑ j : Label, z * x (left j) * y (right j)) =
      z * (∑ i, x (first i)) * (∑ j, y (second j)) +
      z * (∑ j, x (second j)) * (∑ i, y (first i)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp only [Fintype.sum_prod_type,left,right,Bool.false_eq_true,↓reduceIte,Finset.mul_sum,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

noncomputable def nested (P : Params) (D : Ct) (p' p : Momentum) (t : Ends)
    (j : Label) (d : Keys) (k : Momentum) :=
  outer P p' p k t d * input P D k (left j) d.2.1 * input P D k (right j) d.2.2

theorem sum_nested (h : Physical P) (hd : OrderNine.lower P D) (he : 0 < P.ε) (ht : P.ε ≤ 1)
    (p' p : Momentum) (t : Ends) (k : Momentum) :
    (∑ j, ∑ d, nested P D p' p t j d k) =
    Dispersion.integrand P (insertion P D) p' p P.ε k t.2.2 t.1 t.2.1 := by
  rw [Finset.sum_comm]
  change _ = entry P p' p k t (insertion P D P.ε k)
  simp only [nested,fun d : Keys => orders (fun A => input P D k A d.2.1)
    (fun A => input P D k A d.2.2) (outer P p' p k t d),
    first_sum h hd he ht, second_sum h hd he ht,Finset.sum_add_distrib,
    insertion,entry_add,← combine_eq]

end QED.ChainPilot.Mixed
end
