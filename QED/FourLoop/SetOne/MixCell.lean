/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixTrace

/-!
# Separating the local flavor and spin sums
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

abbrev Mat := Matrix Id Id ℂ

noncomputable def factor (P : Params) (D : Ct) (f : Fields) : A.Rule → ℂ
  | .gauge _ => I * P.e
  | .current _ => I * ((P.e^2 * D.d₁ f 0 * P.e : ℝ) : ℂ)
  | .kinetic => -I

noncomputable def tensor (P : Params) (D : Ct) (f : Fields) (l : A.Photon → Id)
    (k : Momentum) : A.Rule → Mat
  | .gauge a | .current a => gamma (l a)
  | .kinetic => fermionCtMatrix (P.e^2 * D.d₂ f 0) (P.e^2 * D.dm f 0)
      ((flavors P).mass f) k

theorem node_factor (P : Params) (D : Ct) (f : Fields) (l : A.Photon → Id)
    (k : Momentum) (i j : Id) (r : A.Rule) :
    node P D f l k i j r = factor P D f r * tensor P D f l k r i j := by
  cases r <;> rfl

noncomputable def spins (P : Params) (D : Ct) (A : Piece) (k : Momentum)
    (q : Fin A.d → Momentum) (a : Duo) (f : Fields) :=
  ∑ r : Fin A.h → Duo, loopSum (fun i => factor P D f (A.rule i))
    (fun i => tensor P D f (indices a r) (A.electron k q i) (A.rule i))
    (fun i => electronPropagator ((flavors P).mass f) P.ε (A.electron k q i))
    (∏ i, light P (A.photon k q i) (r i).1 (r i).2)

theorem cell_eq (P : Params) (D : Ct) (k : Momentum) (q : Fin A.d → Momentum)
    (a : Duo) (f : Fields) (hc : A.c = 0) :
    (∑ s, pieceTerm P D A k q a (fun _ => f) s) = spins P D A k q a f := by
  rw [Fintype.sum_prod_type]
  have hc' : (∏ _i : Fin A.c, ctTerm P D A.grade k a) = 1 := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hc,pow_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [pieceTerm, siteTerm,hc',node_factor]
  rfl

theorem sum_flavor {m : ℕ} (P : Params) (F : (Fin m → Fields) → ℂ) (h : m = 1) :
    (∑ x, (∏ i, ((flavors P).coeff (x i):ℂ)) * F x) =
      ∑ f, ((flavors P).coeff f:ℂ) * F (fun _ => f) := by
  subst m
  rw [sum_pi_one]
  simp only [Fin.prod_univ_one]

theorem inner_eq (P : Params) (D : Ct) (k : Momentum) (q : Fin A.d → Momentum)
    (a : Duo) (hn : A.n = 1) (hc : A.c = 0) :
    inner P D A k q a = -1 * (1/I) * norm A.d *
      ∑ f, ((flavors P).coeff f:ℂ) * spins P D A k q a f := by
  unfold inner weight
  rw [show (-1:ℂ)^A.n = -1 by rw [hn,pow_one],sum_flavor P _ hn]
  simp only [cell_eq P D k q a _ hc]

theorem tree_eq (P : Params) (D : Ct) (g : ℕ) (j : Fin 2)
    (k : Momentum) (q : Fin 0 → Momentum) (a : Duo) :
    inner P D (.tree g j) k q a = (1/I) * ctTerm P D g k a := by
  simp only [inner, weight, Fintype.sum_prod_type,Piece.n,Piece.d,Piece.h,Piece.r,Piece.c,
    Piece.grade, pieceTerm,siteTerm,spinTerm,internalTerm,sum_pi_null,Fin.prod_univ_zero,
    Fin.prod_univ_one, norm, Nat.add_zero, mul_zero, pow_zero, ofReal_one, inv_one,
    mul_one,one_mul]

end QED.ChainPilot.Mixed
end
