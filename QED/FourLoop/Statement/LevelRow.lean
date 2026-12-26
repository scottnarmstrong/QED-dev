/-
Adapted from QED-dev, GradedProof by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.GradedProof.Homogeneity
public import QED.GradedProof.GEx2Solve
public import QED.ChainProof.SetANestedAtValUniq

/-!
# A top-grade counterterm insertion

The variation of a contribution of order 2n or 2n+1 in its top counterterm
is supported on the same few rows at every n ≥ 2. We compare these rows with
their level-one counterparts, including the coupling factors. No loop
integral is evaluated here.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
namespace QED.Numerical.Level
noncomputable section

variable {F : Type} {N : ℕ} {κ : Fin N → Wick.VertexKind}

abbrev Agree := @ChainProof.SetANestedAt.AgreeBelow F

/-- Only its levels zero and one are used. -/
def shift (e : ℝ) (D : Counterterms F) (k : ℕ) : Counterterms F where
  d₁ f r := if r = 1 then e^(2*k) * D.d₁ f (k+1) else 0
  d₂ f r := if r = 1 then e^(2*k) * D.d₂ f (k+1) else 0
  dm f r := if r = 1 then e^(2*k) * D.dm f (k+1) else 0
  d₃ r := if r = 1 then e^(2*k) * D.d₃ (k+1) else 0

theorem agree_shift (e : ℝ) (D E : Counterterms F) (k : ℕ) :
    Agree (shift e D k) (shift e E k) 1 :=
  ⟨fun _ _ h => by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]; exact ⟨rfl,rfl,rfl⟩,
   fun _ h => by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]; rfl⟩

def Active (κ : Fin N → Wick.VertexKind) (j : ℕ) : Prop :=
  Nonempty (CtVertex κ) ∧ (∑ t, (κ t).order) = 2+j

theorem at_most_one (h : (∑ t, (κ t).order) ≤ 3) : Subsingleton (CtVertex κ) := by
  classical
  constructor
  intro t u
  by_contra hn
  have hne : t.1 ≠ u.1 := fun h => hn (Subtype.ext h)
  have hk := Finset.sum_le_sum_of_subset (f := fun t => (κ t).order)
    (Finset.subset_univ ({t.1,u.1} : Finset (Fin N)))
  rw [Finset.sum_pair hne] at hk
  have ht := two_le_order_of_ne_gauge t.2
  have hu := two_le_order_of_ne_gauge u.2
  omega

theorem one_sum (h : (∑ t, (κ t).order) ≤ 3) (t : CtVertex κ) (g : Grading κ) :
    gradedOrder κ g = (∑ s, (κ s).order) + 2 * g t := by
  let _ := at_most_one h
  unfold gradedOrder
  rw [Finset.sum_eq_single t]
  · intro u _ hn
    exact (hn (Subsingleton.elim u t)).elim
  · simp

theorem top {g : Grading κ} {k j : ℕ} (hj : j ≤ 1)
    (ho : gradedOrder κ g = 2*(k+1)+j) (t : CtVertex κ) (ht : k ≤ g t) :
    Active κ j ∧ g = fun _ => k := by
  have h₁ := two_mul_add_two_le g t
  have h₂ := Finset.single_le_sum (f := fun s : CtVertex κ => 2 * g s)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have hb : (∑ t, (κ t).order) ≤ 3 := by unfold gradedOrder at ho; omega
  have he := one_sum hb t g
  let _ := at_most_one hb
  refine ⟨⟨⟨t⟩,by omega⟩,?_⟩
  funext u
  rw [Subsingleton.elim u t]
  omega

section
open scoped Classical
variable [Fintype F] [DecidableEq F] {nf nA : ℕ}
variable (P : Params) (Φ : Lepton.Flavors F) (D E : Counterterms F) (C : Contraction nf nA κ)
variable (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4)

theorem row_congr (g g' : Grading κ)
    (h : ∀ f (t : CtVertex κ),
      P.e^(2*(g t+1))*D.d₁ f (g t) = P.e^(2*(g' t+1))*E.d₁ f (g' t) ∧
      P.e^(2*(g t+1))*D.d₂ f (g t) = P.e^(2*(g' t+1))*E.d₂ f (g' t) ∧
      P.e^(2*(g t+1))*D.dm f (g t) = P.e^(2*(g' t+1))*E.dm f (g' t) ∧
      P.e^(2*(g t+1))*D.d₃ (g t) = P.e^(2*(g' t+1))*E.d₃ (g' t)) :
    contractionValue P Φ D C g pOut pIn kIn αOut βIn μ =
    contractionValue P Φ E C g' pOut pIn kIn αOut βIn μ := by
  have ha : ∀ φ k, contractionAmplitude P Φ D C φ g pIn kIn k αOut βIn μ =
       contractionAmplitude P Φ E C φ g' pIn kIn k αOut βIn μ := by
    intro φ k
    unfold contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases hg : κ t = .gauge
    · exact vertexFactor_of_gauge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t hg
    · simp only [hg, ↓reduceDIte]
      let u : CtVertex κ := ⟨t,hg⟩
      rw [(h _ u).1,(h _ u).2.1,(h _ u).2.2.1,(h Φ.openLine u).2.2.2]
  have hr : ∀ k, regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      regulatedAmplitude P Φ E C g' pIn kIn k αOut βIn μ := fun k =>
    Finset.sum_congr rfl fun φ _ => by rw [ha]
  unfold contractionValue
  simp only [hr]

theorem row_shift (k : ℕ) :
    contractionValue P Φ D C (fun _ => k+1) pOut pIn kIn αOut βIn μ =
    contractionValue P Φ (shift P.e D k) C (fun _ => 1) pOut pIn kIn αOut βIn μ := by
  apply row_congr
  intro f t
  have h : 2*(k+1+1) = 4+2*k := by omega
  simp [shift,h,pow_add,mul_assoc]

theorem row_low {k : ℕ} (h : Agree D E k) (g : Grading κ) (hl : ∀ t, g t < k) :
    contractionValue P Φ D C g pOut pIn kIn αOut βIn μ =
    contractionValue P Φ E C g pOut pIn kIn αOut βIn μ := by
  apply row_congr
  intro f t
  obtain ⟨a,b,c⟩ := h.1 f _ (hl t)
  rw [a,b,c,h.2 _ (hl t)]
  exact ⟨rfl,rfl,rfl,rfl⟩

end

end
end QED.Numerical.Level
end
