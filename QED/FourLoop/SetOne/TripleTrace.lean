/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleFactors

/-!
# Dirac traces, the open spinor and the external-index constraints
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Spectral
noncomputable section

open QED.ChainPilot.Words QED.ChainProof.Enum QED.TwoLoop.Routing QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration

namespace Path

variable {N n d : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape n d}

variable {X : Data C n d}
def op (P : Params) (p' p k : Vec) (μ i j u v : Index) :=
  (I*P.e)^3*(1/I)^2 * spinor P p' p k μ i j u v

def closedLoop (P : Params) (k q : Vec) (a : Pair) (f : Fin 3) :=
  (I*P.e)^2*(1/I)^2 * Matrix.trace (electronPropagator (P.mass f) P.ε (q+k) * gamma a.1 *
    electronPropagator (P.mass f) P.ε q * gamma a.2)

theorem op_sum (P : Params) (p' p k : Vec) (μ i j u v : Index) :
    (∑ y, Vopen P.e μ u v i j y * Fopen P p' p k y) = op P p' p k μ i j u v := by
  rw [op,spinor,HCBB.chain_eq_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold Vopen Fopen
  ring

theorem loop_sum (P : Params) (k q : Vec) (a : Pair) (f : Fin 3) :
    (∑ x, Vloop P.e a x * Floop P k q f x) = closedLoop P k q a f := by
  rw [closedLoop,← TwoLoop.NestedVP.trace_rotate,HCBB.trace_eq_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Vloop Floop
  ring

theorem factor_sum (P : Params) (p' p : Vec) (ℓ : Fin (n+1) → Vec)
    (μ i j u v : Index) (a : Assign) (f : Fin n → Fin 3) (c : ℂ) :
    (∑ y, ∑ x : Quartet n,
      Vopen P.e μ u v i j y * (∏ r, Vloop P.e (a (S.bubble r)) (x r)) * counter P (a ∘ S.ct) (ℓ 0) *
      (Fopen P p' p (ℓ 0) y * ∏ r, Floop P (ℓ 0) (ℓ r.succ) (f r) (x r)) * c) =
      op P p' p (ℓ 0) μ i j u v * c * counter P (a ∘ S.ct) (ℓ 0) *
        ∏ r, closedLoop P (ℓ 0) (ℓ r.succ) (a (S.bubble r)) (f r) := by
  simp only [← op_sum,← loop_sum,Fintype.prod_sum]
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

namespace Valid
variable (h : Valid X S)
include h

theorem external_fields (α β : Wick.FermionVertex κ → Index) (l : Wick.PhotonSlot κ → Index)
    (i j μ : Index) :
    ((∀ i' t, C.1.1 (.inl i') = .inr t → α t = i) ∧
        (∀ t i', C.1.1 (.inr t) = .inl i' → β t = j) ∧
        (∀ j' a, C.1.2 (.inl j') = .inr a → l a = μ)) ↔
      (l (X.a (.inl 1)) = μ ∧ α (X.v (.inl 2)) = i ∧ β (X.v (.inl 0)) = j) := by
  simp only [Fin.forall_fin_one,h.output,h.probe,h.input_iff,Sum.inr.injEq,forall_eq,forall_eq']
  tauto

omit h in
theorem select (a b c i j k : Index) [Decidable (a = i ∧ b = j ∧ c = k)] (z : ℂ) :
    (if a = i ∧ b = j ∧ c = k then (1:ℂ) else 0) * z =
      if a = i then (if b = j then (if c = k then z else 0) else 0) else 0 := by
  by_cases h1 : a = i <;> by_cases h2 : b = j <;> by_cases h3 : c = k <;> simp [h1,h2,h3]

open scoped Classical in
theorem constrain (μ i j : Index)
    (F : (Wick.FermionVertex κ → Index) → (Wick.FermionVertex κ → Index) →
      (Wick.PhotonSlot κ → Index) → ℂ) :
    (∑ α, ∑ β, ∑ l, (if (∀ i' t, C.1.1 (.inl i') = .inr t → α t = i) ∧
        (∀ t i', C.1.1 (.inr t) = .inl i' → β t = j) ∧
        (∀ j' a, C.1.2 (.inl j') = .inr a → l a = μ) then (1:ℂ) else 0) * F α β l) =
      ∑ u, ∑ v, ∑ a, ∑ y, ∑ x, F (h.A i y x) (h.B j y x) (h.L μ u v a) := by
  rw [show (∑ α : Wick.FermionVertex κ → Index, ∑ β : Wick.FermionVertex κ → Index,
      ∑ l : Wick.PhotonSlot κ → Index, _) = ∑ l, ∑ α, ∑ β, _ from
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm]
  rw [h.lors]
  have ea (i y x) : h.A i y x (X.v (.inl 2)) = i := (h.A_eval i y x _).trans rfl
  have eb (j y x) : h.B j y x (X.v (.inl 0)) = j := (h.B_eval j y x _).trans rfl
  have el (μ u v a) : h.L μ u v a (X.a (.inl 1)) = μ := (h.L_eval μ u v a _).trans rfl
  simp only [h.spins]
  simp only [h.external_fields,ea,eb,el,select,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
end Valid

end Path

end
end QED.ChainPilot.Spectral
end
