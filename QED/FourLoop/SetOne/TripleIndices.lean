/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TriplePath

/-!
# Reindexing the constrained field sums

Two external and four internal open-line spin indices, four indices per
bubble, one external photon index and eight internal photon indices.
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
abbrev Four := HCBB.Spin4
abbrev Quartet (n : ℕ) := Fin n → Four

def alpha (i : Index) (y : Four) (x : Quartet n) : Site n → Index
  | .inl k => ![y.1,y.2.2.1,i] k
  | .inr (k,false) => (x k).2.2.1
  | .inr (k,true) => (x k).1

def beta (j : Index) (y : Four) (x : Quartet n) : Site n → Index
  | .inl k => ![j,y.2.1,y.2.2.2] k
  | .inr (k,false) => (x k).2.1
  | .inr (k,true) => (x k).2.2.2

def lor (μ u v : Index) (a : Assign) : Port → Index
  | .inl k => ![u,μ,v] k
  | .inr (k,false) => (a k).1
  | .inr (k,true) => (a k).2

namespace Valid

variable (h : Valid X S)
include h

def A (i : Index) (y : Four) (x : Quartet n) := alpha i y x ∘ h.sites.symm
def B (j : Index) (y : Four) (x : Quartet n) := beta j y x ∘ h.sites.symm
def L (μ u v : Index) (a : Assign) := lor μ u v a ∘ h.ports.symm

theorem A_eval (i : Index) (y : Four) (x : Quartet n) (s : Site n) :
    h.A i y x (X.v s) = alpha i y x s := by rw [A,Function.comp_apply,h.pre_v]

theorem B_eval (j : Index) (y : Four) (x : Quartet n) (s : Site n) :
    h.B j y x (X.v s) = beta j y x s := by rw [B,Function.comp_apply,h.pre_v]

theorem L_eval (μ u v : Index) (a : Assign) (s : Port) :
    h.L μ u v a (X.a s) = lor μ u v a s := by rw [L,Function.comp_apply,h.pre_a]

def spinEquiv : (Index × Index × Four × Quartet n) ≃
    ((Wick.FermionVertex κ → Index) × (Wick.FermionVertex κ → Index)) where
  toFun t := (h.A t.1 t.2.2.1 t.2.2.2, h.B t.2.1 t.2.2.1 t.2.2.2)
  invFun t :=
    (t.1 (X.v (.inl 2)), t.2 (X.v (.inl 0)),
      (t.1 (X.v (.inl 0)), t.2 (X.v (.inl 1)),t.1 (X.v (.inl 1)),t.2 (X.v (.inl 2))),
      fun i => (t.1 (X.v (.inr (i,true))),t.2 (X.v (.inr (i,false))),
        t.1 (X.v (.inr (i,false))),t.2 (X.v (.inr (i,true)))))
  left_inv t := by
    simp only [h.A_eval,h.B_eval]
    rfl
  right_inv t := by
    refine Prod.ext ?_ ?_ <;> funext k <;> obtain ⟨s,rfl⟩ := h.fermions.2 k
    · simp only [h.A_eval]
      rcases s with j|⟨j,_|_⟩
      · fin_cases j <;> rfl
      · rfl
      · rfl
    · simp only [h.B_eval]
      rcases s with j|⟨j,_|_⟩
      · fin_cases j <;> rfl
      · rfl
      · rfl

def lorEquiv : (Index × Index × Index × Assign) ≃ (Wick.PhotonSlot κ → Index) where
  toFun t := h.L t.1 t.2.1 t.2.2.1 t.2.2.2
  invFun l := (l (X.a (.inl 1)),l (X.a (.inl 0)),l (X.a (.inl 2)),
    fun i => (l (X.a (.inr (i,false))),l (X.a (.inr (i,true)))))
  left_inv t := by
    simp only [h.L_eval]
    rfl
  right_inv l := by
    funext p
    obtain ⟨s,rfl⟩ := h.slots.2 p
    simp only [h.L_eval]
    rcases s with j|⟨j,_|_⟩
    · fin_cases j <;> rfl
    · rfl
    · rfl

theorem spins [Fintype (Wick.FermionVertex κ → Index)] (F :
    (Wick.FermionVertex κ → Index) → (Wick.FermionVertex κ → Index) → ℂ) :
    (∑ a, ∑ b, F a b) = ∑ i, ∑ j, ∑ y, ∑ x, F (h.A i y x) (h.B j y x) := by
  rw [← Fintype.sum_prod_type' F, ← h.spinEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem lors [Fintype (Wick.PhotonSlot κ → Index)] (F : (Wick.PhotonSlot κ → Index) → ℂ) :
    (∑ l, F l) = ∑ μ, ∑ u, ∑ v, ∑ a, F (h.L μ u v a) := by
  rw [← h.lorEquiv.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  rfl
end Valid

end Path

end
end QED.ChainPilot.Spectral
end
