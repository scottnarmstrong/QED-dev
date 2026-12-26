/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenLine
import Mathlib.Tactic.FinCases

/-!
# Conservation in photon variables for any ordering of the chords
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

def mark (v x : Fin (n+1)) : ℤ := if x = v then 1 else 0
def tube (a b i : Fin (n+1)) : ℤ := if a ≤ i ∧ i < b then 1 else 0

theorem telescope (v a b : Fin (n+1)) (hab : a ≤ b) :
    (∑ i : Fin n, (mark v i.castSucc - mark v i.succ) * tube a b i.castSucc) =
    mark v a - mark v b := by
  let f := fun i : ℕ => if i = v.val then (1:ℤ) else 0
  have he (i : Fin (n+1)) : mark v i = f i.val := by simp [mark,f,Fin.val_inj]
  have hi : Finset.Ico a.val b.val ⊆ Finset.range n := fun i h => by
    rw [Finset.mem_Ico] at h
    rw [Finset.mem_range]
    omega
  have hj := Finset.sum_Ico_sub f (show a.val ≤ b.val from hab)
  rw [← Finset.inter_eq_right.mpr hi,← Finset.filter_mem_eq_inter,Finset.sum_filter] at hj
  rw [he,he,← neg_sub,← hj,← Finset.sum_neg_distrib,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [he,Fin.val_castSucc,Fin.val_succ,Finset.mem_Ico,tube,Fin.le_def,Fin.lt_def]
  split_ifs <;> simp

def row (d : Fin L ≃ PhotonLine C) : Line C → Fin L → ℤ
  | .inl f => fun c => tube (d c).1.1 (d c).head.1 f.1.1
  | .inr g => fun c => if d c = g then 1 else 0

theorem photon_row (d : Fin L ≃ PhotonLine C) (j i : Fin L) :
    row d (.inr (d j)) i = if i = j then 1 else 0 := by simp [row]

def external (h : Standard C) : Line C → Fin 2 → ℤ
  | .inl f => if f.1.1 < h.x0.1 then ![0,1] else ![1,0]
  | .inr _ => ![0,0]

namespace Standard

variable (h : Standard C)
include h

theorem inflow (u : Line C → ℤ) (v : Fin (n+1)) :
    inflowZ C u v =
      (∑ i : Fin n, (mark v i.castSucc - mark v i.succ) * u (.inl (h.strand i))) +
      ∑ g : PhotonLine C, (mark v g.head.1 - mark v g.1.1) * u (.inr g) := by
  rw [inflowZ,Fintype.sum_sum_type,← (Equiv.ofBijective _ h.bij).sum_comp]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.ofBijective_apply,Line.ends,h.head_at,h.tail_at,mark]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Line.ends,mark,sub_mul,ite_mul,one_mul,zero_mul]
    congr 2

theorem balance (d : Fin L ≃ PhotonLine C) (v : Fin (n+1)) (s : Fin L) :
    inflowZ C (fun f => row d f s) v = 0 := by
  rw [h.inflow]
  simp only [row,h.head_at,telescope _ _ _ (h.ordered (d s)).le,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  abel

theorem ext_marks (v : Fin (n+1)) :
    extZ C v = ![mark v (Fin.last n) - mark v h.x0.1, mark v h.x0.1 - mark v 0] := by
  have h₀ : (∃ t : Wick.FermionVertex κ, t.1 = v ∧ C.1.1 (.inr t) = .inl 0) ↔ Fin.last n = v :=
    ⟨fun ⟨t,e,g⟩ => ((h.end_in t).mp g).symm.trans e,
      fun p => ⟨⟨_,h.hk (Fin.last n)⟩,p,(h.end_in _).mpr rfl⟩⟩
  have h₁ : (∃ t : Wick.FermionVertex κ, t.1 = v ∧ C.1.1 (.inl 0) = .inr t) ↔ (0:Fin (n+1)) = v :=
    ⟨fun ⟨t,e,g⟩ => ((h.end_out t).mp g).symm.trans e,
      fun p => ⟨⟨_,h.hk 0⟩,p,(h.end_out _).mpr rfl⟩⟩
  have h₂ : (∃ a : Wick.PhotonSlot κ, a.1 = v ∧ C.1.2 (.inl 0) = .inr a) ↔ h.x0.1 = v :=
    ⟨fun ⟨a,e,g⟩ => (congrArg Sigma.fst (Sum.inr_injective (h.at_x0.symm.trans g))).trans e,
      fun p => ⟨_,p,h.at_x0⟩⟩
  simp only [extZ,h₀,h₁,h₂,mark]

theorem boundary (v : Fin (n+1)) (s : Fin 2) :
    inflowZ C (fun f => external h f s) v + extZ C v s = 0 := by
  have h₀ (i : Fin n) : external h (.inl (h.strand i)) 0 = tube h.x0.1 (Fin.last n) i.castSucc := by
    simp only [external,h.head_at,tube,Fin.castSucc_lt_last,and_true]
    split_ifs <;> simp_all only [Matrix.cons_val_zero] <;> omega
  have h₁ (i : Fin n) : external h (.inl (h.strand i)) 1 = tube 0 h.x0.1 i.castSucc := by
    simp only [external,h.head_at,tube,Fin.zero_le,true_and]
    split_ifs <;> rfl
  have hp (g : PhotonLine C) (j : Fin 2) : external h (.inr g) j = 0 := by fin_cases j <;> rfl
  rw [h.inflow,h.ext_marks]
  simp only [hp,mul_zero,Finset.sum_const_zero,add_zero]
  fin_cases s
  · change (∑ i, _ * external h _ 0) + (mark v (Fin.last n) - mark v h.x0.1) = 0
    simp only [h₀,telescope _ _ _ (Fin.le_last h.x0.1)]
    abel
  · change (∑ i, _ * external h _ 1) + (mark v h.x0.1 - mark v 0) = 0
    simp only [h₁,telescope _ _ _ (Fin.zero_le h.x0.1)]
    abel

def routing (d : Fin L ≃ PhotonLine C) : Rows C L where
  row := row d
  ext := external h
  count := h.n_photons.symm.trans ((Fintype.card_congr d).symm.trans (Fintype.card_fin _))
  balance := h.balance d
  boundary := h.boundary
  unit := fun j => ⟨.inr (d j),photon_row d j⟩

end Standard

end
end QED.OpenCatalogue.Routing
end
