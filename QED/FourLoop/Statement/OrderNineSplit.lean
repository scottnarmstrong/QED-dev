/-
Released under Apache 2.0.
The selected-part argument follows QED/TotalProof/SplitPartition.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.SetOne.TripleDomain
public import QED.FourLoop.Statement.OrderNineAssembly
public import QED.FourLoop.Roster.CycleRevValue

/-!
# Removing the certified class from the physical target

The complement is a family of contractions, selected before integration.
Cycles with an odd number of photon attachments cancel separately, with no
restriction on the grading.
-/

@[expose] public section

open Complex Filter QED.WickModel QED.ChainProof.Enum QED.ChainPilot QED.CyclePilot
open QFT

namespace QED.OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

theorem pairCount (u w : Wick.FermionVertex κ) (hu : κ u.1 = .gauge)
    (hw : κ w.1 = .gauge) (ne : u ≠ w) (a : C.1.1 (.inr u) = .inr w)
    (b : C.1.1 (.inr w) = .inr u) : cyclePhotons C u = 2 := by
  classical
  have hc : (Finset.univ.filter fun t : Wick.FermionVertex κ =>
      C.1.1.SameCycle (.inr u) (.inr t)) = {u,w} := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
      have eh : ∀ j : ℕ, (C.1.1 ^ j) (.inr u) = .inr u ∨ (C.1.1 ^ j) (.inr u) = .inr w := by
        intro j
        induction j with
        | zero => exact .inl rfl
        | succ j ih =>
          rw [pow_succ',Equiv.Perm.mul_apply]
          rcases ih with h|h
          · exact .inr ((congrArg _ h).trans a)
          · exact .inl ((congrArg _ h).trans b)
      simpa only [hk,Sum.inr.injEq] using eh k
    · rintro (rfl|rfl)
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact a ▸ (Equiv.Perm.SameCycle.refl C.1.1 (.inr u)).apply_right
  unfold cyclePhotons
  calc
    _ = ∑ t ∈ ({u,w} : Finset (Wick.FermionVertex κ)), (κ t.1).photonSlots := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      convert hc using 1
      ext y
      simp only [Finset.mem_filter]
    _ = 2 := by rw [Finset.sum_pair ne,hu,hw]; rfl

theorem chain_even {n : ℕ} (h : VPChain.IsVPChain n C) : ¬ HasOddCycle C := by
  obtain ⟨W,g⟩ := (isVPChain_iff _ _).mp h
  rintro ⟨t,hn,ho⟩
  have ha : C.1.1.SameCycle (.inl 0) (.inr W.a) :=
    g.s0a ▸ (Equiv.Perm.SameCycle.refl C.1.1 (.inl 0)).apply_right
  have hb : C.1.1.SameCycle (.inl 0) (.inr W.b) := g.sab ▸ ha.apply_right
  have hc : C.1.1.SameCycle (.inl 0) (.inr W.c) := g.sbc ▸ hb.apply_right
  rcases g.exh t.1 with e|e|e|⟨i,e⟩
  · exact hn 0 ((Subtype.ext e : t = W.a) ▸ ha)
  · exact hn 0 ((Subtype.ext e : t = W.b) ▸ hb)
  · exact hn 0 ((Subtype.ext e : t = W.c) ▸ hc)
  rcases g.ins i with ⟨hd,hs,ne,u,w,hu,hw,a,b⟩|⟨hd,hs,_⟩
  · have gu : κ u.1 = .gauge := hu ▸ hd
    have gw : κ w.1 = .gauge := hw ▸ hs
    have hne : u ≠ w := fun ee => ne (hu.symm.trans ((congrArg Subtype.val ee).trans hw))
    have h2 : cyclePhotons C t = 2 := by
      rcases e with e|e
      · rw [show t = u from Subtype.ext (e.trans hu.symm)]
        exact pairCount u w gu gw hne a b
      · rw [show t = w from Subtype.ext (e.trans hw.symm)]
        exact pairCount w u gw gu hne.symm b a
    rw [h2] at ho
    obtain ⟨k,hk⟩ := ho
    omega
  · apply t.2
    rcases e with e|e
    · rw [e,hd]
    · rw [e,hs,hd]

abbrev Selection := ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
  Contraction 1 1 κ → Graded.Grading κ → Prop

theorem filtered (P : Params) (D : Ct) (p' p : Momentum) (ε : ℝ) (K : ℕ)
    (sel : Selection) (pred : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Prop) :
    Graded.familyVertex {P with ε} (flavors P) D sel K p' p =
      Graded.familyVertex {P with ε} (flavors P) D (fun C g => sel C g ∧ pred C) K p' p +
      Graded.familyVertex {P with ε} (flavors P) D (fun C g => sel C g ∧ ¬ pred C) K p' p := by
  classical
  funext μ
  ext i j
  simp only [Pi.add_apply,Graded.familyVertex,Matrix.add_apply,Matrix.of_apply,← mul_add]
  apply congrArg ((1/I) * ·)
  unfold Graded.selectedPart
  simp only [← mul_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.filter_filter,← Finset.filter_filter,Finset.sum_filter_add_sum_filter_not]

def restSel : Selection := fun C _ => (IsOnePI C ∧ ¬ HasOddCycle C) ∧ ¬ VPChain.IsVPChain 3 C

noncomputable def rest : Amplitude := fun P D p' p ε =>
  Graded.familyVertex {P with ε} (flavors P) D restSel 9 p' p

theorem exact_split : total = triple + rest := by
  funext P D p' p ε
  unfold total
  rw [filtered _ _ _ _ _ _ _ (fun C => HasOddCycle C)]
  have hz : Graded.familyVertex {P with ε} (flavors P) D
      (fun C _ => IsOnePI C ∧ HasOddCycle C) 9 p' p = 0 :=
    funext fun μ => familyVertex_hasOddCycle_eq_zero _ _ _ _ _ _ μ
  rw [hz,zero_add,filtered _ _ _ _ _ _ _ (fun C => VPChain.IsVPChain 3 C)]
  have he : (fun {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
       (_ : Graded.Grading κ) => (IsOnePI C ∧ ¬ HasOddCycle C) ∧ VPChain.IsVPChain 3 C) =
      (fun {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
        (_ : Graded.Grading κ) => IsOnePI C ∧ VPChain.IsVPChain 3 C) := by
    funext N κ C _
    exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,chain_even h.2⟩,h.2⟩⟩
  rw [he]
  rfl

end QED.OrderNine
end
