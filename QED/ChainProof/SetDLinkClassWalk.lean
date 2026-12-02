/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDLinkReps
import QED.ChainProof.SetCLinkClassWalk

/-!
# Numbering the closed fermion cycle of set (d)

After the open line is identified, the closed cycle has exactly four positions.
The first return time numbers these positions starting from the external photon vertex.
-/

public section

namespace QED.ChainProof.SetDLink

open QED.WickModel QED.TwoLoop.Enumeration
open QED.ChainProof.SetCLink (exists_period)


variable {κ : Fin 7 → Wick.VertexKind} {C : Contraction 1 1 κ}

private theorem sigmaPow_sameCycle (n : ℕ) (x : Fin 1 ⊕ Wick.FermionVertex κ) :
    C.1.1.SameCycle x ((C.1.1 ^ n) x) :=
  ⟨(n : ℤ), by rw [zpow_natCast]⟩

private theorem loop_point (u : Wick.FermionVertex κ)
    (hsep : ¬ C.1.1.SameCycle (.inl 0) (.inr u)) (n : ℕ) :
    ∃ v : Wick.FermionVertex κ, (C.1.1 ^ n) (.inr u) = .inr v := by
  have hc := sigmaPow_sameCycle (C := C) n (.inr u)
  cases he : (C.1.1 ^ n) (.inr u) with
  | inl i =>
    rw [he, Subsingleton.elim i 0] at hc
    exact (hsep hc.symm).elim
  | inr v => exact ⟨v, rfl⟩

/-- A loop disjoint from the three open vertices and containing four distinct vertices
has first return time four. -/
theorem setD_cycle_numbering
    (openVertex : Fin 3 → Wick.FermionVertex κ) (ho : Function.Injective openVertex)
    (hopen : ∀ i, C.1.1.SameCycle (.inl 0) (.inr (openVertex i)))
    (u : Wick.FermionVertex κ) (hsep : ¬ C.1.1.SameCycle (.inl 0) (.inr u))
    (loopVertex : Fin 4 → Wick.FermionVertex κ) (hl : Function.Injective loopVertex)
    (hloop : ∀ i, C.1.1.SameCycle (.inr u) (.inr (loopVertex i))) :
    ∃ v : Fin 4 → Wick.FermionVertex κ, Function.Injective v ∧ v 0 = u ∧
      (∀ j, C.1.1.SameCycle (.inr u) (.inr (v j))) ∧
      ∀ j, C.1.1 (.inr (v j)) = .inr (v (j + 1)) := by
  classical
  obtain ⟨p, hp, hret, hinj, hcov⟩ := exists_period C.1.1 (.inr u)
  let v (i : ℕ) : Wick.FermionVertex κ := Classical.choose (loop_point u hsep i)
  have hv (i : ℕ) : (C.1.1 ^ i) (.inr u) = .inr (v i) :=
    Classical.choose_spec (loop_point u hsep i)
  have hvc (i : ℕ) : C.1.1.SameCycle (.inr u) (.inr (v i)) :=
    hv i ▸ sigmaPow_sameCycle (C := C) i (.inr u)
  let f : Fin 3 ⊕ Fin p → Fin 7 := Sum.elim (fun i => (openVertex i).1) (fun i => (v i).1)
  have hf : Function.Injective f := by
    intro x y he
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (ho (Subtype.ext he))
    · have hEq : openVertex i = v j := Subtype.ext he
      exact (hsep ((hopen i).trans (hEq ▸ (hvc j)).symm)).elim
    · have hEq : openVertex j = v i := Subtype.ext he.symm
      exact (hsep ((hopen j).trans (hEq ▸ (hvc i)).symm)).elim
    · exact congrArg Sum.inr (Fin.ext (hinj i j i.isLt j.isLt
        ((hv i).trans ((congrArg Sum.inr (Subtype.ext he)).trans (hv j).symm))))
  have hupper : 3 + p ≤ 7 := by simpa using Fintype.card_le_of_injective f hf
  let ix (i : Fin 4) := Classical.choose (hcov (.inr (loopVertex i)) (hloop i))
  have hix (i : Fin 4) : ix i < p ∧ (C.1.1 ^ ix i) (.inr u) = .inr (loopVertex i) :=
    Classical.choose_spec (hcov (.inr (loopVertex i)) (hloop i))
  let emb (i : Fin 4) : Fin p := ⟨ix i, (hix i).1⟩
  have hemb : Function.Injective emb := by
    intro i j he
    have e : ix i = ix j := congrArg Fin.val he
    apply hl
    apply Sum.inr.inj (α := Fin 1)
    rw [← (hix i).2, ← (hix j).2, e]
  have hlower : 4 ≤ p := by simpa using Fintype.card_le_of_injective emb hemb
  have hfour : p = 4 := by omega
  subst p
  refine ⟨fun i => v i, ?_, ?_, fun i => hvc i, ?_⟩
  · intro i j e
    exact Fin.ext (hinj i j i.isLt j.isLt
      ((hv i).trans ((congrArg Sum.inr e).trans (hv j).symm)))
  · apply Sum.inr.inj (α := Fin 1)
    simpa using (hv 0).symm
  · have hstep (i : ℕ) : C.1.1 (.inr (v i)) = .inr (v (i + 1)) := by
      rw [← hv i, ← hv (i + 1), pow_succ', Equiv.Perm.mul_apply]
    have hwrap : v 4 = v 0 := by
      apply Sum.inr.inj (α := Fin 1)
      exact (hv 4).symm.trans (hret.trans (by simpa using hv 0))
    intro j
    fin_cases j
    · exact hstep 0
    · exact hstep 1
    · exact hstep 2
    · exact (hstep 3).trans (congrArg Sum.inr hwrap)

end QED.ChainProof.SetDLink

end
