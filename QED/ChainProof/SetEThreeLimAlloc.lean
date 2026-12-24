/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLim

/-!
# The allocation of the exponents for the five diagrams of a family

The five diagrams of a family have the same five electron segments; the insertion of the external
photon doubles one of them. `limAlloc_of_family`: one allocation for the five segments and the three
photons gives the allocation for every diagram of the family, because an exponent can be increased.
-/

@[expose] public section

open QED.ChainProof.SetALinkV QED.ThreeLoopE.SetETrace

namespace QED.ChainProof.SetEThree

/-- The basis criterion is monotone in the exponents. -/
theorem basisCrit_mono_exp {m : ℕ} {a : Fin m → Fin 3 → ℤ} {e e' : Fin m → ℕ} {R : ℕ}
    (h : BasisCrit a e R) (he : ∀ x, e x ≤ e' x) : BasisCrit a e' R := by
  refine ⟨h.1, fun t hs ht => ⟨(h.2 t hs ht).1, ?_⟩⟩
  obtain ⟨c, h1, h2, h3, h4⟩ := (h.2 t hs ht).2
  choose q hq using h4
  refine ⟨fun x => c x + Pi.single (q x) (e' x - e x), fun x => ?_, fun x p hp => ?_, fun p =>
    (h3 p).trans (Finset.sum_le_sum fun x _ => Nat.le_add_right _ _), fun x => ⟨q x, hq x⟩⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, h1, Finset.sum_pi_single', Finset.mem_univ,
      ite_true]
    exact Nat.add_sub_cancel' (he x)
  · rcases eq_or_ne p (q x) with rfl | hne
    · exact hq x
    · exact h2 x p (by simpa [hne] using hp)

/-- The rows of `seDiag f j` have an allocation of the exponents, after merging parallel rows. -/
def LimAlloc (f : Fin 10) (j : Fin 5) : Prop :=
  ∃ (k : ℕ) (b : Fin k → Fin 3 → ℤ) (cls : Fin 12 → Fin k),
    (∀ i, limRow f j (limCls i) = b (cls i) ∨ limRow f j (limCls i) = -b (cls i)) ∧
      BasisCrit b (fun x => mergeE cls (fun i => 2 - limDeg i) x * 3) 13

/-- The classes of the twelve denominators, from those of the segments and of the photons. -/
def famCls {k : ℕ} (cl : Fin 5 → Fin k) (ph : Fin 3 → Fin k) (j : Fin 5) (i : Fin 12) : Fin k :=
  if h : i.val < 6 then cl (seTraceSlot j ⟨i, h⟩) else ph ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- **One allocation for the five diagrams of a family.** -/
theorem limAlloc_of_family (f : Fin 10) {k : ℕ} (b : Fin k → Fin 3 → ℤ) (cl : Fin 5 → Fin k)
    (ph : Fin 3 → Fin k) (e : Fin k → ℕ)
    (h1 : ∀ i s, seTraceMomentumCoeffs f (seTraceSegmentOrder f i) (Fin.castSucc s) = -b (cl i) s)
    (h2 : ∀ c s, b (ph c) s = if c = s then 1 else 0) (h3 : critB b e 13 = true)
    (h4 : ∀ j x, e x ≤ mergeE (famCls cl ph j) (fun i => 2 - limDeg i) x * 3) (j : Fin 5) :
    LimAlloc f j := by
  refine ⟨k, b, famCls cl ph j, fun i => ?_, basisCrit_mono_exp (basisCrit_of_critB h3) (h4 j)⟩
  by_cases h : i.val < 6
  · refine .inr (funext fun s => ?_)
    simp only [limRow, limCls, famCls, h, show i.val < 9 by omega, dite_true, segThree, h1,
      Pi.neg_apply]
  · refine .inl (funext fun s => ?_)
    have hc : (limCls i).val = 6 + i.val % 3 := by unfold limCls; split_ifs <;> dsimp only <;> omega
    simp only [limRow, famCls, h, hc, h2, dite_false, show ¬ 6 + i.val % 3 < 6 by omega,
      Nat.add_left_cancel_iff, Fin.ext_iff]

end QED.ChainProof.SetEThree

end
