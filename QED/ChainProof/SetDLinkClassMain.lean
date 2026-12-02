/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDLinkClassWalk
public import QED.ChainProof.SetALinkClassLoop
import QED.ChainProof.EnumWitness

/-!
# Classification of the three-loop set (d) contractions

Number the open line starting from the external fermion and the closed cycle starting from
the external photon vertex. Then classify the photon pairing by the partners of vertices
`0, 1, 2`. The three partners give a permutation of `4, 5, 6`.
-/

public section

namespace QED.ChainProof.SetDLink

open QED.WickModel QED.TwoLoop.Enumeration QED.TwoLoop.Relabel
open QED.ChainProof.SetALink QED.ChainProof.Enum QED.GradedProof.VP2

/-- At seven vertices the representatives are precisely the six photon orderings. -/
@[expose] def repsSD : (N : ℕ) → List (RepA N)
  | 7 => (List.finRange 6).map fun i => ⟨gauges 7, repSD i, 0⟩
  | _ => []

private theorem partnersSD_complete : ∀ a b c : Fin 7,
    (4 ≤ a.val) → (4 ≤ b.val) → (4 ≤ c.val) → a ≠ b → a ≠ c → b ≠ c →
    ∃ i : Fin 6, partnersSD i 0 = a ∧ partnersSD i 1 = b ∧ partnersSD i 2 = c := by
  decide +kernel

private theorem tauSD_steps : ∀ i : Fin 6,
    tauSD i (.inl 0) = .inr (psSD 3) ∧
    ∀ j : Fin 3, tauSD i (.inr (psSD (Fin.castLE (by decide) j))) =
      .inr (psSD (partnersSD i j)) := by
  decide +kernel

private theorem tauSD_covers : ∀ (i : Fin 6) (j : Fin 7), 3 ≤ j.val →
    (.inr (psSD j) : Fin 1 ⊕ Wick.PhotonSlot (gauges 7)) = tauSD i (.inl 0) ∨
    ∃ k : Fin 3, .inr (psSD j) = tauSD i (.inr (psSD (Fin.castLE (by decide) k))) := by
  decide +kernel

section Seven

variable {κ : Fin 7 → Wick.VertexKind} {C : Contraction 1 1 κ}

private theorem setD_closed_labels
    (a b c u va vb vc : Wick.FermionVertex κ)
    (s0a : C.1.1 (.inl 0) = .inr a) (sab : C.1.1 (.inr a) = .inr b)
    (sbc : C.1.1 (.inr b) = .inr c) (sc0 : C.1.1 (.inr c) = .inl 0)
    (hsep : ¬ C.1.1.SameCycle (.inl 0) (.inr u))
    (hva : C.1.1.SameCycle (.inr u) (.inr va))
    (hvb : C.1.1.SameCycle (.inr u) (.inr vb))
    (hvc : C.1.1.SameCycle (.inr u) (.inr vc))
    (hl : Function.Injective (![u, va, vb, vc] : Fin 4 → _)) :
    ∃ v : Fin 4 → Wick.FermionVertex κ, v 0 = u ∧
      (∀ j, C.1.1.SameCycle (.inr u) (.inr (v j))) ∧
      (∀ j, C.1.1 (.inr (v j)) = .inr (v (j + 1))) ∧
      Function.Injective (![a, b, c, v 0, v 1, v 2, v 3] : Fin 7 → _) := by
  have hab : a ≠ b := fun e => by
    rw [← e] at sab
    have h := C.1.1.injective (s0a.trans sab.symm)
    cases h
  have hac : a ≠ c := fun e => by rw [e, sc0] at sab; cases sab
  have hbc : b ≠ c := fun e => by rw [e, sc0] at sbc; cases sbc
  have ho : Function.Injective (![a, b, c] : Fin 3 → _) := by
    refine injective_of_lt fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
  have ha := sameCycle_of_eq s0a
  have hb := ha.trans (sameCycle_of_eq sab)
  have hc := hb.trans (sameCycle_of_eq sbc)
  have hopen : ∀ i : Fin 3, C.1.1.SameCycle (.inl 0) (.inr (![a, b, c] i)) := by
    intro i
    fin_cases i
    exacts [ha, hb, hc]
  have hloop : ∀ j : Fin 4, C.1.1.SameCycle (.inr u) (.inr (![u, va, vb, vc] j)) := by
    intro j
    fin_cases j
    exacts [Equiv.Perm.SameCycle.refl _ _, hva, hvb, hvc]
  obtain ⟨v, hvi, hv0, hvc', hstep⟩ :=
    setD_cycle_numbering ![a, b, c] ho hopen u hsep ![u, va, vb, vc] hl hloop
  have hcross (i : Fin 3) (j : Fin 4) : ![a, b, c] i ≠ v j := fun e =>
    hsep ((hopen i).trans (e ▸ (hvc' j)).symm)
  refine ⟨v, hv0, hvc', hstep, injective_of_lt fun i j hij => ?_⟩
  have hvne (i j : Fin 4) (h : i ≠ j) : v i ≠ v j := fun e => h (hvi e)
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | assumption |
      exact hcross 0 _ | exact hcross 1 _ | exact hcross 2 _ | exact hvne _ _ (by decide)

private theorem classifySeven (g : Graded.Grading κ) (hC : QED.ThreeLoop.IsSetD C) :
    ∃ i : Fin 6, ∃ π : Equiv.Perm (Fin 7), ∃ hκ : ∀ t, κ (π t) = (gauges 7) t,
      C = relabelK π hκ (repSD i) ∧ g = gradMap π hκ 0 := by
  obtain ⟨hk, a, b, c, u, sa, sb, sc, su, xa, xb, xc, s0a, sab, sbc, sc0, hsep, _,
    hsu, t0u, hsa, hsb, hsc, ta, tb, tc, va, vb, vc, hva, hvb, hvc, hca, hcb, hcc⟩ := hC
  have slot_eq {s t : Wick.PhotonSlot κ} (h : s.1 = t.1) : s = t :=
    ps_eq_of_gauge h (hk _)
  have loop_inj : Function.Injective (![u, va, vb, vc] : Fin 4 → _) := by
    have distinct (s t : Wick.PhotonSlot κ) (x y : Fin 1 ⊕ Wick.PhotonSlot κ)
        (hs : C.1.2 x = .inr s) (ht : C.1.2 y = .inr t) (hxy : x ≠ y) :
        s.1 ≠ t.1 := fun e => hxy (C.1.2.injective (hs.trans ((congrArg Sum.inr
          (slot_eq e)).trans ht.symm)))
    have hsa_sb : sa ≠ sb := fun e => by
      have hab := hsa.symm.trans ((congrArg Sigma.fst e).trans hsb)
      have eq := fv_ext hab
      rw [← eq] at sab
      have h := C.1.1.injective (s0a.trans sab.symm)
      cases h
    have hsa_sc : sa ≠ sc := fun e => by
      have hac := fv_ext (hsa.symm.trans ((congrArg Sigma.fst e).trans hsc))
      rw [hac, sc0] at sab
      cases sab
    have hsb_sc : sb ≠ sc := fun e => by
      have hbc := fv_ext (hsb.symm.trans ((congrArg Sigma.fst e).trans hsc))
      rw [hbc, sc0] at sbc
      cases sbc
    have hua : u ≠ va := fun e => distinct su xa _ _ t0u ta (by simp)
      (hsu.trans ((congrArg Subtype.val e).trans hva))
    have hub : u ≠ vb := fun e => distinct su xb _ _ t0u tb (by simp)
      (hsu.trans ((congrArg Subtype.val e).trans hvb))
    have huc : u ≠ vc := fun e => distinct su xc _ _ t0u tc (by simp)
      (hsu.trans ((congrArg Subtype.val e).trans hvc))
    have hab : va ≠ vb := fun e => distinct xa xb _ _ ta tb (fun h => hsa_sb (Sum.inr.inj h))
      (hva.symm.trans ((congrArg Subtype.val e).trans hvb))
    have hac : va ≠ vc := fun e => distinct xa xc _ _ ta tc (fun h => hsa_sc (Sum.inr.inj h))
      (hva.symm.trans ((congrArg Subtype.val e).trans hvc))
    have hbc : vb ≠ vc := fun e => distinct xb xc _ _ tb tc (fun h => hsb_sc (Sum.inr.inj h))
      (hvb.symm.trans ((congrArg Subtype.val e).trans hvc))
    refine injective_of_lt fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
  obtain ⟨v, hv0, _, hstep, hvi⟩ :=
    setD_closed_labels a b c u va vb vc s0a sab sbc sc0 (hsep 0) hca hcb hcc loop_inj
  let f : Fin 7 → Wick.FermionVertex κ := ![a, b, c, v 0, v 1, v 2, v 3]
  let π := Equiv.ofBijective (fun j => (f j).1)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun i j e => hvi (fv_ext e), rfl⟩)
  let hκ : ∀ t, κ (π t) = (gauges 7) t := fun _ => hk _
  have p_map (j : Fin 7) : (psMap π hκ (psSD j)).1 = (f j).1 := rfl
  have sa_map : psMap π hκ (psSD 0) = sa := slot_eq ((p_map 0).trans hsa.symm)
  have sb_map : psMap π hκ (psSD 1) = sb := slot_eq ((p_map 1).trans hsb.symm)
  have sc_map : psMap π hκ (psSD 2) = sc := slot_eq ((p_map 2).trans hsc.symm)
  have su_map : psMap π hκ (psSD 3) = su := slot_eq
    ((p_map 3).trans ((congrArg Subtype.val hv0).trans hsu.symm))
  let ix (w : Wick.FermionVertex κ) : Fin 7 := π.symm w.1
  have hix (w : Wick.FermionVertex κ) : f (ix w) = w :=
    fv_ext (π.apply_symm_apply w.1)
  have ix_ge (w : Wick.FermionVertex κ) (hw : C.1.1.SameCycle (.inr u) (.inr w))
      (hne : w ≠ u) : 4 ≤ (ix w).val := by
    have hj := hix w
    generalize ix w = j at hj ⊢
    fin_cases j
    · exact (hsep 0 ((sameCycle_of_eq s0a).trans ((show a = w from hj) ▸ hw).symm)).elim
    · exact (hsep 0 (((sameCycle_of_eq s0a).trans (sameCycle_of_eq sab)).trans
        ((show b = w from hj) ▸ hw).symm)).elim
    · exact (hsep 0 ((((sameCycle_of_eq s0a).trans (sameCycle_of_eq sab)).trans
        (sameCycle_of_eq sbc)).trans ((show c = w from hj) ▸ hw).symm)).elim
    · exact (hne (hj.symm.trans hv0)).elim
    · decide
    · decide
    · decide
  have ix_ne {w z : Wick.FermionVertex κ} (hne : w ≠ z) : ix w ≠ ix z :=
    fun e => hne ((hix w).symm.trans ((congrArg f e).trans (hix z)))
  have loop_ne (j k : Fin 4) (h : j ≠ k) :
      (![u, va, vb, vc] : Fin 4 → _) j ≠ ![u, va, vb, vc] k :=
    fun e => h (loop_inj e)
  obtain ⟨i, ia, ib, ic⟩ := partnersSD_complete (ix va) (ix vb) (ix vc)
    (ix_ge va hca (loop_ne 1 0 (by decide)))
    (ix_ge vb hcb (loop_ne 2 0 (by decide)))
    (ix_ge vc hcc (loop_ne 3 0 (by decide)))
    (ix_ne (loop_ne 1 2 (by decide)))
    (ix_ne (loop_ne 1 3 (by decide)))
    (ix_ne (loop_ne 2 3 (by decide)))
  have xa_map : psMap π hκ (psSD (partnersSD i 0)) = xa := slot_eq
    ((p_map _).trans ((congrArg Subtype.val ((congrArg f ia).trans (hix va))).trans hva))
  have xb_map : psMap π hκ (psSD (partnersSD i 1)) = xb := slot_eq
    ((p_map _).trans ((congrArg Subtype.val ((congrArg f ib).trans (hix vb))).trans hvb))
  have xc_map : psMap π hκ (psSD (partnersSD i 2)) = xc := slot_eq
    ((p_map _).trans ((congrArg Subtype.val ((congrArg f ic).trans (hix vc))).trans hvc))
  refine ⟨i, π, hκ, eq_relabelK_of_agree π hκ (repSD i) C ?_ ?_, ?_⟩
  · intro z
    change C.1.1 (extFK π hκ z) = extFK π hκ (sigmaSD z)
    rcases z with j | j
    · rw [Subsingleton.elim j 0]
      exact s0a
    · obtain ⟨t, rfl⟩ : ∃ t, j = fvSD t := ⟨j.1, fv_ext rfl⟩
      fin_cases t
      · exact sab
      · exact sbc
      · exact sc0
      · exact hstep 0
      · exact hstep 1
      · exact hstep 2
      · exact hstep 3
  · let E := extPK (nA := 1) π hκ
    change ∀ z, C.1.2 (E z) = E (tauSD i z)
    have h0 : C.1.2 (E (.inl 0)) = E (tauSD i (.inl 0)) := by
      simpa only [E, (tauSD_steps i).1, extPK_inl, extPK_inr, su_map] using t0u
    have hs (j : Fin 3) : C.1.2 (E (.inr (psSD (Fin.castLE (by decide) j)))) =
        E (tauSD i (.inr (psSD (Fin.castLE (by decide) j)))) := by
      rw [(tauSD_steps i).2]
      fin_cases j
      · change C.1.2 (.inr (psMap π hκ (psSD 0))) =
          .inr (psMap π hκ (psSD (partnersSD i 0)))
        rw [sa_map, xa_map]
        exact ta
      · change C.1.2 (.inr (psMap π hκ (psSD 1))) =
          .inr (psMap π hκ (psSD (partnersSD i 1)))
        rw [sb_map, xb_map]
        exact tb
      · change C.1.2 (.inr (psMap π hκ (psSD 2))) =
          .inr (psMap π hκ (psSD (partnersSD i 2)))
        rw [sc_map, xc_map]
        exact tc
    have reverse {b} (h : C.1.2 (E b) = E (tauSD i b)) :
        C.1.2 (E (tauSD i b)) = E (tauSD i (tauSD i b)) := by
      rw [← h, (C.2 (E b)).1, (tauSD_invol i b).1]
    intro z
    rcases z with j | j
    · rw [Subsingleton.elim j 0]
      exact h0
    · obtain ⟨t, rfl⟩ : ∃ t, j = psSD t := ⟨j.1, ps_eq_of_gauge rfl rfl⟩
      by_cases ht : 3 ≤ t.val
      · rcases tauSD_covers i t ht with h | ⟨k, h⟩
        · rw [h]
          exact reverse h0
        · rw [h]
          exact reverse (hs k)
      · exact hs ⟨t.val, by omega⟩
  · rw [gradMap_zero]
    funext t
    exact (t.2 (hk _)).elim

end Seven

/-- Every graded order-seven 1PI set (d) contraction is a relabelling of a representative
with zero grading. -/
theorem exists_rep_setD {N : ℕ} {κ : Fin N → Wick.VertexKind} (g : Graded.Grading κ)
    (hg : Graded.gradedOrder κ g = 7) (C : Contraction 1 1 κ) (_hC₁ : IsOnePI C)
    (hC : QED.ThreeLoop.IsSetD C) :
    ∃ R ∈ repsSD N, ∃ π : Equiv.Perm (Fin N), ∃ hκ : ∀ t, κ (π t) = R.kinds t,
      C = relabelK π hκ R.rep ∧ g = gradMap π hκ R.grad := by
  have hN := gradedOrder_of_gauge (Equiv.refl (Fin N)).bijective hC.1 g
  have e : N = 7 := hN.symm.trans hg
  subst N
  obtain ⟨i, π, hκ, hC, hG⟩ := classifySeven g hC
  refine ⟨⟨gauges 7, repSD i, 0⟩, ?_, π, hκ, hC, hG⟩
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

end QED.ChainProof.SetDLink

end
