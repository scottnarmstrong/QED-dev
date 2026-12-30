/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertOrdinaryShape
public import QED.Textbook.InsertOrdinaryRelabel

/-!
# Summing marked ordinary graphs over all vertex labels
-/

@[expose] public section

open QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.TwoLoop.Relabel QED.GradedProof.VP2
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ κ' : Fin N → Wick.VertexKind}

private abbrev WickVal (nf na N : ℕ) :=
  ∀ {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → ℂ

private def fixedOrdinary (N K : ℕ) (closed : Bool) (V : WickVal nf (na + 1) N) : ℂ :=
  ∑ κ : Fin N → Wick.VertexKind, ∑ g ∈ ordinaryGrades κ K,
    ∑ C : Contraction nf (na + 1) κ,
      if IsOnePI C ∧ markedKind C .gauge closed then ((fermionSign C : ℤ) : ℂ) * V C g else 0

private def vertexOrdinary (N K : ℕ) (v : Fin N) (closed : Bool)
    (V : WickVal nf (na + 1) N) : ℂ :=
  ∑ κ : Fin N → Wick.VertexKind, ∑ g ∈ ordinaryGrades κ K,
    ∑ C : Contraction nf (na + 1) κ,
      if ordinaryAt C v closed then ((fermionSign C : ℤ) : ℂ) * V C g else 0

private theorem fixedOrdinary_vertices (N K : ℕ) (closed : Bool) (V : WickVal nf (na + 1) N) :
    fixedOrdinary N K closed V = ∑ v, vertexOrdinary N K v closed V := by
  unfold fixedOrdinary vertexOrdinary
  simp_rw [ordinaryAt_sum]
  -- Exchange the sums over kinds, gradings and vertex labels.
  calc
    _ = ∑ κ : Fin N → Wick.VertexKind,
        ∑ v, ∑ g ∈ ordinaryGrades κ K, ∑ C : Contraction nf (na + 1) κ,
          if ordinaryAt C v closed then ((fermionSign C : ℤ) : ℂ) * V C g else 0 := by
      refine Finset.sum_congr rfl fun κ _ => ?_
      calc
        _ = ∑ g ∈ ordinaryGrades κ K, ∑ v, ∑ C : Contraction nf (na + 1) κ,
            if ordinaryAt C v closed then ((fermionSign C : ℤ) : ℂ) * V C g else 0 :=
          Finset.sum_congr rfl fun g _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem at_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction nf (na + 1) κ) (v : Fin N) (closed : Bool) :
    ordinaryAt (relabelK π hκ C) (π v) closed ↔ ordinaryAt C v closed := by
  unfold ordinaryAt
  rw [isOnePI_relabelK_iff, hκ]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t', s', ht, hs, hp, hz⟩
    obtain ⟨t, rfl⟩ := (fvMap π hκ).surjective t'
    obtain ⟨s, rfl⟩ := (psMap π hκ).surjective s'
    refine ⟨t, s, π.injective ht, π.injective hs, ?_, ?_⟩
    · rw [relabelK_snd_inl] at hp
      exact (extPK π hκ).injective (hp.trans (extPK_inr π hκ s).symm)
    · rw [ordinaryTag_relabel] at hz
      exact hz
  · rintro ⟨t, s, ht, hs, hp, hz⟩
    refine ⟨fvMap π hκ t, psMap π hκ s, congrArg π ht, congrArg π hs, ?_, ?_⟩
    · rw [relabelK_snd_inl, hp, extPK_inr]
    · rw [ordinaryTag_relabel, hz]

private theorem sum_grades_equiv {N' : ℕ} {κ' : Fin N' → Wick.VertexKind}
    (K K' : ℕ) (e : Grading κ ≃ Grading κ')
    (ho : ∀ g : Grading κ, gradedOrder κ g = K ↔ gradedOrder κ' (e g) = K')
    (A : Grading κ → ℂ) (B : Grading κ' → ℂ)
    (h : ∀ g : Grading κ, gradedOrder κ g = K → A g = B (e g)) :
    (∑ g ∈ ordinaryGrades κ K, A g) = ∑ g ∈ ordinaryGrades κ' K', B g := by
  refine Finset.sum_bij' (fun g _ => e g) (fun g _ => e.symm g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    exact (mem_ordinaryGrades _ _).mpr ((ho g).mp ((mem_ordinaryGrades _ _).mp hg))
  · intro g hg
    apply (mem_ordinaryGrades _ _).mpr
    apply (ho (e.symm g)).mpr
    rw [e.apply_symm_apply]
    exact (mem_ordinaryGrades _ _).mp hg
  · intro g _
    exact e.symm_apply_apply g
  · intro g _
    exact e.apply_symm_apply g
  · intro g hg
    exact h g ((mem_ordinaryGrades _ _).mp hg)

variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (po pi : Fin nf → Vec) (q : Fin na → Vec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4)

omit [DecidableEq F] in
include D a b μ ν in
private theorem last_clear (hden : OrdinaryDensityCorrespondence (F := F) (nf := nf) (na := na))
    (K : ℕ) (hN : 0 < N) (closed : Bool)
    {κ' : Fin (N + 1) → Wick.VertexKind} (B : Contraction nf (na + 1) κ')
    (G : Grading κ') (hB : ordinaryAt B (Fin.last N) closed)
    (horder : gradedOrder κ' G = K + 1) (hU : Unshifted P Φ nf na K po pi q)
    (he : 0 < nf + na) (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j) :
    ∃ s : Times (n B), LineClear P Φ po pi (Fin.snoc q 0) B (fun _ => s) := by
  obtain ⟨κ, rfl⟩ := exists_appendGauge κ' hB.2.1
  obtain ⟨g, rfl⟩ := (ordinaryGradeEquiv κ).surjective G
  obtain ⟨⟨hc, hp⟩, _⟩ := (ordinaryAt_last B closed).mp hB
  obtain ⟨C, f, rfl⟩ := appendInsertion_delete hN hc hp
  have hc' := appendInsertion_remove_onePI f hc
  have hg : gradedOrder κ g = K := by
    change gradedOrder (appendGauge κ) (appendGrading g) = K + 1 at horder
    rw [gradedOrder_append] at horder
    omega
  obtain ⟨h, M, c, hM, hclear, hd⟩ := hden P Φ D C g po pi q a b μ ν f hc' he hm
    (hU C g hc' hg)
  exact ⟨fun j => c (Fin.cast h j) 0, hclear⟩

private theorem vertexOrdinary_relabel
    (hden : OrdinaryDensityCorrespondence (F := F) (nf := nf) (na := na))
    (rep : F → F) (K : ℕ) (hN : 0 < N) (v : Fin (N + 1)) (closed : Bool)
    (hBlock : Blocks Φ rep) (hD : BlockedBelow D rep ((K + 1) / 2))
    (hU : Unshifted P Φ nf na K po pi q) (he : 0 < nf + na)
    (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j) :
    let V : WickVal nf (na + 1) (N + 1) :=
      fun C g => limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
    vertexOrdinary (N + 1) (K + 1) v closed V =
      vertexOrdinary (N + 1) (K + 1) (Fin.last N) closed V := by
  dsimp only
  unfold vertexOrdinary
  let π : Equiv.Perm (Fin (N + 1)) := Equiv.swap v (Fin.last N)
  have hv : π v = Fin.last N := Equiv.swap_apply_left _ _
  let E : (Fin (N + 1) → Wick.VertexKind) ≃ (Fin (N + 1) → Wick.VertexKind) :=
    Equiv.arrowCongr π (Equiv.refl Wick.VertexKind)
  refine Fintype.sum_equiv E _ _ fun κ => ?_
  have hκ : ∀ t, E κ (π t) = κ t := fun t => by simp [E]
  refine sum_grades_equiv (K + 1) (K + 1) (ordinaryRelabelGrades π hκ)
    (fun g => by change _ ↔ gradedOrder (E κ) (gradMap π hκ g) = _; rw [gradedOrder_relabel])
    _ _ fun g hg => ?_
  refine Fintype.sum_equiv (ordinaryRelabelEquiv π hκ) _ _ fun C => ?_
  change (if ordinaryAt C v closed then _ else 0) =
    if ordinaryAt (relabelK π hκ C) (Fin.last N) closed then _ else 0
  rw [← hv, at_relabel π hκ C v closed]
  by_cases hc : ordinaryAt C v closed
  · rw [ite_eq_left hc, ite_eq_left hc]
    change ((fermionSign C : ℤ) : ℂ) *
      limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) =
      ((fermionSign (relabelK π hκ C) : ℤ) : ℂ) *
        limitValue P Φ D (relabelK π hκ C) (gradMap π hκ g)
          po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
    rw [fermionSign_relabelK]
    have hc' := (at_relabel π hκ C v closed).mpr hc
    rw [hv] at hc'
    have hg' := gradedOrder_relabel π hκ g
    rw [hg] at hg'
    obtain ⟨s, hs⟩ := last_clear P Φ D po pi q a b μ ν hden K hN closed
      (relabelK π hκ C) (gradMap π hκ g) hc' hg' hU he hm
    have hm' : ∑ i, po i = ∑ i, pi i + ∑ j, Fin.snoc q 0 j := by
      simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_zero] using hm
    obtain ⟨t, ht⟩ := ordinaryClear_of_relabel P Φ π hκ C po pi (Fin.snoc q 0) hc.1 hm' s hs
    have hD' : BlockedBelow D rep (gradedOrder κ g / 2) := hg.symm ▸ hD
    exact congrArg (((fermionSign C : ℤ) : ℂ) * ·)
      (limitValue_relabel P Φ D π hκ C g hc.1 po pi (Fin.snoc q 0) a b
        (Fin.snoc μ ν) hm' (by omega) hBlock hD' ⟨_, ht⟩ ⟨_, hs⟩).symm
  · simp only [ite_eq_right hc]

private theorem lastOrdinary_lines
    (hden : OrdinaryDensityCorrespondence (F := F) (nf := nf) (na := na))
    (rep : F → F) (K : ℕ) (hN : 0 < N) (closed : Bool)
    (hBlock : Blocks Φ rep) (hD : BlockedBelow D rep ((K + 1) / 2))
    (hU : Unshifted P Φ nf na K po pi q) (he : 0 < nf + na)
    (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j) :
    vertexOrdinary (N + 1) (K + 1) (Fin.last N) closed
      (fun C g => limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)) =
      ∑ κ : Fin N → Wick.VertexKind, ∑ g ∈ ordinaryGrades κ K,
        ∑ C : Contraction nf na κ,
          if IsOnePI C then ((fermionSign C : ℤ) : ℂ) *
            integratedInsertions P Φ D C g po pi q a b μ ν closed false else 0 := by
  unfold vertexOrdinary
  let V (κ' : Fin (N + 1) → Wick.VertexKind) (G : Grading κ')
      (B : Contraction nf (na + 1) κ') :=
    if ordinaryAt B (Fin.last N) closed then
      ((fermionSign B : ℤ) : ℂ) *
        limitValue P Φ D B G po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) else 0
  change (∑ κ' : Fin (N + 1) → Wick.VertexKind, ∑ G ∈ ordinaryGrades κ' (K + 1),
    ∑ B, V κ' G B) = _
  have hfilter : (∑ κ' : Fin (N + 1) → Wick.VertexKind, ∑ G ∈ ordinaryGrades κ' (K + 1),
    ∑ B, V κ' G B) =
      ∑ κ' ∈ Finset.univ.filter (fun κ' : Fin (N + 1) → Wick.VertexKind =>
        κ' (Fin.last N) = .gauge), ∑ G ∈ ordinaryGrades κ' (K + 1), ∑ B, V κ' G B := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun κ' _ => ?_
    split
    · rfl
    · rename_i h
      exact Finset.sum_eq_zero fun G _ => Finset.sum_eq_zero fun B _ =>
        ite_eq_right fun hb => h hb.2.1
  rw [hfilter]
  symm
  refine Finset.sum_bij' (fun κ _ => appendGauge κ) (fun κ' _ j => κ' j.castSucc) ?_ ?_ ?_ ?_ ?_
  · intro κ _
    simp [appendGauge]
  · simp
  · intro κ _
    funext j
    simp [appendGauge]
  · intro κ' hk
    have he := (Finset.mem_filter.mp hk).2
    obtain ⟨κ, rfl⟩ := exists_appendGauge κ' he
    have he' : (fun j : Fin N => appendGauge κ j.castSucc) = κ := by
      funext j
      simp [appendGauge]
    rw [he']
  · intro κ _
    refine sum_grades_equiv K (K + 1) (ordinaryGradeEquiv κ)
      (fun g => by change _ ↔ gradedOrder (appendGauge κ) (appendGrading g) = _
                   rw [gradedOrder_append]; omega) _ _ fun g hg => ?_
    change (∑ C : Contraction nf na κ,
      if IsOnePI C then ((fermionSign C : ℤ) : ℂ) *
        integratedInsertions P Φ D C g po pi q a b μ ν closed false else 0) =
      ∑ B : Contraction nf (na + 1) (appendGauge κ), V (appendGauge κ) (appendGrading g) B
    have hred : (∑ C : Contraction nf na κ,
      if IsOnePI C then ((fermionSign C : ℤ) : ℂ) *
        integratedInsertions P Φ D C g po pi q a b μ ν closed false else 0) =
        ∑ C : {C : Contraction nf na κ // IsOnePI C},
          ∑ f : FermionLine C.1,
            if (tag C.1 (.inr f.1)).isSome = closed then
              ((fermionSign C.1 : ℤ) : ℂ) *
                limitValue P Φ D (appendInsertion C.1 f) (appendGrading g)
                  po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) else 0 := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_subtype (p := IsOnePI) _ (by simp)]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [integratedOrdinary_lines P Φ D C.1 g po pi q a b μ ν hden rep closed C.2 he hm
        hBlock (by simpa only [hg] using hD) (hU C.1 g C.2 hg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      split <;> simp_all
    rw [hred]
    let Wred (p : Σ C : {C : Contraction nf na κ // IsOnePI C}, FermionLine C.1) : ℂ :=
      if (tag p.1.1 (.inr p.2.1)).isSome = closed then
        ((fermionSign p.1.1 : ℤ) : ℂ) *
          limitValue P Φ D (appendInsertion p.1.1 p.2) (appendGrading g)
            po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) else 0
    change (∑ C : {C : Contraction nf na κ // IsOnePI C}, ∑ f : FermionLine C.1,
      Wred ⟨C, f⟩) = _
    rw [← Fintype.sum_sigma]
    let BSel (B : Contraction nf (na + 1) (appendGauge κ)) : Prop :=
      IsOnePI B ∧ B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)
    let W (B : Contraction nf (na + 1) (appendGauge κ)) : ℂ :=
      if (tag B (.inr (newFermion κ))).isSome = closed then
        ((fermionSign B : ℤ) : ℂ) *
          limitValue P Φ D B (appendGrading g) po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) else 0
    have hv : (∑ B : Contraction nf (na + 1) (appendGauge κ),
        V (appendGauge κ) (appendGrading g) B) =
        ∑ B : {B // BSel B}, W B.1 := by
      rw [← Finset.sum_subtype (p := BSel) (Finset.univ.filter BSel) (by simp)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      unfold V W
      rw [ordinaryAt_last]
      by_cases h : IsOnePI B ∧ B.1.2 (.inl (Fin.last na)) = .inr (newPhoton κ)
      · simp [h]
      · simp [h]
    rw [hv]
    refine Fintype.sum_equiv (appendInsertionEquiv hN) _ _ fun p => ?_
    change Wred p =
      W (appendInsertion p.1.1 p.2)
    unfold W Wred
    rw [ordinaryTag_append, appendInsertion_sign]

/-- The ordinary marked sum over all irreducible graphs is the sum of the
integrated insertions in the original graphs, with their original Wick
factorial, charge order and fermionic sign. -/
theorem ordinary_insertion_of_density
    (hden : OrdinaryDensityCorrespondence (F := F) (nf := nf) (na := na)) :
    OrdinaryInsertion (F := F) (nf := nf) (na := na) := by
  intro P Φ D rep K closed po pi q a b μ ν he hBlock hD hU hm
  let V (N : ℕ) : WickVal nf (na + 1) N :=
    fun C g => limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
  let R (N : ℕ) : ℂ :=
    ∑ κ : Fin N → Wick.VertexKind, ∑ g ∈ ordinaryGrades κ K,
      ∑ C : Contraction nf na κ,
        if IsOnePI C then ((fermionSign C : ℤ) : ℂ) *
          integratedInsertions P Φ D C g po pi q a b μ ν closed false else 0
  have hleft : ordinaryPart P Φ D (K + 1) closed po pi q a b μ ν =
      ∑ N ∈ Finset.range (K + 1 + 1),
        if 1 < N then (N.factorial : ℂ)⁻¹ * fixedOrdinary N (K + 1) closed (V N) else 0 := by
    unfold ordinaryPart weightedSum
    refine Finset.sum_congr rfl fun N _ => ?_
    by_cases hN : 1 < N
    · simp only [hN, true_and, ite_true, fixedOrdinary, ordinaryGrades, V, Finset.sum_filter]
    · simp [hN]
  have hright : weightedSum nf na K (fun C _ => IsOnePI C)
      (fun C g => integratedInsertions P Φ D C g po pi q a b μ ν closed false) =
      ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ * R N := by
    unfold weightedSum R ordinaryGrades
    simp_rw [Finset.sum_filter]
  have hR0 : R 0 = 0 := by
    unfold R
    refine Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun g hg =>
      Finset.sum_eq_zero fun C _ => ?_
    by_cases hc : IsOnePI C
    · rw [ite_eq_left hc]
      have hg' := (mem_ordinaryGrades g K).mp hg
      rw [integratedOrdinary_lines P Φ D C g po pi q a b μ ν hden rep closed hc he hm
        hBlock (by simpa only [hg'] using hD) (hU C g hc hg')]
      let _ : IsEmpty (FermionLine C) := ⟨fun f => Fin.elim0 f.1.1⟩
      simp
    · rw [ite_eq_right hc]
  rw [hleft, hright, Finset.sum_range_succ']
  simp only [show ¬ 1 < 0 by omega, ite_false, add_zero]
  refine Finset.sum_congr rfl fun N _ => ?_
  by_cases hN : 0 < N
  · rw [ite_eq_left (by omega : 1 < N + 1), fixedOrdinary_vertices]
    have hv (v : Fin (N + 1)) :
        vertexOrdinary (N + 1) (K + 1) v closed (V (N + 1)) =
          vertexOrdinary (N + 1) (K + 1) (Fin.last N) closed (V (N + 1)) :=
      vertexOrdinary_relabel P Φ D po pi q a b μ ν hden rep K hN v closed
        hBlock hD hU he hm
    simp_rw [hv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hh : vertexOrdinary (N + 1) (K + 1) (Fin.last N) closed (V (N + 1)) = R N :=
      lastOrdinary_lines P Φ D po pi q a b μ ν hden rep K hN closed hBlock hD hU he hm
    rw [hh, Nat.factorial_succ, Nat.cast_mul]
    have hn : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    field_simp
  · have hn : N = 0 := by omega
    subst N
    simp [hR0]

end

end QED.Textbook.Insertion

end
