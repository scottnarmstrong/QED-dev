/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertBookValue

/-!
# The Wick sum with a distinguished gauge counterterm
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.ChainProof.RepsIntBB
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ κ' : Fin N → Wick.VertexKind}

private abbrev GradeData (N : ℕ) := Σ κ : Fin N → Wick.VertexKind, Grading κ

private def grades (κ : Fin N → Wick.VertexKind) (K : ℕ) : Finset (Grading κ) :=
  (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
    (fun g => gradedOrder κ g = K)

private def gradeData (N K : ℕ) : Finset (GradeData N) :=
  Finset.univ.sigma fun κ => grades κ K

private theorem mem_grades (g : Grading κ) (K : ℕ) :
    g ∈ grades κ K ↔ gradedOrder κ g = K := by
  unfold grades
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro t
  have ht := twice_grade_le_order g t
  rw [Finset.mem_range]
  omega

private theorem mem_gradeData (x : GradeData N) (K : ℕ) :
    x ∈ gradeData N K ↔ gradedOrder x.1 x.2 = K := by
  cases x
  simp [gradeData, mem_grades]

private def markedData (N K : ℕ) (v : Fin N) (kind : Wick.VertexKind) (k : ℕ) :
    Finset (GradeData N) :=
  (gradeData N K).filter (fun x => x.1 v = kind ∧ level x.2 v = k)

private theorem mem_markedData (x : GradeData N) (K : ℕ) (v : Fin N)
    (kind : Wick.VertexKind) (k : ℕ) :
    x ∈ markedData N K v kind k ↔
      gradedOrder x.1 x.2 = K ∧ x.1 v = kind ∧ level x.2 v = k := by
  simp [markedData, mem_gradeData]

private abbrev changeData (x : GradeData N) (v : Fin N) (kind : Wick.VertexKind) (k : ℕ) :
    GradeData N := ⟨changeKind x.1 v kind, changeGrade x.2 v kind k⟩

private theorem data_ext (x y : GradeData N) (h : x.1 = y.1)
    (hl : ∀ t, level x.2 t = level y.2 t) : x = y := by
  rcases x with ⟨κ, g⟩
  rcases y with ⟨κ', g'⟩
  dsimp at h hl
  subst κ'
  rw [grade_ext g g' hl]

private theorem changeData_back (x : GradeData N) (v : Fin N) (kind : Wick.VertexKind)
    (k : ℕ) : changeData (changeData x v kind k) v (x.1 v) (level x.2 v) = x := by
  apply data_ext
  · exact changeKind_back _ _ _
  · intro t
    by_cases ht : t = v
    · subst t
      change level (changeGrade (changeGrade x.2 v kind k) v (x.1 v) (level x.2 v)) v = _
      rw [changeGrade_at]
      by_cases hv : x.1 v = .gauge
      · simp [hv, level]
      · simp [hv]
    · exact (changeGrade_away _ _ _ ht).trans (changeGrade_away _ _ _ ht)

private theorem promote_mem (x : GradeData N) (K k : ℕ) (v : Fin N)
    (hx : x ∈ markedData N K v .gauge 0) :
    changeData x v .gaugeCt k ∈ markedData N (K + 2 * (k + 1)) v .gaugeCt k := by
  obtain ⟨ho, hv, _⟩ := (mem_markedData _ _ _ _ _).1 hx
  refine (mem_markedData _ _ _ _ _).2 ⟨?_, changeKind_at _ _ _, ?_⟩
  · exact (promote_order x.2 v hv k).trans (congrArg (· + 2 * (k + 1)) ho)
  · simp [changeData, changeGrade_at]

private theorem demote_mem (x : GradeData N) (K k : ℕ) (v : Fin N)
    (hx : x ∈ markedData N (K + 2 * (k + 1)) v .gaugeCt k) :
    changeData x v .gauge 0 ∈ markedData N K v .gauge 0 := by
  obtain ⟨ho, hv, hl⟩ := (mem_markedData _ _ _ _ _).1 hx
  have he := demote_order x.2 v hv
  refine (mem_markedData _ _ _ _ _).2 ⟨?_, changeKind_at _ _ _, ?_⟩
  · change gradedOrder (changeKind x.1 v .gauge) (changeGrade x.2 v .gauge 0) = K
    omega
  · simp [changeData, changeGrade_at]

private def atMark (C : Contraction nf (na + 1) κ) (v : Fin N) (closed : Bool) : Prop :=
  IsOnePI C ∧ ∃ (t : Wick.FermionVertex κ) (s : Wick.PhotonSlot κ),
    t.1 = v ∧ s.1 = v ∧ C.1.2 (.inl (Fin.last na)) = .inr s ∧
      (tag C (.inr t)).isSome = closed

private theorem atMark_unique {C : Contraction nf (na + 1) κ} {v u : Fin N}
    {closed : Bool} (hv : atMark C v closed) (hu : atMark C u closed) : v = u := by
  obtain ⟨_, t, s, ht, hs, hp, _⟩ := hv
  obtain ⟨_, t', s', ht', hs', hp', _⟩ := hu
  exact hs.symm.trans ((congrArg Sigma.fst (Sum.inr.inj (hp.symm.trans hp'))).trans hs')

private theorem atMark_cast (h : fieldSlots κ = fieldSlots κ')
    (C : Contraction nf (na + 1) κ) (v : Fin N) (closed : Bool) :
    atMark (slotCast h C) v closed ↔ atMark C v closed := by
  unfold atMark
  rw [slotCast_onePI]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t', s', ht, hs, hp, hc⟩
    obtain ⟨t, rfl⟩ := (Equiv.cast (spinSlots_eq h)).surjective t'
    obtain ⟨s, rfl⟩ := (Equiv.cast (lightSlots_eq h)).surjective s'
    exact ⟨t, s, (spinCast_val h t).symm.trans ht, (lightCast_val h s).symm.trans hs,
      (slotCast_photon h C _ s).1 hp, (slotCast_closed h C t).symm.trans hc⟩
  · rintro ⟨t, s, ht, hs, hp, hc⟩
    exact ⟨cast (spinSlots_eq h) t, cast (lightSlots_eq h) s,
      (spinCast_val h t).trans ht, (lightCast_val h s).trans hs,
      (slotCast_photon h C _ s).2 hp, (slotCast_closed h C t).trans hc⟩

private def markedSel (C : Contraction nf (na + 1) κ) (g : Grading κ)
    (kind : Wick.VertexKind) (k : ℕ) (closed : Bool) : Prop :=
  IsOnePI C ∧ ∃ (t : Wick.FermionVertex κ) (s : Wick.PhotonSlot κ),
    s.1 = t.1 ∧ C.1.2 (.inl (Fin.last na)) = .inr s ∧ κ t.1 = kind ∧
      level g t.1 = k ∧ (tag C (.inr t)).isSome = closed

private theorem markedSel_gauge (C : Contraction nf (na + 1) κ) (g : Grading κ)
    (closed : Bool) :
    markedSel C g .gauge 0 closed ↔ IsOnePI C ∧ markedKind C .gauge closed := by
  unfold markedSel markedKind
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, s, hs, hp, hk, _, hc⟩
    exact ⟨t, s, hs, hp, hk, hc⟩
  · rintro ⟨t, s, hs, hp, hk, hc⟩
    exact ⟨t, s, hs, hp, hk, by simp [level, hk], hc⟩

private theorem markedSel_iff (C : Contraction nf (na + 1) κ) (g : Grading κ)
    (kind : Wick.VertexKind) (k : ℕ) (closed : Bool) :
    markedSel C g kind k closed ↔
      ∃ v, (κ v = kind ∧ level g v = k) ∧ atMark C v closed := by
  constructor
  · rintro ⟨hc, t, s, hs, hp, hk, hl, hz⟩
    exact ⟨t.1, ⟨hk, hl⟩, hc, t, s, rfl, hs, hp, hz⟩
  · rintro ⟨v, ⟨hk, hl⟩, hc, t, s, ht, hs, hp, hz⟩
    exact ⟨hc, t, s, hs.trans ht.symm, hp, ht.symm ▸ hk, ht.symm ▸ hl, hz⟩

private theorem mark_sum (C : Contraction nf (na + 1) κ) (g : Grading κ)
    (kind : Wick.VertexKind) (k : ℕ) (closed : Bool) (W : ℂ) :
    (if markedSel C g kind k closed then W else 0) =
      ∑ v, if (κ v = kind ∧ level g v = k) ∧ atMark C v closed then W else 0 := by
  by_cases h : markedSel C g kind k closed
  · obtain ⟨v, hv, hm⟩ := (markedSel_iff C g kind k closed).1 h
    rw [ite_eq_left h, Finset.sum_eq_single v]
    · rw [ite_eq_left ⟨hv, hm⟩]
    · intro u _ hu
      rw [ite_eq_right]
      exact fun hx => hu (atMark_unique hx.2 hm)
    · simp
  · rw [ite_eq_right h]
    symm
    exact Finset.sum_eq_zero fun v _ => ite_eq_right fun hv =>
      h ((markedSel_iff C g kind k closed).2 ⟨v, hv⟩)

private abbrev WickVal (nf na N : ℕ) :=
  ∀ {κ : Fin N → Wick.VertexKind}, Contraction nf (na + 1) κ → Grading κ → ℂ

private def fixedSum (N K : ℕ) (kind : Wick.VertexKind) (k : ℕ) (closed : Bool)
    (V : WickVal nf na N) : ℂ :=
  ∑ κ : Fin N → Wick.VertexKind, ∑ g ∈ grades κ K,
    ∑ C ∈ (Finset.univ : Finset (Contraction nf (na + 1) κ)).filter
        (fun C => markedSel C g kind k closed),
      ((fermionSign C : ℤ) : ℂ) * V C g

private def vertexSum (N K : ℕ) (v : Fin N) (kind : Wick.VertexKind)
    (k : ℕ) (closed : Bool) (V : WickVal nf na N) : ℂ :=
  ∑ x ∈ markedData N K v kind k,
    ∑ C ∈ (Finset.univ : Finset (Contraction nf (na + 1) x.1)).filter
        (fun C => atMark C v closed),
      ((fermionSign C : ℤ) : ℂ) * V C x.2

private theorem fixedSum_vertices (N K : ℕ) (kind : Wick.VertexKind)
    (k : ℕ) (closed : Bool) (V : WickVal nf na N) :
    fixedSum N K kind k closed V = ∑ v, vertexSum N K v kind k closed V := by
  unfold fixedSum vertexSum
  rw [Finset.sum_sigma']
  simp only [Finset.sum_filter]
  simp_rw [mark_sum]
  have hh (x : GradeData N) :
      (∑ C : Contraction nf (na + 1) x.1, ∑ v,
        if (x.1 v = kind ∧ level x.2 v = k) ∧ atMark C v closed
          then ((fermionSign C : ℤ) : ℂ) * V C x.2 else 0) =
      ∑ v, ∑ C : Contraction nf (na + 1) x.1,
        if (x.1 v = kind ∧ level x.2 v = k) ∧ atMark C v closed
          then ((fermionSign C : ℤ) : ℂ) * V C x.2 else 0 := Finset.sum_comm
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold markedData gradeData
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.1 v = kind ∧ level x.2 v = k
  · simp [h]
  · simp [h]

variable {F : Type} [Fintype F] [DecidableEq F]

private theorem vertexSum_promote (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) (rep : F → F) (N K k : ℕ) (v : Fin N) (closed : Bool)
    (po pi : Fin nf → Vec) (q : Fin (na + 1) → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin (na + 1) → Fin 4)
    (hB : Blocks Φ rep) (hD : BlockedBelow D rep ((K + 2 * (k + 1)) / 2))
    (hU : Unshifted P Φ nf (na + 1) K po pi q)
    (hU' : Unshifted P Φ nf (na + 1) (K + 2 * (k + 1)) po pi q)
    (hd : ∀ f, D.d₁ f k = D.d₁ Φ.openLine k) :
    let V : WickVal nf na N := fun C g => limitValue P Φ D C g po pi q a b μ
    vertexSum N (K + 2 * (k + 1)) v .gaugeCt k closed V =
      ((P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k : ℝ) : ℂ) *
        vertexSum N K v .gauge 0 closed V := by
  dsimp only
  unfold vertexSum
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun x _ => changeData x v .gaugeCt k)
    (fun x _ => changeData x v .gauge 0) (fun x hx => promote_mem x K k v hx)
    (fun x hx => demote_mem x K k v hx) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hv, hl⟩ := (mem_markedData _ _ _ _ _).1 hx
    rw [← hv, ← hl, changeData_back]
  · intro x hx
    obtain ⟨_, hv, hl⟩ := (mem_markedData _ _ _ _ _).1 hx
    rw [← hv, ← hl, changeData_back]
  · intro x hx
    obtain ⟨ho, hv, _⟩ := (mem_markedData _ _ _ _ _).1 hx
    rw [Finset.mul_sum]
    let h := promote_slots v hv
    refine Finset.sum_bij' (fun C _ => slotCast h C)
      (fun C _ => (slotCast h).symm C) ?_ ?_ ?_ ?_ ?_
    · intro C hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (atMark_cast h C v closed).2 (Finset.mem_filter.mp hc).2⟩
    · intro C hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply (atMark_cast h ((slotCast h).symm C) v closed).1
      rw [(slotCast h).apply_symm_apply]
      exact (Finset.mem_filter.mp hc).2
    · intro C _
      exact (slotCast h).symm_apply_apply C
    · intro C _
      exact (slotCast h).apply_symm_apply C
    · intro C hc
      have hc' : atMark C v closed := (Finset.mem_filter.mp hc).2
      dsimp only
      rw [slotCast_sign h C, promoted_limit P Φ D C x.2 v hv K k po pi q a b μ rep
          hB hD hU hU' hd hc'.1 ho]
      ring

private theorem fixedSum_promote (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) (rep : F → F) (N K k : ℕ) (closed : Bool)
    (po pi : Fin nf → Vec) (q : Fin (na + 1) → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin (na + 1) → Fin 4)
    (hB : Blocks Φ rep) (hD : BlockedBelow D rep ((K + 2 * (k + 1)) / 2))
    (hU : Unshifted P Φ nf (na + 1) K po pi q)
    (hU' : Unshifted P Φ nf (na + 1) (K + 2 * (k + 1)) po pi q)
    (hd : ∀ f, D.d₁ f k = D.d₁ Φ.openLine k) :
    let V : WickVal nf na N := fun C g => limitValue P Φ D C g po pi q a b μ
    fixedSum N (K + 2 * (k + 1)) .gaugeCt k closed V =
      ((P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k : ℝ) : ℂ) *
        fixedSum N K .gauge 0 closed V := by
  dsimp only
  rw [fixedSum_vertices, fixedSum_vertices, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ =>
    vertexSum_promote P Φ D rep N K k v closed po pi q a b μ hB hD hU hU' hd

private theorem fixedSum_zero (N K : ℕ) (kind : Wick.VertexKind) (k : ℕ)
    (closed : Bool) (V : WickVal nf na N) (h : K < N) :
    fixedSum N K kind k closed V = 0 := by
  unfold fixedSum
  refine Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun g hg => ?_
  have hh := vertexCount_le_order g
  rw [(mem_grades g K).mp hg] at hh
  omega

/-- The marked vertex counterterm sum is the marked ordinary sum of the reduced charge
order multiplied by the common vertex-renormalization coefficient. All vertex labels,
fermion signs, factorials and loop routings are accounted for. -/
theorem counterterm_bookkeeping : CountertermBookkeeping (F := F) (nf := nf) (na := na) := by
  intro P Φ D rep K k closed po pi q a b μ ν hB hD hU' hU hd
  let V (N : ℕ) : WickVal nf na N :=
    fun C g => limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
  let c : ℂ := ((P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k : ℝ) : ℂ)
  have hct :
      countertermPart P Φ D (K + 2 * (k + 1)) k closed po pi q a b μ ν =
        ∑ N ∈ Finset.range (K + 2 * (k + 1) + 1),
          (N.factorial : ℂ)⁻¹ * fixedSum N (K + 2 * (k + 1)) .gaugeCt k closed (V N) := rfl
  have hg : fullOrdinaryPart P Φ D K closed po pi q a b μ ν =
      ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
        fixedSum N K .gauge 0 closed (V N) := by
    unfold fullOrdinaryPart weightedSum fixedSum grades
    simp only [markedSel_gauge, V]
  rw [hct, hg]
  have hsum :
      (∑ N ∈ Finset.range (K + 2 * (k + 1) + 1),
        (N.factorial : ℂ)⁻¹ * fixedSum N (K + 2 * (k + 1)) .gaugeCt k closed (V N)) =
      ∑ N ∈ Finset.range (K + 2 * (k + 1) + 1),
        (N.factorial : ℂ)⁻¹ * (c * fixedSum N K .gauge 0 closed (V N)) := by
    refine Finset.sum_congr rfl fun N _ => congrArg ((N.factorial : ℂ)⁻¹ * ·) ?_
    exact fixedSum_promote P Φ D rep N K k closed po pi (Fin.snoc q 0) a b
      (Fin.snoc μ ν) hB hD hU hU' hd
  rw [hsum]
  have hs : (∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
      fixedSum N K .gauge 0 closed (V N)) =
      ∑ N ∈ Finset.range (K + 2 * (k + 1) + 1), (N.factorial : ℂ)⁻¹ *
        fixedSum N K .gauge 0 closed (V N) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro N _ hNK
    have hNK' : K < N := by simp only [Finset.mem_range, not_lt] at hNK; omega
    rw [fixedSum_zero N K .gauge 0 closed (V N) hNK', mul_zero]
  rw [hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun N _ => by ring

end

end QED.Textbook.Insertion

end
