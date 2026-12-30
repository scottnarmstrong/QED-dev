/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertBookGrade
public import QED.Textbook.InsertContactInverse
public import QED.Textbook.InsertContactIntegral

/-!
# Bijection of the graded kinetic and ordinary marked graphs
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

private theorem contactGrade_change (g : Grading κ) (v : Fin N) :
    contactGrade v g = changeGrade g v .gauge 0 := by
  apply grade_ext
  intro u
  by_cases h : u = v
  · subst u
    exact (contactGrade_probe v g).trans (by
      have he := changeGrade_at g v .gauge 0
      simp only [ite_true] at he
      exact he.symm)
  · exact (contactGrade_level v g u h).trans (changeGrade_away g .gauge 0 h).symm

private theorem restoreOrder (g : Grading κ) (v : Fin N) (hv : κ v = .gauge) (k : ℕ) :
    gradedOrder (changeKind κ v .fermionCt) (changeGrade g v .fermionCt k) + 1 =
      gradedOrder κ g + 2 * (k + 1) := by
  rw [gradedOrder_levels, gradedOrder_levels]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  have he : (∑ t ∈ Finset.univ.erase v,
      ((changeKind κ v .fermionCt t).order + 2 * level (changeGrade g v .fermionCt k) t)) =
      ∑ t ∈ Finset.univ.erase v, ((κ t).order + 2 * level g t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hn := (Finset.mem_erase.mp ht).1
    rw [changeKind_away _ _ hn, changeGrade_away _ _ _ hn]
  rw [he, changeKind_at, changeGrade_at, hv]
  have hlevel : level g v = 0 := by simp [level, hv]
  rw [hlevel]
  simp only [Wick.VertexKind.order, reduceCtorEq, ite_false]
  omega

private theorem contactDemote_mem (x : GradeData N) (K k : ℕ) (v : Fin N)
    (hx : x ∈ markedData N K v .fermionCt k) :
    changeData x v .gauge 0 ∈ markedData N (K + 1 - 2 * (k + 1)) v .gauge 0 := by
  obtain ⟨ho, hv, hl⟩ := (mem_markedData _ _ _ _ _).1 hx
  refine (mem_markedData _ _ _ _ _).2 ⟨?_, changeKind_at _ _ _, ?_⟩
  · change gradedOrder (contactKinds x.1 v) (changeGrade x.2 v .gauge 0) = _
    rw [← contactGrade_change, contactGrade_order v hv, ho, hl]
  · simp [changeData, changeGrade_at]

private theorem contactRestore_mem (x : GradeData N) (K k : ℕ) (v : Fin N)
    (hk : 2 * (k + 1) ≤ K)
    (hx : x ∈ markedData N (K + 1 - 2 * (k + 1)) v .gauge 0) :
    changeData x v .fermionCt k ∈ markedData N K v .fermionCt k := by
  obtain ⟨ho, hv, _⟩ := (mem_markedData _ _ _ _ _).1 hx
  refine (mem_markedData _ _ _ _ _).2 ⟨?_, changeKind_at _ _ _, ?_⟩
  · have he := restoreOrder x.2 v hv k
    change gradedOrder (changeKind x.1 v .fermionCt) (changeGrade x.2 v .fermionCt k) = K
    omega
  · simp [changeData, changeGrade_at]

private def sourceAt (C : Contraction nf na κ) (v : Fin N) (closed : Bool) : Prop :=
  IsOnePI C ∧ ∃ t : Wick.FermionVertex κ, t.1 = v ∧ (tag C (.inr t)).isSome = closed

private def targetAt (B : Contraction nf (na + 1) κ) (v : Fin N) (closed : Bool) : Prop :=
  IsOnePI B ∧ ∃ (t : Wick.FermionVertex κ) (s : Wick.PhotonSlot κ),
    t.1 = v ∧ s.1 = v ∧ B.1.2 (.inl (Fin.last na)) = .inr s ∧
      (tag B (.inr t)).isSome = closed

private theorem contactTag_closed (v : Fin N) (hv : κ v = .fermionCt)
    (C : Contraction nf na κ) (t : Wick.FermionVertex κ) :
    (tag (contactGraph v hv C) (.inr (contactFermion v hv t))).isSome =
      (tag C (.inr t)).isSome := by
  rw [← contactSpin_internal (nf := nf) v hv, contactTag]
  cases tag C (.inr t) <;> rfl

private theorem contactAt_iff (C : Contraction nf na κ) (v : Fin N) (hv : κ v = .fermionCt)
    (closed : Bool) : targetAt (contactGraph v hv C) v closed ↔ sourceAt C v closed := by
  unfold targetAt sourceAt
  rw [contactOnePI_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, s, ht, hs, hp, hz⟩
    obtain ⟨u, rfl⟩ := (contactFermion v hv).surjective t
    exact ⟨u, ht, (contactTag_closed v hv C u).symm.trans hz⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨contactFermion v hv t, contactNewPhoton κ v, ht, rfl,
      contactGraph_probe v hv C, (contactTag_closed v hv C t).trans hz⟩

private theorem targetAt_unique {B : Contraction nf (na + 1) κ} {v u : Fin N}
    {closed : Bool} (hv : targetAt B v closed) (hu : targetAt B u closed) : v = u := by
  obtain ⟨_, t, s, ht, hs, hp, _⟩ := hv
  obtain ⟨_, t', s', ht', hs', hp', _⟩ := hu
  exact hs.symm.trans ((congrArg Sigma.fst (Sum.inr.inj (hp.symm.trans hp'))).trans hs')

private theorem targetAt_surjective (v : Fin N) (hv : κ v = .fermionCt)
    (B : Contraction nf (na + 1) (contactKinds κ v)) (closed : Bool)
    (hB : targetAt B v closed) :
    ∃ C : Contraction nf na κ, sourceAt C v closed ∧ contactGraph v hv C = B := by
  have hB' := hB
  obtain ⟨_, t, s, ht, hs, hp, hz⟩ := hB
  rw [contactPhoton_at v s hs] at hp
  obtain ⟨C, rfl⟩ := contactGraph_surjective v hv B hp
  exact ⟨C, (contactAt_iff C v hv closed).mp hB', rfl⟩

variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (po pi : Fin nf → Vec) (q : Fin na → Vec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4)

private def sourceVertexSum (N K : ℕ) (v : Fin N) (k : ℕ) (closed : Bool) : ℂ :=
  ∑ x ∈ markedData N K v .fermionCt k,
    ∑ C ∈ (Finset.univ : Finset (Contraction nf na x.1)).filter
        (fun C => sourceAt C v closed),
      ((fermionSign C : ℤ) : ℂ) *
        contactVertexValue P Φ D C x.2 po pi q a b μ ν v closed

private def targetVertexSum (N K : ℕ) (v : Fin N) (closed : Bool) : ℂ :=
  ∑ x ∈ markedData N K v .gauge 0,
    ∑ B ∈ (Finset.univ : Finset (Contraction nf (na + 1) x.1)).filter
        (fun B => targetAt B v closed),
      ((fermionSign B : ℤ) : ℂ) *
        limitValue P Φ D B x.2 po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)

omit [DecidableEq F] in
private theorem sourceVertexValue (C : Contraction nf na κ) (g : Grading κ)
    (v : Fin N) (hv : κ v = .fermionCt) (k : ℕ) (hl : level g v = k) (closed : Bool)
    (hc : sourceAt C v closed) :
    contactVertexValue P Φ D C g po pi q a b μ ν v closed =
      ((P.e ^ (2 * (k + 1)) * D.d₂ Φ.openLine k : ℝ) : ℂ) *
        limitValue P Φ D (contactGraph v hv C) (changeGrade g v .gauge 0)
          po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) := by
  rw [contactVertexValue, dite_eq_left hv]
  obtain ⟨_, t, ht, hz⟩ := hc
  have he : t = ⟨v, by simp [hv]⟩ := Subtype.ext ht
  rw [← he, ite_eq_left hz, hl, contactGrade_change]

omit [DecidableEq F] in
private theorem vertexSum_contact (N K k : ℕ) (v : Fin N) (closed : Bool)
    (hk : 2 * (k + 1) ≤ K) :
    sourceVertexSum P Φ D po pi q a b μ ν N K v k closed =
      ((P.e ^ (2 * (k + 1)) * D.d₂ Φ.openLine k : ℝ) : ℂ) *
        targetVertexSum P Φ D po pi q a b μ ν N (K + 1 - 2 * (k + 1)) v closed := by
  unfold sourceVertexSum targetVertexSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun x _ => changeData x v .gauge 0)
    (fun x _ => changeData x v .fermionCt k)
    (fun x hx => contactDemote_mem x K k v hx)
    (fun x hx => contactRestore_mem x K k v hk hx) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hv, hl⟩ := (mem_markedData _ _ _ _ _).1 hx
    rw [← hv, ← hl, changeData_back]
  · intro x hx
    obtain ⟨_, hv, hl⟩ := (mem_markedData _ _ _ _ _).1 hx
    rw [← hv, ← hl, changeData_back]
  · intro x hx
    obtain ⟨ho, hv, hl⟩ := (mem_markedData _ _ _ _ _).1 hx
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun C _ => contactGraph v hv C) ?_ ?_ ?_ ?_
    · intro C hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (contactAt_iff C v hv closed).2 (Finset.mem_filter.mp hc).2⟩
    · intro C _ C' _ h
      exact contactGraph_injective v hv h
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      obtain ⟨C, hc, rfl⟩ := targetAt_surjective v hv B closed hB
      exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
    · intro C hc
      rw [sourceVertexValue P Φ D po pi q a b μ ν C x.2 v hv k hl closed
        (Finset.mem_filter.mp hc).2]
      change _ = _ * (((fermionSign (contactGraph v hv C) : ℤ) : ℂ) *
        limitValue P Φ D (contactGraph v hv C) (changeGrade x.2 v .gauge 0)
          po pi (Fin.snoc q 0) a b (Fin.snoc μ ν))
      have hs := contactGraph_sign v hv C
      simp only [hs]
      ring

private def targetFixedSum (N K : ℕ) (closed : Bool) : ℂ :=
  ∑ x ∈ gradeData N K,
    ∑ B ∈ (Finset.univ : Finset (Contraction nf (na + 1) x.1)).filter
        (fun B => IsOnePI B ∧ markedKind B .gauge closed),
      ((fermionSign B : ℤ) : ℂ) *
        limitValue P Φ D B x.2 po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)

private theorem targetMark_iff (B : Contraction nf (na + 1) κ) (g : Grading κ)
    (closed : Bool) :
    IsOnePI B ∧ markedKind B .gauge closed ↔
      ∃ v, (κ v = .gauge ∧ level g v = 0) ∧ targetAt B v closed := by
  constructor
  · rintro ⟨hc, t, s, hs, hp, hk, hz⟩
    exact ⟨t.1, ⟨hk, by simp [level, hk]⟩, hc, t, s, rfl, hs, hp, hz⟩
  · rintro ⟨v, ⟨hk, hl⟩, hc, t, s, ht, hs, hp, hz⟩
    exact ⟨hc, t, s, hs.trans ht.symm, hp, ht ▸ hk, hz⟩

private theorem targetMark_sum (B : Contraction nf (na + 1) κ) (g : Grading κ)
    (closed : Bool) (W : ℂ) :
    (if IsOnePI B ∧ markedKind B .gauge closed then W else 0) =
      ∑ v, if (κ v = .gauge ∧ level g v = 0) ∧ targetAt B v closed then W else 0 := by
  by_cases h : IsOnePI B ∧ markedKind B .gauge closed
  · obtain ⟨v, hv, hm⟩ := (targetMark_iff B g closed).1 h
    rw [ite_eq_left h, Finset.sum_eq_single v]
    · rw [ite_eq_left ⟨hv, hm⟩]
    · intro u _ hu
      rw [ite_eq_right]
      exact fun hx => hu (targetAt_unique hx.2 hm)
    · simp
  · rw [ite_eq_right h]
    symm
    exact Finset.sum_eq_zero fun v _ => ite_eq_right fun hv =>
      h ((targetMark_iff B g closed).2 ⟨v, hv⟩)

omit [DecidableEq F] in
private theorem targetFixed_vertices (N K : ℕ) (closed : Bool) :
    targetFixedSum P Φ D po pi q a b μ ν N K closed =
      ∑ v, targetVertexSum P Φ D po pi q a b μ ν N K v closed := by
  unfold targetFixedSum targetVertexSum
  simp only [Finset.sum_filter]
  have hh (x : GradeData N) :
      (∑ B : Contraction nf (na + 1) x.1,
        if IsOnePI B ∧ markedKind B .gauge closed then
          ((fermionSign B : ℤ) : ℂ) *
            limitValue P Φ D B x.2 po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) else 0) =
      ∑ v, ∑ B : Contraction nf (na + 1) x.1,
        if (x.1 v = .gauge ∧ level x.2 v = 0) ∧ targetAt B v closed then
          ((fermionSign B : ℤ) : ℂ) *
            limitValue P Φ D B x.2 po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun B _ => targetMark_sum B x.2 closed _
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold markedData
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.1 v = .gauge ∧ level x.2 v = 0 <;> simp [h]

omit [DecidableEq F] in
private theorem targetFixed_zero (N K : ℕ) (closed : Bool) (h : K < N) :
    targetFixedSum P Φ D po pi q a b μ ν N K closed = 0 := by
  unfold targetFixedSum
  refine Finset.sum_eq_zero fun x hx => ?_
  have ho := (mem_gradeData x K).mp hx
  have hn := vertexCount_le_order x.2
  omega

omit [DecidableEq F] in
private theorem ordinaryFixed (K : ℕ) (closed : Bool) :
    fullOrdinaryPart P Φ D K closed po pi q a b μ ν =
      ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
        targetFixedSum P Φ D po pi q a b μ ν N K closed := by
  unfold fullOrdinaryPart weightedSum targetFixedSum gradeData grades
  simp only [Finset.sum_sigma]

private def sourceFixedSum (N K : ℕ) (closed : Bool) : ℂ :=
  ∑ x ∈ gradeData N K,
    ∑ C ∈ (Finset.univ : Finset (Contraction nf na x.1)).filter (fun C => IsOnePI C),
      ((fermionSign C : ℤ) : ℂ) *
        integratedInsertions P Φ D C x.2 po pi q a b μ ν closed true

omit [DecidableEq F] in
private theorem sourceVertex_partition (C : Contraction nf na κ) (g : Grading κ)
    (K : ℕ) (v : Fin N) (hg : gradedOrder κ g = K) (hc : IsOnePI C)
    (closed : Bool) :
    ((fermionSign C : ℤ) : ℂ) * contactVertexValue P Φ D C g po pi q a b μ ν v closed =
      ∑ k ∈ Finset.range (K / 2),
        if (κ v = .fermionCt ∧ level g v = k) ∧ sourceAt C v closed then
          ((fermionSign C : ℤ) : ℂ) *
            contactVertexValue P Φ D C g po pi q a b μ ν v closed else 0 := by
  by_cases ht : κ v = .fermionCt
  · have hk : level g v ∈ Finset.range (K / 2) := by
      have hb := contactLevel_bound g v ht
      rw [Finset.mem_range]
      omega
    by_cases hz : sourceAt C v closed
    · simp only [ht, true_and, hz, and_true]
      rw [Finset.sum_ite_eq, ite_eq_left hk]
    · have hv : contactVertexValue P Φ D C g po pi q a b μ ν v closed = 0 := by
        rw [contactVertexValue, dite_eq_left ht, ite_eq_right]
        exact fun hs => hz ⟨hc, ⟨v, by simp [ht]⟩, rfl, hs⟩
      simp [hz, hv]
  · simp [ht, contactVertexValue]

private theorem sourceMark_sum (C : Contraction nf na κ) (g : Grading κ)
    (K : ℕ) (hg : gradedOrder κ g = K) (closed : Bool) (rep : F → F)
    (he : 0 < nf + na) (hB : Blocks Φ rep) (hD : BlockedBelow D rep ((K + 1) / 2))
    (hshare : ∀ f k, 2 * (k + 1) ≤ K → D.d₂ f k = D.d₂ Φ.openLine k)
    (hU : Unshifted P Φ nf na K po pi q) :
    (if IsOnePI C then ((fermionSign C : ℤ) : ℂ) *
      integratedInsertions P Φ D C g po pi q a b μ ν closed true else 0) =
      ∑ k ∈ Finset.range (K / 2), ∑ v,
        if (κ v = .fermionCt ∧ level g v = k) ∧ sourceAt C v closed then
          ((fermionSign C : ℤ) : ℂ) *
            contactVertexValue P Φ D C g po pi q a b μ ν v closed else 0 := by
  by_cases hc : IsOnePI C
  · rw [ite_eq_left hc, integratedContacts_vertices P Φ D C g po pi q a b μ ν rep closed
      hc he hB (by rwa [hg]) (hU C g hc hg) (by rwa [hg]), Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range (K / 2))]
    exact Finset.sum_congr rfl fun v _ =>
      sourceVertex_partition P Φ D po pi q a b μ ν C g K v hg hc closed
  · simp [hc, sourceAt]

private theorem sourceFixed_vertices (N K : ℕ) (closed : Bool) (rep : F → F)
    (he : 0 < nf + na) (hB : Blocks Φ rep) (hD : BlockedBelow D rep ((K + 1) / 2))
    (hshare : ∀ f k, 2 * (k + 1) ≤ K → D.d₂ f k = D.d₂ Φ.openLine k)
    (hU : Unshifted P Φ nf na K po pi q) :
    sourceFixedSum P Φ D po pi q a b μ ν N K closed =
      ∑ k ∈ Finset.range (K / 2), ∑ v,
        sourceVertexSum P Φ D po pi q a b μ ν N K v k closed := by
  unfold sourceFixedSum sourceVertexSum
  simp only [Finset.sum_filter]
  let T := fun (x : GradeData N) (C : Contraction nf na x.1) (k : ℕ) (v : Fin N) =>
    if (x.1 v = .fermionCt ∧ level x.2 v = k) ∧ sourceAt C v closed then
      ((fermionSign C : ℤ) : ℂ) *
        contactVertexValue P Φ D C x.2 po pi q a b μ ν v closed else 0
  have hh : (∑ x ∈ gradeData N K, ∑ C : Contraction nf na x.1,
      if IsOnePI C then ((fermionSign C : ℤ) : ℂ) *
        integratedInsertions P Φ D C x.2 po pi q a b μ ν closed true else 0) =
      ∑ x ∈ gradeData N K, ∑ C : Contraction nf na x.1,
        ∑ k ∈ Finset.range (K / 2), ∑ v, T x C k v := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun C _ => ?_
    exact sourceMark_sum P Φ D po pi q a b μ ν C x.2 K (mem_gradeData x K |>.mp hx)
      closed rep he hB hD hshare hU
  rw [hh]
  have hs (x : GradeData N) :
      (∑ C : Contraction nf na x.1, ∑ k ∈ Finset.range (K / 2), ∑ v, T x C k v) =
      ∑ k ∈ Finset.range (K / 2), ∑ v, ∑ C : Contraction nf na x.1, T x C k v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  simp_rw [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold markedData
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x.1 v = .fermionCt ∧ level x.2 v = k <;> simp [T, hx]

omit [DecidableEq F] in
private theorem sourceWeighted (K : ℕ) (closed : Bool) :
    weightedSum nf na K (fun C _ => IsOnePI C)
      (fun C g => integratedInsertions P Φ D C g po pi q a b μ ν closed true) =
      ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
        sourceFixedSum P Φ D po pi q a b μ ν N K closed := by
  unfold weightedSum sourceFixedSum gradeData grades
  simp only [Finset.sum_sigma]

/-- The sum of kinetic contact insertions at each charge order equals the ordinary
marked photon sums of lower orders multiplied by their common kinetic-counterterm
coefficients. The original fermionic sign and all labelled Wick weights are preserved. -/
theorem contact_insertion : ContactInsertion (F := F) (nf := nf) (na := na) := by
  intro P Φ D rep K closed po pi q a b μ ν he hB hD hshare hU _hm
  rw [sourceWeighted]
  simp_rw [sourceFixed_vertices P Φ D po pi q a b μ ν _ K closed rep
    he hB hD hshare hU]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 2 * (k + 1) ≤ K := by
    rw [Finset.mem_range] at hk
    omega
  let d : ℂ := ((P.e ^ (2 * (k + 1)) * D.d₂ Φ.openLine k : ℝ) : ℂ)
  let J := K + 1 - 2 * (k + 1)
  have hn (N : ℕ) :
      (∑ v : Fin N, (N.factorial : ℂ)⁻¹ *
        sourceVertexSum P Φ D po pi q a b μ ν N K v k closed) =
      d * ((N.factorial : ℂ)⁻¹ * targetFixedSum P Φ D po pi q a b μ ν N J closed) := by
    rw [targetFixed_vertices, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [vertexSum_contact P Φ D po pi q a b μ ν N K k v closed hk']
    dsimp only [d, J]
    ring
  simp_rw [hn]
  rw [← Finset.mul_sum, ordinaryFixed]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro N hN hNJ
  have hn' : J < N := by
    dsimp [J] at *
    simp only [Finset.mem_range, not_lt] at hNJ
    omega
  rw [targetFixed_zero P Φ D po pi q a b μ ν N J closed hn', mul_zero]

end

end QED.Textbook.Insertion

end
