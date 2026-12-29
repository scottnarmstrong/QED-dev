/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions
public import QED.FourLoop.GroupV.HardLimit.MatchingTrace
import QED.FourLoop.GroupV.HardLimit.SlowPairings
import QED.FourLoop.GroupV.HardLimit.WordLemmas
import QED.FourLoop.GroupV.WordPlacement

/-!
# The derivative of the vector part of a line

`hasDerivAt_mul_vectorPart`: the derivative of `x * vectorPart` in the length `x` of the line `e` is
the integrand of the number `a` plus `x` times the integrand of the word with the external vertex in
the line `e`.

The integrand `vectorPart` is a sum over the matchings with one open line
(`vectorPart_eq_openMoment`). The derivative of a pairing in the length of `e` replaces the pairing
by a product of two pairings with `e` (`hasDerivAt_edgePairing`), so the derivative is a sum over
matchings with a marked edge. The word with the external vertex in `e` has two lines in place of
`e`, before and after the vertex (`oldLine`, `newLine`). In its trace the two factors of these lines
are contracted (`splitTrace_paired`, `splitTrace_add_swap`), and `sum_contractions` compares the
sums.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical
open QED.DimReg.FormalTrace (Factor.sub Letter.sub Letter.put rename countF_append countF_idx
    countF_nil wordTrace_rename)
open scoped Matrix

namespace QED.FourLoop.GroupV.Word.Matching

noncomputable section

section Matchings

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The matchings in which exactly the lines of `X` are open. -/
private def matchingsExcept (X : Finset α) : Finset (Finset (Sym2 α)) :=
  Finset.univ.filter fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a ∈ X

/-- The members of this set. -/
@[simp] private theorem mem_matchingsExcept {E : Finset (Sym2 α)} {X : Finset α} :
    E ∈ matchingsExcept X ↔ IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a ∈ X := by
  simp [matchingsExcept]

omit [Fintype α] in

/-- One more edge gives its two ends to the lines with an edge. -/
private theorem matchedLines_insert_edge (E : Finset (Sym2 α)) (a b : α) :
    matchedLines (insert s(a, b) E) = insert a (insert b (matchedLines E)) := by
  ext x
  simp [matchedLines, Finset.biUnion_insert, or_assoc]

/-- An edge between two open lines gives a matching without these open lines. -/
private theorem insert_mem_matchingsExcept {E : Finset (Sym2 α)} {X : Finset α} {a b : α}
    (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b)
    (hE : E ∈ matchingsExcept (insert a (insert b X))) :
    insert s(a, b) E ∈ matchingsExcept X := by
  obtain ⟨hE, hX⟩ := mem_matchingsExcept.mp hE
  have hEa : a ∉ matchedLines E := (hX a).mpr (by simp)
  have hEb : b ∉ matchedLines E := (hX b).mpr (by simp)
  rw [mem_matchingsExcept]
  constructor
  · rw [← Finset.singleton_union]
    apply IsMatching.union
    · constructor
      · intro x hx
        rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp hx) with h | h
        · exact hab (h.1.symm.trans h.2)
        · exact hab (h.2.symm.trans h.1)
      · intro x y z hy hz
        exact Sym2.congr_right.mp ((Finset.mem_singleton.mp hy).trans
          (Finset.mem_singleton.mp hz).symm)
    · exact hE
    · rw [show ({s(a, b)} : Finset (Sym2 α)) = insert s(a, b) ∅ from rfl,
        matchedLines_insert_edge]
      rw [show matchedLines (∅ : Finset (Sym2 α)) = ∅ by simp [matchedLines],
        Finset.disjoint_insert_left, Finset.disjoint_insert_left]
      exact ⟨hEa, hEb, by simp⟩
  · intro x
    rw [matchedLines_insert_edge]
    by_cases hxa : x = a
    · subst x; simp [ha]
    by_cases hxb : x = b
    · subst x; simp [hb]
    simpa [hxa, hxb] using hX x

/-- Without an edge its two ends are open. -/
private theorem erase_mem_matchingsExcept {E : Finset (Sym2 α)} {X : Finset α} {a b : α}
    (hE : E ∈ matchingsExcept X) (hu : s(a, b) ∈ E) :
    E.erase s(a, b) ∈ matchingsExcept (insert a (insert b X)) := by
  obtain ⟨hvalid, hX⟩ := mem_matchingsExcept.mp hE
  refine mem_matchingsExcept.mpr ⟨hvalid.mono (Finset.erase_subset _ _), fun x => ?_⟩
  have hbound (y : α) (hy : y ∈ s(a, b)) : y ∉ matchedLines (E.erase s(a, b)) := by
    intro hym
    obtain ⟨v, hv⟩ := mem_matchedLines.mp hym
    exact (Finset.ne_of_mem_erase hv)
      (IsMatching.eq_of_mem hvalid (Finset.mem_of_mem_erase hv) hu y (Sym2.mem_mk_left _ _) hy)
  by_cases hxa : x = a
  · subst x; simp [hbound a (Sym2.mem_mk_left _ _)]
  by_cases hxb : x = b
  · subst x; simp [hbound b (Sym2.mem_mk_right _ _)]
  simp only [Finset.mem_insert, hxa, hxb, false_or, ← hX]
  constructor
  · intro hn hv
    obtain ⟨y, hy⟩ := mem_matchedLines.mp hv
    apply hn
    refine mem_matchedLines.mpr ⟨y, Finset.mem_erase.mpr ⟨?_, hy⟩⟩
    intro h
    have hx := h ▸ Sym2.mem_mk_left x y
    exact (Sym2.mem_iff.mp hx).elim hxa hxb
  · exact fun hn hv => hn (matchedLines_mono (Finset.erase_subset _ _) hv)

/-- **A sum over matchings, by the partner of the line `a`.** -/
private theorem sum_matchings_by_partner (X : Finset α) (a : α) (ha : a ∉ X)
    (T : Finset (Sym2 α) → ℝ) :
    (∑ M ∈ matchingsExcept X, T M) =
      ∑ b ∈ Finset.univ \ insert a X, ∑ E ∈ matchingsExcept (insert a (insert b X)),
        T (insert s(a, b) E) := by
  classical
  rw [Finset.sum_sigma' _ _ (fun b E => T (insert s(a, b) E))]
  symm
  refine Finset.sum_bij (fun (p : Σ _ : α, Finset (Sym2 α)) _ => insert s(a, p.1) p.2)
    ?_ ?_ ?_ (by simp)
  · rintro ⟨b, E⟩ hp
    obtain ⟨hb, hE⟩ := Finset.mem_sigma.mp hp
    have hn := (Finset.mem_sdiff.mp hb).2
    exact insert_mem_matchingsExcept ha (fun h => hn (Finset.mem_insert_of_mem h))
      (Ne.symm (fun h => hn (Finset.mem_insert.mpr (Or.inl h)))) hE
  · rintro ⟨b, E⟩ hp ⟨g, D⟩ hq he
    obtain ⟨_, hE⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_, hD⟩ := Finset.mem_sigma.mp hq
    have hb' : b ∉ insert a X := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).1).2
    have hba : b ≠ a := fun h => hb' (Finset.mem_insert.mpr (Or.inl h))
    have hbX : b ∉ X := fun h => hb' (Finset.mem_insert_of_mem h)
    have hV := (mem_matchingsExcept.mp (insert_mem_matchingsExcept ha hbX hba.symm hE)).1
    have hb : s(a, b) ∈ insert s(a, b) E := Finset.mem_insert_self _ _
    have hg : s(a, g) ∈ insert s(a, b) E := he.symm ▸ Finset.mem_insert_self _ _
    have hbg := hV.2 a b g hb hg
    subst g
    have hn {U : Finset (Sym2 α)} (hU : U ∈ matchingsExcept (insert a (insert b X))) :
        s(a, b) ∉ U := fun h => (mem_matchingsExcept.mp hU).2 a |>.mpr
            (Finset.mem_insert_self _ _) <|
          mem_matchedLines.mpr ⟨b, h⟩
    have hED : E = D := by
      simpa [Finset.erase_insert (hn hE), Finset.erase_insert (hn hD)] using
        congrArg (fun U : Finset (Sym2 α) => U.erase s(a, b)) he
    subst D
    rfl
  · intro M hM
    obtain ⟨hV, hX⟩ := mem_matchingsExcept.mp hM
    have hMa : a ∈ matchedLines M := not_not.mp (mt (hX a).mp ha)
    obtain ⟨b, hb⟩ := mem_matchedLines.mp hMa
    have hba : b ≠ a := by rintro rfl; exact hV.1 _ hb
    have hMb : b ∈ matchedLines M := mem_matchedLines.mpr ⟨a, Sym2.eq_swap ▸ hb⟩
    have hbX : b ∉ X := mt (hX b).mpr (not_not_intro hMb)
    refine ⟨⟨b, M.erase s(a, b)⟩, Finset.mem_sigma.mpr ⟨?_, erase_mem_matchingsExcept hM hb⟩,
      Finset.insert_erase hb⟩
    simp [hba, hbX]

/-- The lines with an edge are all lines that are not in `X`. -/
private theorem matchedLines_eq_compl {M : Finset (Sym2 α)} {X : Finset α}
    (hM : M ∈ matchingsExcept X) :
    matchedLines M = Finset.univ \ X := by
  ext a
  simpa using not_congr ((mem_matchingsExcept.mp hM).2 a)

omit [Fintype α] [DecidableEq α] in

/-- A sum over the lines with an edge counts each edge twice. -/
private theorem sum_ends_eq_two_mul (M : Finset (Sym2 α)) (hM : IsMatching M) (T : Sym2 α → ℝ) :
    (∑ f ∈ matchedLines M, T s(f, partner M f)) = ∑ u ∈ M, 2 * T u := by
  let _ : DecidableEq α := Classical.decEq α
  unfold matchedLines
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro u hu
    induction u using Sym2.ind with
    | _ a b =>
      have hab := ((mem_iff_partner hM a b).mp hu).2
      have ha := partner_of_mem hM hu
      have hb := partner_of_mem hM (Sym2.eq_swap ▸ hu : s(b, a) ∈ M)
      have hu' : (s(a, b) : Sym2 α).toFinset = {a, b} := by
        ext i
        simp [Sym2.mem_iff]
      rw [hu', Finset.sum_insert (by simpa using hab), Finset.sum_singleton, ha, hb]
      rw [Sym2.eq_swap (a := b) (b := a), two_mul]
  · intro u hu v hv hne
    apply Finset.disjoint_left.mpr
    intro a hau hav
    exact hne (IsMatching.eq_of_mem hM hu hv a (Sym2.mem_toFinset.mp hau)
        (Sym2.mem_toFinset.mp hav))

omit [Fintype α] in

/-- A sum over pairs of different lines can be taken in the other order. -/
private theorem sum_offDiag_comm (S : Finset α) (F : α → α → ℝ) :
    (∑ f ∈ S, ∑ g ∈ S.erase f, F f g) = ∑ f ∈ S, ∑ g ∈ S.erase f, F g f := by
  have h (f : α) : S.erase f = S.filter (· ≠ f) := by ext g; simp [and_comm]
  simp_rw [h, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [ne_comm]

/-- The product of the weights of the edges. -/
private def edgeProduct (K : Sym2 α → ℝ) (M : Finset (Sym2 α)) : ℝ := ∏ u ∈ M, K u

omit [Fintype α] in

/-- One more edge gives one more factor. -/
private theorem edgeProduct_insert (K : Sym2 α → ℝ) {M : Finset (Sym2 α)} {a b : α}
    (ha : a ∉ matchedLines M) :
    edgeProduct K (insert s(a, b) M) = K s(a, b) * edgeProduct K M := by
  exact Finset.prod_insert (fun h => ha (mem_matchedLines.mpr ⟨b, h⟩))

/-- The weight of an edge after the derivative: the product of the weights from its two ends to the
line `e`. -/
private def markedPairing (K : Sym2 α → ℝ) (e : α) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun f g => K s(e, f) * K s(e, g), fun _ _ => mul_comm _ _⟩

omit [Fintype α] [DecidableEq α] in

/-- The value for the edge of two lines. -/
@[simp] private theorem markedPairing_mk (K : Sym2 α → ℝ) (e f g : α) :
    markedPairing K e s(f, g) = K s(e, f) * K s(e, g) := rfl

/-- The sum over the matchings with the open lines `z` and `f`, with traces `p f`. -/
private def openMoment (K : Sym2 α → ℝ) (p : α → Finset (Sym2 α) → ℝ) (z f : α) : ℝ :=
  ∑ M ∈ matchingsExcept {z, f}, edgeProduct K M * p f M

/-- The sum over the matchings with the open lines `z` and `e` in which one edge has the weight
`markedPairing`. -/
private def markedMoment (K : Sym2 α → ℝ) (p : α → Finset (Sym2 α) → ℝ) (z e : α) : ℝ :=
  ∑ M ∈ matchingsExcept {z, e}, ∑ u ∈ M,
    (2 * markedPairing K e u) * edgeProduct K (M.erase u) * p e M

/-- A sum over two lines `f`, `g`, the partners of `z` and `e`, and the matchings of the other
lines. -/
private def sumTwoPartners (z e : α) (T : α → α → Finset (Sym2 α) → ℝ) : ℝ :=
  let S : Finset α := Finset.univ \ {z, e}
  ∑ f ∈ S, ∑ g ∈ S.erase f, ∑ M ∈ matchingsExcept (insert f (insert g {z, e})), T f g M

/-- The two partners can be exchanged. -/
private theorem sumTwoPartners_swap (z e : α) (T : α → α → Finset (Sym2 α) → ℝ) :
    sumTwoPartners z e T = sumTwoPartners z e (fun f g M => T g f M) := by
  unfold sumTwoPartners
  rw [sum_offDiag_comm]
  simp only [Finset.insert_comm]

/-- The sum with a marked edge in this form: the marked edge joins `f` and `g`. -/
private theorem markedMoment_eq (K : Sym2 α → ℝ) (p : α → Finset (Sym2 α) → ℝ) (z e : α) :
    markedMoment K p z e = sumTwoPartners z e (fun f g M =>
      K s(e, f) * K s(e, g) * edgeProduct K M * p e (insert s(f, g) M)) := by
  classical
  let X : Finset α := {z, e}
  let S : Finset α := Finset.univ \ X
  let T (M : Finset (Sym2 α)) (u : Sym2 α) :=
    markedPairing K e u * edgeProduct K (M.erase u) * p e M
  have hS (f : α) : Finset.univ \ insert f X = S.erase f := by
    ext g
    simp [S]
  have expansion :
      markedMoment K p z e =
        ∑ M ∈ matchingsExcept X, ∑ f ∈ S, T M s(f, partner M f) := by
    unfold markedMoment
    refine Finset.sum_congr rfl fun M hM => ?_
    dsimp only [S]
    rw [← matchedLines_eq_compl hM, sum_ends_eq_two_mul M (mem_matchingsExcept.mp hM).1]
    exact Finset.sum_congr rfl fun u _ => by unfold T; ring
  rw [expansion, Finset.sum_comm]
  unfold sumTwoPartners
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfX := (Finset.mem_sdiff.mp hf).2
  rw [sum_matchings_by_partner X f hfX, hS]
  refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun M hM => ?_
  have hfg : f ≠ g := (Finset.ne_of_mem_erase hg).symm
  have hgX := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hg)).2
  have hJ := mem_matchingsExcept.mp (insert_mem_matchingsExcept hfX hgX hfg hM)
  have hEdge : s(f, g) ∉ M := fun h => ((mem_matchingsExcept.mp hM).2 f).mpr (by simp)
    (mem_matchedLines.mpr ⟨g, h⟩)
  rw [partner_of_mem hJ.1 (Finset.mem_insert_self _ _)]
  simp [T, Finset.erase_insert hEdge]

/-- The sums with the open line `f` in this form: `g` is the partner of `e`. -/
private theorem sum_openMoment_eq (K : Sym2 α → ℝ) (p : α → Finset (Sym2 α) → ℝ) {z e : α}
    (hze : z ≠ e) :
    (∑ f ∈ Finset.univ \ {z, e}, K s(e, f) * openMoment K p z f) =
      sumTwoPartners z e (fun f g M =>
        K s(e, f) * K s(e, g) * edgeProduct K M * p f (insert s(e, g) M)) := by
  classical
  unfold openMoment sumTwoPartners
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf' := (Finset.mem_sdiff.mp hf).2
  have hfe : f ≠ e := by simpa using (fun h : f = e => hf' (by simp [h]))
  have heX : e ∉ ({z, f} : Finset α) := by simp [hze.symm, hfe.symm]
  rw [sum_matchings_by_partner {z, f} e heX, Finset.mul_sum]
  have hS : Finset.univ \ insert e ({z, f} : Finset α) =
      (Finset.univ \ ({z, e} : Finset α)).erase f := by ext g; simp; tauto
  rw [hS]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  have hX : insert e (insert g ({z, f} : Finset α)) = insert f (insert g {z, e}) := by
    ext a
    simp
    tauto
  refine Finset.sum_congr (congrArg matchingsExcept hX) fun M hM => ?_
  rw [edgeProduct_insert K (((mem_matchingsExcept.mp hM).2 e).mpr (by simp))]
  ring

/-- The sum over the matchings of all lines: `z` is the partner of `e`, or `z` and `e` have two
partners. -/
private theorem sum_full_matchings_eq (K : Sym2 α → ℝ) (p : α → Finset (Sym2 α) → ℝ)
    (v : Finset (Sym2 α) → ℝ) {z e : α} (hze : z ≠ e) (d : ℝ)
    (hself : ∀ M ∈ matchingsExcept {z, e}, v (insert s(z, e) M) = (d - 2) * p e M) :
    (∑ M ∈ matchingsExcept ∅, edgeProduct K M * v M) =
      (d - 2) * K s(z, e) * openMoment K p z e +
      sumTwoPartners z e (fun f g M =>
        K s(z, f) * K s(e, g) * edgeProduct K M * v (insert s(z, f) (insert s(e, g) M))) := by
  let F (f : α) := ∑ M ∈ matchingsExcept {z, f},
    edgeProduct K (insert s(z, f) M) * v (insert s(z, f) M)
  rw [sum_matchings_by_partner ∅ z (by simp)]
  change (∑ f ∈ Finset.univ \ {z}, F f) = _
  have he : e ∈ Finset.univ \ ({z} : Finset α) := by simp [hze.symm]
  rw [← Finset.sum_erase_add _ F he, add_comm]
  have hS : (Finset.univ \ ({z} : Finset α)).erase e = Finset.univ \ {z, e} := by
    ext f
    simp [and_comm]
  rw [hS]
  congr 1
  · unfold F openMoment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M hM
    rw [hself M hM, edgeProduct_insert K (((mem_matchingsExcept.mp hM).2 z).mpr (by simp))]
    ring
  · unfold sumTwoPartners
    refine Finset.sum_congr rfl fun f hf => ?_
    have hf' := (Finset.mem_sdiff.mp hf).2
    have hfe : f ≠ e := fun h => hf' (by simp [h])
    have heX : e ∉ ({z, f} : Finset α) := by simp [hze.symm, hfe.symm]
    unfold F
    rw [sum_matchings_by_partner {z, f} e heX]
    have hS' : Finset.univ \ insert e ({z, f} : Finset α) =
        (Finset.univ \ ({z, e} : Finset α)).erase f := by ext g; simp; tauto
    rw [hS']
    refine Finset.sum_congr rfl fun g hg => ?_
    have hX : insert e (insert g ({z, f} : Finset α)) = insert f (insert g {z, e}) := by
      ext a
      simp
      tauto
    refine Finset.sum_congr (congrArg matchingsExcept hX) fun M hM => ?_
    have hge : g ≠ e := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hg)).2 (by simp [h])
    have hgz : g ≠ z := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hg)).2 (by simp [h])
    have hgf := Finset.ne_of_mem_erase hg
    have hgX : g ∉ ({z, f} : Finset α) := by simp [hgz, hgf]
    have hJ : insert s(e, g) M ∈ matchingsExcept {z, f} :=
        insert_mem_matchingsExcept heX hgX hge.symm (hX.symm ▸ hM)
    have hz : z ∉ matchedLines (insert s(e, g) M) := ((mem_matchingsExcept.mp hJ).2 z).mpr (by simp)
    rw [edgeProduct_insert K hz, edgeProduct_insert K
        (((mem_matchingsExcept.mp hM).2 e).mpr (by simp))]
    ring

/-- **The sum over the matchings of all lines** by the sums with one open line, if the traces
satisfy the two rules `h₁` and `h₂`. -/
private theorem sum_contractions (K : Sym2 α → ℝ) (p : α → Finset (Sym2 α) → ℝ)
    (v : Finset (Sym2 α) → ℝ) {z e : α} (hze : z ≠ e) (d : ℝ)
    (hcopy : ∀ f, K s(z, f) = K s(e, f))
    (hself : ∀ M ∈ matchingsExcept {z, e}, v (insert s(z, e) M) = (d - 2) * p e M)
    (hmix : ∀ f g, f ∉ ({z, e} : Finset α) → g ∉ ({z, e} : Finset α) → f ≠ g →
      ∀ M ∈ matchingsExcept (insert f (insert g {z, e})),
      v (insert s(z, f) (insert s(e, g) M)) + v (insert s(z, g) (insert s(e, f) M)) =
        -2 * p f (insert s(e, g) M) - 2 * p g (insert s(e, f) M) + 2 * p e (insert s(f, g) M)) :
    (∑ M ∈ matchingsExcept ∅, edgeProduct K M * v M) =
      (d - 2) * K s(e, e) * openMoment K p z e + markedMoment K p z e -
        2 * (∑ f ∈ Finset.univ \ {z, e}, K s(e, f) * openMoment K p z f) := by
  rw [sum_full_matchings_eq K p v hze d hself, markedMoment_eq, sum_openMoment_eq K p hze]
  simp only [hcopy]
  let T (f g : α) (M : Finset (Sym2 α)) :=
    K s(e, f) * K s(e, g) * edgeProduct K M * v (insert s(z, f) (insert s(e, g) M))
  let L (f g : α) (M : Finset (Sym2 α)) :=
    K s(e, f) * K s(e, g) * edgeProduct K M * p f (insert s(e, g) M)
  let R (f g : α) (M : Finset (Sym2 α)) :=
    K s(e, f) * K s(e, g) * edgeProduct K M * p e (insert s(f, g) M)
  change _ + sumTwoPartners z e T = _ + sumTwoPartners z e R - 2 * sumTwoPartners z e L
  have hadd (U W : α → α → Finset (Sym2 α) → ℝ) :
      sumTwoPartners z e (fun f g M => U f g M + W f g M) =
          sumTwoPartners z e U + sumTwoPartners z e W := by
    simp [sumTwoPartners, Finset.sum_add_distrib]
  have hmul (k : ℝ) (U : α → α → Finset (Sym2 α) → ℝ) :
      sumTwoPartners z e (fun f g M => k * U f g M) = k * sumTwoPartners z e U := by
    simp only [sumTwoPartners, Finset.mul_sum]
  have h :
      sumTwoPartners z e (fun f g M => T f g M + T g f M) =
        sumTwoPartners z e (fun f g M => -2 * L f g M + -2 * L g f M + 2 * R f g M) := by
    unfold sumTwoPartners
    refine Finset.sum_congr rfl fun f hf =>
      Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun M hM => ?_
    have hm := hmix f g (Finset.mem_sdiff.mp hf).2
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hg)).2 (Finset.ne_of_mem_erase hg).symm M hM
    dsimp only [T, L, R]
    linear_combination K s(e, f) * K s(e, g) * edgeProduct K M * hm
  rw [hadd, hadd, hadd, hmul, hmul, hmul, ← sumTwoPartners_swap z e T,
      ← sumTwoPartners_swap z e L] at h
  linarith

end Matchings

section Draw

variable (c : PhotonWord) (a : Fin (lineCount c))

/-- The lines of the word with the external vertex in the line `a`. -/
private abbrev SplitLine := Fin (lineCount (insertPoint .external c a))

/-- The old lines; the line `a` is the line before the external vertex. -/
private def keptLine : Fin (lineCount c) ↪ SplitLine c a :=
  outerLine (a.val + 1) (by rw [lineCount_insert_external, Nat.add_comm])

/-- The line behind the external vertex. -/
private def addedLine : SplitLine c a :=
  ⟨a.val + 1, by rw [lineCount_insert_external]; exact Nat.succ_lt_succ a.isLt⟩

/-- An old line is not the added line. -/
@[simp] private theorem keptLine_ne_addedLine (f : Fin (lineCount c)) :
    keptLine c a f ≠ addedLine c a := by
  intro h
  have := congrArg Fin.val h
  change lineAfterInsert (a.val + 1) 1 f = a.val + 1 at this
  unfold lineAfterInsert at this
  split at this <;> omega

/-- All other lines are old lines. -/
private theorem mem_range_keptLine (f : SplitLine c a) :
    f ∈ Set.range (keptLine c a) ↔ f ≠ addedLine c a := by
  unfold keptLine
  rw [mem_range_outerLine _ a.isLt]
  rw [Fin.ne_iff_vne]
  change f.val < a.val + 1 ∨ a.val + 1 + 1 ≤ f.val ↔ f.val ≠ a.val + 1
  omega

/-- The list with the factor of line `j`, empty if there is no such line. -/
private def lineFactors (w : PhotonWord) (f : Fin (lineCount w) → Factor ℝ) (j : ℕ) :
    List (Factor ℝ) :=
  if h : j < lineCount w then [f ⟨j, h⟩] else []

/-- The factors before the line `a` in the trace, with the outer external factor. -/
private def factorsBeforeLine (f : SplitLine c a → Factor ℝ) : List (Factor ℝ) :=
  [externalFactor] ++ factorsWithLines (.idx 0) (.idx 1) (lineFactors c (f ∘ keptLine c a)) (a.val +
      1) (c.drop (a.val + 1))

/-- The factors behind the line `a` in the trace. -/
private def factorsAfterLine (f : SplitLine c a → Factor ℝ) : List (Factor ℝ) :=
  factorsWithLines (.idx 0) (.idx 1)
    (fun j => if j < a.val then lineFactors c (f ∘ keptLine c a) j else []) 0 (c.take (a.val + 1))

/-- The factors of the word with the list `L` in place of the line `a`. -/
private def wordWithLine (f : SplitLine c a → Factor ℝ) (L : List (Factor ℝ)) : List (Factor ℝ) :=
  factorsBeforeLine c a f ++ L ++ factorsAfterLine c a f

/-- With the factor of the line `a` these are the factors of the word. -/
private theorem wordWithLine_single (f : SplitLine c a → Factor ℝ) :
    wordWithLine c a f [f (keptLine c a a)] =
      [externalFactor] ++ factorsWithLines (.idx 0) (.idx 1) (lineFactors c (f ∘ keptLine c a)) 0
          c := by
  let p := a.val + 1
  have hp : p ≤ c.length := by have := a.isLt; unfold p lineCount at *; omega
  have hl : (c.take p).length = p := List.length_take_of_le hp
  have hn : c.take p ≠ [] := by
    intro h
    rw [h, List.length_nil] at hl
    simp [p] at hl
  have hg : lineCount (c.take p) = a.val := by simp [lineCount, hl, p]
  have h := factorsWithLines_split (.idx 0) (.idx 1) (lineFactors c (f ∘ keptLine c a)) 0 (c.take p)
      (c.drop p) hn
  rw [List.take_append_drop, hl, hg] at h
  have hf : lineFactors c (f ∘ keptLine c a) a.val = [f (keptLine c a a)] := by
    simp only [lineFactors, dite_eq_left a.isLt, Function.comp_apply]
  simp only [Nat.zero_add, hf] at h
  simpa only [wordWithLine, factorsBeforeLine, factorsAfterLine, p, ← List.append_assoc] using
    congrArg (fun l : List (Factor ℝ) => [externalFactor] ++ l) h.symm

/-- With the external factor between the factors of the two parts of the line these are the factors
of the word with the external vertex. -/
private theorem wordWithLine_split (f : SplitLine c a → Factor ℝ) :
    wordWithLine c a f [f (addedLine c a), externalFactor, f (keptLine c a a)] =
      [externalFactor] ++ factorsWithLines (.idx 0) (.idx 1)
          (lineFactors (insertPoint .external c a) f) 0 (insertPoint .external c a) := by
  let p := a.val + 1
  let P := c.take p
  let exponent := c.drop p
  have hp : p ≤ c.length := by have := a.isLt; unfold p lineCount at *; omega
  have hl : P.length = p := List.length_take_of_le hp
  have hn : P ≠ [] := by intro h; rw [h, List.length_nil] at hl; simp [p] at hl
  have hg : lineCount P = a.val := by simp [lineCount, hl, p]
  have hc : P ++ exponent = c := List.take_append_drop _ _
  let g := lineFactors (insertPoint .external c a) f
  let F := lineFactors c (f ∘ keptLine c a)
  have h (j : ℕ) (_ : j < (P ++ exponent).length) : g (lineAfterInsert P.length 1 j) = F j := by
    rw [hl]
    by_cases hj : j < lineCount c
    · have hj' : lineAfterInsert p 1 j < lineCount (insertPoint .external c a) := by
        rw [lineCount_insert_external]
        exact lineAfterInsert_lt _ _ _ hj
      simp only [g, F, lineFactors, dite_eq_left hj, dite_eq_left hj', Function.comp_apply]
      rfl
    · have hj' : ¬ lineAfterInsert p 1 j < lineCount (insertPoint .external c a) := by
        rw [lineCount_insert_external, lineAfterInsert,
            ite_eq_right (by have := a.isLt; unfold p; omega)]
        omega
      simp [g, F, lineFactors, hj, hj']
  have hsplit := factorsWithLines_insert (.idx 0) (.idx 1) F g P exponent .external h
  rw [← insertPoint_external_eq c a, factorsWithLines_last (.idx 0) (.idx 1) F 0 P hn, hl,
      hg] at hsplit
  have hz : g p = [f (addedLine c a)] := by
    unfold g lineFactors
    rw [dite_eq_left (show p < lineCount (insertPoint .external c a) from (addedLine c a).isLt)]
    rfl
  have ha : F a.val = [f (keptLine c a a)] := by simp [F, lineFactors, a.isLt]
  rw [hz, Nat.zero_add, ha] at hsplit
  simpa [wordWithLine, factorsBeforeLine, factorsAfterLine, g, F, P, exponent, p, pointFactors,
      externalFactor, List.append_assoc] using
    congrArg (fun l : List (Factor ℝ) => [externalFactor] ++ l) hsplit.symm

/-- Only the factors of the other lines matter. -/
private theorem wordWithLine_congr {f g : SplitLine c a → Factor ℝ} (L : List (Factor ℝ))
    (h : ∀ x, x ≠ addedLine c a → x ≠ keptLine c a a → f x = g x) :
    wordWithLine c a f L = wordWithLine c a g L := by
  have he (j : ℕ) (hja : j ≠ a.val) :
      lineFactors c (f ∘ keptLine c a) j = lineFactors c (g ∘ keptLine c a) j := by
    by_cases hj : j < lineCount c
    · simp only [lineFactors, dite_eq_left hj, Function.comp_apply]
      rw [h _ (keptLine_ne_addedLine c a _)
          (fun he => hja (congrArg Fin.val ((keptLine c a).injective he)))]
    · simp [lineFactors, hj]
  unfold wordWithLine factorsBeforeLine factorsAfterLine
  congr 3
  · exact factorsWithLines_congr _ _ _ _ _ _ fun j hj _ => he j (by omega)
  · funext j
    by_cases hj : j < a.val
    · simp [hj, he j hj.ne]
    · simp [hj]

/-- A change of the indices in a factor. -/
private abbrev changeIndices (ρ : ℕ → ℕ) : Factor ℝ → Factor ℝ := Factor.sub (rename ρ)

/-- The value for one index. -/
private theorem changeIndices_idx (ρ : ℕ → ℕ) (q : ℕ) :
    changeIndices ρ (.site (.idx q)) = .site (.idx (ρ q)) := rfl

/-- The change of the indices, if the indices below six stay. -/
private theorem map_wordWithLine (f : SplitLine c a → Factor ℝ) (L : List (Factor ℝ))
    (ρ : ℕ → ℕ) (hρ : ∀ q < 6, ρ q = q) :
    (wordWithLine c a f L).map (changeIndices ρ) =
      wordWithLine c a (changeIndices ρ ∘ f) (L.map (changeIndices ρ)) := by
  have hs (x : Point 4) := map_rename_pointFactors ρ hρ (.idx 0) (.idx 1)
    (fun q hq => by intro h; have := Letter.idx.inj h; omega)
    (fun q hq => by intro h; have := Letter.idx.inj h; omega) x
  have hμ : changeIndices ρ externalFactor = externalFactor :=
      congrArg (fun q => Factor.site (Letter.idx q)) (hρ 0 (by decide))
  have hg (j : ℕ) :
      (lineFactors c (f ∘ keptLine c a) j).map (changeIndices ρ) =
        lineFactors c ((changeIndices ρ ∘ f) ∘ keptLine c a) j := by
    by_cases hj : j < lineCount c <;> simp [lineFactors, hj]
  unfold wordWithLine factorsBeforeLine factorsAfterLine
  simp only [List.map_append, List.map_cons, List.map_nil, hμ,
    map_factorsWithLines _ _ _ _ _ _ (fun x _ => hs x), hg]
  congr 2
  funext j
  by_cases hj : j < a.val <;> simp [hj, hg]

/-- The factor of a line for a matching with the indices `n` of the edges. -/
private abbrev splitLineFactor (M : Finset (Sym2 (SplitLine c a))) (n : Sym2 (SplitLine c a) → ℕ) :=
  matchedLineFactor M n (fun _ => 0)

/-- The factor with one index. -/
private abbrev indexFactor (q : ℕ) : Factor ℝ := .site (.idx q)

/-- The factors of the word with the external factor in the open line `f`; the added line has no
factor. -/
private def openTraceFactors (f : SplitLine c a) (M : Finset (Sym2 (SplitLine c a)))
    (n : Sym2 (SplitLine c a) → ℕ) :
    List (Factor ℝ) :=
  let g := Function.update (splitLineFactor c a M n) f externalFactor
  wordWithLine c a g [g (keptLine c a a)]

/-- The factors of the word with the external vertex for a matching of its lines. -/
private def splitTraceFactors (M : Finset (Sym2 (SplitLine c a))) (n : Sym2 (SplitLine c a) → ℕ) :
    List (Factor ℝ) :=
  let g := splitLineFactor c a M n
  wordWithLine c a g [g (addedLine c a), externalFactor, g (keptLine c a a)]

/-- These are the factors `matchedWordFactors` of the word with the external vertex. -/
private theorem splitTraceFactors_eq (M : Finset (Sym2 (SplitLine c a)))
    (n : Sym2 (SplitLine c a) → ℕ) :
    splitTraceFactors c a M n = [externalFactor] ++ matchedWordFactors (insertPoint .external c a) M
        n (fun _ => 0) (.idx 0) (.idx 1) :=
  wordWithLine_split c a _

/-- The trace does not depend on the choice of the indices of the edges. -/
private theorem traceIn_openTraceFactors_congr (f : SplitLine c a)
    (M : Finset (Sym2 (SplitLine c a))) (hM : IsMatching M) (n n' : Sym2 (SplitLine c a) → ℕ)
    (hn : Set.InjOn n M) (hn' : Set.InjOn n' M) (hl : ∀ u ∈ M, 6 ≤ n u) (hl' : ∀ u ∈ M, 6 ≤ n' u)
    (d : ℝ) :
    traceIn d (openTraceFactors c a f M n) = traceIn d (openTraceFactors c a f M n') := by
  obtain ⟨ρ, hi, hρ, he⟩ := exists_rename M n n' hn hn' hl hl'
  have hμ : changeIndices ρ externalFactor = externalFactor :=
      congrArg indexFactor (hρ 0 (by decide))
  have hline (x : SplitLine c a) :
      changeIndices ρ (splitLineFactor c a M n x) = splitLineFactor c a M n' x := by
    by_cases hx : partner M x = x
    · simp [matchedLineFactor, hx, Factor.sub]
    · have hmem := (mem_iff_partner hM x (partner M x)).mpr ⟨rfl, Ne.symm hx⟩
      simp only [matchedLineFactor, hx, ite_false, changeIndices_idx, he _ hmem]
  have hg : changeIndices ρ ∘ Function.update (splitLineFactor c a M n) f externalFactor =
      Function.update (splitLineFactor c a M n') f externalFactor := by
    funext x
    by_cases hx : x = f <;> simp [Function.comp_apply, hx, hμ, hline]
  have hm := wordTrace_rename d 1 traceForm hi (openTraceFactors c a f M n)
  have hmap : (openTraceFactors c a f M n).map (changeIndices ρ) = openTraceFactors c a f M n' := by
    unfold openTraceFactors
    rw [map_wordWithLine c a _ _ ρ hρ]
    simp only [List.map_singleton]
    exact congrArg (fun g : SplitLine c a → Factor ℝ => wordWithLine c a g [g (keptLine c a a)]) hg
  rw [hmap] at hm
  exact hm.symm

end Draw

section Clifford

/-- The replacement of one index by another is a change of the indices. -/
private theorem replaceIndex_eq_changeIndices (q r : ℕ) :
    replaceIndex q (.idx r) = changeIndices (Function.update id q r) := by
  funext f
  cases f with
  | prop _ => rfl
  | site l =>
    cases l with
    | vec _ => rfl
    | idx j =>
      by_cases h : j = q <;> simp [replaceIndex, changeIndices, Factor.sub, Letter.sub, rename,
        Letter.put, h]

/-- The replacement of an index of an edge in the factors of a word. -/
private theorem map_replaceIndex_wordWithLine (c : PhotonWord) (a : Fin (lineCount c))
    (f : SplitLine c a → Factor ℝ) (L : List (Factor ℝ)) {q : ℕ} (hq : 6 ≤ q) (r : ℕ) :
    (wordWithLine c a f L).map (replaceIndex q (.idx r)) =
      wordWithLine c a (replaceIndex q (.idx r) ∘ f) (L.map (replaceIndex q (.idx r))) := by
  rw [replaceIndex_eq_changeIndices]
  exact map_wordWithLine c a f L _ (fun x hx => Function.update_of_ne (by omega) _ _)

/-- The replacement in a factor with one index. -/
@[simp] private theorem replaceIndex_indexFactor (q r i : ℕ) :
    replaceIndex q (.idx r) (indexFactor i) = indexFactor (if i = q then r else i) := by
  rw [replaceIndex_eq_changeIndices, changeIndices_idx, Function.update_apply]
  rfl

/-- An index that does not occur can be replaced. -/
private theorem map_replaceIndex_of_absent (q r : ℕ) (L : List (Factor ℝ)) (hq : countF q L = 0) :
    L.map (replaceIndex q (.idx r)) = L := by
  have hnot := List.countP_eq_zero.mp hq
  calc
    _ = L.map id := by
      refine List.map_congr_left fun x hx => ?_
      cases x with
      | prop _ => rfl
      | site l =>
        cases l with
        | vec _ => rfl
        | idx i =>
          have hi : i ≠ q := by simpa using hnot (.site (.idx i)) hx
          change replaceIndex q (.idx r) (indexFactor i) = indexFactor i
          rw [replaceIndex_indexFactor, ite_eq_right hi]
    _ = _ := List.map_id _

/-- **The same index on both sides of the external factor** gives the factor `d - 2`. -/
private theorem traceIn_index_external_index (d : ℝ) (gram B : List (Factor ℝ)) {q : ℕ} (hq : 6 ≤ q)
    (h : PairedF (gram ++ [indexFactor q, externalFactor, indexFactor q] ++ B)) :
    traceIn d (gram ++ [indexFactor q, externalFactor, indexFactor q] ++ B) =
      (d - 2) * traceIn d (gram ++ [externalFactor] ++ B) := by
  have hq0 : q ≠ 0 := by omega
  have hcount := h q
  simp only [countF_append, indexFactor, externalFactor, countF_idx, countF_nil, ite_true,
      ite_eq_right hq0.symm] at hcount
  have hA : countF q gram = 0 := by omega
  have hB : countF q B = 0 := by omega
  have hsmall : PairedF ((gram ++ [externalFactor]) ++ B) := by
    intro i
    by_cases hi : i = q
    · subst i
      simp [countF_append, externalFactor, countF_idx, hA, hB, hq0.symm]
    · simpa [countF_append, externalFactor, countF_idx, Ne.symm hi] using h i
  have hs : PairedF (indexFactor q :: externalFactor :: (gram ++ indexFactor q :: B)) := by
    intro i
    have hi := h i
    simp only [countF_append, indexFactor, externalFactor, countF_idx, countF_nil] at hi ⊢
    omega
  have hswap := trace_idx_idx_add_swap d gram (indexFactor q :: B) hq0 hs
  rw [List.map_append, List.map_cons, map_replaceIndex_of_absent q 0 gram hA,
      map_replaceIndex_of_absent q 0 B hB,
    replaceIndex_indexFactor, ite_eq_left rfl] at hswap
  have hcontract := trace_idx_idx d (gram ++ [externalFactor]) B q hsmall (by
    simp [countF_append, externalFactor, countF_idx, hA, hB, hq0.symm])
  simp only [traceIn, traceIn, List.append_assoc, List.cons_append, List.nil_append, indexFactor,
      externalFactor] at hswap hcontract ⊢
  linarith

/-- **Two different indices on both sides of the external factor**: the sum of the two orders gives
three traces in which two of the three indices are contracted. -/
private theorem traceIn_index_external_index_add_swap (d : ℝ) (gram B : List (Factor ℝ)) {q r : ℕ}
    (hq : 6 ≤ q) (hr : 6 ≤ r) (hqr : q ≠ r)
    (h : PairedF (gram ++ [indexFactor q, externalFactor, indexFactor r] ++ B)) :
    traceIn d (gram ++ [indexFactor q, externalFactor, indexFactor r] ++ B) +
      traceIn d (gram ++ [indexFactor r, externalFactor, indexFactor q] ++ B) =
      -2 * traceIn d ((gram ++ [indexFactor r] ++ B).map (replaceIndex q (.idx 0))) -
      2 * traceIn d ((gram ++ [indexFactor q] ++ B).map (replaceIndex r (.idx 0))) +
      2 * traceIn d ((gram ++ [externalFactor] ++ B).map (replaceIndex q (.idx r))) := by
  have h₁ : PairedF (indexFactor q :: externalFactor :: (gram ++ indexFactor r :: B)) := by
    intro i
    have hi := h i
    simp only [countF_append, indexFactor, externalFactor, countF_idx, countF_nil] at hi ⊢
    omega
  have h₂ : PairedF (indexFactor r :: externalFactor :: (gram ++ indexFactor q :: B)) := by
    intro i
    have hi := h i
    simp only [countF_append, indexFactor, externalFactor, countF_idx, countF_nil] at hi ⊢
    omega
  have h₃ : PairedF (indexFactor q :: indexFactor r :: ((gram ++ [externalFactor]) ++ B)) := by
    intro i
    have hi := h i
    simp only [countF_append, indexFactor, externalFactor, countF_idx, countF_nil] at hi ⊢
    omega
  have h₁' := trace_idx_idx_add_swap d gram (indexFactor r :: B) (show q ≠ 0 by omega) h₁
  have h₂' := trace_idx_idx_add_swap d gram (indexFactor q :: B) (show r ≠ 0 by omega) h₂
  have h₃' := trace_idx_idx_add_swap d (gram ++ [externalFactor]) B hqr h₃
  simp only [traceIn, traceIn, List.append_assoc, List.cons_append, List.nil_append, indexFactor,
      externalFactor] at h₁' h₂' h₃' ⊢
  linarith

end Clifford

section Labels

variable {N : ℕ}

/-- The indices of the edges are at least six. -/
private theorem six_le_pairIndex (u : Sym2 (Fin N)) : 6 ≤ pairIndex u := Nat.le_add_right _ _

/-- The indices of the edges are smaller than six plus the number of the lines. -/
private theorem pairIndex_lt (u : Sym2 (Fin N)) : pairIndex u < 6 + N := by
  unfold pairIndex
  exact Nat.add_lt_add_left (Fin.isLt _) _

/-- One more edge can have any index that is not used. -/
private theorem exists_labels_insert {M : Finset (Sym2 (Fin N))} {n : Sym2 (Fin N) → ℕ}
    {u : Sym2 (Fin N)} {q : ℕ} (hu : u ∉ M) (hi : Set.InjOn n M) (hn : ∀ v ∈ M, 6 ≤ n v)
    (hq : 6 ≤ q) (hfresh : ∀ v ∈ M, n v ≠ q) :
    Set.InjOn (Function.update n u q) (↑(insert u M : Finset (Sym2 (Fin N)))) ∧ ∀ v ∈ insert u M,
        6 ≤ Function.update n u q v := by
  constructor
  · intro v hv w hw he
    by_cases hvi : v = u
    · subst v
      by_cases hwi : w = u
      · exact hwi.symm
      · rw [Function.update_self, Function.update_of_ne hwi] at he
        exact (hfresh w ((Finset.mem_insert.mp hw).resolve_left hwi) he.symm).elim
    · by_cases hwi : w = u
      · subst w
        rw [Function.update_self, Function.update_of_ne hvi] at he
        exact (hfresh v ((Finset.mem_insert.mp hv).resolve_left hvi) he).elim
      · rw [Function.update_of_ne hvi, Function.update_of_ne hwi] at he
        exact hi ((Finset.mem_insert.mp hv).resolve_left hvi)
            ((Finset.mem_insert.mp hw).resolve_left hwi) he
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simpa using hq
    · simpa [Function.update_of_ne (show v ≠ u from fun h => hu (h ▸ hv))] using hn _ hv

/-- One more edge gives its index to its two ends and changes no other factor. -/
private theorem matchedLineFactor_insert {M : Finset (Sym2 (Fin N))} {a b : Fin N}
    (hM : IsMatching M) (hJ : IsMatching (insert s(a, b) M))
    (hab : a ≠ b) (n : Sym2 (Fin N) → ℕ) (q : ℕ) (x : Fin N) :
    matchedLineFactor (insert s(a, b) M) (Function.update n s(a, b) q) (fun _ => 0) x =
      if x = a ∨ x = b then indexFactor q else matchedLineFactor M n (fun _ => 0) x := by
  by_cases ha : x = a
  · subst x
    rw [matchedLineFactor, partner_of_mem hJ (Finset.mem_insert_self _ _)]
    simp [hab, hab.symm, indexFactor]
  by_cases hb : x = b
  · subst x
    have h : s(b, a) ∈ insert s(a, b) M := Sym2.eq_swap ▸ Finset.mem_insert_self _ _
    rw [matchedLineFactor, partner_of_mem hJ h]
    simp [hab, hab.symm, indexFactor, Sym2.eq_swap (a := b) (b := a)]
  have hn : x ∉ matchedLines ({s(a, b)} : Finset (Sym2 (Fin N))) := by
    intro hx
    obtain ⟨y, hy⟩ := mem_matchedLines.mp hx
    exact (Sym2.eq_iff.mp (Finset.mem_singleton.mp hy)).elim (fun h => ha h.1) (fun h => hb h.1)
  rw [← Finset.union_singleton] at hJ ⊢
  rw [matchedLineFactor, partner_union_left hM hJ x hn]
  by_cases hx : partner M x = x
  · simp [ha, hb, hx, matchedLineFactor]
  · have he : s(x, partner M x) ≠ s(a, b) := by
      intro h
      exact (Sym2.eq_iff.mp h).elim (fun h => ha h.1) (fun h => hb h.1)
    simp [ha, hb, hx, matchedLineFactor, he]

/-- The replacement of an unused index does not change the factors. -/
private theorem replaceIndex_matchedLineFactor {M : Finset (Sym2 (Fin N))} (x : Fin N)
    {q r : ℕ} (hq : 6 + N ≤ q) :
    replaceIndex q (.idx r) (matchedLineFactor M pairIndex (fun _ => 0) x) =
      matchedLineFactor M pairIndex (fun _ => 0) x := by
  by_cases h : partner M x = x
  · simp [matchedLineFactor, h, replaceIndex, Factor.sub]
  · have hn := pairIndex_lt s(x, partner M x)
    simp only [matchedLineFactor, h, ite_false]
    exact replaceIndex_indexFactor q r _ |>.trans (by rw [ite_eq_right (by omega)])

end Labels

section WordContractions

variable (c : PhotonWord) (a : Fin (lineCount c)) (d : ℝ)

local notation "β" => SplitLine c a
local notation "z₀" => addedLine c a
local notation "e₀" => keptLine c a a

/-- The trace for the open line `f`. -/
private abbrev openTrace (f : β) (M : Finset (Sym2 β)) :
    ℝ := traceIn d (openTraceFactors c a f M pairIndex)

/-- The trace of the word with the external vertex. -/
private abbrev splitTrace (M : Finset (Sym2 β)) : ℝ := traceIn d (splitTraceFactors c a M pairIndex)

/-- An open line has no edge. -/
private theorem not_mem_edge_of_open {M : Finset (Sym2 β)} {X : Finset β}
    (hM : M ∈ matchingsExcept X) {x y : β} (hx : x ∈ X) : s(x, y) ∉ M :=
  fun h => ((mem_matchingsExcept.mp hM).2 x).mpr hx (mem_matchedLines.mpr ⟨y, h⟩)

/-- The trace with other indices of the edges; every index occurs twice. -/
private theorem splitTrace_eq_of_labels (hc : IsHardWord c) {M : Finset (Sym2 β)}
    (hM : IsMatching M) (n : Sym2 β → ℕ) (hi : Set.InjOn n M) (hn : ∀ u ∈ M, 6 ≤ n u) :
    splitTrace c a d M = traceIn d (splitTraceFactors c a M n) ∧
        PairedF (splitTraceFactors c a M n) := by
  have hok := hasClosedIndices_external c a hc.2.2 hc.1.2.1
  simp only [splitTrace, splitTraceFactors_eq]
  exact ⟨traceIn_change_indices _ M hM pairIndex n (pairIndex_injOn hM) hi
    (fun u _ => six_le_pairIndex u) hn d _ _ _ _ hok,
      pairedF_matchedWordFactors _ M hM n hi hn _ _ _ _ hok⟩

/-- One more edge in the trace for the open line. -/
private theorem openTrace_insert {M : Finset (Sym2 β)} {u v f : β} (hM : IsMatching M)
    (hJ : IsMatching (insert s(u, v) M)) (huv : u ≠ v) (hu : s(u, v) ∉ M)
    {q : ℕ} (hq : 6 + lineCount (insertPoint .external c a) ≤ q) :
    openTrace c a d f (insert s(u, v) M) =
      let g := fun x : β => if x = f then externalFactor else
        if x = u ∨ x = v then indexFactor q else splitLineFactor c a M pairIndex x
      traceIn d (wordWithLine c a g [g e₀]) := by
  let n := Function.update (pairIndex : Sym2 β → ℕ) s(u, v) q
  have hn := exists_labels_insert hu (pairIndex_injOn hM) (fun w _ => six_le_pairIndex w)
    (show 6 ≤ q by omega) (fun w _ => ne_of_lt ((pairIndex_lt w).trans_le hq))
  rw [show openTrace c a d f _ = traceIn d (openTraceFactors c a f (insert s(u, v) M) n) from
    traceIn_openTraceFactors_congr c a f _ hJ pairIndex n (pairIndex_injOn hJ) hn.1
        (fun w _ => six_le_pairIndex w) hn.2 d]
  unfold openTraceFactors
  have hf := matchedLineFactor_insert hM hJ huv pairIndex q
  simp only [n, splitLineFactor, Function.update_apply, hf]
  apply congrArg (traceIn d)
  apply wordWithLine_congr
  intro x _ _
  simp only [Function.update_apply, hf]

/-- **The two parts of the line are partners**: the trace is `d - 2` times the trace with the line
open. -/
private theorem splitTrace_paired (hc : IsHardWord c) (M : Finset (Sym2 β))
    (hM : M ∈ matchingsExcept {z₀, e₀}) :
    splitTrace c a d (insert s(z₀, e₀) M) = (d - 2) * openTrace c a d e₀ M := by
  let q := 6 + lineCount (insertPoint .external c a)
  let n := Function.update (pairIndex : Sym2 β → ℕ) s(z₀, e₀) q
  let g := splitLineFactor c a M pairIndex
  have hze := (keptLine_ne_addedLine c a a).symm
  have hV := (mem_matchingsExcept.mp hM).1
  have hJ := (mem_matchingsExcept.mp
      (insert_mem_matchingsExcept (X := ∅) (by simp) (by simp) hze hM)).1
  have hu := not_mem_edge_of_open c a hM (y := e₀) (Finset.mem_insert_self z₀ {e₀})
  have hn := exists_labels_insert hu (pairIndex_injOn hV) (fun w _ => six_le_pairIndex w)
    (show 6 ≤ q by omega) (fun w _ => (pairIndex_lt w).ne)
  have ha := splitTrace_eq_of_labels c a d hc hJ n hn.1 hn.2
  have heq : splitTraceFactors c a (insert s(z₀, e₀) M) n =
      wordWithLine c a g [indexFactor q, externalFactor, indexFactor q] := by
    have hf := matchedLineFactor_insert hV hJ hze pairIndex q
    unfold splitTraceFactors
    simp only [n, splitLineFactor, hf, true_or, or_true, ite_true]
    apply wordWithLine_congr
    intro x hxz hxe
    simp [hxz, hxe, g, splitLineFactor, hf]
  rw [heq] at ha
  have ho : openTraceFactors c a e₀ M pairIndex = wordWithLine c a g [externalFactor] := by
    simp only [openTraceFactors, Function.update_self]
    apply wordWithLine_congr
    intro x _ hx
    simp [Function.update_of_ne hx, g]
  rw [ha.1, show openTrace c a d e₀ M = _ from congrArg (traceIn d) ho]
  exact traceIn_index_external_index d _ _ (by omega) ha.2

/-- The trace if the two parts have the partners `f` and `g`, with given indices `q` and `r`. -/
private theorem splitTrace_insert_two (hc : IsHardWord c) {f g : β} (hf : f ∉ ({z₀, e₀} : Finset β))
    (hg : g ∉ ({z₀, e₀} : Finset β)) (hfg : f ≠ g) {M : Finset (Sym2 β)}
    (hM : M ∈ matchingsExcept (insert f (insert g {z₀, e₀}))) {q r : ℕ}
    (hq : 6 + lineCount (insertPoint .external c a) ≤ q)
    (hr : 6 + lineCount (insertPoint .external c a) ≤ r) (hqr : q ≠ r) :
    let F := fun x : β => if x = f then indexFactor q else if x =
      g then indexFactor r else splitLineFactor c a M pairIndex x
    splitTrace c a d (insert s(z₀, f) (insert s(e₀, g) M)) =
      traceIn d (wordWithLine c a F [indexFactor q, externalFactor, indexFactor r]) ∧
          PairedF (wordWithLine c a F [indexFactor q, externalFactor, indexFactor r]) := by
  let J := insert s(e₀, g) M
  let R := insert s(z₀, f) J
  let l := Function.update (pairIndex : Sym2 β → ℕ) s(e₀, g) r
  let n := Function.update l s(z₀, f) q
  have hf' : f ≠ z₀ ∧ f ≠ e₀ := by simpa using hf
  have hg' : g ≠ z₀ ∧ g ≠ e₀ := by simpa using hg
  have hze := (keptLine_ne_addedLine c a a).symm
  have heX : e₀ ∉ ({z₀, f} : Finset β) := by simp [hze.symm, hf'.2.symm]
  have hgX : g ∉ ({z₀, f} : Finset β) := by simp [hg'.1, hfg.symm]
  have hX : insert e₀ (insert g ({z₀, f} : Finset β)) = insert f (insert g {z₀, e₀}) := by
    ext x
    simp
    tauto
  have hJ : J ∈ matchingsExcept {z₀, f} :=
      insert_mem_matchingsExcept heX hgX hg'.2.symm (hX.symm ▸ hM)
  have hR : R ∈ matchingsExcept ∅ :=
      insert_mem_matchingsExcept (X := ∅) (by simp) (by simp) hf'.1.symm hJ
  have hV := (mem_matchingsExcept.mp hM).1
  have hJv := (mem_matchingsExcept.mp hJ).1
  have hRv := (mem_matchingsExcept.mp hR).1
  have hu : s(e₀, g) ∉ M := not_mem_edge_of_open c a hM (by simp)
  have hv : s(z₀, f) ∉ J := not_mem_edge_of_open c a hJ (by simp)
  have hl := exists_labels_insert hu (pairIndex_injOn hV) (fun w _ => six_le_pairIndex w)
    (show 6 ≤ r by omega) (fun w _ => ne_of_lt ((pairIndex_lt w).trans_le hr))
  have hn := exists_labels_insert hv hl.1 hl.2 (show 6 ≤ q by omega) (show ∀ w ∈ J, l w ≠ q from by
    intro w _
    by_cases hw : w = s(e₀, g)
    · simp [l, hw, hqr.symm]
    · change Function.update pairIndex s(e₀, g) r w ≠ q
      rw [Function.update_of_ne hw]
      exact ne_of_lt ((pairIndex_lt w).trans_le hq))
  have ha := splitTrace_eq_of_labels c a d hc hRv n hn.1 hn.2
  have h₁ := matchedLineFactor_insert hV hJv hg'.2.symm pairIndex r
  have h₂ := matchedLineFactor_insert hJv hRv hf'.1.symm l q
  have hdraw :
      splitTraceFactors c a R n =
        wordWithLine c a (fun x : β => if x = f then indexFactor q else if x =
            g then indexFactor r else
          splitLineFactor c a M pairIndex x) [indexFactor q, externalFactor, indexFactor r] := by
    simp only [splitTraceFactors, R, n, splitLineFactor, h₂, l, J, h₁, true_or, ite_true, hze.symm,
      hf'.2.symm, false_or, ite_false]
    apply wordWithLine_congr
    intro x hxz hxe
    simp only [h₂, l, J, h₁, hxz, hxe, false_or]
  rwa [hdraw] at ha

/-- The factors of the other lines: `f` has the index `q`, and `g` has the index `r`. -/
private def twoLabelFactor (M : Finset (Sym2 β)) (f g : β) (q r : ℕ) (x : β) : Factor ℝ :=
  if x = f then indexFactor q else if x =
      g then indexFactor r else splitLineFactor c a M pairIndex x

/-- The two lines can be exchanged together with their indices. -/
private theorem twoLabelFactor_swap (M : Finset (Sym2 β)) {f g : β} (hfg : f ≠ g) (q r : ℕ) :
    twoLabelFactor c a M g f r q = twoLabelFactor c a M f g q r := by
  funext x
  by_cases hx : x = f <;> simp [twoLabelFactor, hx, hfg]

/-- With the edge from the line `a` to one of the two partners this is still a matching. -/
private theorem insert_two_mem_matchingsExcept {f g : β} (hf : f ∉ ({z₀, e₀} : Finset β))
    (hg : g ∉ ({z₀, e₀} : Finset β)) (hfg : f ≠ g) {M : Finset (Sym2 β)}
    (hM : M ∈ matchingsExcept (insert f (insert g {z₀, e₀}))) :
    IsMatching (insert s(e₀, g) M) := by
  have hf' : f ≠ z₀ ∧ f ≠ e₀ := by simpa using hf
  have hg' : g ≠ z₀ ∧ g ≠ e₀ := by simpa using hg
  have hX : insert e₀ (insert g ({z₀, f} : Finset β)) = insert f (insert g {z₀, e₀}) := by
    ext x
    simp
    tauto
  have hJ := insert_mem_matchingsExcept (X := {z₀, f}) (a := e₀) (b := g)
      (by simp [keptLine_ne_addedLine, hf'.2.symm])
    (by simp [hg'.1, hfg.symm]) hg'.2.symm (hX.symm ▸ hM)
  exact (mem_matchingsExcept.mp hJ).1

/-- If the index of `f` is contracted with the external factor, the line `f` is open. -/
private theorem replaceIndex_first_label {f g : β} (hf : f ∉ ({z₀, e₀} : Finset β))
    (hg : g ∉ ({z₀, e₀} : Finset β)) (hfg : f ≠ g) {M : Finset (Sym2 β)}
    (hM : M ∈ matchingsExcept (insert f (insert g {z₀, e₀}))) {q r : ℕ}
    (hq : 6 + lineCount (insertPoint .external c a) ≤ q)
    (hr : 6 + lineCount (insertPoint .external c a) ≤ r) (hqr : q ≠ r) :
    traceIn d ((wordWithLine c a (twoLabelFactor c a M f g q r) [indexFactor r]).map
        (replaceIndex q (.idx 0))) =
      openTrace c a d f (insert s(e₀, g) M) := by
  have hf' : f ≠ z₀ ∧ f ≠ e₀ := by simpa using hf
  have hg' : g ≠ z₀ ∧ g ≠ e₀ := by simpa using hg
  have hJ := insert_two_mem_matchingsExcept c a hf hg hfg hM
  have hE : s(e₀, g) ∉ M := not_mem_edge_of_open c a hM (by simp)
  rw [map_replaceIndex_wordWithLine c a _ _ (by omega) 0,
      openTrace_insert c a d (mem_matchingsExcept.mp hM).1 hJ hg'.2.symm hE hr]
  simp only [List.map_singleton, replaceIndex_indexFactor, ite_eq_right hqr.symm, hf'.2.symm,
      ite_false]
  apply congrArg (traceIn d)
  apply wordWithLine_congr
  intro x _ hxe
  by_cases hx : x = f
  · simp only [Function.comp_apply, twoLabelFactor, hx, ite_true, replaceIndex_indexFactor,
        indexFactor, externalFactor]
  by_cases hy : x = g
  · simp [Function.comp_apply, twoLabelFactor, hy, hfg.symm, hqr.symm]
  simp [Function.comp_apply, twoLabelFactor, hx, hy, hxe, replaceIndex_matchedLineFactor x hq]

/-- If the two indices are contracted with each other, `f` and `g` are partners and the line itself
is open. -/
private theorem replaceIndex_labels_joined {f g : β} (hf : f ∉ ({z₀, e₀} : Finset β))
    (hg : g ∉ ({z₀, e₀} : Finset β)) (hfg : f ≠ g) {M : Finset (Sym2 β)}
    (hM : M ∈ matchingsExcept (insert f (insert g {z₀, e₀}))) {q r : ℕ}
    (hq : 6 + lineCount (insertPoint .external c a) ≤ q)
    (hr : 6 + lineCount (insertPoint .external c a) ≤ r) (hqr : q ≠ r) :
    traceIn d ((wordWithLine c a (twoLabelFactor c a M f g q r) [externalFactor]).map
        (replaceIndex q (.idx r))) =
      openTrace c a d e₀ (insert s(f, g) M) := by
  have hJ := (mem_matchingsExcept.mp (insert_mem_matchingsExcept hf hg hfg hM)).1
  have hE : s(f, g) ∉ M := not_mem_edge_of_open c a hM (by simp)
  rw [map_replaceIndex_wordWithLine c a _ _ (by omega) r,
      openTrace_insert c a d (mem_matchingsExcept.mp hM).1 hJ hfg hE hr]
  have hμ : replaceIndex q (.idx r) externalFactor = externalFactor := by
    change replaceIndex q (.idx r) (indexFactor 0) = indexFactor 0
    rw [replaceIndex_indexFactor, ite_eq_right (by omega)]
  simp only [List.map_singleton, hμ]
  apply congrArg (traceIn d)
  apply wordWithLine_congr
  intro x _ hxe
  have hf' : f ≠ e₀ := by exact fun h => hf (by simp [h])
  have hg' : g ≠ e₀ := by exact fun h => hg (by simp [h])
  by_cases hx : x = f
  · simp [Function.comp_apply, twoLabelFactor, hx, hf']
  by_cases hy : x = g
  · simp [Function.comp_apply, twoLabelFactor, hy, hfg.symm, hg', hqr.symm]
  simp [Function.comp_apply, twoLabelFactor, hx, hy, hxe, replaceIndex_matchedLineFactor x hq]

/-- **The two parts of the line have different partners**: the sum of the two orders by the traces
with one open line. -/
private theorem splitTrace_add_swap (hc : IsHardWord c) {f g : β}
    (hf : f ∉ ({z₀, e₀} : Finset β)) (hg : g ∉ ({z₀, e₀} : Finset β)) (hfg : f ≠ g)
    {M : Finset (Sym2 β)} (hM : M ∈ matchingsExcept (insert f (insert g {z₀, e₀}))) :
    splitTrace c a d (insert s(z₀, f) (insert s(e₀, g) M)) +
      splitTrace c a d (insert s(z₀, g) (insert s(e₀, f) M)) =
      -2 * openTrace c a d f (insert s(e₀, g) M) - 2 * openTrace c a d g (insert s(e₀, f) M) +
        2 * openTrace c a d e₀ (insert s(f, g) M) := by
  let q := 6 + lineCount (insertPoint .external c a)
  let r := q + 1
  let F := twoLabelFactor c a M f g q r
  have hq : 6 + lineCount (insertPoint .external c a) ≤ q := le_rfl
  have hr : 6 + lineCount (insertPoint .external c a) ≤ r := Nat.le_succ q
  have hqr : q ≠ r := Nat.ne_of_lt (Nat.lt_succ_self q)
  have hM' : M ∈ matchingsExcept (insert g (insert f {z₀, e₀})) :=
      Finset.insert_comm f g {z₀, e₀} ▸ hM
  have h₁ := splitTrace_insert_two c a d hc hf hg hfg hM hq hr hqr
  have h₂ := splitTrace_insert_two c a d hc hg hf hfg.symm hM' hr hq hqr.symm
  have hv₂ : splitTrace c a d (insert s(z₀, g) (insert s(e₀, f) M)) =
      traceIn d (wordWithLine c a F [indexFactor r, externalFactor, indexFactor q]) :=
    h₂.1.trans (congrArg (fun G =>
        traceIn d (wordWithLine c a G [indexFactor r, externalFactor, indexFactor q]))
      (twoLabelFactor_swap c a M hfg q r))
  have hcl := traceIn_index_external_index_add_swap d (factorsBeforeLine c a F)
      (factorsAfterLine c a F) (q := q) (r := r) (by omega) (by omega) hqr h₁.2
  change traceIn d (wordWithLine c a F [indexFactor q, externalFactor, indexFactor r]) +
      traceIn d (wordWithLine c a F [indexFactor r, externalFactor, indexFactor q]) =
    -2 * traceIn d ((wordWithLine c a F [indexFactor r]).map (replaceIndex q (.idx 0))) -
    2 * traceIn d ((wordWithLine c a F [indexFactor q]).map (replaceIndex r (.idx 0))) +
    2 * traceIn d ((wordWithLine c a F [externalFactor]).map (replaceIndex q (.idx r))) at hcl
  have hv₁ : splitTrace c a d (insert s(z₀, f) (insert s(e₀, g) M)) =
      traceIn d (wordWithLine c a F [indexFactor q, externalFactor, indexFactor r]) := h₁.1
  have hsecond := replaceIndex_first_label c a d hg hf hfg.symm hM' hr hq hqr.symm
  rw [twoLabelFactor_swap c a M hfg q r] at hsecond
  dsimp only [F] at hv₁ hv₂ hcl
  rw [hv₁, hv₂, hcl, replaceIndex_first_label c a d hf hg hfg hM hq hr hqr, hsecond,
    replaceIndex_labels_joined c a d hf hg hfg hM hq hr hqr]

end WordContractions

section Gaussian

variable (c : PhotonWord) (a : Fin (lineCount c)) (d : ℝ) (t : Times)
local notation "β" => SplitLine c a
local notation "e₀" => keptLine c a a
local notation "z₀" => addedLine c a
local notation "W" => insertPoint (Point.external) c a

/-- The old lines have the same photons. -/
private theorem lineVector_keptLine (f : Fin (lineCount c)) :
    lineVector W (keptLine c a f) = lineVector c f :=
  lineVector_insert_external c a f

/-- The added line has the photons of the line `a`. -/
private theorem lineVector_addedLine : lineVector W z₀ = lineVector c a := by
  let p := a.val + 1
  let P := c.take p
  let exponent := c.drop p
  have hp : p ≤ c.length := by have := a.isLt; unfold p lineCount at *; omega
  have hl : P.length = p := List.length_take_of_le hp
  have hc := photonsOver_insert_new P exponent .external (by simp)
  rw [← insertPoint_external_eq c a, hl] at hc
  unfold lineVector
  rw [show (z₀ : ℕ) = p from rfl, hc]
  rfl

/-- The weights of the edges in the word with the external vertex, by the matrix of the word without
it. -/
private def splitPairing (s : Fin (lineCount c) → ℝ) : Sym2 β → ℝ :=
  edgeWeight (fun f g : β => gramInv c t s (lineVector W f) (lineVector W g))
    (fun f g => gramInv_comm c t s (lineVector W f) (lineVector W g))

/-- The value for the edge of two lines. -/
@[simp] private theorem splitPairing_mk (s : Fin (lineCount c) → ℝ) (f g : β) :
    splitPairing c a t s s(f, g) = gramInv c t s (lineVector W f) (lineVector W g) / 2 := rfl

/-- A sum over the matchings of the old lines with the open line `f`. -/
private theorem sum_matchings_keptLine (f : Fin (lineCount c)) (T : Finset (Sym2 β) → ℝ) :
    (∑ M ∈ matchingsExcept {z₀, keptLine c a f}, T M) =
      ∑ E ∈ matchingsExcept {f}, T (E.map (keptLine c a).sym2Map) := by
  let i := keptLine c a
  have hmember (E : Finset (Sym2 (Fin (lineCount c)))) :
      E.map i.sym2Map ∈ matchingsExcept {z₀, i f} ↔ E ∈ matchingsExcept {f} := by
    simp only [mem_matchingsExcept, isMatching_map, matchedLines_map, and_congr_right_iff,
        Finset.mem_singleton]
    intro _
    constructor
    · intro h x
      simpa [i, keptLine_ne_addedLine] using h (i x)
    · intro h x
      by_cases hx : x = z₀
      · subst x
        have hn : z₀ ∉ (matchedLines E).map i := by
          rintro hm
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
          exact keptLine_ne_addedLine c a j hj
        simp [hn]
      · obtain ⟨j, rfl⟩ := (mem_range_keptLine c a x).mpr hx
        simpa [i, keptLine_ne_addedLine] using h j
  symm
  refine Finset.sum_bij (fun E _ => E.map i.sym2Map) (fun E hE => (hmember E).mpr hE)
    (fun _ _ _ _ h => Finset.map_injective i.sym2Map h) ?_ (fun _ _ => rfl)
  intro M hM
  have hz : z₀ ∉ matchedLines M := ((mem_matchingsExcept.mp hM).2 z₀).mpr (by simp)
  have hr (u : Sym2 β) (hu : u ∈ M) (x : β) (hx : x ∈ u) : x ∈ Set.range i := by
    apply (mem_range_keptLine c a x).mpr
    rintro rfl
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact hz (mem_matchedLines.mpr ⟨y, hu⟩)
  obtain ⟨E, hE⟩ := exists_map_eq i M hr
  exact ⟨E, (hmember E).mp (hE.symm ▸ hM), hE⟩

/-- The factor of an old line, with the index of its edge in the old word. -/
private theorem matchedLineFactor_keptLine {M : Finset (Sym2 (Fin (lineCount c)))}
    (hM : IsMatching M) (f : Fin (lineCount c)) :
    splitLineFactor c a (M.map (keptLine c a).sym2Map) pairIndex (keptLine c a f) =
      matchedLineFactor M (pairIndex ∘ (keptLine c a).sym2Map) (fun _ => 0) f := by
  simp only [splitLineFactor, matchedLineFactor, partner_map _ _ hM,
      (keptLine c a).injective.eq_iff]
  rfl

/-- The trace in the vector part of the line `f` is the trace `openTrace`. -/
private theorem traceIn_external_keptLine (hc : IsHardWord c) (f : Fin (lineCount c))
    {M : Finset (Sym2 (Fin (lineCount c)))} (hM : M ∈ matchingsExcept {f}) :
    traceIn d ([externalFactor] ++ matchedWordFactors (insertPoint .external c f)
        (M.map (keptLine c f).sym2Map)
      pairIndex (fun _ => 0) (.idx 0) (.idx 1)) =
        openTrace c a d (keptLine c a f) (M.map (keptLine c a).sym2Map) := by
  let i := keptLine c a
  let n := pairIndex ∘ i.sym2Map
  have hv := (mem_matchingsExcept.mp hM).1
  have hv' := (isMatching_map i M).mpr hv
  have hi : Set.InjOn n M := by
    intro u hu v hv he
    exact i.sym2Map.injective (pairIndex_injOn hv' (Finset.mem_map_of_mem _ hu)
      (Finset.mem_map_of_mem _ hv) he)
  have hfix : partner M f = f :=
      (partner_eq_self_iff hv f).mpr (((mem_matchingsExcept.mp hM).2 f).mpr (by simp))
  have h := traceIn_external c M hv n hi (fun u _ => six_le_pairIndex (i.sym2Map u))
    f hfix d hc.2.2 hc.1.2.1
  change traceIn d ([externalFactor] ++ matchedWordFactors (insertPoint .external c f)
      (M.map (keptLine c f).sym2Map)
    pairIndex (fun _ => 0) (.idx 0) (.idx 1)) = _ at h
  change _ = traceIn d (openTraceFactors c a (i f) _ pairIndex)
  rw [h]
  simp only [openTraceFactors, wordWithLine_single, List.append_assoc]
  apply congrArg (traceIn d)
  apply congrArg (fun l : List (Factor ℝ) => [externalFactor] ++ l)
  let F := lineFactors c (Function.update (splitLineFactor c a (M.map i.sym2Map) pairIndex) (i f)
    externalFactor ∘ i)
  have hF (j : ℕ) (hj : j < lineCount c) : F (0 + j) = if j =
      f.val then [externalFactor] else masslessLineFactor c M n j := by
    simp only [Nat.zero_add, F, lineFactors, dite_eq_left hj, Function.comp_apply,
        Function.update_apply,
      i.injective.eq_iff, Fin.ext_iff, masslessLineFactor, matchedLineFactor_keptLine c a hv, n, i]
    split <;> rfl
  have hdec := factorsWithLines_eq_around c M n f 0 F externalFactor hF
  have hbound (j : ℕ) : (if j < 0 + lineCount c then F j else []) = F j := by
    by_cases hj : j < lineCount c <;> simp [hj, F, lineFactors]
  simpa only [hbound, List.append_assoc, List.singleton_append] using hdec.symm

/-- The factor in front of the sums: the sign, the power of the determinant, and the normalization.
-/
private def momentPrefactor (s : Fin (lineCount c) → ℝ) : ℝ :=
  (-1) ^ lineCount c * (gram c t s).det ^ (-d / 2) / (-(4 * d))

/-- **The vector part of the line `f`** as the sum `openMoment`. -/
private theorem vectorPart_eq_openMoment (hc : IsHardWord c) (s : Fin (lineCount c) → ℝ)
    (f : Fin (lineCount c)) :
    vectorPart c d f t s =
      momentPrefactor c d t s * openMoment (splitPairing c a t s) (openTrace c a d) z₀
          (keptLine c a f) := by
  let i := keptLine c a
  rw [vectorPart_eq_sum_matchings, openMoment, sum_matchings_keptLine c a f]
  have hset : Finset.univ.filter (fun E : Finset (Sym2 (Fin (lineCount c))) =>
      IsMatching E ∧ ∀ j, j ∉ matchedLines E ↔ j = f) = matchingsExcept {f} := by
    ext E
    simp [matchingsExcept]
  rw [hset]
  let C := edgeWeight (fun j k : Fin (lineCount c) =>
    gramInv c t s (lineVector c j) (lineVector c k))
    (fun j k => gramInv_comm c t s (lineVector c j) (lineVector c k))
  let coeff := (-1 : ℝ) ^ lineCount c * (gram c t s).det ^ (-d / 2)
  change coeff * (∑ M ∈ matchingsExcept {f}, edgeProduct C M *
    (traceIn d ([externalFactor] ++ matchedWordFactors (insertPoint .external c f)
      (M.map (keptLine c f).sym2Map)
      pairIndex (fun _ => 0) (.idx 0) (.idx 1)) / (-(4 * d)))) = _
  have hp (M : Finset (Sym2 (Fin (lineCount c)))) :
      edgeProduct C M = edgeProduct (splitPairing c a t s) (M.map i.sym2Map) := by
    unfold edgeProduct
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun u _ => ?_
    induction u using Sym2.ind with
    | _ j k =>
      change gramInv c t s (lineVector c j) (lineVector c k) / 2 =
          gramInv c t s (lineVector W (i j)) (lineVector W (i k)) / 2
      rw [lineVector_keptLine c a j, lineVector_keptLine c a k]
  unfold momentPrefactor
  change _ = coeff / (-(4 * d)) * _
  rw [div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [traceIn_external_keptLine c a d hc f hM, hp, mul_div_assoc]

/-- The lengths with a zero for the added line. -/
private theorem insertZeroLine_eq_lengthsAfterInsert (s : ℕ → ℝ) :
    (fun f : β => insertZeroLine (a.val + 1) s f) =
      lengthsAfterInsert c .external a (fun f => s f) := by
  funext f
  have hf := Nat.lt_of_lt_of_eq f.isLt (lineCount_insert_external c a)
  unfold insertZeroLine lengthsAfterInsert
  by_cases h : f.val < a.val + 1
  · have h' : f.val < lineCount c := by have := a.isLt; omega
    simp [h, h', h.ne, show f.val ≤ a.val by omega]
  · by_cases hz : f.val = a.val + 1
    · simp [hz]
    · have h' : f.val - 1 < lineCount c := by omega
      simp [h, hz, h', show ¬ f.val ≤ a.val by omega]

/-- **The word with the external vertex**, with length zero of the added line, as a sum over the
matchings of all lines. -/
private theorem vertexCoeff_eq_sum_matchings (s : Fin (lineCount c) → ℝ) :
    vertexCoeff c d a t (lengthsAfterInsert c .external a s) =
      -momentPrefactor c d t s * ∑ M ∈ matchingsExcept (∅ : Finset β),
        edgeProduct (splitPairing c a t s) M * splitTrace c a d M := by
  unfold vertexCoeff
  rw [masslessIntegrand_eq_sum_matchings]
  simp only [lineCount_insert_external c a, gram_insert_external c a t s]
  have hCov :
      edgeWeight (fun f g : β => gramInv W t (lengthsAfterInsert c .external a s) (lineVector W f)
          (lineVector W g))
        (fun f g => gramInv_comm W t (lengthsAfterInsert c .external a s) (lineVector W f)
          (lineVector W g)) =
      splitPairing c a t s := by
    funext u
    induction u using Sym2.ind with
    | _ f g =>
      change gramInv W t (lengthsAfterInsert c .external a s) (lineVector W f) (lineVector W g) /
          2 =
        gramInv c t s (lineVector W f) (lineVector W g) / 2
      simp only [gramInv, gram_insert_external]
  have hset : Finset.univ.filter (fun E : Finset (Sym2 (Fin (lineCount W))) =>
      IsMatching E ∧ ∀ j, j ∉ matchedLines E ↔ j ∈ (∅ : Finset (Fin (lineCount W)))) =
      matchingsExcept (∅ : Finset β) := by
    ext E
    simp [matchingsExcept]
  rw [hCov, hset]
  simp only [edgeProduct, splitTrace, splitTraceFactors_eq, momentPrefactor, pow_succ]
  ring

end Gaussian

section Derivative

variable (c : PhotonWord) (a : Fin (lineCount c)) (d : ℝ) (t : Times) (s : Fin (lineCount c) → ℝ)
local notation "β" => SplitLine c a
local notation "e₀" => keptLine c a a
local notation "z₀" => addedLine c a
local notation "K" => splitPairing c a t s
local notation "P" => openMoment K (openTrace c a d) z₀

/-- The derivative of the factor in front. -/
private theorem hasDerivAt_momentPrefactor (h : (gram c t s).PosDef) :
    HasDerivAt (fun x => momentPrefactor c d t (Function.update s a x))
      (momentPrefactor c d t s * (-d * K s(e₀, e₀))) (s a) := by
  have hn : (gram c t (Function.update s a (s a))).det ≠ 0 := by
    simpa only [Function.update_eq_self] using h.det_pos.ne'
  have hd := (hasDerivAt_det_gram a h).rpow_const (p := -d / 2) (.inl hn)
  have hp : HasDerivAt (fun x => (gram c t (Function.update s a x)).det ^ (-d / 2))
      ((gram c t s).det ^ (-d / 2) * (-d * K s(e₀, e₀))) (s a) := by
    apply hd.congr_deriv
    simp only [Function.update_eq_self, splitPairing_mk, lineVector_keptLine]
    rw [Real.rpow_sub_one h.det_pos.ne']
    field_simp [h.det_pos.ne']
  unfold momentPrefactor
  exact ((hp.const_mul ((-1 : ℝ) ^ lineCount c)).div_const (-(4 * d))).congr_deriv (by ring)

/-- **The derivative of the weight of an edge** in the length of the line `a` is `-2` times
`markedPairing`. -/
private theorem hasDerivAt_splitPairing (h : (gram c t s).PosDef) (u : Sym2 β) :
    HasDerivAt (fun x => splitPairing c a t (Function.update s a x) u)
      (-(2 * markedPairing K e₀ u)) (s a) := by
  induction u using Sym2.ind with
  | _ f g =>
    have hf := (hasDerivAt_gramInv a h (lineVector (insertPoint .external c a) f)
        (lineVector (insertPoint .external c a) g)).div_const 2
    apply hf.congr_deriv
    simp only [markedPairing_mk, splitPairing_mk, lineVector_keptLine]
    rw [gramInv_comm c t s (lineVector (insertPoint .external c a) f) (lineVector c a)]
    ring

/-- The derivative of the sum `openMoment` is a sum with a marked edge. -/
private theorem hasDerivAt_openMoment (h : (gram c t s).PosDef) :
    HasDerivAt (fun x => openMoment (splitPairing c a t (Function.update s a x)) (openTrace c a d)
        z₀ e₀)
      (-markedMoment K (openTrace c a d) z₀ e₀) (s a) := by
  let J (u : Sym2 β) := 2 * markedPairing K e₀ u
  have hterm (M : Finset (Sym2 β)) :
      HasDerivAt (fun x => edgeProduct (splitPairing c a t (Function.update s a x)) M *
          openTrace c a d e₀ M)
        (∑ u ∈ M, -(J u * edgeProduct K (M.erase u) * openTrace c a d e₀ M)) (s a) := by
    have hp := HasDerivAt.fun_finsetProd (u := M) (fun u _ => hasDerivAt_splitPairing c a t s h u)
    refine (hp.mul_const (openTrace c a d e₀ M)).congr_deriv ?_
    simp only [Function.update_eq_self, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by unfold J edgeProduct; ring
  unfold openMoment markedMoment
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro M _
  rw [← Finset.sum_neg_distrib]
  exact hterm M

/-- A sum over the old lines. -/
private theorem sum_keptLine (F : β → ℝ) :
    (∑ f : Fin (lineCount c), F (keptLine c a f)) =
      F e₀ + ∑ f ∈ Finset.univ \ {z₀, e₀}, F f := by
  have hmap : Finset.univ.map (keptLine c a) = Finset.univ.erase z₀ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, ← Set.mem_range, mem_range_keptLine,
      Finset.mem_erase, and_true]
  have he : e₀ ∈ Finset.univ.erase z₀ :=
      Finset.mem_erase.mpr ⟨keptLine_ne_addedLine c a a, Finset.mem_univ _⟩
  have hS : (Finset.univ.erase z₀).erase e₀ = Finset.univ \ {z₀, e₀} := by
    ext f
    simp [and_comm]
  rw [← Finset.sum_map, hmap, ← Finset.sum_erase_add _ F he, add_comm, hS]

/-- **The derivative of the vector part** of the line `a` is the integrand for the external vertex
minus the vector parts of all lines with their pairings. -/
private theorem hasDerivAt_vectorPart (hc : IsHardWord c) (h : (gram c t s).PosDef) :
    HasDerivAt (fun x => vectorPart c d a t (Function.update s a x))
      (vertexCoeff c d a t (lengthsAfterInsert c .external a s) -
        ∑ f : Fin (lineCount c), gramInv c t s (lineVector c a) (lineVector c f) *
            vectorPart c d f t s) (s a) := by
  have hp := (hasDerivAt_momentPrefactor c a d t s h).mul (hasDerivAt_openMoment c a d t s h)
  refine hp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun x => vectorPart_eq_openMoment c a d t hc _ a))
    |>.congr_deriv ?_
  simp only [Function.update_eq_self]
  have hb := sum_contractions K (openTrace c a d) (splitTrace c a d)
      (keptLine_ne_addedLine c a a).symm d
    (fun f => by rw [splitPairing_mk, splitPairing_mk, lineVector_addedLine, lineVector_keptLine])
    (splitTrace_paired c a d hc) (fun f g hf hg hfg M hM =>
      splitTrace_add_swap c a d hc hf hg hfg hM)
  have hsum :
      (∑ f : Fin (lineCount c), gramInv c t s (lineVector c a) (lineVector c f) *
        vectorPart c d f t s) =
        momentPrefactor c d t s * (2 * (K s(e₀, e₀) * P e₀ +
          ∑ f ∈ Finset.univ \ {z₀, e₀}, K s(e₀, f) * P f)) := by
    rw [← sum_keptLine c a (fun f => K s(e₀, f) * P f)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [vectorPart_eq_openMoment c a d t hc s f, splitPairing_mk, lineVector_keptLine,
        lineVector_keptLine]
    ring
  rw [vertexCoeff_eq_sum_matchings c a d t s, hsum]
  linear_combination momentPrefactor c d t s * hb

end Derivative

/-- **The derivative of `x * vectorPart`** in the length `x` of the line `e` is the integrand of the
number `a` plus `x` times the integrand of the word with the external vertex. -/
theorem hasDerivAt_mul_vectorPart (c : PhotonWord) (hc : IsHardWord c) (d : ℝ) (t : Times)
    (ht : t ∈ orth Photon) (e : ℕ) (he : e < lineCount c) (s : ℕ → ℝ) (hs : ∀ f, 0 ≤ s f) :
    HasDerivAt (fun x => x * vectorPart c d e t (fun f => Function.update s e x f))
      (vectorCoeff c d ⟨e, he⟩ t (fun f => s f) +
        s e * vertexCoeff c d e t (fun f => insertZeroLine (e + 1) s f)) (s e) := by
  let a : Fin (lineCount c) := ⟨e, he⟩
  let r : Fin (lineCount c) → ℝ := fun f => s f.val
  have hr : (gram c t r).PosDef := gram_posDef c ht (fun f => hs f)
  have hu (x : ℝ) : (fun f : Fin (lineCount c) => Function.update s e x f.val) =
      Function.update r a x := by
    funext f
    by_cases hf : f = a
    · subst f
      simp [a]
    · have hf' : (f : ℕ) ≠ e := fun h => hf (Fin.ext h)
      simp [Function.update_of_ne hf, Function.update_of_ne hf', r]
  simp_rw [hu]
  have h := hasDerivAt_vectorPart c a d t r hc hr
  refine ((hasDerivAt_id (s e)).mul h).congr_deriv ?_
  have hsame : Function.update r a (s e) = r := Function.update_eq_self _ _
  rw [← insertZeroLine_eq_lengthsAfterInsert c a s, hsame]
  change 1 * vectorPart c d a t r + s e *
      (vertexCoeff c d a t (fun f => insertZeroLine (e + 1) s f) -
        ∑ f : Fin (lineCount c), gramInv c t r (lineVector c a) (lineVector c f) *
            vectorPart c d f t r) = _
  unfold vectorCoeff
  ring

end

end QED.FourLoop.GroupV.Word.Matching

end
