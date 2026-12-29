/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.HalfWordSums
public import QED.FourLoop.GroupV.SoftLimit.WordValues

/-!
# A half as a sum of skeleton integrals

* `LineAlgebra.halfSeries_eq_sum_skeletonIntegral`: a half is the sum over its skeletons and over
  the distributions of the other photons on their lines, with dressed lines.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section

section Slots

/-- A list of photons, each with the set of photons in the gap after it. -/
private abbrev Slots := List (Photon × (Finset Photon))

/-- The photons in the gaps. -/
private def reserved : Slots → Finset Photon
  | [] => ∅
  | p :: l => p.2 ∪ reserved l

/-- The word of the listed photons without the gaps. -/
private def spine (l : Slots) : List (Point 4) := l.map fun p => Word.Point.photon p.1

/-- The listed photons lie in `R`, and the sets in the gaps are disjoint from `R` and from each
other. -/
private def Separated (R : Finset Photon) : Slots → Prop
  | [] => True
  | p :: l => p.1 ∈ R ∧ Disjoint p.2 (R ∪ reserved l) ∧ Separated R l

/-- The formal product of the listed photons and the strings in their gaps. -/
private def formalSlots (m : Series) : Slots → FormalWords
  | [] => 1
  | p :: l => FormalWords.single [.photon p.1] * (FormalWords.string m p.2.card p.2 * formalSlots m
      l)

private theorem names_cons (p : Point 4) (w : List (Point 4)) :
    wordPhotons (p :: w) = wordPhotons [p] ∪ wordPhotons w := wordPhotons_append [p] w

@[simp] private theorem names_single_ph (i : Photon) : wordPhotons [.photon i] = {i} := by
  ext j
  simp

private theorem names_cons_ph (i : Photon) (w : List (Point 4)) :
    wordPhotons (.photon i :: w) = {i} ∪ wordPhotons w := by rw [names_cons, names_single_ph]

private theorem mem_reserved (l : Slots) (i : Photon) :
    i ∈ reserved l ↔ ∃ p ∈ l, i ∈ p.2 := by
  induction l with
  | nil => simp [reserved]
  | cons p l ih =>
    simp only [reserved, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (hi | ⟨q, hq, hi⟩)
      · exact ⟨p, Or.inl rfl, hi⟩
      · exact ⟨q, Or.inr hq, hi⟩
    · rintro ⟨q, (rfl | hq), hi⟩
      · exact Or.inl hi
      · exact Or.inr ⟨q, hq, hi⟩

/-- Every term retains its spine, and can use extra labels only from its assigned gaps. -/
private theorem formalSlots_generated (m : Series) (R : Finset Photon) (l : Slots) (hl :
    Separated R l) :
    Generated (fun w => wordPhotons (spine l) ⊆ wordPhotons w ∧
        wordPhotons w ⊆ R ∪ reserved l) (formalSlots m l) := by
  induction l with
  | nil => rw [formalSlots, ← single_nil]; exact .atom [] ⟨by simp [spine], by simp⟩
  | cons p l ih =>
    obtain ⟨hp, hd, hl⟩ := hl
    have hg := (string_generated m p.2.card p.2).mul (ih hl)
      (R := fun w => wordPhotons (spine l) ⊆ wordPhotons w ∧ wordPhotons w ⊆ R ∪ reserved (p :: l))
      (fun a b ha hb => by
        simp only [wordPhotons_append]
        refine ⟨hb.1.trans Finset.subset_union_right, Finset.union_subset ?_ ?_⟩
        · exact ha.1.trans (Finset.subset_union_left.trans Finset.subset_union_right)
        · exact hb.2.trans (Finset.union_subset_union_right Finset.subset_union_right))
    have hph : Generated (fun w => w = [.photon p.1]) (FormalWords.single [.photon p.1]) :=
        .atom _ rfl
    exact hph.mul hg (fun a w ha hw => by
      subst a
      simp only [spine, List.map_cons, names_cons_ph, wordPhotons_append]
      exact ⟨Finset.union_subset_union_right hw.1, Finset.union_subset
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hp)) hw.2⟩)

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The matrix product of the listed photons and the dressed lines in their gaps. -/
private def slotValue (T : LineAlgebra D A) (t u : Times) (b : SampleData D A) (s :
    Finset Photon) : Slots → A
  | [] => 1
  | p :: l =>
    let s' := toggle s (.photon p.1)
    slotValue T t u b s' l *
      (dressedLine T t u p.2 (momentumAt 0 u (fun i => (b i).1) s') * (b p.1).2)

private theorem step_subset {R s : Finset Photon} {i : Photon} (hs : s ⊆ R) (hi : i ∈ R) :
    toggle s (.photon i) ⊆ R := by
  exact (advanceWord_subset s [.photon i]).trans (Finset.union_subset hs (by simpa using hi))

/-- In a closed insertion, fixed photons supply the entering momentum throughout. -/
private theorem eval_closed_at (T : LineAlgebra D A) (t u : Times) (R s B : Finset Photon) (b :
    SampleData D A)
    (hs : s ⊆ R) (hd : Disjoint B R) {F : FormalWords} (hF : Generated (ClosedOn B) F) :
    evalSum T t u R 0 s b F =
      evalSum T t u ∅ (momentumAt 0 u (fun i => (b i).1) s) ∅ b F := by
  apply hF.agree
  intro w hw
  have hB : Disjoint (wordPhotons w) R := hd.mono_left hw.1
  have hn : wordPhotons w \ R = wordPhotons w := Finset.sdiff_eq_self_of_disjoint hB
  rw [evalSum_single, evalSum_single, hn, Finset.sdiff_empty]
  apply contractLabels_congr
  intro y r
  let c := patchData T (wordPhotons w) b y r
  have hm : momentumAt (0 : Momentum D) u (fun i => (c i).1) s =
      momentumAt 0 u (fun i => (b i).1) s := by
    apply momentum_congr
    intro i hi
    exact congrArg Prod.fst (patchData_of_notMem T (wordPhotons w) b y r
      (fun he => Finset.disjoint_left.mp hB he (hs hi)))
  have he := raw_shift T u 0 s ∅ w c (by simpa using hB.symm.mono_left hs)
  simpa only [Finset.union_empty, Finset.empty_union, hm] using he

variable [CompleteSpace A]

private theorem eval_prepend (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    (R s : Finset Photon) (b : SampleData D A) (i : Photon) (hi : i ∈ R) (hs : s ⊆ R)
    {P : List (Point 4) → Prop} {F : FormalWords} (hF : Generated P F) :
    evalSum T t u R 0 s b (FormalWords.single [.photon i] * F) =
      evalSum T t u R 0 (toggle s (.photon i)) b F *
        (T.line (momentumAt 0 u (fun j => (b j).1) (toggle s (.photon i))) * (b i).2) := by
  let s' := toggle s (.photon i)
  have ha : Generated (fun w => w = [.photon i]) (FormalWords.single [.photon i]) := .atom _ rfl
  have hn : wordPhotons [.photon i] \ R = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
      (by simpa using hi)
  have he := Generated.eval_mul ha hF (evalSum T t u R 0 s b) (evalSum T t u R 0 s b)
    (evalSum T t u R 0 s' b) (fun a w ha _ => by
      subst a
      exact evalSum_append T t u h R (Or.inl rfl) s b [.photon i] w hs
        (step_subset hs hi) (by rw [hn]; simp))
  rw [he, evalSum_single, hn, contract_empty]
  simp [s', travelKernel, vertexValue]

/-- Contracting the filled slots produces a dressed line in every gap. -/
private theorem eval_slots (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    (R s : Finset Photon) (b : SampleData D A) (l : Slots) (hl : Separated R l) (hs : s ⊆ R) :
    evalSum T t u R 0 s b (formalSlots (sideMass D t u) l) = slotValue T t u b s l := by
  induction l generalizing s with
  | nil => simp [formalSlots, slotValue]
  | cons p l ih =>
    obtain ⟨hp, hd, hl⟩ := hl
    let m := sideMass D t u
    let s' := toggle s (.photon p.1)
    have hs' : s' ⊆ R := step_subset hs hp
    let e := evalSum T t u R 0 s' b
    have hF := string_generated m p.2.card p.2
    have hL := formalSlots_generated m R l hl
    have hmul := Generated.eval_mul hF hL e e e (fun a w ha hw => by
      have hn : wordPhotons w \ R ⊆ reserved l := by
        intro i hi
        obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hi
        exact (Finset.mem_union.mp (hw.2 hin)).resolve_left hout
      have hd' : Disjoint (wordPhotons a \ R) (wordPhotons w \ R) :=
        hd.mono (Finset.sdiff_subset.trans ha.1) (hn.trans Finset.subset_union_right)
      have he := evalSum_append T t u h R (Or.inl rfl) s' b a w hs' (by rwa [ha.advanceWord_eq]) hd'
      simpa only [ha.advanceWord_eq] using he)
    have ha := hF.mul hL (R := fun _ => True) fun _ _ _ _ => trivial
    let K := momentumAt 0 u (fun i => (b i).1) s'
    have hK : IsInStripOrZero (3/4) K := by
      have hm := (momentum_data u h.scale (fun i => (b i).1)
        (by norm_num : 0 ≤ (0 : ℝ)) (K := 0) (Or.inl rfl) s').1
      rcases hm with h0 | h1
      · exact Or.inl h0
      · have hc : s'.card ≤ 4 := by simpa using Finset.card_le_univ s'
        have hc' : (s'.card : ℝ) ≤ 4 := by exact_mod_cast hc
        exact Or.inr (isInStrip_mono (by linarith) h1)
    change evalSum T t u R 0 s b (FormalWords.single [.photon p.1] * (FormalWords.string m p.2.card
        p.2 * formalSlots m l)) =
      slotValue T t u b s' l * (dressedLine T t u p.2 K * (b p.1).2)
    rw [eval_prepend T t u h R s b p.1 hp hs ha]
    change e (FormalWords.string m p.2.card p.2 * formalSlots m l) * (T.line K * (b p.1).2) = _
    rw [hmul]
    change (evalSum T t u R 0 s' b (formalSlots m l) *
      evalSum T t u R 0 s' b (FormalWords.string m p.2.card p.2)) * (T.line K * (b p.1).2) = _
    rw [ih s' hl hs', eval_closed_at T t u R s' p.2 b hs'
      (hd.mono_right Finset.subset_union_left) hF]
    change (slotValue T t u b s' l * evalSum T t u ∅ K ∅ b (FormalWords.string m p.2.card p.2)) *
      (T.line K * (b p.1).2) = _
    rw [mul_assoc, ← mul_assoc (evalSum T t u ∅ K ∅ b _) (T.line K), evalSum_string T t u h hK]
    rfl

end Slots

section Outer

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

private theorem contract_add (T : LineAlgebra D A) (t u : Times) (U : Finset Photon) (b :
    SampleData D A)
    {F G : SampleData D A → A} (hf : ContractOK T t u U b F) (hg : ContractOK T t u U b G) :
    ContractOK T t u U b (fun c => F c + G c) ∧
      contractLabels T t u U b (fun c => F c + G c) =
        contractLabels T t u U b F + contractLabels T t u U b G := by
  constructor
  · intro r
    simp only [smul_add]
    exact (hf r).add (hg r)
  · simp only [contractLabels, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by
      simp only [smul_add]
      exact integral_add (hf r) (hg r)

private theorem contract_smul (T : LineAlgebra D A) (t u : Times) (U : Finset Photon) (b :
    SampleData D A)
    (a : ℂ) {F : SampleData D A → A} (hf : ContractOK T t u U b F) :
    ContractOK T t u U b (fun c => a • F c) ∧
      contractLabels T t u U b (fun c => a • F c) = a • contractLabels T t u U b F := by
  have he (y : U → RealVector D) (r : U → Fin D) :
      photonWeight t u U y • (a • F (patchData T U b y r)) =
        a • (photonWeight t u U y • F (patchData T U b y r)) := smul_comm _ _ _
  constructor
  · intro r
    simp only [he]
    exact Integrable.smul a (hf r)
  · simp only [contractLabels, Finset.smul_sum, he, integral_smul]

/-- A common set of internal labels may be held fixed while an insertion is integrated. -/
private theorem eval_freeze (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    (Z U : Finset Photon) (hd : Disjoint Z U) (b : SampleData D A) {F : FormalWords}
    (hF : Generated (fun w => U ⊆ wordPhotons w) F) :
    ContractOK T t u U b (fun c => evalSum T t u (Z ∪ U) 0 ∅ c F) ∧
      evalSum T t u Z 0 ∅ b F =
        contractLabels T t u U b (fun c => evalSum T t u (Z ∪ U) 0 ∅ c F) := by
  induction hF with
  | atom w hw =>
    let S := wordPhotons w \ (Z ∪ U)
    have hSU : Disjoint U S := by
      refine Finset.disjoint_left.mpr fun i hi hS => ?_
      exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_right _ hi)
    have hn : wordPhotons w \ Z = U ∪ S := by
      ext i
      simp only [S, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hn, hz⟩
        by_cases hu : i ∈ U
        · exact Or.inl hu
        · exact Or.inr ⟨hn, not_or.mpr ⟨hz, hu⟩⟩
      · rintro (hu | ⟨hn, hs⟩)
        · exact ⟨hw hu, fun hz => Finset.disjoint_left.mp hd hz hu⟩
        · exact ⟨hn, fun hz => hs (Or.inl hz)⟩
    simp only [evalSum_single, hn]
    exact ⟨contract_outerOK T t u U S hSU b _ (h.integrable (Or.inl rfl) _ _ _ _),
      contract_union T t u U S hSU b _ (h.integrable (Or.inl rfl) _ _ _ _)⟩
  | zero => simp [ContractOK, contractLabels]
  | add _ _ ha hb =>
    simp only [map_add]
    obtain ⟨hi, he⟩ := contract_add T t u U b ha.1 hb.1
    exact ⟨hi, (congrArg₂ (· + ·) ha.2 hb.2).trans he.symm⟩
  | smul a _ hi =>
    simp only [map_smul]
    obtain ⟨hj, he⟩ := contract_smul T t u U b a hi.1
    exact ⟨hj, (congrArg (a • ·) hi.2).trans he.symm⟩

/-- The list of the photons `f` with the gaps `X`. -/
private def toSlots {n : ℕ} (f : Fin n → Photon) (X : Fin n → Finset Photon) : Slots :=
  List.ofFn fun i => (f i, X i)

private theorem spine_toSlots {n : ℕ} (f : Fin n → Photon) (X : Fin n → Finset Photon) :
    spine (toSlots f X) = (List.ofFn f).map Word.Point.photon := by
  simp only [spine, toSlots, List.map_ofFn, Function.comp_def]

private theorem separated_toSlots (R : Finset Photon) {n : ℕ} (f : Fin n → Photon) (X : Fin n →
    Finset Photon)
    (hf : ∀ i, f i ∈ R) (hR : ∀ i, Disjoint (X i) R)
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) : Separated R (toSlots f X) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change Separated R (List.ofFn fun i => (f i, X i))
    rw [List.ofFn_succ]
    refine ⟨hf 0, Finset.disjoint_union_right.mpr ⟨hR 0, ?_⟩,
      ih (fun i => f i.succ) (fun i => X i.succ) (fun i => hf i.succ) (fun i => hR i.succ)
        (fun i j hne => hX i.succ j.succ (fun he => hne (Fin.succ_inj.mp he)))⟩
    refine Finset.disjoint_left.mpr fun i hi hb => ?_
    obtain ⟨p, hp, hb⟩ := (mem_reserved _ i).mp hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact Finset.disjoint_left.mp (hX 0 j.succ (Fin.succ_ne_zero j).symm) hi hb

private theorem formalSlots_ofFn (m : Series) {n : ℕ} (f : Fin n → Photon) (X : Fin n →
    Finset Photon) :
    formalSlots m (toSlots f X) =
      (List.ofFn fun e => FormalWords.single [.photon (f e)] * FormalWords.string m (X e).card (X
          e)).prod := by
  induction n with
  | zero => simp [toSlots, formalSlots]
  | succ n ih =>
    unfold toSlots
    rw [List.ofFn_succ, List.ofFn_succ, formalSlots, List.prod_cons, mul_assoc]
    rw [← ih]
    rfl

private theorem filled_toSlots (m : Series) {n : ℕ} (f : Fin n → Photon) (X : Fin n →
    Finset Photon) :
    FormalWords.filled m (List.ofFn f) n X = formalSlots m (toSlots f X) := by
  rw [FormalWords.filled, formalSlots_ofFn, List.ofFn_congr List.length_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  have hi : (Fin.cast List.length_ofFn.symm i : Fin (List.ofFn f).length).val < n := i.isLt
  rw [dite_eq_left hi]
  simp only [List.get_ofFn, Fin.cast_cast, Fin.cast_refl, id_eq]
  rfl

private theorem slotValue_ofFn (T : LineAlgebra D A) (t u : Times) (b : SampleData D A) (s :
    Finset Photon)
    {n : ℕ} (f : Fin n → Photon) (X : Fin n → Finset Photon) :
    slotValue T t u b s (toSlots f X) =
      (List.ofFn fun e : Fin n => dressedLine T t u (X e) (momentumAt 0 u (fun i => (b i).1)
        (advanceWord s (((List.ofFn f).map Word.Point.photon).take (e.val +
            1)))) * (b (f e)).2).reverse.prod := by
  induction n generalizing s with
  | zero => simp [toSlots, slotValue]
  | succ n ih =>
    unfold toSlots
    rw [List.ofFn_succ, List.ofFn_succ, slotValue]
    simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      List.ofFn_succ (f := f), List.map_cons, Fin.val_zero, zero_add,
      List.take_succ_cons, List.take_zero, advanceWord_cons, advanceWord_nil]
    exact congrArg (· * _) (ih (toggle s (.photon (f 0))) (fun i => f i.succ) (fun i => X i.succ))

private theorem fillings_separated (Z U B : Finset Photon) {f : Fin (Z.card + 2 * U.card) → Photon}
    (hf : f ∈ halfWords Z U) (hd : Disjoint Z B)
    {X : Fin (Z.card + 2 * U.card) → Finset Photon} (hX : X ∈ gapFillings _ (B \ U)) :
    Separated (Z ∪ U) (toSlots f X) := by
  obtain ⟨hsep, hunion⟩ := (Finset.mem_filter.mp hX).2
  refine separated_toSlots (Z ∪ U) f X (fun i => ?_) (fun i => ?_) hsep
  · rw [← (Finset.mem_filter.mp hf).2.1, List.mem_toFinset]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · refine Finset.disjoint_left.mpr fun j hj hr => ?_
    have hm : j ∈ B \ U := by
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
    rcases Finset.mem_union.mp hr with hz | hu
    · exact Finset.disjoint_left.mp hd hz (Finset.mem_sdiff.mp hm).1
    · exact (Finset.mem_sdiff.mp hm).2 hu

end Outer

section Half

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The photon ends of a half, each followed by its mass insertions. -/
private def halfPoints {n : ℕ} (f : Fin n → Photon) (a : Fin n → Fin 5) : List (Point 4) :=
  (List.ofFn fun e => Word.Point.photon (f e) :: List.replicate (a e).val Word.Point.unit).flatten

private theorem names_halfPoints {n : ℕ} (f : Fin n → Photon) (a : Fin n → Fin 5) :
    wordPhotons (halfPoints f a) = (List.ofFn f).toFinset := by
  rw [← wordPhotons_map (List.ofFn f)]
  ext i
  simp only [mem_wordPhotons, ← List.count_pos_iff, halfPoints, count_blocks, List.map_ofFn,
      Function.comp_def]

omit [NormedRing A] [NormedAlgebra ℂ A] in
private theorem half_prefix_momentum (u : Times) (b : SampleData D A) {n : ℕ} (f : Fin n → Photon)
    (hc : ∀ i, (List.ofFn f).count i ≤ 2) (e : ℕ) :
    momentumAt 0 u (fun i => (b i).1) (advanceWord ∅ ((List.ofFn fun j => Word.Point.photon (f
        j)).take (e + 1))) =
      ∑ i : Photon, if ((List.ofFn f).take (e + 1)).count i =
          1 then scaledMomentum (u i) (b i).1 else 0 := by
  have hinj : Function.Injective (Word.Point.photon (n := 4)) := fun _ _ => Word.Point.photon.inj
  have he : (List.ofFn fun j => Word.Point.photon (f j)) = (List.ofFn f).map Word.Point.photon := by
    simp only [List.map_ofFn, Function.comp_def]
  rw [he, advance_eq_cover _ (fun i => by rw [List.count_map_of_injective _ _ hinj]; exact hc i)]
  simp only [momentumAt, zero_add, photonsOver, Finset.sum_filter, ← List.map_take,
    List.count_map_of_injective _ _ hinj]

/-- The two index types for the mass insertions of a half. -/
private def unitsEquiv {n : ℕ} (f : Fin n → Photon) : (Fin n → Fin 5) ≃ (Fin (List.ofFn f).length →
    Fin 5) where
  toFun a e := a (Fin.cast List.length_ofFn e)
  invFun a e := a (Fin.cast List.length_ofFn.symm e)
  left_inv a := by funext e; rfl
  right_inv a := by funext e; rfl

private theorem unitsEquiv_sum {n : ℕ} (f : Fin n → Photon) (a : Fin n → Fin 5) :
    (∑ e, (unitsEquiv f a e).val) = ∑ e, (a e).val :=
  (finCongr (List.length_ofFn (f := f))).sum_comp (fun e => (a e).val)

/-- The mass insertions of a half give the powers of its lines. -/
private theorem eval_half_word (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    (x : MomentumSample D) (v : Photon → A) (Z U : Finset Photon) (hd : Disjoint Z U)
    (f : Fin (Z.card + 2 * U.card) → Photon) (hf : f ∈ halfWords Z U)
    (a : Fin (Z.card + 2 * U.card) → Fin 5) :
    evalSum T t u Z 0 ∅ (sampleData x v) (FormalWords.single (halfPoints f a)) =
      halfWordIntegral T t u x v U (List.ofFn f) (unitsEquiv f a) := by
  have hn : wordPhotons (halfPoints f a) \ Z = U := by
    rw [names_halfPoints, (Finset.mem_filter.mp hf).2.1]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hi, hz⟩ => hi.resolve_left hz, fun hu =>
      ⟨Or.inr hu, fun hz => Finset.disjoint_left.mp hd hz hu⟩⟩
  rw [evalSum_single, hn, contractLabels_eq_integral T t u U _ _ (h.integrable (Or.inl rfl) _ _ _
      _)]
  unfold halfWordIntegral
  apply integral_congr_ae
  filter_upwards [] with y
  apply congrArg (photonWeight t u U y • ·)
  refine Finset.sum_congr rfl fun r _ => ?_
  let b := patchData T U (sampleData x v) y r
  have hc := count_halfWord_le Z U hf
  change travelKernel T u 0 ∅ (halfPoints f a) b = _
  rw [travelKernel, halfPoints, travel_blocks _ _ rfl]
  simp only [half_prefix_momentum u b f hc]
  rw [List.ofFn_congr List.length_ofFn]
  apply congrArg (fun l : List A => l.reverse.prod)
  apply congrArg List.ofFn
  funext e
  simp only [Fin.val_cast, List.get_ofFn, Fin.cast_cast, Fin.cast_refl, id_eq]
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· ^ ·)
    · apply congrArg T.line
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ U <;> simp [b, patchData, Function.updateFinset, sampleData, hi]
    · rfl
  · by_cases hi : f e ∈ U <;> simp [b, vertexValue, patchData, Function.updateFinset, sampleData,
      hi]

/-- The integral of the formal half is the half. -/
private theorem eval_half (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    (x : MomentumSample D) (v : Photon → A) (Z B : Finset Photon) (hz : Z.Nonempty) (hd :
        Disjoint Z B) :
    evalSum T t u Z 0 ∅ (sampleData x v) (FormalWords.half (sideMass D t u) Z B) =
        halfSeries T t u x Z B v := by
  unfold FormalWords.half halfSeries
  rw [ite_eq_right hz.ne_empty]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun f hf => ?_
  have hd' := hd.mono_right (Finset.mem_powerset.mp hU)
  rw [← (unitsEquiv f).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [unitsEquiv_sum]
  split
  · rw [map_smul]
    exact congrArg (_ • ·) (eval_half_word T t u h x v Z U hd' f hf a)
  · rw [map_zero]

private theorem slotValue_skel (T : LineAlgebra D A) (t u : Times) (x : MomentumSample D) (v :
    Photon → A)
    (Z U : Finset Photon)
    (f : Fin (Z.card + 2 * U.card) → Photon) (hf : f ∈ halfWords Z U)
    (X : Fin (Z.card + 2 * U.card) → Finset Photon) (y : U → RealVector D) (r : U → Fin D) :
    slotValue T t u (patchData T U (sampleData x v) y r) ∅ (toSlots f X) =
      Word.wordMatrix ((List.ofFn f).map Word.Point.photon ++ [.external])
        (fun e => gapLines T t u _ X e (0 + ∑ i ∈ photonsOver ((List.ofFn f).map Word.Point.photon
            ++ [.external]) e,
          photonFlow u x U y i))
        (fun p => match p with
          | .photon i => if hi : i ∈ U then T.gamma (r ⟨i, hi⟩) else v i
          | _ => 1) := by
  rw [slotValue_ofFn, mats_concat, one_mul]
  have hlen : ((List.ofFn f).map Word.Point.photon).length = Z.card + 2 * U.card := by simp
  rw [List.ofFn_congr hlen]
  apply congrArg (fun l : List A => l.reverse.prod)
  apply congrArg List.ofFn
  funext e
  simp only [Fin.val_cast, List.getElem_map, List.getElem_ofFn, gapLines, dite_eq_left e.isLt]
  have hc (i : Photon) : ((List.ofFn f).map (Word.Point.photon (n :=
      4)) ++ [Word.Point.external]).count (Word.Point.photon i) ≤ 2 := by
    simpa only [List.count_append, List.count_cons, List.count_nil, show
      (Word.Point.external == Word.Point.photon i) = false by simp, Bool.false_eq_true, ite_false,
          zero_add, add_zero,
      List.count_map_of_injective _ _ (fun _ _ => Word.Point.photon.inj)] using count_halfWord_le Z
          U hf i
  have hcover : photonsOver ((List.ofFn f).map Word.Point.photon ++ [.external]) e =
      advanceWord ∅ (((List.ofFn f).map Word.Point.photon).take (e.val + 1)) := by
    rw [← advance_eq_cover _ hc, List.take_append_of_le_length (by simp)]
  apply congrArg₂ (· * ·)
  · rw [hcover]
    apply congrArg (dressedLine T t u (X e))
    unfold momentumAt
    apply congrArg ((0 : Momentum D) + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ U <;> simp [photonFlow, patchData, Function.updateFinset, sampleData, hi]
  · by_cases hi : f e ∈ U <;> simp [patchData, Function.updateFinset, sampleData, hi]

variable [CompleteSpace A]

/-- The integral of a skeleton with strings in its gaps is `skeletonIntegral` with dressed lines.
-/
private theorem eval_filled (T : LineAlgebra D A) (t u : Times) (h : IsAdmissible T t u)
    (x : MomentumSample D) (v : Photon → A) (Z B U : Finset Photon) (hd : Disjoint Z B) (hU : U ⊆ B)
    (f : Fin (Z.card + 2 * U.card) → Photon) (hf : f ∈ halfWords Z U)
    (X : Fin (Z.card + 2 * U.card) → Finset Photon) (hX : X ∈ gapFillings _ (B \ U)) :
    evalSum T t u Z 0 ∅ (sampleData x v) (FormalWords.filled (sideMass D t u) (List.ofFn f) _ X) =
      skeletonIntegral T t u x U 0 ((List.ofFn f).map Word.Point.photon ++ [.external]) (gapLines T
          t u _ X) v := by
  let R := Z ∪ U
  let l := toSlots f X
  let b := sampleData x v
  have hd' := hd.mono_right hU
  have hl : Separated R l := fillings_separated Z U B hf hd hX
  have hn : wordPhotons (spine l) = R := by
    rw [spine_toSlots f X, wordPhotons_map, (Finset.mem_filter.mp hf).2.1]
  have hg := (formalSlots_generated (sideMass D t u) R l hl).mono
    (Q := fun w => U ⊆ wordPhotons w) (fun w hw =>
        by rw [hn] at hw; exact Finset.subset_union_right.trans hw.1)
  obtain ⟨hok, he⟩ := eval_freeze T t u h Z U hd' b hg
  rw [filled_toSlots]
  change evalSum T t u Z 0 ∅ b (formalSlots (sideMass D t u) l) = _
  rw [he]
  have hval (c : SampleData D A) :
      evalSum T t u R 0 ∅ c (formalSlots (sideMass D t u) l) = slotValue T t u c ∅ l :=
    eval_slots T t u h R ∅ c l hl (Finset.empty_subset _)
  change contractLabels T t u U b (fun c => evalSum T t u R 0 ∅ c (formalSlots (sideMass D t u) l))
      = _
  simp only [hval]
  have hvok : ContractOK T t u U b (fun c => slotValue T t u c ∅ l) :=
    contractOK_congr T t u U b (fun y r => hval (patchData T U b y r)) hok
  rw [contractLabels_eq_integral T t u U b _ hvok]
  unfold skeletonIntegral skeletonIntegrand
  apply integral_congr_ae
  filter_upwards [] with y
  apply congrArg (photonWeight t u U y • ·)
  refine Finset.sum_congr rfl fun r _ => ?_
  exact slotValue_skel T t u x v Z U f hf X y r

end Half

/-- The mass of the empty set of photons is zero. -/
private theorem sideMass_empty (D : ℕ) (t u : Times) : sideMass D t u ∅ = 0 := by
  have hw : irreducibleWords ∅ = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
    have hpos : (∅ : Finset Photon).Nonempty := (Finset.mem_filter.mp hf).2.1
    exact Finset.not_nonempty_empty hpos
  let p := bareSelfEnergy wickWords D (fun i => t i / (u i) ^ 2) (fun _ => Side.before) Side.before
  have hp (j : ℕ) : p j ∅ = 0 := by
    unfold p bareSelfEnergy
    split
    · rw [hw, Finset.sum_empty]
    · rfl
  have hs (m : Series) : (-Series.subst p m) ∅ = 0 := by simp [Series.subst, Series.mul, hp]
  change ((∏ i ∈ (∅ : Finset Photon), u i ^ (4 - (D : ℝ)) : ℝ) : ℂ) * (Series.massSolution p) ∅ = 0
  suffices hm : Series.massSolution p ∅ = 0 by rw [hm, mul_zero]
  unfold Series.massSolution
  rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply']
  exact hs _

section

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅] [CompleteSpace 𝔅]

/-- A half is the sum of the skeleton integrals with dressed lines. -/
theorem LineAlgebra.halfSeries_eq_sum_skeletonIntegral (T : LineAlgebra D 𝔅)
    (hT : T.IsRegular) (t : Times) (ht : t ∈ orth Photon) (u : Times) (hu : u ∈ unitScales)
    (x : MomentumSample D) (Z B : Finset Photon) (hZ : Z.Nonempty) (hZB : Disjoint Z B)
    (v : Photon → 𝔅) :
    halfSeries T t u x Z B v = ∑ U ∈ B.powerset,
      ∑ f ∈ halfWords Z U with IsSkeleton ((List.ofFn f).map Point.photon ++ [.external]),
        ∑ X ∈ gapFillings (Z.card + 2 * U.card) (B \ U),
          skeletonIntegral T t u x U 0 ((List.ofFn f).map Point.photon ++ [.external])
            (gapLines T t u _ X) v := by
  have h : IsAdmissible T t u :=
    ⟨hT, fun i => ⟨QED.DimReg.DilVal.mem_orth.mp hu.2 i, (hu.1 i).2⟩,
      QED.DimReg.DilVal.mem_orth.mp ht⟩
  rw [← eval_half T t u h x v Z B hZ hZB, FormalWords.half_eq_sum_skeletons _ (sideMass_empty D t
      u) Z B hZ hZB]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun f hf =>
    Finset.sum_congr rfl fun X hX => ?_
  exact eval_filled T t u h x v Z B U hZB (Finset.mem_powerset.mp hU)
    f (Finset.mem_filter.mp hf).1 X hX

end

end

end

end QED.FourLoop.GroupV.SoftLimit
