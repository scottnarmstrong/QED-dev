/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.WordSums
public import QED.FourLoop.GroupV.SoftLimit.SelfEnergyValues

/-!
# The self-energy as a sum of skeleton integrals

* `LineAlgebra.properSelfEnergy_eq_sum_skeletonIntegral`: the proper self-energy is the sum over
  the irreducible skeletons and over the distributions of the other photons on their lines, with
  dressed lines.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

/-- The photons in the gaps of a word. -/
def fillNames : List (Point 4) → (ℕ → Finset Photon) → Finset Photon
  | [], _ => ∅
  | [_], _ => ∅
  | _ :: q :: ps, X => X 0 ∪ fillNames (q::ps) (fun e => X (e+1))

/-- A photon is in the gaps of a word if it is in the set of one of its lines. -/
theorem mem_fillNames (v : List (Point 4)) (X : ℕ → Finset Photon) (i : Photon) :
    i ∈ fillNames v X ↔ ∃ e < lineCount v, i ∈ X e := by
  induction v generalizing X with
  | nil => simp [fillNames, lineCount]
  | cons p v ih =>
    cases v with
    | nil => simp [fillNames, lineCount]
    | cons q ps =>
      rw [fillNames, Finset.mem_union, ih]
      have hg : lineCount (p::q::ps) = lineCount (q::ps) + 1 := by simp [lineCount]
      constructor
      · rintro (h | ⟨e, he, h⟩)
        · exact ⟨0, by omega, h⟩
        · exact ⟨e+1, by omega, h⟩
      · rintro ⟨e, he, hi⟩
        cases e with
        | zero => exact Or.inl hi
        | succ e => exact Or.inr ⟨e, by omega, hi⟩

/-- The formal product of the points of a word and the strings in its gaps. -/
def fillExpr (m : Series) : List (Point 4) → (ℕ → Finset Photon) → FormalWords
  | [], _ => 1
  | [p], _ => FormalWords.single [p]
  | p :: q :: ps, X =>
    FormalWords.single [p] * FormalWords.string m (X 0).card (X 0) * fillExpr m (q::ps) (fun e => X
        (e+1))

/-- The word `w` contains the photons of `v`, and otherwise only photons of `B`. -/
def FillOn (v : List (Point 4)) (B : Finset Photon) (w : List (Point 4)) : Prop :=
  wordPhotons v ⊆ wordPhotons w ∧ wordPhotons w ⊆ wordPhotons v ∪ B ∧ (v ≠ [] → w ≠ [])

/-- The words of the filled product contain the photons of the word, and otherwise only photons of
the gaps. -/
theorem fillExpr_mem_wordSpan (m : Series) (v : List (Point 4)) (X : ℕ → Finset Photon) :
    fillExpr m v X ∈ wordSpan (FillOn v (fillNames v X)) := by
  induction v generalizing X with
  | nil =>
    rw [fillExpr, ← single_nil]
    exact single_mem_wordSpan ⟨Subset.rfl, Finset.subset_union_left, id⟩
  | cons p v ih =>
    cases v with
    | nil =>
      rw [fillExpr]
      exact single_mem_wordSpan ⟨Subset.rfl, Finset.subset_union_left, id⟩
    | cons q ps =>
      rw [fillExpr, mul_assoc]
      have htail : FormalWords.string m (X 0).card (X 0) * fillExpr m (q::ps) (fun e => X (e+1)) ∈
          wordSpan (fun w => wordPhotons (q::ps) ⊆ wordPhotons w ∧
            wordPhotons w ⊆ wordPhotons (q::ps) ∪ (X 0 ∪ fillNames (q::ps) (fun e => X (e+1)))) :=
                by
        apply mul_mem_wordSpan (string_mem_wordSpan m (X 0).card (X 0)) (ih (fun e => X (e+1)))
        intro a b ha hb
        rw [wordPhotons_append]
        exact ⟨hb.1.trans Finset.subset_union_right,
          Finset.union_subset (ha.1.trans (Finset.subset_union_left.trans
              Finset.subset_union_right))
            (hb.2.1.trans (Finset.union_subset Finset.subset_union_left
              (Finset.subset_union_right.trans Finset.subset_union_right)))⟩
      apply mul_mem_wordSpan (P := fun w => w = [p]) (single_mem_wordSpan rfl) htail
      rintro _ b rfl hb
      have he : wordPhotons (p::q::ps) = wordPhotons [p] ∪ wordPhotons (q::ps) :=
          wordPhotons_append [p] (q::ps)
      simp only [FillOn, wordPhotons_append, he, fillNames]
      refine ⟨Finset.union_subset Finset.subset_union_left (hb.1.trans Finset.subset_union_right),
          ?_,
        fun _ => List.cons_ne_nil _ _⟩
      exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
        (hb.2.trans (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
          Finset.subset_union_right))

/-- The photons of the first gap are integrated independently of the rest of the word. -/
private theorem contract_fill_cons {T : LineAlgebra D A} {t u : Times}
    (ht' : t ∈ orth Photon) (hu : u ∈ unitScales) {K : Momentum D}
    (hL : ∀ S, IsModerate (fun x _ => shiftedLine T u K x S))
    {S H R : Finset Photon} (p : Point 4) {v w : List (Point 4)} (hv : ClosedOn H v) (hw : w ≠ [])
    (hHR : Disjoint H R) (hp : Disjoint (wordPhotons [p]) (H ∪ R))
    (hWH : Disjoint (openPhotons S [p] ∪ wordPhotons w) H)
    (hSR : Disjoint (openPhotons S [p]) R) (x : MomentumSample D) (r : Polarizations D) :
    contractPhotons t u ((H ∪ R) ∩ wordPhotons (p :: (v ++ w))) (wordKernel T u K S (p :: (v ++
        w))) x r =
      contractPhotons t u (R ∩ wordPhotons w) (wordKernel T u K (openPhotons S [p]) w) x r *
        contractPhotons t u (H ∩ wordPhotons v) (gapKernel T u K (openPhotons S [p]) v) x r *
            vertexMatrix T r p := by
  let S' := openPhotons S [p]
  have hsets : (H ∪ R) ∩ wordPhotons (p :: (v ++ w)) = (R ∩ wordPhotons w) ∪ wordPhotons v := by
    change (H ∪ R) ∩ wordPhotons ([p] ++ (v ++ w)) = _
    rw [wordPhotons_append, wordPhotons_append, Finset.inter_union_distrib_left,
        Finset.disjoint_iff_inter_eq_empty.1 hp.symm, Finset.empty_union,
      Finset.inter_union_distrib_left, Finset.inter_eq_right.2 (hv.1.trans
          Finset.subset_union_left),
      Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.1 (hWH.mono_left Finset.subset_union_right).symm,
          Finset.empty_union, Finset.union_comm]
  have he : wordKernel T u K S (p :: (v ++ w)) =
      fun z s => wordKernel T u K S' w z s * gapKernel T u K S' v z s * vertexMatrix T s p := by
    funext z s
    exact bare_cons_gap _ _ p (openPhotons_eq_self S' hv.2) hw
  have hd : Disjoint (R ∩ wordPhotons w) (wordPhotons v) :=
      hHR.symm.mono Finset.inter_subset_left hv.1
  have hhead : Disjoint (wordPhotons [p]) ((R ∩ wordPhotons w) ∪ wordPhotons v) :=
    hp.mono_right (Finset.union_subset (Finset.inter_subset_left.trans Finset.subset_union_right)
      (hv.1.trans Finset.subset_union_left))
  rw [hsets, he, contractPhotons_mul_right ht' hu (isModerate_mul (isModerate_wordKernel hL S' w)
      (isModerate_gapKernel hL S' v))
    (dependsOn_vertexMatrix T p) hhead, Finset.inter_eq_right.2 hv.1]
  rw [contractPhotons_mul ht' hu (isModerate_wordKernel hL S' w) (isModerate_gapKernel hL S' v) hd
    (dependsOn_wordKernel T u K S' w) (dependsOn_gapKernel T u K S' v) (hWH.mono_right hv.1)
    (Finset.disjoint_union_left.2 ⟨hSR.mono_right Finset.inter_subset_left, hd.symm⟩)]

/-- The integral over the photons in the gaps gives the skeleton with dressed lines. -/
theorem eval_fillExpr [CompleteSpace A] {T : LineAlgebra D A} {t u : Times}
    (ht' : t ∈ orth Photon) (hu : u ∈ unitScales) {K : Momentum D}
    (hL : ∀ S, IsModerate (fun x _ => shiftedLine T u K x S)) (v : List (Point 4)) (X : ℕ →
        Finset Photon) (S : Finset Photon)
    (hS : Disjoint (S ∪ wordPhotons v) (fillNames v X))
    (hX : ∀ i < lineCount v, ∀ j < lineCount v, i ≠ j → Disjoint (X i) (X j))
    (x : MomentumSample D) (r : Polarizations D) :
    evalWord T t u K (fillNames v X) S x r (fillExpr (sideMass D t u) v X) =
      wordChain (fun e s => dressedLine T t u (X e) (sampleMomentum u K s x)) (vertexMatrix T r) S
          v := by
  induction v generalizing S X with
  | nil =>
    rw [fillNames, fillExpr, ← single_nil, evalWord, liftWords_word, Finset.empty_inter,
        contractPhotons_empty]
    rfl
  | cons p v ih =>
    cases v with
    | nil =>
      rw [fillNames, fillExpr, evalWord, liftWords_word, Finset.empty_inter, contractPhotons_empty]
      rfl
    | cons q ps =>
      let S' := openPhotons S [p]
      let X' : ℕ → Finset Photon := fun e => X (e+1)
      let R := fillNames (q::ps) X'
      have hg : lineCount (p::q::ps) = lineCount (q::ps) + 1 := by simp [lineCount]
      have hHR : Disjoint (X 0) R := by
        apply Finset.disjoint_left.2
        intro i hi hR
        obtain ⟨j, hj, hij⟩ := (mem_fillNames (q::ps) X' i).1 hR
        exact Finset.disjoint_left.1 (hX 0 (by omega) (j+1) (by omega) (by omega)) hi hij
      have hnames : wordPhotons (p::q::ps) = wordPhotons [p] ∪ wordPhotons (q::ps) :=
        wordPhotons_append [p] (q::ps)
      have hSD : S' ∪ wordPhotons (q::ps) ⊆ S ∪ wordPhotons (p::q::ps) := by
        rw [hnames, ← Finset.union_assoc]
        exact Finset.union_subset_union (openPhotons_subset S [p]) Subset.rfl
      have hpb : wordPhotons [p] ⊆ S ∪ wordPhotons (p::q::ps) := by
        rw [hnames]
        exact Finset.subset_union_left.trans Finset.subset_union_right
      change Disjoint (S ∪ wordPhotons (p::q::ps)) (X 0 ∪ R) at hS
      have hSR := hS.mono hSD (Finset.subset_union_right : R ⊆ X 0 ∪ R)
      have hSH : Disjoint S' (X 0) :=
        hS.mono (Finset.subset_union_left.trans hSD) Finset.subset_union_left
      have hpair : ∀ i < lineCount (q::ps), ∀ j < lineCount (q::ps), i ≠ j →
          Disjoint (X' i) (X' j) :=
        fun i hi j hj hij => hX (i+1) (by omega) (j+1) (by omega) (by omega)
      have he :
          evalWord T t u K (X 0 ∪ R) S x r (fillExpr (sideMass D t u) (p::q::ps) X) =
            evalWord T t u K R S' x r (fillExpr (sideMass D t u) (q::ps) X') *
              evalGap T t u K (X 0) S' x r (FormalWords.string (sideMass D t u) (X 0).card (X 0)) *
                vertexMatrix T r p := by
        unfold evalWord evalGap
        rw [fillExpr, mul_assoc, liftWords_single_mul]
        conv_rhs => rw [mul_assoc]
        rw [← liftWords_mul_right
          (fun v => contractPhotons t u (X 0 ∩ wordPhotons v) (gapKernel T u K S' v) x r)
          (FormalWords.string (sideMass D t u) (X 0).card (X 0)) (vertexMatrix T r p)]
        apply liftWords_mul (string_mem_wordSpan _ _ _) (fillExpr_mem_wordSpan _ (q::ps) X')
        intro v w hv hw
        have hDis : Disjoint (S' ∪ wordPhotons w) (X 0) := by
          refine (Finset.disjoint_union_left.2 ⟨hSH, ?_⟩)
          exact (Finset.disjoint_union_left.2
            ⟨hS.mono (Finset.subset_union_right.trans hSD) Finset.subset_union_left,
                hHR.symm⟩).mono_left hw.2.1
        exact (contract_fill_cons ht' hu hL p hv (hw.2.2 (List.cons_ne_nil _ _)) hHR
          (hS.mono_left hpb) hDis (hSR.mono_left Finset.subset_union_left) x r).trans (mul_assoc _
              _ _)
      change evalWord T t u K (X 0 ∪ R) S x r (fillExpr (sideMass D t u) (p::q::ps) X) = _
      rw [he, ih X' S' hSR hpair, evalGap_string ht' hu hL _ _ _ hSH]
      rfl

/-- The defining product of `filled` has no factor after the last point. -/
private theorem fillExpr_ofFn (m : Series) (w : List Photon) (X : ℕ → Finset Photon) :
    fillExpr m (w.map Word.Point.photon) X = (List.ofFn fun e : Fin w.length =>
      FormalWords.single [.photon (w.get e)] * if e.val < w.length - 1 then FormalWords.string m (X
          e).card (X e) else 1).prod := by
  induction w generalizing X with
  | nil => simp [fillExpr]
  | cons p w ih =>
    cases w with
    | nil => simp [List.ofFn_succ, fillExpr]
    | cons q ps =>
      let f : Fin (p::q::ps : List Photon).length → FormalWords := fun e =>
        FormalWords.single [.photon ((p::q::ps : List Photon).get e)] *
          if e.val < (p::q::ps : List Photon).length - 1 then FormalWords.string m (X e).card (X e)
              else 1
      let g : Fin (q::ps : List Photon).length → FormalWords := fun e =>
        FormalWords.single [.photon ((q::ps : List Photon).get e)] *
          if e.val < (q::ps : List Photon).length - 1 then FormalWords.string m (X (e+1)).card (X
              (e+1)) else 1
      have htail : (fun e : Fin (q::ps : List Photon).length => f e.succ) = g := by
        funext e
        have he : e.succ.val < (p::q::ps : List Photon).length - 1 ↔
            e.val < (q::ps : List Photon).length - 1 := by
          simp only [Fin.val_succ, List.length_cons]
          omega
        simp only [f, g, he]
        rfl
      have hhead : f 0 = FormalWords.single [.photon p] * FormalWords.string m (X 0).card (X 0) :=
          by
        have h0 : 0 < (p::q::ps : List Photon).length - 1 := by
          simp only [List.length_cons]
          omega
        simp only [f, Fin.val_zero, List.get_cons_zero, h0, ite_true]
      change fillExpr m ((p::q::ps).map Word.Point.photon) X = (List.ofFn f).prod
      rw [List.ofFn_succ, htail, hhead, List.prod_cons]
      change FormalWords.single [.photon p] * FormalWords.string m (X 0).card (X 0) *
        fillExpr m ((q::ps).map Word.Point.photon) (fun e => X (e+1)) = _
      exact congrArg (fun z => FormalWords.single [.photon p] * FormalWords.string m (X 0).card (X
          0) * z) (ih (fun e => X (e+1)))

/-- The set of photons at gap `e`, empty beyond the last gap. -/
private def gapSupport {n : ℕ} (X : Fin n → Finset Photon) (e : ℕ) : Finset Photon :=
  if h : e < n then X ⟨e,h⟩ else ∅

private theorem filled_eq {m : Series} {w : List Photon} {n : ℕ} (hn : n = w.length - 1)
    (X : Fin n → Finset Photon) : FormalWords.filled m w n X =
        fillExpr m (w.map Word.Point.photon) (gapSupport X) := by
  subst n
  rw [fillExpr_ofFn]
  unfold FormalWords.filled
  congr 1
  apply congrArg List.ofFn
  funext e
  by_cases he : e.val < w.length - 1 <;> simp [gapSupport, he]

/-- The total set of gap variables and disjointness come from the defining filling condition. -/
private theorem filling_data {v : List (Point 4)} {n : ℕ} (hn : n = lineCount v) {B : Finset Photon}
    {X : Fin n → Finset Photon} (hX : X ∈ gapFillings n B) :
    fillNames v (gapSupport X) = B ∧
      ∀ i < lineCount v, ∀ j < lineCount v, i ≠ j → Disjoint (gapSupport X i) (gapSupport X j) := by
  have hh := (Finset.mem_filter.1 hX).2
  subst n
  constructor
  · rw [← hh.2]
    ext i
    rw [mem_fillNames, Finset.mem_biUnion]
    constructor
    · rintro ⟨e, he, hi⟩
      exact ⟨⟨e,he⟩, Finset.mem_univ _, by simpa [gapSupport, he] using hi⟩
    · rintro ⟨e, _, hi⟩
      exact ⟨e, e.isLt, by simpa [gapSupport, e.isLt] using hi⟩
  · intro i hi j hj hij
    simp only [gapSupport, hi, hj, dite_true]
    exact hh.1 _ _ (fun he => hij (congrArg Fin.val he))

/-- Integrate a finite linear combination of integrable contracted kernels. -/
private theorem contractU_sum (t u : Times) (U : Finset Photon) {α : Type} (a : Finset α)
    (c : α → ℂ) (F : α → SampleKernel D A) (x : MomentumSample D) (r : Polarizations D)
    (hF : ∀ i ∈ a, Integrable (fun y : U → Fin D → ℝ =>
      photonWeight t u U y • ∑ s : U → Fin D, F i (mergeSample U x y) (mergeSample U r s))) :
    contractPhotons t u U (fun x r => ∑ i ∈ a, c i • F i x r) x r =
      ∑ i ∈ a, c i • contractPhotons t u U (F i) x r := by
  unfold contractPhotons
  have he (y : U → Fin D → ℝ) :
      photonWeight t u U y • (∑ s : U → Fin D, ∑ i ∈ a,
          c i • F i (mergeSample U x y) (mergeSample U r s)) =
        ∑ i ∈ a, c i • (photonWeight t u U y • ∑ s : U → Fin D,
            F i (mergeSample U x y) (mergeSample U r s)) := by
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum, smul_comm (photonWeight t u U y)]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · exact fun i hi => (hF i hi).smul (c i)

/-- The photons of the skeleton are integrated after those of the strings. -/
private theorem evalWord_outer {T : LineAlgebra D A} {t u : Times} (ht' : t ∈ orth Photon)
    (hu : u ∈ unitScales) {K : Momentum D} (hL : ∀ S, IsModerate (fun x _ => shiftedLine T u K x S))
    {U J : Finset Photon} (hUJ : Disjoint U J) (S : Finset Photon) (P : FormalWords) (hP :
        P ∈ wordSpan (fun v => U ⊆ wordPhotons v))
    (x : MomentumSample D) (r : Polarizations D) :
    evalWord T t u K (U ∪ J) S x r P =
      contractPhotons t u U (fun x r => evalWord T t u K J S x r P) x r := by
  simp only [evalWord, liftWords_apply]
  let F := fun v : FreeMonoid (Point 4) => contractPhotons t u (J ∩ wordPhotons (FreeMonoid.toList
      v))
    (wordKernel T u K S (FreeMonoid.toList v))
  change _ = contractPhotons t u U (fun z s => ∑ v ∈ P.coeff.support, P.coeff v • F v z s) x r
  rw [contractU_sum]
  · apply Finset.sum_congr rfl
    intro v hv
    have hh := mem_wordSpan.1 hP v hv
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hh,
      (contractPhotons_union ht' hu (isModerate_wordKernel hL S _) (hUJ.mono_right
          Finset.inter_subset_left) x r).1]
  · intro v _
    exact (contractPhotons_union ht' hu (isModerate_wordKernel hL S _) (hUJ.mono_right
        Finset.inter_subset_left) x r).2

/-- The recursive matrix product gives exactly the integrand using the dressed gap lines. -/
private theorem contractPhotons_dressed (T : LineAlgebra D A) (t u : Times) (K : Momentum D)
    (U : Finset Photon) (v : List (Point 4)) (hnames : wordPhotons v = U) (hext :
        Point.external ∉ v) (hc : ∀ i : Photon, v.count (.photon i) ≤ 2)
    {n : ℕ} (hn : n = lineCount v) (X : Fin n → Finset Photon) (x : MomentumSample D) (r :
        Polarizations D) :
    contractPhotons t u U
      (fun z s => wordChain (fun e S => dressedLine T t u (gapSupport X e) (sampleMomentum u K S
          z)) (vertexMatrix T s) ∅ v)
      x r = skeletonIntegral T t u x U K v (gapLines T t u n X) 0 := by
  unfold contractPhotons skeletonIntegral skeletonIntegrand photonWeight
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [wordChain_eq_wordMatrix]
  apply mats_congr_used
  · intro e he
    have hel : e < n := hn.symm ▸ he
    simp only [openPhotons_take hc, gapSupport, gapLines, hel, dite_true, sampleMomentum,
        photonFlow, mergeSample]
  · intro p hp
    cases p with
    | photon i =>
      have hi : i ∈ U := hnames ▸ mem_wordPhotons.2 hp
      simp [vertexMatrix, mergeSample, hi]
    | external => exact (hext hp).elim
    | transfer => rfl
    | unit => rfl

/-- The integral of a skeleton with strings in its gaps is `skeletonIntegral` with dressed lines.
-/
private theorem eval_filled [CompleteSpace A] {T : LineAlgebra D A} {t u : Times}
    (ht' : t ∈ orth Photon) (hu : u ∈ unitScales) {K : Momentum D}
    (hL : ∀ S, IsModerate (fun x _ => shiftedLine T u K x S))
    {U B : Finset Photon} (hUB : U ⊆ B) {f : Fin (2 * U.card) → Photon} (hf :
        f ∈ irreducibleWords U)
    (X : Fin (2 * U.card - 1) → Finset Photon) (hX : X ∈ gapFillings (2 * U.card - 1) (B \ U))
    (x : MomentumSample D) (r : Polarizations D) :
    evalWord T t u K B ∅ x r (FormalWords.filled (sideMass D t u) (List.ofFn f) _ X) =
      skeletonIntegral T t u x U K ((List.ofFn f).map Word.Point.photon) (gapLines T t u _ X) 0 :=
          by
  let v := (List.ofFn f).map Word.Point.photon
  let X' := gapSupport X
  let P := fillExpr (sideMass D t u) v X'
  have hn : 2 * U.card - 1 = lineCount v := by simp [v, lineCount]
  have hfill := filling_data hn hX
  have hname : wordPhotons v = U := (wordPhotons_map_photon (List.ofFn f)).trans
      (isIrreducibleWord_of_mem hf).2.1
  have hc : ∀ i : Photon, v.count (.photon i) ≤ 2 := by
    intro i
    have he : v.count (.photon i) = (List.ofFn f).count i :=
      List.count_map_of_injective _ _ (by intro a b h; simpa using h) i
    rw [he]
    by_cases hi : i ∈ U
    · exact ((isIrreducibleWord_of_mem hf).2.2.1 i hi).le
    · rw [List.count_eq_zero.2 (fun hm => hi
        (by rw [← (isIrreducibleWord_of_mem hf).2.1]; simpa using hm))]
      omega
  have hP : P ∈ wordSpan (fun w => U ⊆ wordPhotons w) :=
    wordSpan_mono (fun _ hw => hname ▸ hw.1) (fillExpr_mem_wordSpan _ v X')
  have he : FormalWords.filled (sideMass D t u) (List.ofFn f) (2 * U.card - 1) X = P :=
    filled_eq (by simp) X
  rw [he, ← Finset.union_sdiff_of_subset hUB,
    evalWord_outer ht' hu hL Finset.disjoint_sdiff ∅ P hP]
  have hinner : (fun z s => evalWord T t u K (B \ U) ∅ z s P) =
      fun z s => wordChain (fun e S => dressedLine T t u (X' e) (sampleMomentum u K S z))
          (vertexMatrix T s) ∅ v := by
    funext z s
    rw [← hfill.1]
    exact eval_fillExpr ht' hu hL v X' ∅
      (by rw [Finset.empty_union, hname, hfill.1]; exact Finset.disjoint_sdiff) hfill.2 z s
  rw [hinner]
  exact contractPhotons_dressed T t u K U v hname (by simp [v]) hc hn X x r

/-- The mass of the empty set of photons is zero. -/
private theorem sideMass_empty (D : ℕ) (t u : Times) : sideMass D t u ∅ = 0 := by
  have hw : irreducibleWords (∅ : Finset Photon) = ∅ := by
    ext w
    simp [irreducibleWords, IsIrreducibleWord]
    rfl
  let p := bareSelfEnergy wickWords (D : ℝ) (fun i => t i / (u i)^2) (fun _ => Side.before)
      Side.before
  have hp (j : ℕ) : p j ∅ = 0 := by
    simp only [p, bareSelfEnergy, hw, Finset.sum_empty, ite_self]
  have hs (m : Series) : (-Series.subst p m) ∅ = 0 := by simp [Series.subst, Series.mul, hp]
  have hi (n : ℕ) : ((fun m : Series => -Series.subst p m)^[n] 0) ∅ = 0 := by
    cases n with
    | zero => rfl
    | succ n => rw [Function.iterate_succ_apply']; exact hs _
  unfold sideMass scaledSeries massShift Series.massSolution
  change _ * ((fun m : Series => -Series.subst p m)^[4] 0) ∅ = 0
  rw [hi, mul_zero]

section

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅] [CompleteSpace 𝔅]

/-- A self-energy is the sum of the skeleton integrals with dressed lines. -/
theorem LineAlgebra.properSelfEnergy_eq_sum_skeletonIntegral (T : LineAlgebra D 𝔅)
    (hT : T.IsRegular) (t : Times) (ht : t ∈ orth Photon) (u : Times) (hu : u ∈ unitScales)
    (B : Finset Photon) (K : Momentum D) (hK : IsInStripOrZero (stripHeight B) K) :
    properSelfEnergy T t u B K = ∑ U ∈ B.powerset,
      ∑ f ∈ irreducibleWords U with IsSkeleton ((List.ofFn f).map Point.photon),
        ∑ X ∈ gapFillings (2 * U.card - 1) (B \ U),
          skeletonIntegral T t u 0 U K ((List.ofFn f).map Point.photon) (gapLines T t u _ X) 0 := by
  let ht' := ht
  have hk : IsInStripOrZero (1/4) K := by
    rcases hK with hK | hK
    · exact Or.inl hK
    · exact Or.inr ⟨hK.1,
        by unfold stripHeight at hK; linarith [hK.2.1, Nat.cast_nonneg (α := ℝ) B.card], hK.2.2⟩
  let m := sideMass D t u
  have h := congrArg (evalWord T t u K B ∅ 0 0) (FormalWords.proper_eq_sum_skeletons m
      (sideMass_empty D t u) B)
  simp only [map_sum] at h
  have he : Disjoint (∅ : Finset Photon) B := by simp
  dsimp only [m] at h
  rw [evalWord_proper T t u K he] at h
  simp only [sampleMomentum, Finset.sum_empty, add_zero] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro X hX
  exact eval_filled ht' hu (isModerate_shiftedLine hT hu hk) (Finset.mem_powerset.1 hU)
    (Finset.mem_filter.1 hf).1 X hX 0 0

end

end

end QED.FourLoop.GroupV.SoftLimit
