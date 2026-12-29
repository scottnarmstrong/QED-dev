/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.BlockGeometry
public import QED.FourLoop.GroupV.HardLimit.MatchingGauss
public import QED.FourLoop.GroupV.WordReverse

/-!
# A hard block without loose points, 2: sums over matchings, and the open line of the block

* `limitIntegrand_eq_sum_matchings`, `masslessIntegrand_eq_sum_matchings`: the limit of the
  integrand and the integrands of the numbers of a hard word, as sums over matchings.
* `sum_matchings_eq_sum_split`: only matchings contribute in which exactly one line of the block has
  no hard partner in the block. The sum is then a sum over this open line, the matching in the block
  and the matching outside (`IsChart`, `sum_isSplitAt_eq`).
* `pairings_open_line`: outside of the block the open line behaves like the new line of the word
  with two unit points, times the coefficient `1 - ∑ g, h g * gramInv B e g`.
* `scalarCoeff_eq_sum_matchings`, `vectorPart_eq_sum_matchings`: the numbers of the block as sums
  over the matchings of the other lines of the block.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF countF_append countF_idx)
open QED.FourLoop.ProperTime (pairings)
open scoped Classical Matrix

namespace QED.FourLoop.GroupV.Word.Matching

noncomputable section

/-- `P`, a unit point, `Q`. This is the term `P ++ [.unit] ++ Q`, which elaborates slowly if it is
written out. -/
local notation:65 P:65 " ++₁ " Q:66 => HAppend.hAppend (HAppend.hAppend P [Point.unit]) Q

/-- `P`, two unit points, `Q`. -/
local notation:65 P:65 " ++₂ " Q:66 =>
  HAppend.hAppend (HAppend.hAppend P [Point.unit, Point.unit]) Q

/-- The pairing `leadingPairing` is symmetric. -/
theorem leadingPairing_comm (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) (a b : Photon → ℝ) :
    leadingPairing S v t s a b = leadingPairing S v t s b a := by
  have hA : (leadingGram S v t s)ᵀ = leadingGram S v t s := by
    unfold leadingGram
    rw [Matrix.transpose_add, (Matrix.isSymm_diagonal _).eq, Matrix.transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.transpose_smul]
    split <;> rw [Matrix.transpose_vecMulVec]
  have hInv : ((leadingGram S v t s)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA]
  exact hInv.dotProduct_mulVec_comm

/-- The weight of an edge: half of the pairing of its two lines. -/
def edgeWeight {α : Type*} (C : α → α → ℝ) (h : ∀ a b, C a b = C b a) :
    Sym2 α → ℝ := Sym2.lift ⟨fun a b => C a b / 2, fun a b => by
      change C a b / 2 = C b a / 2
      rw [h a b]⟩

/-- The product of the weights over the edges of an involution is a product over the first lines. -/
theorem prod_edgeWeight {N : ℕ} {σ : Equiv.Perm (Fin N)}
    {J : Finset (Fin N)} (hJ : J ⊆ pairRepresentatives σ) (C : Fin N → Fin N → ℝ)
    (h : ∀ a b, C a b = C b a) :
    (∏ u ∈ edgesOfPairing σ J, edgeWeight C h u) = ∏ a ∈ J, C a (σ a) / 2 := by
  unfold edgesOfPairing
  rw [Finset.prod_image (Finset.card_image_iff.mp (card_edgesOfPairing hJ))]
  rfl

/-- The edges that are not chosen. -/
private theorem edgesOfPairing_sdiff {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : Function.Involutive σ)
    {J : Finset (Fin N)} (hJ : J ⊆ pairRepresentatives σ) :
    edgesOfPairing σ (pairRepresentatives σ) \ edgesOfPairing σ J =
        edgesOfPairing σ (pairRepresentatives σ \ J) := by
  ext u
  induction u using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgesOfPairing hσ Finset.Subset.rfl a b,
      mem_edgesOfPairing hσ hJ a b,
      mem_edgesOfPairing hσ (Finset.sdiff_subset : pairRepresentatives σ \ J ⊆ pairRepresentatives
      σ)]
    tauto

/-- The index of the two factors of a pair, from the number of its first line. -/
def pairIndex {N : ℕ} (u : Sym2 (Fin N)) : ℕ :=
  6 + (Sym2.lift ⟨min, min_comm⟩ u).val

/-- The factor of a line for a matching `E`. A line with a partner has the index `label` of its
edge; a line without a partner has its mean `m`. -/
def matchedLineFactor {N : ℕ} (E : Finset (Sym2 (Fin N))) (label : Sym2 (Fin N) → ℕ)
    (m : ℕ → ℝ) (a : Fin N) : Factor ℝ :=
  if partner E a = a then .prop (m a) else .site (.idx (label s(a, partner E a)))

/-- The factors of a word for a matching of its lines. -/
def matchedWordFactors (v : PhotonWord) (E : Finset (Sym2 (Fin (lineCount v))))
    (label : Sym2 (Fin (lineCount v)) → ℕ) (m : ℕ → ℝ) (pr ki : Letter ℝ) : List (Factor ℝ) :=
  factorsWithLines pr ki
    (fun j => if h : j < lineCount v then [matchedLineFactor E label m ⟨j, h⟩] else []) 0 v

/-- For the edges of an involution these are the factors for this pairing. -/
private theorem matchedWordFactors_edgesOfPairing (v : PhotonWord) (m : ℕ → ℝ) (pr ki : Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ) :
    matchedWordFactors v (edgesOfPairing σ (pairRepresentatives σ)) pairIndex m pr ki =
        wordFactorsWithMeans v pr ki m σ := by
  rw [wordFactorsWithMeans_eq]
  simp only [matchedWordFactors, matchedLineFactor, partner_edgesOfPairing hσ, pairIndex,
      Sym2.lift_mk]

/-- **The limit of the integrand as a sum over matchings** `E` with a set `H` of hard edges. -/
theorem limitIntegrand_eq_sum_matchings (S : Finset Photon) (v : PhotonWord) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (r : Fin (lineCount v) → ℝ) :
    let Ci := edgeWeight (fun a b : Fin (lineCount v) => innerPairing S v t r a b)
      (fun a b => leadingPairing_comm S v t r (hardPart S v a) (hardPart S v b))
    let Co := edgeWeight (fun a b : Fin (lineCount v) => outerPairing S v t r a b)
      (fun a b => leadingPairing_comm S v t r (slowLine S v t r a) (slowLine S v t r b))
    limitIntegrand S v d t F pr ki r =
      timeProduct t v * (-1) ^ lineCount v *
          ((leadingGram S v t r).det ^ (-d / 2) * Real.exp (-leadingExponent S v t r)) *
      ∑ E ∈ Finset.univ.filter IsMatching,
        ∑ H ∈ E.powerset.filter (fun H => H.card + hardPhotonCount S v = hardLineCount S v),
          (∏ u ∈ H, Ci u) * (∏ u ∈ E \ H, Co u) *
          traceIn d (F ++ matchedWordFactors v E pairIndex (leadingMean S v t r) pr ki) := by
  let Iw := edgeWeight (fun a b : Fin (lineCount v) => innerPairing S v t r a b)
    (fun a b => leadingPairing_comm S v t r (hardPart S v a) (hardPart S v b))
  let Ow := edgeWeight (fun a b : Fin (lineCount v) => outerPairing S v t r a b)
    (fun a b => leadingPairing_comm S v t r (slowLine S v t r a) (slowLine S v t r b))
  let T (E H : Finset (Sym2 (Fin (lineCount v)))) :=
    (∏ u ∈ H, Iw u) * (∏ u ∈ E \ H, Ow u) *
      traceIn d (F ++ matchedWordFactors v E pairIndex (leadingMean S v t r) pr ki)
  unfold limitIntegrand
  change _ = _ * (∑ E ∈ Finset.univ.filter IsMatching,
      ∑ H ∈ E.powerset.filter (fun H => H.card + hardPhotonCount S v = hardLineCount S v), T E H)
  rw [← sum_pairings_eq_sum_matchings (lineCount v) (hardPhotonCount S v) (hardLineCount S v) T]
  congr 1
  refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun J hJ => ?_
  have hinv : Function.Involutive σ := (Finset.mem_filter.mp hσ).2
  have hs : J ⊆ pairRepresentatives σ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  simp only [T]
  rw [matchedWordFactors_edgesOfPairing v _ pr ki σ hinv, edgesOfPairing_sdiff hinv hs]
  have hI : (∏ u ∈ edgesOfPairing σ J, Iw u) = ∏ i ∈ J, innerPairing S v t r i (σ i) / 2 :=
    prod_edgeWeight hs _ _
  have hO : (∏ u ∈ edgesOfPairing σ (pairRepresentatives σ \ J), Ow u) =
      ∏ i ∈ pairRepresentatives σ \ J, outerPairing S v t r i (σ i) / 2 :=
    prod_edgeWeight Finset.sdiff_subset _ _
  rw [hI, hO]
  have hreps : pairRepresentatives σ =
      Finset.univ.filter (fun i : Fin (lineCount v) => i < σ i) := by
    ext i
    simp only [pairRepresentatives, Finset.mem_filter]
  rw [hreps]

/-- A line is its own partner exactly if it has no edge. -/
theorem partner_eq_self_iff {α : Type*} {E : Finset (Sym2 α)} (hE : IsMatching E)
    (a : α) : partner E a = a ↔ a ∉ matchedLines E := by
  rw [mem_matchedLines]
  by_cases h : ∃ b, s(a, b) ∈ E
  · obtain ⟨b, hb⟩ := h
    have hm := (mem_iff_partner hE a b).mp hb
    constructor
    · intro he
      exact (hm.2 (he.symm.trans hm.1)).elim
    · intro hn
      exact (hn ⟨b, hb⟩).elim
  · simp [partner, h]

/-- A sum over the pairings with given lines without a partner is a sum over matchings. -/
private theorem sum_pairingsOff_eq (N : ℕ) (X : Finset (Fin N))
    (T : Finset (Sym2 (Fin N)) → ℝ) :
    (∑ σ ∈ pairingsOff N X, T (edgesOfPairing σ (pairRepresentatives σ))) =
      ∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a ∈ X), T E := by
  refine Finset.sum_bij (fun σ _ => edgesOfPairing σ (pairRepresentatives σ)) ?_ ?_ ?_ (by simp)
  · intro σ hσ
    obtain ⟨hp, hX⟩ := Finset.mem_filter.mp hσ
    have hinv : Function.Involutive σ := (Finset.mem_filter.mp hp).2
    have hv := isMatching_edgesOfPairing hinv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, fun a => ?_⟩
    rw [← partner_eq_self_iff hv, partner_edgesOfPairing hinv]
    exact hX a
  · intro σ hσ τ hτ he
    have hs : Function.Involutive σ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
    have ht : Function.Involutive τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
    apply Equiv.ext
    intro i
    rw [← congrFun (partner_edgesOfPairing hs) i, he, ← congrFun (partner_edgesOfPairing ht) i]
  · intro E hE
    obtain ⟨hv, hX⟩ := (Finset.mem_filter.mp hE).2
    refine ⟨(partner_involutive hv).toPerm, Finset.mem_filter.mpr ⟨?_, ?_⟩,
        edgesOfPairing_partner hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, partner_involutive hv⟩
    · intro a
      exact (partner_eq_self_iff hv a).trans (hX a)

/-- **The integrand of a word without mass as a sum over matchings** in which exactly the lines of
`X` have no edge. -/
theorem masslessIntegrand_eq_sum_matchings (v : PhotonWord) (d : ℝ) (F : List (Factor ℝ))
    (X : Finset (Fin (lineCount v))) (t : Times) (r : Fin (lineCount v) → ℝ) :
    let C := edgeWeight (fun a b : Fin (lineCount v) =>
      gramInv v t r (lineVector v a) (lineVector v b))
      (fun a b => gramInv_comm v t r (lineVector v a) (lineVector v b))
    masslessIntegrand v d F X t r =
      (-1) ^ lineCount v * (gram v t r).det ^ (-d / 2) *
        ∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a ∈ X),
          (∏ u ∈ E, C u) * traceIn d (F ++ matchedWordFactors v E pairIndex (fun _ => 0) (.idx 0)
          (.idx 1)) := by
  let C := edgeWeight (fun a b : Fin (lineCount v) =>
    gramInv v t r (lineVector v a) (lineVector v b))
    (fun a b => gramInv_comm v t r (lineVector v a) (lineVector v b))
  let T (E : Finset (Sym2 (Fin (lineCount v)))) :=
    (∏ u ∈ E, C u) * traceIn d (F ++ matchedWordFactors v E pairIndex (fun _ => 0) (.idx 0)
      (.idx 1))
  unfold masslessIntegrand
  change _ = _ * ∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a ∈ X),
      T E
  rw [← sum_pairingsOff_eq (lineCount v) X T]
  congr 1
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hinv : Function.Involutive σ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
  have hI : (∏ u ∈ edgesOfPairing σ (pairRepresentatives σ), C u) =
      ∏ i ∈ pairRepresentatives σ, gramInv v t r (lineVector v i) (lineVector v (σ i)) / 2 :=
    prod_edgeWeight Finset.Subset.rfl _ _
  rw [show (∏ i : Fin (lineCount v), if i <
      σ i then gramInv v t r (lineVector v i) (lineVector v (σ i)) / 2 else 1) =
      ∏ i ∈ pairRepresentatives σ, gramInv v t r (lineVector v i) (lineVector v (σ i)) /
          2 from (Finset.prod_filter ..).symm]
  simp only [T]
  rw [hI, wordFactors_zero, matchedWordFactors_edgesOfPairing v _ _ _ σ hinv]

/-- If the hard edges have pairings different from zero and their number is the largest one, exactly
one line of the block is open. -/
private theorem isSaturatedOn_of_ne_zero (S : Finset Photon) (v : PhotonWord)
    (hv : IsClosedCovered v) (bp : List PhotonWord) (B : PhotonWord) (bq : List PhotonWord)
    (hb : hardBlocks S v = bp ++ B :: bq) (hB : B.length ≠ 1) (hl : loosePoints S B = [])
    (t : Times) (ht : t ∈ orth Photon) (s : ℕ → ℝ) (hs : ∀ e, 0 ≤ s e)
    (E H : Finset (Sym2 (Fin (lineCount v)))) (hE : IsMatching E) (hHE : H ⊆ E)
    (hD : H.card + hardPhotonCount S v = hardLineCount S v)
    (hN : ∀ a b, s(a, b) ∈ H → innerPairing S v t (fun e => s e) a b ≠ 0) :
    let L := Finset.univ.filter (fun e : Fin (lineCount v) =>
      bp.flatten.length ≤ e.val ∧ e.val < bp.flatten.length + lineCount B)
    (edgesInside L H).card + 1 = (photonsOf B).card ∧ IsSaturatedOn L E H := by
  let P := bp.flatten
  let Q := bq.flatten
  let w := P ++₁ Q
  let p := P.length
  let k := lineCount B
  let T := S \ photonsOf B
  let r := removeLines p k s
  obtain ⟨⟨hword, hk, hw, _, hph, hlin, _⟩, _, _, _, hcross, houter, _, _⟩ :=
    gaussian_of_block S v hv bp B bq hb hB .unit (Or.inr ⟨hl, rfl⟩) t ht s hs
  change v = P ++ B ++ Q at hword
  change lineCount v = k + lineCount w at hk
  change IsClosedCovered w at hw
  have hp : p ≤ lineCount w := by simp [w, p, lineCount]
  have hw' : IsClosedCovered (P ++ B ++ Q) := hword ▸ hv
  have hlen := length_block_eq hl (count_photon_block hw' hw)
  have hvlen : 0 < v.length := List.length_pos_iff.mpr hv.1
  have hwlen : v.length = P.length + B.length + Q.length := by
    simp only [hword, List.length_append]
  have hgap : v.length - 1 = B.length - 1 + (P.length + 1 + Q.length - 1) := by
    simpa only [k, w, lineCount, List.length_append, List.length_cons, List.length_nil] using hk
  have hBpos : 0 < B.length := by omega
  have hn : k + 1 = 2 * (photonsOf B).card := by unfold k lineCount; omega
  have hph' : hardPhotonCount S v = (photonsOf B).card + hardPhotonCount T w := by
    simpa only [(eq_of_loosePoints_nil hl).1] using hph
  have hr : AllNonneg (fun e : Fin (lineCount w) => r e) := by
    intro e
    change 0 ≤ if e.val < p then s e.val else s (e.val + k)
    split <;> exact hs _
  have h := card_edgesInside_of_saturated S T v w hw t ht (fun e => s e) (fun e => r e)
    hr p k (photonsOf B).card hp hk hn hph' hlin hcross
    (fun a ha b hb => (houter a ha b hb).1) H (hE.mono hHE) hD hN
  let L := Finset.univ.filter (fun e : Fin (lineCount v) => p ≤ e.val ∧ e.val < p + k)
  have hL : Finset.univ.map (innerLine p hp hk) = L := by
    ext e
    have hmem : e ∈ Finset.univ.map (innerLine p hp hk) ↔ e ∈ Set.range (innerLine p hp hk) := by
      simp
    exact hmem.trans ((mem_range_innerLine p hp hk e).trans
      (by simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]))
  change (edgesInside L H).card + 1 = (photonsOf B).card ∧ IsSaturatedOn L E H
  simp only [hL] at h
  exact ⟨h.1, hE, hHE, h.2.2.2, h.2.2.1⟩

/-- **The sum over matchings as a sum over the open line of the block**, a matching in the block,
and a matching outside with its hard edges. -/
theorem sum_matchings_eq_sum_split (S : Finset Photon) (v : PhotonWord) (hv : IsClosedCovered v)
    (bp : List PhotonWord) (B : PhotonWord) (bq : List PhotonWord)
    (hb : hardBlocks S v = bp ++ B :: bq) (hB : B.length ≠ 1) (hl : loosePoints S B = [])
    (t : Times) (ht : t ∈ orth Photon) (s : ℕ → ℝ) (hs : ∀ e, 0 ≤ s e)
    (f : Finset (Sym2 (Fin (lineCount v))) → Finset (Sym2 (Fin (lineCount v))) → ℝ)
    (hf : ∀ E H (a b : Fin (lineCount v)), s(a, b) ∈ H → innerPairing S v t (fun e => s e) a b = 0 →
      f E H = 0) :
    let L := Finset.univ.filter (fun e : Fin (lineCount v) =>
      bp.flatten.length ≤ e.val ∧ e.val < bp.flatten.length + lineCount B)
    let degree := fun H : Finset (Sym2 (Fin (lineCount v))) =>
      H.card + hardPhotonCount S v = hardLineCount S v
    (∑ E ∈ Finset.univ.filter IsMatching, ∑ H ∈ E.powerset.filter degree, f E H) =
      ∑ x ∈ Finset.univ.filter
        (fun x : Fin (lineCount v) × Finset (Sym2 (Fin (lineCount v))) ×
            Finset (Sym2 (Fin (lineCount v))) × Finset (Sym2 (Fin (lineCount v))) =>
          IsSplitAt L x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ degree (x.2.1 ∪ x.2.2.2)),
        f (x.2.1 ∪ x.2.2.1) (x.2.1 ∪ x.2.2.2) := by
  let L := Finset.univ.filter (fun e : Fin (lineCount v) =>
    bp.flatten.length ≤ e.val ∧ e.val < bp.flatten.length + lineCount B)
  let degree := fun H : Finset (Sym2 (Fin (lineCount v))) =>
    H.card + hardPhotonCount S v = hardLineCount S v
  let all := Finset.univ.filter
    (fun x : Finset (Sym2 (Fin (lineCount v))) × Finset (Sym2 (Fin (lineCount v))) =>
    IsMatching x.1 ∧ x.2 ⊆ x.1 ∧ degree x.2)
  let sat := Finset.univ.filter
    (fun x : Finset (Sym2 (Fin (lineCount v))) × Finset (Sym2 (Fin (lineCount v))) =>
    IsSaturatedOn L x.1 x.2 ∧ degree x.2)
  have hflat :
      (∑ E ∈ Finset.univ.filter IsMatching, ∑ H ∈ E.powerset.filter degree, f E H) =
        ∑ x ∈ all, f x.1 x.2 := by
    symm
    refine Finset.sum_finset_product' _ _ _ (fun x => ?_)
    simp only [all, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
  have hfilter : (∑ x ∈ all, f x.1 x.2) = ∑ x ∈ sat, f x.1 x.2 := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      obtain ⟨hh, hd⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1, hh.2.1, hd⟩
    · intro x hx hsat
      obtain ⟨hE, hsub, hd⟩ := (Finset.mem_filter.mp hx).2
      by_contra hnz
      have hN (a b : Fin (lineCount v)) (hab : s(a, b) ∈ x.2) :
          innerPairing S v t (fun e => s e) a b ≠ 0 := fun h => hnz (hf _ _ a b hab h)
      have hh := (isSaturatedOn_of_ne_zero S v hv bp B bq hb hB hl t ht s hs _ _ hE hsub hd hN).2
      exact hsat (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh, hd⟩)
  refine hflat.trans (hfilter.trans ?_)
  simpa only [sat, L, degree] using sum_isSaturatedOn_eq L (fun _ => degree) f

/-! ### The lines of the block and the lines outside as two index sets -/

/-- The lines with an edge under an embedding of the lines. -/
theorem matchedLines_map {α β : Type*} (f : α ↪ β) (E : Finset (Sym2 α)) :
    matchedLines (E.map f.sym2Map) = (matchedLines E).map f := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := mem_matchedLines.mp hv
    obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hw
    change u.map f = s(v, w) at he
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp (he.symm ▸ Sym2.mem_mk_left v w)
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp ha
    exact Finset.mem_map.mpr ⟨a, mem_matchedLines.mpr ⟨b, hb ▸ hu⟩, rfl⟩
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨b, hb⟩ := mem_matchedLines.mp ha
    exact mem_matchedLines.mpr ⟨f b, Finset.mem_map.mpr ⟨s(a, b), hb, rfl⟩⟩

/-- The lines outside together with the open line `e`, which gets the index `none`. -/
def withOpenLine {β γ : Type*} (o : γ ↪ β) (e : β) (he : e ∉ Set.range o) : Option γ ↪ β where
  toFun := fun x => x.elim e o
  inj' a b h := by
    cases a <;> cases b
    · rfl
    · exact (he ⟨_, h.symm⟩).elim
    · exact (he ⟨_, h⟩).elim
    · exact congrArg some (o.injective h)

/-- Of these lines only `none` is in the block. -/
theorem withOpenLine_mem_range_iff {α β γ : Type*} (i : α ↪ β) (o : γ ↪ β)
    (h : ∀ a, a ∈ Set.range i ↔ a ∉ Set.range o)
    (e : α) (x : Option γ) :
    withOpenLine o (i e) ((h (i e)).mp ⟨e, rfl⟩) x ∈ Set.range i ↔ x = none := by
  cases x with
  | none => exact iff_of_true ⟨e, rfl⟩ rfl
  | some a =>
    refine iff_of_false ?_ (by simp)
    intro hm
    exact (h (o a)).mp hm ⟨a, rfl⟩

/-- The data of a split matching with separate index sets for the lines in the block and outside: a
matching `U` of all lines of the block except `e`, a matching `V` of the lines outside and of
`none`, and its hard edges `K`, which do not use `none`. -/
def IsChart {α γ : Type*} [Fintype α] [DecidableEq α] (e : α) (U : Finset (Sym2 α))
    (V K : Finset (Sym2 (Option γ))) : Prop :=
  IsMatching U ∧ IsMatching V ∧ K ⊆ V ∧ matchedLines U = Finset.univ.erase e ∧ none ∉ matchedLines K

/-- These data are the property `IsSplitAt` of the images. -/
theorem isSplitAt_map_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] (i : α ↪ β)
    (o : γ ↪ β) (h : ∀ a, a ∈ Set.range i ↔ a ∉ Set.range o) (e : α) (U : Finset (Sym2 α))
    (V K : Finset (Sym2 (Option γ))) :
    let m := withOpenLine o (i e) ((h (i e)).mp ⟨e, rfl⟩)
    IsSplitAt (Finset.univ.map i) (i e) (U.map i.sym2Map) (V.map m.sym2Map) (K.map m.sym2Map) ↔
      IsChart e U V K := by
  let m := withOpenLine o (i e) ((h (i e)).mp ⟨e, rfl⟩)
  let L := Finset.univ.map i
  have hl (a : β) : a ∈ L ↔ a ∈ Set.range i := by simp [L]
  have hm (a : Option γ) : m a ∈ L ↔ a = none :=
    (hl (m a)).trans (withOpenLine_mem_range_iff i o h e a)
  have he : i e ∈ L := (hl _).mpr ⟨e, rfl⟩
  have hErase : L.erase (i e) = (Finset.univ.erase e).map i := (Finset.map_erase i _ e).symm
  change IsSplitAt L (i e) (U.map i.sym2Map) (V.map m.sym2Map) (K.map m.sym2Map) ↔ _
  simp only [IsSplitAt, IsChart, he, true_and, isMatching_map, matchedLines_map, hErase,
    (Finset.map_injective i).eq_iff]
  constructor
  · rintro ⟨hU, hV, hK, hiU, _, hVK⟩
    refine ⟨hU, hV, ?_, hiU, ?_⟩
    · intro u hu
      obtain ⟨a, ha, ha'⟩ := Finset.mem_map.mp (hK (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
      rwa [m.sym2Map.injective ha'] at ha
    · intro hn
      exact hVK _ (Finset.mem_map.mpr ⟨_, hn, rfl⟩) he
  · rintro ⟨hU, hV, hK, hiU, hn⟩
    refine ⟨hU, hV, ?_, hiU, ?_, ?_⟩
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_map.mpr ⟨a, hK ha, rfl⟩
    · intro b hb hbL
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hb
      rw [(hm a).mp hbL]
      rfl
    · intro b hb hbL
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      exact hn ((hm a).mp hbL ▸ ha)

/-- Every split matching comes from such data. -/
private theorem exists_isChart {α β γ : Type*} [DecidableEq α] [DecidableEq β] [Fintype α]
    (i : α ↪ β) (o : γ ↪ β) (h : ∀ a, a ∈ Set.range i ↔ a ∉ Set.range o) (e : β)
    (U V K : Finset (Sym2 β)) (hs : IsSplitAt (Finset.univ.map i) e U V K) :
    ∃ (a : α) (U' : Finset (Sym2 α)) (V' K' : Finset (Sym2 (Option γ))),
      i a = e ∧ U'.map i.sym2Map = U ∧
        V'.map (withOpenLine o (i a) ((h (i a)).mp ⟨a,rfl⟩)).sym2Map = V ∧
        K'.map (withOpenLine o (i a) ((h (i a)).mp ⟨a,rfl⟩)).sym2Map = K ∧ IsChart a U' V' K' := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hs.1
  let m := withOpenLine o (i a) ((h (i a)).mp ⟨a,rfl⟩)
  have ho (x : β) (hx : x ∈ matchedLines V) : x ∈ Set.range m := by
    by_cases hxi : x ∈ Set.range i
    · have he := hs.2.2.2.2.2.1 x hx (by simpa using hxi)
      exact ⟨none, he.symm⟩
    · have hxo : x ∈ Set.range o := by
        by_contra hn
        exact hxi ((h x).mpr hn)
      obtain ⟨g, rfl⟩ := hxo
      exact ⟨some g, rfl⟩
  have hU (u : Sym2 β) (hu : u ∈ U) (x : β) (hx : x ∈ u) : x ∈ Set.range i := by
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hx
    have hx' : x ∈ matchedLines U := mem_matchedLines.mpr ⟨b, hu⟩
    rw [hs.2.2.2.2.1] at hx'
    simpa using (Finset.mem_erase.mp hx').2
  have hV (u : Sym2 β) (hu : u ∈ V) (x : β) (hx : x ∈ u) : x ∈ Set.range m := by
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact ho x (mem_matchedLines.mpr ⟨b, hu⟩)
  obtain ⟨U', hU'⟩ := exists_map_eq i U hU
  obtain ⟨V', hV'⟩ := exists_map_eq m V hV
  obtain ⟨K', hK'⟩ := exists_map_eq m K (fun u hu => hV u (hs.2.2.2.1 hu))
  refine ⟨a, U', V', K', rfl, hU', hV', hK', (isSplitAt_map_iff i o h a U' V' K').mp ?_⟩
  change IsSplitAt _ _ _ (V'.map m.sym2Map) (K'.map m.sym2Map)
  rwa [hU', hV', hK']

/-- The split matching from the data with separate index sets. -/
def matchingOfChart {α β γ : Type*} (i : α ↪ β) (o : γ ↪ β)
    (h : ∀ a, a ∈ Set.range i ↔ a ∉ Set.range o)
    (x : α × Finset (Sym2 α) × Finset (Sym2 (Option γ)) × Finset (Sym2 (Option γ))) :
    β × Finset (Sym2 β) × Finset (Sym2 β) × Finset (Sym2 β) :=
  let m := withOpenLine o (i x.1) ((h (i x.1)).mp ⟨x.1, rfl⟩)
  (i x.1, x.2.1.map i.sym2Map, x.2.2.1.map m.sym2Map, x.2.2.2.map m.sym2Map)

/-- **The sum over split matchings** is a sum over the data with separate index sets. -/
theorem sum_isSplitAt_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] (i : α ↪ β) (o : γ ↪ β)
    (h : ∀ a, a ∈ Set.range i ↔ a ∉ Set.range o)
    (ok : β × Finset (Sym2 β) × Finset (Sym2 β) × Finset (Sym2 β) → Prop)
    (f : β × Finset (Sym2 β) × Finset (Sym2 β) × Finset (Sym2 β) → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x =>
      IsSplitAt (Finset.univ.map i) x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ ok x), f x) =
      ∑ x ∈ Finset.univ.filter
        (fun x : α × Finset (Sym2 α) × Finset (Sym2 (Option γ)) × Finset (Sym2 (Option γ)) =>
          IsChart x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ ok (matchingOfChart i o h x)),
              f (matchingOfChart i o h x) := by
  symm
  refine Finset.sum_bij (fun x _ => matchingOfChart i o h x) ?_ ?_ ?_ (by simp)
  · rintro ⟨e, U, V, K⟩ hx
    obtain ⟨hc, hok⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isSplitAt_map_iff i o h e U V K).mpr hc, hok⟩
  · rintro ⟨e, U, V, K⟩ _ ⟨a, U', V', K'⟩ _ he
    have ha : i e = i a := congrArg Prod.fst he
    obtain rfl := i.injective ha
    let m := withOpenLine o (i e) ((h (i e)).mp ⟨e, rfl⟩)
    have hU : U.map i.sym2Map = U'.map i.sym2Map :=
      congrArg (fun x => x.2.1) he
    have hV : V.map m.sym2Map = V'.map m.sym2Map :=
      congrArg (fun x => x.2.2.1) he
    have hK : K.map m.sym2Map = K'.map m.sym2Map :=
      congrArg (fun x => x.2.2.2) he
    rw [Finset.map_injective i.sym2Map hU, Finset.map_injective m.sym2Map hV,
      Finset.map_injective m.sym2Map hK]
  · rintro ⟨e, U, V, K⟩ hx
    obtain ⟨hs, hok⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨a, U', V', K', he, hU, hV, hK, hc⟩ := exists_isChart i o h e U V K hs
    have hEq : matchingOfChart i o h (a, U', V', K') = (e, U, V, K) :=
      Prod.ext he (Prod.ext hU (Prod.ext hV hK))
    refine ⟨(a, U', V', K'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, ?_⟩, hEq⟩
    exact hEq.symm ▸ hok

/-- The new number of a line is a number of a line. -/
theorem lineAfterInsert_lt (p n f : ℕ) (hf : f < n) : lineAfterInsert p 1 f < n + 1 := by
  unfold lineAfterInsert
  split <;> omega

/-- A sum over the lines after one line is inserted. -/
theorem sum_insert_line {M : Type*} [AddCommMonoid M]
    {N n p : ℕ} (hN : N = n + 1) (hp : p ≤ n) (f : Fin N → M) :
    (∑ j, f j) = f ⟨p, by omega⟩ +
      ∑ i : Fin n, f ⟨lineAfterInsert p 1 i, hN ▸ lineAfterInsert_lt p n i i.isLt⟩ := by
  let a : Fin (n + 1) := ⟨p, by omega⟩
  let e := finCongr hN.symm
  calc
    _ = ∑ j : Fin (n + 1), f (e j) := (Equiv.sum_comp e f).symm
    _ = f (e a) + ∑ j : Fin n, f (e (a.succAbove j)) := Fin.sum_univ_succAbove _ a
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext ?_)
      simp only [e, finCongr_apply, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, a,
          lineAfterInsert]
      split <;> rfl

/-- A new line of length zero at a point without photon does not change the matrix. -/
private theorem gram_insert_point (P Q : PhotonWord) (hQ : Q ≠ []) (x : Point 4)
    (hx : ∀ i, x ≠ .photon i) (t : Times) (s : ℕ → ℝ) :
    gram (P ++ x :: Q) t (fun e => insertZeroLine P.length s e) =
        gram (P ++ Q) t (fun e => s e) := by
  have hq := List.length_pos_iff.mpr hQ
  have hN : lineCount (P ++ x :: Q) = lineCount (P ++ Q) + 1 := by simp [lineCount]; omega
  have hp : P.length ≤ lineCount (P ++ Q) := by simp [lineCount]; omega
  unfold gram
  rw [photonTime_insert P Q x hx, sum_insert_line (M := Matrix Photon Photon ℝ) hN hp]
  have hz : insertZeroLine P.length s P.length = 0 := by simp [insertZeroLine]
  simp only [hz, zero_smul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  have hg : insertZeroLine P.length s (lineAfterInsert P.length 1 f) = s f :=
      insertZeroLine_lineAfterInsert _ _ _
  have hr : lineVector (P ++ x :: Q) (lineAfterInsert P.length 1 f) = lineVector (P ++ Q) f := by
    unfold lineVector
    rw [photonsOver_insert_old P Q x hx f]
  change insertZeroLine P.length s (lineAfterInsert P.length 1 f) • _ = _
  rw [hg, hr]

/-- The lengths after the insertion of a point have the length zero for the line after the point. -/
private theorem lengthsAfterInsert_eq (B : PhotonWord) (x : Point 4) (e : ℕ)
    (s : Fin (lineCount B) → ℝ) (a : Fin (lineCount (insertPoint x B e))) :
    lengthsAfterInsert B x e s a =
      insertZeroLine (e + 1) (fun n => if hn : n < lineCount B then s ⟨n, hn⟩ else 0) a := by
  unfold lengthsAfterInsert insertZeroLine
  by_cases h₁ : a.val ≤ e
  · have h₂ : a.val ≠ e + 1 := by omega
    have h₃ : a.val < e + 1 := by omega
    simp only [ite_eq_right h₂, ite_eq_left h₃, ite_eq_left h₁]
  · have h₃ : ¬ a.val < e + 1 := by omega
    simp only [ite_eq_right h₃, ite_eq_right h₁]

/-- The word with the external vertex in line `e` has the same matrix. -/
theorem gram_insert_external (B : PhotonWord) (e : Fin (lineCount B)) (t : Times)
    (s : Fin (lineCount B) → ℝ) :
    gram (insertPoint .external B e) t (lengthsAfterInsert B .external e s) = gram B t s := by
  let p := e.val + 1
  let P := B.take p
  let Q := B.drop p
  have hp : p < B.length := by have := e.isLt; unfold p lineCount at *; omega
  have hP : P.length = p := List.length_take_of_le (Nat.le_of_lt hp)
  have hB : P ++ Q = B := List.take_append_drop p B
  have hQ : Q ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hB
    simp only [hnil, List.append_nil, hP] at hlen
    omega
  have hW : insertPoint .external B e = P ++ .external :: Q := by
    change B.insertIdx p .external = _
    rw [← hP, ← hB]
    exact insertIdx_length_append P Q .external
  let s' (n : ℕ) := if hn : n < lineCount B then s ⟨n, hn⟩ else 0
  have hS : (fun a : Fin (lineCount B) => s' a.val) = s := by
    funext a
    simp only [s', dite_eq_left a.isLt]
  have h := gram_insert_point P Q hQ .external (by simp) t s'
  rw [← hW, hB, hP, hS] at h
  convert h using 2
  funext a
  exact lengthsAfterInsert_eq B .external e s a

/-! ### The indices of the factors for a matching -/

/-- Two edges of a matching with a common line are equal. -/
theorem IsMatching.eq_of_mem {α : Type*} {E : Finset (Sym2 α)} (hE : IsMatching E)
    {u v : Sym2 α} (hu : u ∈ E) (hv : v ∈ E) (a : α) (ha : a ∈ u) (hb : a ∈ v) :
    u = v := by
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hb
  rw [hE.2 a b c hu hv]

/-- The first line of an edge is one of its ends. -/
private theorem min_mem_edge {N : ℕ} (u : Sym2 (Fin N)) :
    Sym2.lift ⟨min, min_comm⟩ u ∈ u := by
  induction u using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk, Sym2.mem_iff]
    exact min_choice a b

/-- Different edges of a matching have different indices. -/
theorem pairIndex_injOn {N : ℕ} {E : Finset (Sym2 (Fin N))} (hE : IsMatching E) :
    Set.InjOn (@pairIndex N) (E : Set (Sym2 (Fin N))) := by
  intro u hu v hv he
  let lo : Sym2 (Fin N) → Fin N := Sym2.lift ⟨min, min_comm⟩
  change 6 + (lo u).val = 6 + (lo v).val at he
  have hL : lo u = lo v := Fin.ext (Nat.add_left_cancel he)
  exact IsMatching.eq_of_mem hE hu hv (lo u) (min_mem_edge u) (hL.symm ▸ min_mem_edge v)

/-- The index of an edge occurs at its two lines. -/
private theorem sum_countF_matchedLineFactor {N : ℕ} (E : Finset (Sym2 (Fin N))) (hE : IsMatching E)
    (label : Sym2 (Fin N) → ℕ) (hi : Set.InjOn label E) (m : ℕ → ℝ) (q : ℕ) :
    (∑ a : Fin N, countF q [matchedLineFactor E label m a]) =
      if ∃ u ∈ E, label u = q then 2 else 0 := by
  by_cases hq : ∃ u ∈ E, label u = q
  · obtain ⟨u, hu, hname⟩ := hq
    have hEach (a : Fin N) :
        countF q [matchedLineFactor E label m a] = if a ∈ u then 1 else 0 := by
      by_cases hfix : partner E a = a
      · have hn : a ∉ u := by
          intro ha
          have hv : a ∈ matchedLines E := by
            obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
            exact mem_matchedLines.mpr ⟨b, hu⟩
          exact (partner_eq_self_iff hE a).mp hfix hv
        simp [matchedLineFactor, hfix, hn]
      · have hv : s(a, partner E a) ∈ E :=
          (mem_iff_partner hE _ _).mpr ⟨rfl, Ne.symm hfix⟩
        have he : label s(a, partner E a) = q ↔ a ∈ u := by
          rw [← hname]
          constructor
          · intro h
            rw [← hi hv hu h]
            exact Sym2.mem_mk_left _ _
          · intro ha
            rw [IsMatching.eq_of_mem hE hv hu a (Sym2.mem_mk_left _ _) ha]
        simp [matchedLineFactor, hfix, countF_idx, he]
    rw [ite_eq_left ⟨u, hu, hname⟩]
    simp only [hEach]
    rw [← Finset.card_filter]
    rw [show Finset.univ.filter (fun a => a ∈ u) = u.toFinset from by ext a; simp]
    apply Sym2.card_toFinset_of_not_isDiag
    induction u using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff]
      rintro rfl
      exact hE.1 a hu
  · rw [ite_eq_right hq]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hfix : partner E a = a
    · simp [matchedLineFactor, hfix]
    · have hv : s(a, partner E a) ∈ E :=
        (mem_iff_partner hE _ _).mpr ⟨rfl, Ne.symm hfix⟩
      have hn : label s(a, partner E a) ≠ q := fun he => hq ⟨_, hv, he⟩
      simp [matchedLineFactor, hfix, countF_idx, hn]

/-- The indices of a word are those of its points and those of its lines. -/
private theorem countF_matchedWordFactors (v : PhotonWord) (E : Finset (Sym2 (Fin (lineCount v))))
    (label : Sym2 (Fin (lineCount v)) → ℕ) (m : ℕ → ℝ) (pr ki : Letter ℝ) (q : ℕ) :
    countF q (matchedWordFactors v E label m pr ki) =
      countF q (v.flatMap (pointFactors pr ki)) + ∑ a : Fin (lineCount v),
          countF q [matchedLineFactor E label m a] := by
  unfold matchedWordFactors
  rw [countF_factorsWithLines]
  congr 1
  let f (i : ℕ) := countF q (if h : i <
    lineCount v then [matchedLineFactor E label m ⟨i, h⟩] else [])
  change (∑ k ∈ Finset.range v.length, f (0 + k)) =
    ∑ a : Fin (lineCount v), countF q [matchedLineFactor E label m a]
  simp only [Nat.zero_add]
  have hs : Finset.range (lineCount v) ⊆ Finset.range v.length :=
    Finset.range_subset_range.mpr (Nat.sub_le _ _)
  rw [← Finset.sum_subset hs (f := f) (fun i _ hi => by
    simp [f, show ¬ i < lineCount v by simpa only [Finset.mem_range] using hi])]
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun a _ => by simp only [f, dite_eq_left a.isLt]

/-- With closed indices of the points and different indices of the edges every index occurs twice.
-/
theorem pairedF_matchedWordFactors (v : PhotonWord) (E : Finset (Sym2 (Fin (lineCount v))))
    (hE : IsMatching E) (label : Sym2 (Fin (lineCount v)) → ℕ) (hI : Set.InjOn label E)
    (hL : ∀ u ∈ E, 6 ≤ label u) (m : ℕ → ℝ) (pr ki : Letter ℝ)
    (F : List (Factor ℝ)) (hF : HasClosedIndices F pr ki v) :
    PairedF (F ++ matchedWordFactors v E label m pr ki) := by
  intro q
  rw [countF_append, countF_matchedWordFactors, sum_countF_matchedLineFactor E hE label hI]
  by_cases hq : ∃ u ∈ E, label u = q
  · obtain ⟨u, hu, huq⟩ := hq
    have hq6 : 6 ≤ q := huq ▸ hL u hu
    obtain ⟨hFq, hpr, hki⟩ := hF.1 q (by omega)
    rw [hFq, countF_pointFactors_of_six_le v hq6 hpr hki, ite_eq_left ⟨u, hu, huq⟩]
    exact Or.inr rfl
  · rw [ite_eq_right hq, add_zero, ← countF_append]
    exact hF.2 q

/-- In a word that has only photon ends every index occurs twice. -/
theorem pairedF_photon_points (v : PhotonWord) (hv : ∀ x ∈ v, ∃ i : Photon, x = .photon i)
    (hc : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) (pr ki : Letter ℝ) :
    PairedF (v.flatMap (pointFactors pr ki)) := by
  intro q
  rw [countF_pointFactors_of_photons v hv pr ki q]
  split
  · exact hc _
  · exact Or.inl rfl

/-- The indices stay closed if the block is replaced by one or two unit points. -/
theorem hasClosedIndices_without_block {S : Finset Photon} {P B Q : PhotonWord}
    {F : List (Factor ℝ)} {pr ki : Letter ℝ} (hF : HasClosedIndices F pr ki (P ++ B ++ Q))
    (hb : loosePoints S B = []) (hc : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) :
    HasClosedIndices F pr ki (P ++₁ Q) ∧ HasClosedIndices F pr ki (P ++₂ Q) := by
  have hclosed := pairedF_photon_points B
    (fun x hx => let ⟨i, _, he⟩ := (eq_of_loosePoints_nil hb).2.2 x hx; ⟨i, he⟩) hc pr ki
  have ho : PairedF (F ++ (P ++ Q).flatMap (pointFactors pr ki)) := by
    intro q
    have hfull := hF.2 q
    have hBlock := hclosed q
    simp only [List.flatMap_append, countF_append] at hfull ⊢
    rcases hfull with hfull | hfull <;> rcases hBlock with hBlock | hBlock <;> omega
  constructor
  · refine ⟨hF.1, ?_⟩
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, pointFactors,
        List.nil_append,
      List.append_nil, List.append_assoc] using ho
  · refine ⟨hF.1, ?_⟩
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, pointFactors,
        List.nil_append,
      List.append_nil, List.append_assoc] using ho

/-- The factor of a line with momentum zero is `1`. -/
theorem traceIn_prop_zero (d : ℝ) (a b : List (Factor ℝ)) (h : PairedF (a ++ b)) :
    traceIn d (a ++ .prop 0 :: b) = traceIn d (a ++ b) := by
  rw [traceIn_prop]
  have hz := traceIn_vec_mul d 0 0 a b h
  simp only [zero_mul] at hz
  rw [hz, sub_zero]

/-! ### The Gaussian data of the open line and outside of the block -/

/-- In a word without lines the mean is `1`. -/
private theorem leadingMean_of_no_lines {S : Finset Photon} {v : PhotonWord} (h : lineCount v = 0)
    (t : Times) (r : Fin (lineCount v) → ℝ) (e : ℕ) : leadingMean S v t r e = 1 := by
  have : IsEmpty (Fin (lineCount v)) := ⟨fun f => Nat.not_lt_zero f (h ▸ f.isLt)⟩
  simp only [leadingMean, leadingSource, Finset.univ_eq_empty, Finset.sum_empty, leadingPairing,
    Matrix.mulVec_zero, dotProduct_zero, sub_zero]

/-- **The Gaussian data of the word from those of the word with two unit points.** For the lines
outside they are the same. The mean of a line `e` of the block, and its pairings with the lines
outside, are those of the new line times `c e`. -/
theorem pairings_open_line (S : Finset Photon) (v : PhotonWord) (hv : IsClosedCovered v)
    (bp : List PhotonWord) (B : PhotonWord) (bq : List PhotonWord)
    (hb : hardBlocks S v = bp ++ B :: bq) (hB : B.length ≠ 1) (hl : loosePoints S B = [])
    (t : Times) (ht : t ∈ orth Photon) (s : ℕ → ℝ) (hs : ∀ e, 0 ≤ s e) :
    let P := bp.flatten
    let Q := bq.flatten
    let p := P.length
    let k := lineCount B
    let w := P ++₁ Q
    let w₂ := P ++₂ Q
    let S' := S \ photonsOf B
    let r := removeLines p k s
    let r₂ := insertZeroLine p r
    let h := fun a : Fin (lineCount B) => s (p + a)
    let c := fun e => 1 - ∑ g : Fin (lineCount B),
      h g * gramInv B t h (lineVector B e) (lineVector B g)
    (∀ f < lineCount w, leadingMean S v t (fun a => s a) (lineAfterInsert p k f) =
      leadingMean S' w₂ t (fun a => r₂ a) (lineAfterInsert p 1 f)) ∧
    (∀ f < lineCount w, ∀ g < lineCount w,
      innerPairing S v t (fun a => s a) (lineAfterInsert p k f) (lineAfterInsert p k g) =
        innerPairing S' w₂ t (fun a => r₂ a) (lineAfterInsert p 1 f) (lineAfterInsert p 1 g) ∧
      outerPairing S v t (fun a => s a) (lineAfterInsert p k f) (lineAfterInsert p k g) =
        outerPairing S' w₂ t (fun a => r₂ a) (lineAfterInsert p 1 f) (lineAfterInsert p 1 g)) ∧
    (∀ e < k,
      leadingMean S v t (fun a => s a) (p + e) = c e * leadingMean S' w₂ t (fun a => r₂ a) p ∧
      ∀ f < lineCount w,
        outerPairing S v t (fun a => s a) (p + e) (lineAfterInsert p k f) =
          c e * outerPairing S' w₂ t (fun a => r₂ a) p (lineAfterInsert p 1 f) ∧
        outerPairing S v t (fun a => s a) (lineAfterInsert p k f) (p + e) =
          c e * outerPairing S' w₂ t (fun a => r₂ a) (lineAfterInsert p 1 f) p) := by
  let P := bp.flatten
  let Q := bq.flatten
  let p := P.length
  let k := lineCount B
  let w := P ++₁ Q
  let w₂ := P ++₂ Q
  let S' := S \ photonsOf B
  let r := removeLines p k s
  let r₂ := insertZeroLine p r
  obtain ⟨_, _, _, _, _, hIG, hMG, hOG⟩ :=
    gaussian_of_block S v hv bp B bq hb hB .unit (Or.inr ⟨hl, rfl⟩) t ht s hs
  obtain ⟨_, hmean, hcov⟩ := pairings_doubled S' P Q t r
  have hrow (f : ℕ) : lineVector w₂ (lineAfterInsert p 1 f) = lineVector w f := by
    unfold lineVector
    rw [show photonsOver w₂ (lineAfterInsert p 1 f) = photonsOver w f by
      simpa only [w₂, w, p, List.append_assoc, List.cons_append, List.nil_append] using
        photonsOver_insert_old P (.unit :: Q) .unit (by simp) f]
  have hnew : lineVector w₂ p = lineVector w p := by unfold lineVector; rw [photonsOver_newLine P Q]
  let h := fun a : Fin (lineCount B) => s (p + a)
  let c := fun e => 1 - ∑ g : Fin (lineCount B),
    h g * gramInv B t h (lineVector B e) (lineVector B g)
  let cr (D : PhotonWord) (e : ℕ) :=
    1 - ∑ g ∈ Finset.range k, s (p + g) *
        gramInv D t (fun a => s (p + a)) (lineVector D e) (lineVector D g)
  have hC (e : ℕ) : cr (unitBlock S B) e = c e := by
    have hn := congrArg (fun D => cr D e) (eq_of_loosePoints_nil hl).2.1
    have hsum := Fin.sum_univ_eq_sum_range (n := lineCount B)
      (fun g => s (p + g) * gramInv B t h (lineVector B e) (lineVector B g))
    exact hn.trans (congrArg (fun x : ℝ => 1 - x) hsum.symm)
  change (∀ f < lineCount w, _) ∧ (∀ f < lineCount w, ∀ g < lineCount w, _) ∧ ∀ e < k, _
  refine ⟨fun f hf => (hMG f hf).trans (hmean _ _ (hrow f)).symm, ?_, ?_⟩
  · intro f hf g hg
    obtain ⟨hi, ho⟩ := hcov _ _ _ _ (hrow f) (hrow g)
    exact ⟨(hIG f hf g hg).1.trans hi.symm, (hIG f hf g hg).2.trans ho.symm⟩
  · intro e he
    obtain ⟨hne, hys⟩ := hOG hl e he
    constructor
    · by_cases hw : lineCount w = 0
      · rw [hmean _ _ hnew, leadingMean_of_no_lines hw, mul_one]
        have hh : leadingMean S v t (fun a => s a) (p + e) = cr (unitBlock S B) e := hne hw
        exact hh.trans (hC e)
      · obtain ⟨_, _, _, hmm, _⟩ := hys hw
        rw [hmean _ _ hnew]
        change leadingMean S v t (fun a => s a) (p + e) =
          cr (unitBlock S B) e * leadingMean S' w t (fun g => r g) p at hmm
        rwa [hC e] at hmm
    · intro f hf
      have hw : lineCount w ≠ 0 := Nat.ne_zero_of_lt hf
      obtain ⟨_, _, _, _, hff⟩ := hys hw
      rw [(hcov _ _ _ _ hnew (hrow f)).2, (hcov _ _ _ _ (hrow f) hnew).2]
      have hh :
          outerPairing S v t (fun a => s a) (p + e) (lineAfterInsert p k f) =
            cr (unitBlock S B) e * outerPairing S' w t (fun g => r g) p f ∧
          outerPairing S v t (fun a => s a) (lineAfterInsert p k f) (p + e) =
            cr (unitBlock S B) e * outerPairing S' w t (fun g => r g) f p := hff f hf
      rwa [hC e] at hh

/-- **The factor in front of the sum over the matchings** is the product of the factors of the block
and of the word with one unit point. -/
theorem prefactor_without_block (S : Finset Photon) (v : PhotonWord) (hv : IsClosedCovered v)
    (bp : List PhotonWord) (B : PhotonWord) (bq : List PhotonWord)
    (hb : hardBlocks S v = bp ++ B :: bq) (hB : B.length ≠ 1) (hl : loosePoints S B = []) (d : ℝ)
    (t : Times) (ht : t ∈ orth Photon) (s : ℕ → ℝ) (hs : ∀ e, 0 ≤ s e) :
    let p := bp.flatten.length
    let k := lineCount B
    let w := bp.flatten ++₁ bq.flatten
    let S' := S \ photonsOf B
    let r := removeLines p k s
    let h := fun a : Fin (lineCount B) => s (p + a)
    timeProduct t v * (-1 : ℝ) ^ lineCount v *
      ((leadingGram S v t (fun a => s a)).det ^ (-d / 2) *
        Real.exp (-leadingExponent S v t (fun a => s a))) =
      (timeProduct t B * (-1 : ℝ) ^ k * (gram B t h).det ^ (-d / 2)) *
        (timeProduct t w * (-1 : ℝ) ^ lineCount w *
          ((leadingGram S' w t (fun a => r a)).det ^ (-d / 2) *
            Real.exp (-leadingExponent S' w t (fun a => r a)))) := by
  obtain ⟨⟨_, hk, _, _, _, _, hT⟩, hD, hQ, _⟩ :=
    gaussian_of_block S v hv bp B bq hb hB .unit (Or.inr ⟨hl, rfl⟩) t ht s hs
  let p := bp.flatten.length
  let k := lineCount B
  let w := bp.flatten ++₁ bq.flatten
  let S' := S \ photonsOf B
  let r := removeLines p k s
  let h := fun a : Fin (lineCount B) => s (p + a)
  have hpB : 0 < (gram B t h).det := (gram_posDef B ht fun a => hs _).det_pos
  have hpr : 0 < (leadingGram S' w t (fun a => r a)).det := (leadingGram_posDef ht fun a => by
    change 0 ≤ if a.val < p then s a.val else s (a.val + k)
    split <;> exact hs _).det_pos
  have hT' : timeProduct t v = timeProduct t B * timeProduct t w := by
    simpa only [timeProduct, (eq_of_loosePoints_nil hl).1] using hT
  have hAB : (gram (unitBlock S B) t (fun a => s (p + a))).det = (gram B t h).det :=
    congrArg (fun D : PhotonWord => (gram D t (fun a => s (p + a))).det)
        (eq_of_loosePoints_nil hl).2.1
  have hD' : (leadingGram S v t (fun a => s a)).det =
      (gram B t h).det * (leadingGram S' w t (fun a => r a)).det := by
    exact hD.trans (congrArg (fun a : ℝ => a * (leadingGram S' w t (fun a => r a)).det) hAB)
  have hsg := congrArg (fun n : ℕ => (-1 : ℝ) ^ n) hk
  simp only [pow_add] at hsg
  change _ = _
  rw [hT', hsg, hD', hQ, Real.mul_rpow hpB.le hpr.le]
  ring

/-- If the weights of the edges at one line get the factor `c`, the product gets this factor at most
once. -/
theorem prod_scale_at_line {α : Type*} [DecidableEq α] (E : Finset (Sym2 α)) (hE : IsMatching E)
    (a : α) (c : ℝ) (C : Sym2 α → ℝ) :
    (∏ u ∈ E, if a ∈ u then c * C u else C u) =
      (if a ∈ matchedLines E then c else 1) * ∏ u ∈ E, C u := by
  have hI (u : Sym2 α) : (if a ∈ u then c * C u else C u) = (if a ∈ u then c else 1) * C u := by
    split <;> simp_all
  simp only [hI, Finset.prod_mul_distrib]
  congr 1
  by_cases ha : a ∈ matchedLines E
  · rw [ite_eq_left ha]
    obtain ⟨b, hb⟩ := mem_matchedLines.mp ha
    rw [Finset.prod_eq_single_of_mem s(a, b) hb]
    · simp
    · intro u hu hne
      rw [ite_eq_right]
      intro h
      exact hne (IsMatching.eq_of_mem hE hu hb a h (Sym2.mem_mk_left _ _))
  · rw [ite_eq_right ha]
    apply Finset.prod_eq_one
    intro u hu
    rw [ite_eq_right]
    intro h
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp h
    exact ha (mem_matchedLines.mpr ⟨b, hu⟩)

/-! ### The numbers of the block -/

/-- **The integrand of the coefficient `b`** as a sum over the matchings of all lines except `e`. -/
theorem scalarCoeff_eq_sum_matchings (B : PhotonWord) (d : ℝ) (e : Fin (lineCount B)) (t : Times)
    (r : Fin (lineCount B) → ℝ) :
    let C := edgeWeight (fun a b : Fin (lineCount B) =>
      gramInv B t r (lineVector B a) (lineVector B b))
      (fun a b => gramInv_comm B t r (lineVector B a) (lineVector B b))
    scalarCoeff B d e t r = (-1) ^ lineCount B * (gram B t r).det ^ (-d / 2) *
      ∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a = e),
        (∏ u ∈ E, C u) * (traceIn d (matchedWordFactors B E pairIndex (fun _ => 0) (.idx 0)
        (.idx 1)) / 4) := by
  unfold scalarCoeff
  rw [masslessIntegrand_eq_sum_matchings, mul_div_assoc, Finset.sum_div]
  simp only [Finset.mem_singleton, List.nil_append, mul_div_assoc]

/-- The word with the external vertex in line `e`. -/
theorem insertPoint_external_eq (B : PhotonWord) (e : Fin (lineCount B)) :
    let p := e.val + 1
    insertPoint .external B e = B.take p ++ .external :: B.drop p := by
  let p := e.val + 1
  have hp : p ≤ B.length := by have := e.isLt; unfold p lineCount at *; omega
  have hP : (B.take p).length = p := List.length_take_of_le hp
  change B.insertIdx p .external = _
  calc
    _ = (B.take p ++ B.drop p).insertIdx (B.take p).length .external := by
      rw [hP, List.take_append_drop]
    _ = _ := insertIdx_length_append (B.take p) (B.drop p) .external

/-- It has one line more. -/
theorem lineCount_insert_external (B : PhotonWord) (e : Fin (lineCount B)) :
    lineCount (insertPoint .external B e) = lineCount B + 1 :=
  lineCount_insertPoint B .external e.isLt

/-- The old lines keep their vectors. -/
theorem lineVector_insert_external (B : PhotonWord) (e : Fin (lineCount B)) (f : ℕ) :
    lineVector (insertPoint .external B e) (lineAfterInsert (e.val + 1) 1 f) = lineVector B f := by
  let p := e.val + 1
  have hp : p ≤ B.length := by have := e.isLt; unfold p lineCount at *; omega
  have hP : (B.take p).length = p := List.length_take_of_le hp
  have h := photonsOver_insert_old (B.take p) (B.drop p) .external (by simp) f
  rw [← insertPoint_external_eq B e, List.take_append_drop, hP] at h
  unfold lineVector
  rw [h]

/-- **The integrand `vectorPart`** as a sum over the matchings of all lines except `e`, by traces of
the word with the external vertex. -/
theorem vectorPart_eq_sum_matchings (B : PhotonWord) (d : ℝ) (e : Fin (lineCount B)) (t : Times)
    (r : Fin (lineCount B) → ℝ) :
    let W := insertPoint .external B e
    let p := e.val + 1
    let i := outerLine p
      (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
    let C := edgeWeight (fun a b : Fin (lineCount B) =>
      gramInv B t r (lineVector B a) (lineVector B b))
      (fun a b => gramInv_comm B t r (lineVector B a) (lineVector B b))
    vectorPart B d e t r = (-1) ^ lineCount B * (gram B t r).det ^ (-d / 2) *
      ∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a = e),
        (∏ u ∈ E, C u) *
          (traceIn d ([externalFactor] ++ matchedWordFactors W (E.map i.sym2Map) pairIndex
            (fun _ => 0) (.idx 0) (.idx 1)) /
            (-(4 * d))) := by
  let W := insertPoint .external B e
  let p := e.val + 1
  let i := outerLine (k := 1) (m := lineCount B) p
    (show lineCount W = 1 + lineCount B by rw [lineCount_insert_external, Nat.add_comm])
  have hp : p ≤ lineCount B := e.isLt
  let z : Fin (lineCount W) := ⟨p, by
    change e.val + 1 < lineCount (insertPoint .external B e)
    rw [lineCount_insert_external]
    exact Nat.succ_lt_succ e.isLt⟩
  have hir (a : Fin (lineCount W)) : a ∈ Set.range i ↔ a ≠ z := by
    rw [mem_range_outerLine p hp]
    have hz : (z : ℕ) = p := rfl
    rw [Fin.ne_iff_vne, hz]
    omega
  have hex : i e = e.castLE (by rw [lineCount_insert_external]; omega) := by
    apply Fin.ext
    exact ite_eq_left e.val.lt_succ_self
  let C := edgeWeight (fun a b : Fin (lineCount B) =>
    gramInv B t r (lineVector B a) (lineVector B b))
    (fun a b => gramInv_comm B t r (lineVector B a) (lineVector B b))
  let CW := edgeWeight (fun a b : Fin (lineCount W) =>
    gramInv W t (lengthsAfterInsert B .external e r) (lineVector W a) (lineVector W b))
    (fun a b => gramInv_comm W t (lengthsAfterInsert B .external e r) (lineVector W a)
      (lineVector W b))
  let openPattern (E : Finset (Sym2 (Fin (lineCount W)))) :=
    ∀ a : Fin (lineCount W), a ∉ matchedLines E ↔ a = i e ∨ a = z
  let T (E : Finset (Sym2 (Fin (lineCount W)))) :=
    (∏ u ∈ E, CW u) *
      (traceIn d ([externalFactor] ++ matchedWordFactors W E pairIndex (fun _ => 0) (.idx 0)
        (.idx 1)) / (-(4 * d)))
  have hsplit :
      (∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ openPattern E), T E) =
        ∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a = e),
          T (E.map i.sym2Map) := by
    have hmember (E : Finset (Sym2 (Fin (lineCount B)))) :
        openPattern (E.map i.sym2Map) ↔ ∀ a, a ∉ matchedLines E ↔ a = e := by
      unfold openPattern
      rw [matchedLines_map]
      constructor
      · intro h a
        have ha : i a ≠ z := (hir (i a)).mp ⟨a, rfl⟩
        simpa [ha, i.injective.eq_iff] using h (i a)
      · intro h a
        by_cases ha : a = z
        · subst a
          have hz : z ∉ (matchedLines E).map i := by
            rintro hm
            obtain ⟨b, _, heq⟩ := Finset.mem_map.mp hm
            exact (hir z).mp ⟨b, heq⟩ rfl
          simp [hz]
        · obtain ⟨b, rfl⟩ := (hir a).mpr ha
          simpa [ha, i.injective.eq_iff] using h b
    symm
    refine Finset.sum_bij (fun E _ => E.map i.sym2Map) ?_ ?_ ?_ (by simp)
    · intro E hE
      obtain ⟨hv, hx⟩ := (Finset.mem_filter.mp hE).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isMatching_map i E).mpr hv,
          (hmember E).mpr hx⟩
    · intro E _ E' _ he
      exact Finset.map_injective i.sym2Map he
    · intro E hE
      obtain ⟨hv, hx⟩ := (Finset.mem_filter.mp hE).2
      have hz := (hx z).mpr (Or.inr rfl)
      have hrange (u : Sym2 (Fin (lineCount W))) (hu : u ∈ E) (a : Fin (lineCount W)) (ha : a ∈ u) :
          a ∈ Set.range i := by
        apply (hir a).mpr
        rintro rfl
        obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
        exact hz (mem_matchedLines.mpr ⟨b, hu⟩)
      obtain ⟨U, hU⟩ := exists_map_eq i E hrange
      exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isMatching_map i U).mp (hU.symm ▸ hv),
        (hmember U).mp (hU.symm ▸ hx)⟩, hU⟩
  have hX :
      Finset.univ.filter (fun f : Fin (lineCount W) => f.val = e.val ∨ f.val = e.val + 1) =
          {i e, z} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton,
      Fin.ext_iff, hex, Fin.val_castLE, z, p]
  have hprod (E : Finset (Sym2 (Fin (lineCount B)))) :
      (∏ u ∈ E.map i.sym2Map, CW u) = ∏ u ∈ E, C u := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun u _ => ?_
    induction u using Sym2.ind with
    | _ a b =>
      change gramInv W t (lengthsAfterInsert B .external e r) (lineVector W (lineAfterInsert p 1 a))
          (lineVector W (lineAfterInsert p 1 b)) / 2 =
        gramInv B t r (lineVector B a) (lineVector B b) / 2
      rw [lineVector_insert_external, lineVector_insert_external]
      simp only [gramInv, W, gram_insert_external]
  change _ = _
  unfold vectorPart
  rw [masslessIntegrand_eq_sum_matchings, hX]
  simp only [lineCount_insert_external, gram_insert_external, pow_succ, mul_neg_one, neg_mul,
      neg_neg,
    mul_div_assoc, Finset.sum_div]
  have hTestSet : Finset.univ.filter
      (fun E : Finset (Sym2 (Fin (lineCount W))) => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔
        a ∈ ({i e, z} : Finset (Fin (lineCount W)))) =
        Finset.univ.filter (fun E => IsMatching E ∧ openPattern E) := by
    ext E
    simp only [Finset.mem_filter, openPattern, Finset.mem_insert, Finset.mem_singleton]
  rw [hTestSet]
  change _ * (∑ E ∈ Finset.univ.filter (fun E => IsMatching E ∧ openPattern E), T E) = _
  rw [hsplit]
  simp only [T, hprod]
  rfl

end

end QED.FourLoop.GroupV.Word.Matching

end
