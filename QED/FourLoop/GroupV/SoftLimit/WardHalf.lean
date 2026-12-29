/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.WardLayout
public import QED.FourLoop.GroupV.SoftLimit.Dual

/-!
# The Ward identity for the halves

A crossing photon of a half is contracted with its own momentum. Next to the projector the result is
the half without this photon, if the lines are on shell (`GammaRep.hasWardIdentity`).

* **Sums over words with masses.** `taggedHalf` and `taggedSelfEnergy` are the half and the
  self-energy as sums over the words of `WardWords`.
* **The identity.** The photon is inserted at every position of every word. The sum telescopes, and
  what remains contains a self-energy next to the projector (`taggedHalf_ward`). This is zero on
  shell.
* **Comparison.** `taggedHalf_eq_halfSeries` and `taggedSelfEnergy_eq` show that the two sums are
  the halves and the subtracted self-energy of `Definitions`. A word with a position where no photon
  is open gives zero, and `sum_hasLayout` counts the other words.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace WardWords

section WordAlgebra

/-- An open photon is a photon of the word. -/
private theorem openPhotons_subset (s : Multiset Photon) : openPhotons s ⊆ s.toFinset := by
  intro i hi
  exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
    (by rw [(mem_openPhotons s i).mp hi]; decide))

private theorem photonEnds_take_subset (w : List WordItem) (n : ℕ) :
    (photonEnds (w.take n)).toFinset ⊆ (photonEnds w).toFinset := by
  have hh := congrArg photonEnds (List.take_append_drop n w)
  rw [photonEnds_append] at hh
  intro i hi
  simpa [← hh, Multiset.mem_toFinset] using
    Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hi) :
      i ∈ photonEnds (w.take n) ∨ i ∈ photonEnds (w.drop n))

/-- A homomorphism maps the product of a word to the product of the images. -/
private theorem map_evalWord {A B : Type} [Monoid A] [Monoid B] (F : A →* B) (tail : Bool)
    (L : Finset Photon → A) (G : WordItem → A) (s : Multiset Photon) (w : List WordItem) :
    F (evalWord tail L G s w) =
      evalWord tail (fun q => F (L q)) (fun a => F (G a)) s w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih => simp only [evalWord, map_mul, ih]; split <;> simp

/-- The product of a word depends only on the lines with photons of the word and on the vertices of
its items. -/
private theorem evalWord_congr {A : Type} [Monoid A] {tail : Bool} {L L' : Finset Photon → A}
    {G G' : WordItem → A} {S : Finset Photon} {s : Multiset Photon} {w : List WordItem}
    (hs : s.toFinset ⊆ S) (hw : (photonEnds w).toFinset ⊆ S)
    (hL : ∀ q ⊆ S, L q = L' q) (hG : ∀ a ∈ w, G a = G' a) :
    evalWord tail L G s w = evalWord tail L' G' s w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    have h₁ : (itemEnds a).toFinset ⊆ S := by
      intro i hi
      apply hw
      simp only [photonEnds_cons, Multiset.mem_toFinset, Multiset.mem_add]
      exact Or.inl (Multiset.mem_toFinset.mp hi)
    have hsw : (s + itemEnds a).toFinset ⊆ S := by
      intro i hi
      rw [Multiset.mem_toFinset, Multiset.mem_add] at hi
      exact hi.elim (fun h => hs (Multiset.mem_toFinset.mpr h))
        (fun h => h₁ (Multiset.mem_toFinset.mpr h))
    have hww : (photonEnds w).toFinset ⊆ S := by
      intro i hi
      apply hw
      simp only [photonEnds_cons, Multiset.mem_toFinset, Multiset.mem_add]
      exact Or.inr (Multiset.mem_toFinset.mp hi)
    simp only [evalWord, ih hsw hww (fun b hb => hG b (List.mem_cons_of_mem a hb)),
      hG a List.mem_cons_self, hL _ ((openPhotons_subset _).trans hsw)]

/-- One more photon is open. -/
private theorem openPhotons_singleton_add {s : Multiset Photon} {i : Photon} (hi : i ∉ s) :
    openPhotons ({i} + s) = insert i (openPhotons s) := by
  ext j
  rw [mem_openPhotons, Multiset.count_add, Finset.mem_insert, mem_openPhotons]
  by_cases h : i = j
  · subst j
    simp [Multiset.count_eq_zero.mpr hi]
  · simp [Ne.symm h]

/-- A photon that came before the word is open in all lines of the word. -/
private theorem evalWord_shift {A : Type} [Monoid A] (L : Finset Photon → A) (G G' : WordItem → A)
    (i : Photon) (s : Multiset Photon) (w : List WordItem) (hs : i ∉ s) (hw : i ∉ photonEnds w)
    (hg : ∀ a ∈ w, G' a = G a) :
    evalWord true L G' ({i} + s) w = evalWord true (fun q => L (insert i q)) G s w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    rw [photonEnds_cons, Multiset.mem_add, not_or] at hw
    have hs' : i ∉ s + itemEnds a := by simp [hs, hw.1]
    simp only [evalWord_cons, add_assoc, ih _ hs' hw.2
      (fun b hb => hg b (List.mem_cons_of_mem a hb)), openPhotons_singleton_add hs',
        hg a List.mem_cons_self]

/-- The word with an inserted photon end is a cut word: the photon is open behind the position. -/
private theorem evalWord_insertEnd {A : Type} [Ring A] (L : Finset Photon → A) (G G' : WordItem → A)
    (i : Photon) (w : List WordItem) (p : ℕ) (hw : i ∉ photonEnds w)
    (hg : ∀ a ∈ w, G' a = G a) (d : A) (hd : G' (.inl i) = d) :
    evalWord true L G' 0 (insertEnd i w p) =
      cutInsert L (fun q => L (insert i q)) G d 0 w p := by
  have hh := congrArg photonEnds (List.take_append_drop p w)
  rw [photonEnds_append] at hh
  have hs : i ∉ photonEnds (w.take p) := fun hi => hw (hh ▸ Multiset.mem_add.mpr (Or.inl hi))
  have hcut : i ∉ photonEnds (w.drop p) := fun hi => hw (hh ▸ Multiset.mem_add.mpr (Or.inr hi))
  have hprefix : evalWord true L G' 0 (w.take p) = evalWord true L G 0 (w.take p) :=
    evalWord_congr (S := Finset.univ) (Finset.subset_univ _) (Finset.subset_univ _)
      (fun _ _ => rfl) (fun a ha => hg a (List.mem_of_mem_take ha))
  rw [insertEnd, evalWord_append _ _ _ _ _ _ (Or.inl rfl), evalWord_cons, hprefix, cutInsert]
  simp only [zero_add, itemEnds, add_comm (photonEnds (w.take p)), openPhotons_singleton_add hs, hd]
  rw [evalWord_shift L G G' i _ _ hs hcut (fun a ha => hg a (List.mem_of_mem_drop ha))]

end WordAlgebra

section WordKernels

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]
variable {t u : Times}

/-- The value at given indices and momenta, as a homomorphism. -/
private def evalAt (r : IndexSample D) (y : MomentumSample D) : Kernel D 𝔅 →* 𝔅 where
  toFun F := F.val r y
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The gamma matrix of the index of a photon. -/
private def gammaKernel (T : LineAlgebra D 𝔅) (i : Photon) : Kernel D 𝔅 :=
  ⟨fun r _ => T.gamma (r i), fun _ => continuous_const,
    ∑ j, ‖T.gamma j‖, 0, Finset.sum_nonneg (fun _ _ => norm_nonneg _),
    fun r y => by
      rw [pow_zero, mul_one]
      exact Finset.single_le_sum (fun j _ => norm_nonneg (T.gamma j)) (Finset.mem_univ (r i))⟩

/-- The vertices: gamma matrices for the photons of `U`, the matrices `v` for the others, and the
masses `m` for the mass insertions. -/
private def vertexKernel (T : LineAlgebra D 𝔅) (m : Series) (U : Finset Photon) (v : Photon → 𝔅) :
    WordItem → Kernel D 𝔅
  | .inl i => if i ∈ U then gammaKernel T i else constKernel (v i)
  | .inr s => constKernel (m s.val • 1)

/-- A line depends on its open photons. -/
private theorem dependsOnPhotons_lineKernel (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (hu : u ∈ unitScales) (s : Finset Photon) : DependsOnPhotons s (lineKernel T hT hu s) := by
  intro r r' y y' _ hy
  simp only [lineKernel_apply]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun i hi => congrArg (scaledMomentum (u i)) (hy i hi)

private theorem dependsOnPhotons_vertexKernel (T : LineAlgebra D 𝔅) (m : Series) (U : Finset Photon)
    (v : Photon → 𝔅) (a : WordItem) :
    DependsOnPhotons (itemEnds a).toFinset (vertexKernel T m U v a) := by
  intro r r' y y' hr hy
  cases a with
  | inl i =>
    by_cases hi : i ∈ U
    · simp only [vertexKernel, ite_eq_left hi, gammaKernel]
      rw [hr i (by simp [itemEnds])]
    · simp only [vertexKernel, ite_eq_right hi, constKernel]
  | inr s => rfl

private theorem dependsOnPhotons_evalWord (tail : Bool) {L : Finset Photon → Kernel D 𝔅}
    {G : WordItem → Kernel D 𝔅} {S : Finset Photon} {s : Multiset Photon} {w : List WordItem}
    (hs : s.toFinset ⊆ S) (hw : (photonEnds w).toFinset ⊆ S)
    (hL : ∀ q ⊆ S, DependsOnPhotons S (L q)) (hG : ∀ a ∈ w, DependsOnPhotons S (G a)) :
    DependsOnPhotons S (evalWord tail L G s w) := by
  intro r r' y y' hr hy
  change evalAt r y _ = evalAt r' y' _
  rw [map_evalWord, map_evalWord]
  exact evalWord_congr hs hw (fun q hq => hL q hq r r' y y' hr hy)
    (fun a ha => hG a ha r r' y y' hr hy)

private theorem itemEnds_subset {a : WordItem} {w : List WordItem} (h : a ∈ w) :
    (itemEnds a).toFinset ⊆ (photonEnds w).toFinset := by
  intro i hi
  obtain ⟨p, s, rfl⟩ := List.append_of_mem h
  simp only [photonEnds_append, photonEnds_cons, Multiset.mem_toFinset, Multiset.mem_add] at hi ⊢
  tauto

/-- The product of a word depends on the photons of the word. -/
private theorem dependsOnPhotons_evalWord_vertexKernel (T : LineAlgebra D 𝔅) (m : Series)
    (U : Finset Photon) (v : Photon → 𝔅) (tail : Bool) {L : Finset Photon → Kernel D 𝔅}
    {S : Finset Photon} {w : List WordItem} (hw : (photonEnds w).toFinset ⊆ S)
    (hL : ∀ q ⊆ S, DependsOnPhotons S (L q)) :
    DependsOnPhotons S (evalWord tail L (vertexKernel T m U v) 0 w) :=
  dependsOnPhotons_evalWord tail (by simp) hw hL
    (fun a ha => (dependsOnPhotons_vertexKernel T m U v a).mono ((itemEnds_subset ha).trans hw))

/-- The product of a word depends on the vertices of its photons only. -/
private theorem evalWord_vertexKernel_congr (T : LineAlgebra D 𝔅) (m : Series) (U V : Finset Photon)
    (v w : Photon → 𝔅) (tail : Bool) (L : Finset Photon → Kernel D 𝔅) (p : List WordItem)
    (hU : ∀ i ∈ (photonEnds p).toFinset, i ∈ U ↔ i ∈ V)
    (hv : ∀ i ∈ (photonEnds p).toFinset, i ∉ U → v i = w i) :
    evalWord tail L (vertexKernel T m U v) 0 p =
      evalWord tail L (vertexKernel T m V w) 0 p := by
  refine evalWord_congr (S := Finset.univ) (Finset.subset_univ _) (Finset.subset_univ _)
    (fun _ _ => rfl) ?_
  rintro (i | s) ha
  · have hi := itemEnds_subset ha (show i ∈ (itemEnds (.inl i)).toFinset by simp [itemEnds])
    by_cases hj : i ∈ U
    · simp [vertexKernel, hj, (hU i hi).mp hj]
    · have hn : i ∉ V := fun hh => hj ((hU i hi).mpr hh)
      simp [vertexKernel, hj, hn, hv i hi hj]
  · rfl

omit [NeZero D] in
private theorem continuous_slash (T : LineAlgebra D 𝔅) : Continuous T.slash :=
  continuous_finsetSum _ fun μ _ => (continuous_apply μ).smul continuous_const

omit [NeZero D] in
/-- The slashed momentum is bounded by the momentum. -/
private theorem norm_slash_le (T : LineAlgebra D 𝔅) (K : Momentum D) :
    ‖T.slash K‖ ≤ (∑ μ, ‖T.gamma μ‖) * ‖K‖ := by
  rw [LineAlgebra.slash, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm K j) (norm_nonneg _)

/-- The slashed momentum of a photon. -/
private def slashKernel (T : LineAlgebra D 𝔅) (hu : u ∈ unitScales) (i : Photon) : Kernel D 𝔅 := by
  refine ⟨fun _ y => T.slash (scaledMomentum (u i) (y i)), fun _ => ?_,
    (∑ μ, ‖T.gamma μ‖) * (u i / 16), 1,
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (div_nonneg (hu.2 i (mem_univ _)).le (by norm_num)), fun r y => ?_⟩
  · simpa only [Function.comp_def, openMomentum, Finset.sum_singleton] using
      (continuous_slash T).comp (continuous_openMomentum u {i})
  · rw [pow_one, mul_assoc]
    refine (norm_slash_le T _).trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ =>
      norm_nonneg _))
    obtain ⟨hht, _, hasp, _⟩ := height_add_scaledMomentum D (u i) (y i) (hu.2 i (mem_univ _))
    have hp : 0 < u i / 16 := div_pos (hu.2 i (mem_univ _)) (by norm_num)
    have hh : ‖scaledMomentum (u i) (y i)‖ ≤ u i / 16 * photonAspect (y i) := by
      rw [mul_comm, ← div_le_iff₀ hp, photonAspect, ← hasp, aspect, hht]
      exact le_add_of_nonneg_left zero_le_one
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    simpa only [sampleAspect, Finset.prod_singleton] using
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ ({i} : Finset Photon))
        (fun j _ => zero_le_one.trans (one_le_photonAspect (y j)))
        (fun j _ _ => one_le_photonAspect (y j))

/-- The resolvent equation for the lines with and without the photon `i`. If no other photon is
open, one line remains. -/
private theorem lineKernel_resolvent (T : LineAlgebra D 𝔅) (hT : T.IsRegular) (hu : u ∈ unitScales)
    (i : Photon) (s : Finset Photon) (hi : i ∉ s) :
    lineKernel T hT hu (insert i s) * slashKernel T hu i * lineKernel T hT hu s =
      lineKernel T hT hu s - lineKernel T hT hu (insert i s) +
        (if s = ∅ then lineKernel T hT hu {i} else 0) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [lineKernel_empty]
  · have hs' : (insert i s).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
    refine kernel_ext fun r y => ?_
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Pi.mul_apply, Pi.sub_apply, lineKernel_apply,
      ite_eq_left hs, ite_eq_left hs', ite_eq_right hs.ne_empty, add_zero]
    have hb (q : Finset Photon) (hq : q.Nonempty) : IsInStrip 1 (openMomentum u q y) :=
      let hq' := (openMomentum_bounds hu q y).1 hq
      ⟨hq'.1, hq'.2.1.trans (openHeight_le_one hu q), hq'.2.2⟩
    have he : openMomentum u (insert i s) y = scaledMomentum (u i) (y i) + openMomentum u s y :=
      Finset.sum_insert hi
    rw [he]
    exact line_mul_slash_mul_line T hT (hb s hs) (he ▸ hb (insert i s) hs')

/-- Next to the projector the line of one photon and its slashed momentum cancel. -/
private theorem lineKernel_mul_shellProj (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (hu : u ∈ unitScales) (i : Photon) :
    lineKernel T hT hu {i} * slashKernel T hu i * constKernel T.shellProj =
      constKernel T.shellProj := by
  refine kernel_ext fun r y => ?_
  change (lineKernel T hT hu {i}).val r y * T.slash (scaledMomentum (u i) (y i)) * T.shellProj =
    T.shellProj
  rw [lineKernel_apply, ite_eq_left (Finset.singleton_nonempty _), openMomentum,
    Finset.sum_singleton]
  have h := (height_add_scaledMomentum D (u i) (y i) (hu.2 i (mem_univ _))).2.1
  have hu₁ : u i ≤ 1 := (hu.1 i).2
  exact line_mul_slash_mul_shellProj T hT ⟨h.1, h.2.1.trans (by linarith), h.2.2⟩

end WordKernels

section InsertedPhoton

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]
variable {t u : Times}

/-- The average depends on the values with the outer photons fixed. -/
private theorem photonAverage_congr (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (x : MomentumSample D) (U : Finset Photon) {F G : Kernel D 𝔅}
    (h : ∀ r : U → Fin D, ∀ y : U → Fin D → ℝ,
      F.val (insertValues U r 0) (insertValues U y x) =
        G.val (insertValues U r 0) (insertValues U y x)) :
    photonAverage 𝔅 ht hu x U F = photonAverage 𝔅 ht hu x U G := by
  refine Finset.sum_congr rfl fun r _ => integral_congr_ae ?_
  exact Filter.Eventually.of_forall fun y => congrArg (densityProduct t u U y • ·) (h r y)

/-- A closed word in front does not change the open photons of a word on other photons. -/
private theorem openPhotons_add_of_closed {s q : Multiset Photon} (hs : openPhotons s = ∅)
    (h : Disjoint s.toFinset q.toFinset) : openPhotons (s + q) = openPhotons q := by
  ext i
  simp only [mem_openPhotons, Multiset.count_add]
  by_cases hi : i ∈ q
  · have hq := Finset.disjoint_right.mp h (Multiset.mem_toFinset.mpr hi)
    rw [Multiset.mem_toFinset] at hq
    simp [Multiset.count_eq_zero.mpr hq]
  · have hh : s.count i ≠ 1 := by
      intro hp
      have := (mem_openPhotons s i).mpr hp
      rw [hs] at this
      exact Finset.notMem_empty i this
    simp [Multiset.count_eq_zero.mpr hi, hh]

/-- A closed word in front does not change the product of a word on other photons. -/
private theorem evalWord_add_of_closed {C : Type} [Monoid C] (L : Finset Photon → C)
    (G : WordItem → C) (s q : Multiset Photon) (w : List WordItem) (hs : openPhotons s = ∅)
    (h : Disjoint s.toFinset (q + photonEnds w).toFinset) :
    evalWord true L G (s + q) w = evalWord true L G q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    simp only [photonEnds_cons, ← add_assoc q] at h
    have hh : (q + itemEnds a).toFinset ⊆ (q + itemEnds a + photonEnds w).toFinset := by
      intro j hj
      rw [Multiset.mem_toFinset, Multiset.mem_add]
      exact Or.inl (Multiset.mem_toFinset.mp hj)
    simp only [evalWord_cons, add_assoc, ih _ h, openPhotons_add_of_closed hs (h.mono_right hh)]

/-- The half as a sum over words with masses. -/
private def taggedHalf (T : LineAlgebra D 𝔅) (hT : T.IsRegular) (ht : t ∈ orth Photon)
    (hu : u ∈ unitScales) (x : MomentumSample D) (Z B : Finset Photon) (v : Photon → 𝔅) : 𝔅 :=
  ∑ c ∈ wordConfigs Z B, photonAverage 𝔅 ht hu x c.1
    (evalWord true (lineKernel T hT hu) (vertexKernel T (sideMass D t u) c.1 v) 0 c.2)

/-- The self-energy with its mass term as a sum over closed words with masses. -/
private def taggedSelfEnergy (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (B : Finset Photon) : 𝔅 :=
  ∑ c ∈ closedWordConfigs B, photonAverage 𝔅 ht hu x c.1
    (evalWord false (lineKernel T hT hu) (vertexKernel T (sideMass D t u) c.1 0) 0 c.2)

/-- The outer photon `i` with its slashed momentum, inserted at one position. -/
private theorem photonAverage_insertEnd (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (U : Finset Photon)
    (v : Photon → 𝔅) (i : Photon) (hi : i ∉ U) (w : List WordItem) (hw : i ∉ photonEnds w) (p : ℕ) :
    let L := lineKernel T hT hu
    let G := vertexKernel T (sideMass D t u) U v
    photonAverage 𝔅 ht hu x U
      (evalWord true L (vertexKernel T (sideMass D t u) U
        (Function.update v i (T.slash (scaledMomentum (u i) (x i))))) 0 (insertEnd i w p)) =
    photonAverage 𝔅 ht hu x U
      (cutInsert L (fun q => L (insert i q)) G (slashKernel T hu i) 0 w p) := by
  dsimp only
  let G := vertexKernel T (sideMass D t u) U v
  let G' := Function.update G (.inl i) (slashKernel T hu i)
  have hg (a : WordItem) (ha : a ∈ w) : G' a = G a := by
    have hn : a ≠ (Sum.inl i : WordItem) := by
      intro h
      subst a
      exact hw (Multiset.count_pos.mp (count_photonEnds_pos.mpr ha))
    exact Function.update_of_ne hn _ G
  rw [← evalWord_insertEnd _ G G' i w p hw hg _ (Function.update_self ..)]
  refine photonAverage_congr ht hu x U fun r y => ?_
  change evalAt (insertValues U r 0) (insertValues U y x) _ =
    evalAt (insertValues U r 0) (insertValues U y x) _
  rw [map_evalWord, map_evalWord]
  refine evalWord_congr (S := Finset.univ) (Finset.subset_univ _) (Finset.subset_univ _)
    (fun _ _ => rfl) ?_
  rintro (j | s) _
  · by_cases hj : j = i
    · subst j
      simp [evalAt, vertexKernel, G', hi, slashKernel, constKernel]
    · have ha : (Sum.inl j : WordItem) ≠ Sum.inl i := fun ha => hj (Sum.inl.inj ha)
      simp [evalAt, vertexKernel, G', G, hj, ha]
  · simp [G', G, vertexKernel]

/-- What remains of the insertion at a position without an open photon, next to the projector. -/
private def wardResidue (T : LineAlgebra D 𝔅) (hT : T.IsRegular) (hu : u ∈ unitScales) (i : Photon)
    (U : Finset Photon) (m : Series) (v : Photon → 𝔅) (p w : List WordItem) : Kernel D 𝔅 :=
  evalWord true (fun s => lineKernel T hT hu (insert i s)) (vertexKernel T m U v) (photonEnds p) w *
    lineKernel T hT hu {i} * evalWord false (lineKernel T hT hu) (vertexKernel T m U v) 0 p *
      constKernel T.shellProj

/-- The sum over the positions in one word. -/
private theorem sum_insertEnd_mul_shellProj [CompleteSpace 𝔅] (T : LineAlgebra D 𝔅)
    (hT : T.IsRegular) (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D)
    (U : Finset Photon) (v : Photon → 𝔅) (i : Photon) (hi : i ∉ U) (w : List WordItem)
    (hw : i ∉ photonEnds w) :
    let av := photonAverage 𝔅 ht hu x U
    let L := lineKernel T hT hu
    let V := vertexKernel T (sideMass D t u) U
    (∑ p ∈ Finset.range (w.length + 1), av (evalWord true L
      (V (Function.update v i (T.slash (scaledMomentum (u i) (x i))))) 0 (insertEnd i w p))) *
        T.shellProj =
    av (evalWord true L (V v) 0 w) * T.shellProj +
      ∑ p ∈ Finset.range w.length,
        if openPhotons (photonEnds (w.take (p + 1))) = ∅ then
          av (wardResidue T hT hu i U (sideMass D t u) v (w.take (p + 1)) (w.drop (p + 1)))
            else 0 := by
  dsimp only
  let L := lineKernel T hT hu
  let L' := fun s => L (insert i s)
  let G := vertexKernel T (sideMass D t u) U v
  let R := fun s : Finset Photon => if s = ∅ then L {i} else 0
  let d := slashKernel T hu i
  let h : Kernel D 𝔅 := constKernel T.shellProj
  let av := photonAverage 𝔅 ht hu x U
  have hr (p : ℕ) (_ : p < w.length) :
      let q := openPhotons (photonEnds (w.take (p + 1)))
      L' q * d * L q = L q - L' q + R q :=
    lineKernel_resolvent T hT hu i _ (fun h => hw (Multiset.mem_toFinset.mp
      (photonEnds_take_subset _ _ (openPhotons_subset _ h))))
  have htel := congrArg av (telescope_word L L' R G d h (lineKernel_mul_shellProj T hT hu i) w hr)
  have hrewrite :
      (∑ p ∈ Finset.range (w.length + 1), av (evalWord true L
        (vertexKernel T (sideMass D t u) U (Function.update v i
          (T.slash (scaledMomentum (u i) (x i))))) 0
        (insertEnd i w p))) =
      ∑ p ∈ Finset.range (w.length + 1), av (cutInsert L L' G d 0 w p) :=
    Finset.sum_congr rfl fun p _ => photonAverage_insertEnd T hT ht hu x U v i hi w hw p
  change _ * T.shellProj = av (evalWord true L G 0 w) * T.shellProj + _
  rw [hrewrite]
  have hav (F : Kernel D 𝔅) : av (F * h) = av F * T.shellProj :=
      photonAverage_mul_const ht hu x U F T.shellProj
  simp only [map_add, hav, map_sum] at htel
  rw [htel, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← hav]
  by_cases hc : openPhotons (photonEnds (w.take (p + 1))) = ∅
  · simp [cutResidue, wardResidue, hc, L, L', G, R, h, av]
  · simp [cutResidue, hc, R]

/-- The closed word in front and the rest have no common photon, so the average is a product. -/
private theorem photonAverage_wardResidue [CompleteSpace 𝔅] (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) {Z B C : Finset Photon}
    (hc : C ⊆ B) (hZB : Disjoint Z B) (i : Photon) (hi : i ∉ B) (v : Photon → 𝔅) {a b : WordConfig}
    (ha : a ∈ wordConfigs ∅ C) (hb : b ∈ wordConfigs Z (B \ C)) :
    let m := sideMass D t u
    let L := lineKernel T hT hu
    let L' := fun s => L (insert i s)
    photonAverage 𝔅 ht hu x (a.1 ∪ b.1)
      (wardResidue T hT hu i (a.1 ∪ b.1) m v a.2 b.2) =
    (photonAverage 𝔅 ht hu x b.1
      (evalWord true L' (vertexKernel T m b.1 v) 0 b.2 * L {i})) *
    ((photonAverage 𝔅 ht hu x a.1
      (evalWord false L (vertexKernel T m a.1 0) 0 a.2)) * T.shellProj) := by
  dsimp only
  obtain ⟨haU, hae, _⟩ := mem_wordConfigs.mp ha
  obtain ⟨hbU, hbe, _⟩ := mem_wordConfigs.mp hb
  have haB := haU.trans hc
  have hD : Disjoint a.1 b.1 := Finset.disjoint_left.mpr fun j h₁ h₂ =>
    (Finset.mem_sdiff.mp (hbU h₂)).2 (haU h₁)
  have has : (photonEnds a.2).toFinset = a.1 := by
    rw [hae, toFinset_endInventory, Finset.empty_union]
  have hbs : (photonEnds b.2).toFinset = Z ∪ b.1 := by rw [hbe, toFinset_endInventory]
  have haZ : Disjoint a.1 Z := hZB.symm.mono_left haB
  have hd : Disjoint a.1 (Z ∪ b.1) := Finset.disjoint_union_right.mpr ⟨haZ, hD⟩
  have hda : Disjoint (insert i (Z ∪ b.1)) a.1 := Finset.disjoint_left.mpr fun j hj ha =>
    (Finset.mem_insert.mp hj).elim (fun h => hi (h ▸ haB ha))
      (fun h => Finset.disjoint_left.mp hd ha h)
  have hoff : openPhotons (photonEnds a.2) = ∅ := by
    rw [hae, openPhotons_endInventory ∅ _ (by simp)]
  let m := sideMass D t u
  let L := lineKernel T hT hu
  let L' := fun s => L (insert i s)
  have hr := evalWord_add_of_closed L' (vertexKernel T m (a.1 ∪ b.1) v) (photonEnds a.2) 0 b.2 hoff
    (by simpa only [zero_add, has, hbs] using hd)
  simp only [add_zero] at hr
  have hL := evalWord_vertexKernel_congr T m (a.1 ∪ b.1) a.1 v 0 false L a.2 (by
    rw [has]; exact fun j hj => ⟨fun _ => hj, Finset.mem_union_left _⟩)
    (by rw [has]; exact fun j hj hn => False.elim (hn (Finset.mem_union_left _ hj)))
  have hR := evalWord_vertexKernel_congr T m (a.1 ∪ b.1) b.1 v v true L' b.2 (by
    rw [hbs]
    intro j hj
    have hn : j ∉ a.1 := fun h => Finset.disjoint_left.mp hd h hj
    simp [hn]) (fun _ _ _ => rfl)
  unfold wardResidue
  change _ = photonAverage 𝔅 ht hu x b.1
    (evalWord true L' (vertexKernel T m b.1 v) 0 b.2 * L {i}) * _
  rw [hr, hL, hR, Finset.union_comm a.1 b.1, mul_assoc (_ * _)]
  let F := evalWord true L' (vertexKernel T m b.1 v) 0 b.2 * L {i}
  let G := evalWord false L (vertexKernel T m a.1 0) 0 a.2
  have hF : DependsOnPhotons (insert i (Z ∪ b.1)) F :=
    (dependsOnPhotons_evalWord_vertexKernel T m b.1 v true
      (by rw [hbs]; exact Finset.subset_insert _ _) (fun q hq =>
        (dependsOnPhotons_lineKernel T hT hu (insert i q)).mono
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, hq⟩))).mul
      ((dependsOnPhotons_lineKernel T hT hu {i}).mono
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  have hG : DependsOnPhotons a.1 G :=
    dependsOnPhotons_evalWord_vertexKernel T m a.1 0 false (by rw [has])
      (fun q hq => (dependsOnPhotons_lineKernel T hT hu q).mono hq)
  change photonAverage 𝔅 ht hu x (b.1 ∪ a.1) (F * (G * constKernel T.shellProj)) = _
  rw [photonAverage_mul ht hu x hD.symm hF (hG.mul (dependsOnPhotons_const _ _)) hda hD,
    photonAverage_mul_const ht hu x a.1 G T.shellProj]

/-- **The Ward identity for sums over words**: it holds if the self-energies vanish next to the
projector. -/
private theorem taggedHalf_ward [CompleteSpace 𝔅] (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (Z B : Finset Photon)
    (hZB : Disjoint Z B) (i : Photon) (hiZ : i ∉ Z) (hiB : i ∉ B) (v : Photon → 𝔅)
    (hShell : ∀ C, taggedSelfEnergy T hT ht hu x C * T.shellProj = 0) :
    taggedHalf T hT ht hu x (insert i Z) B
      (Function.update v i (T.slash (scaledMomentum (u i) (x i)))) * T.shellProj =
      taggedHalf T hT ht hu x Z B v * T.shellProj := by
  unfold taggedHalf
  rw [sum_wordConfigs_insert hiZ hiB]
  simp only [Finset.sum_mul]
  let F := fun U p w => photonAverage 𝔅 ht hu x U
    (wardResidue T hT hu i U (sideMass D t u) v p w)
  calc
    _ = (∑ c ∈ wordConfigs Z B, (photonAverage 𝔅 ht hu x c.1
        (evalWord true (lineKernel T hT hu) (vertexKernel T (sideMass D t u) c.1 v) 0 c.2) *
          T.shellProj +
        ∑ j ∈ Finset.range c.2.length,
          if openPhotons (photonEnds (c.2.take (j + 1))) = ∅ then
            F c.1 (c.2.take (j + 1)) (c.2.drop (j + 1)) else 0)) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hiU : i ∉ c.1 := fun h => hiB ((mem_wordConfigs.mp hc).1 h)
      have hw : i ∉ photonEnds c.2 := by
        rw [← Multiset.count_eq_zero, (mem_wordConfigs.mp hc).2.1, count_endInventory,
          ite_eq_right hiZ, ite_eq_right hiU]
      rw [← Finset.sum_mul]
      exact sum_insertEnd_mul_shellProj T hT ht hu x c.1 v i hiU c.2 hw
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_closedCuts hZB F]
      apply add_eq_left.mpr
      refine Finset.sum_eq_zero fun C hc => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b hb => ?_
      let L := lineKernel T hT hu
      let m := sideMass D t u
      let av := fun U => photonAverage 𝔅 ht hu x U
      let X := av b.1 (evalWord true (fun q => L (insert i q)) (vertexKernel T m b.1 v) 0 b.2 *
          L {i})
      have hf : (∑ a ∈ closedWordConfigs C, F (a.1 ∪ b.1) a.2 b.2) =
          ∑ a ∈ closedWordConfigs C, X *
            (av a.1 (evalWord false L (vertexKernel T m a.1 0) 0 a.2) * T.shellProj) :=
        Finset.sum_congr rfl fun a ha =>
          photonAverage_wardResidue T hT ht hu x (Finset.mem_powerset.mp hc) hZB i hiB v
            (Finset.mem_filter.mp ha).1 hb
      rw [hf, ← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_eq_zero_of_right X (hShell C)

end InsertedPhoton

section WordLayouts

/-- A photon is open at every position where the word has a line. -/
private def HasOpenPrefixes (tail : Bool) (w : List Photon) : Prop :=
  ∀ n, 0 < n → n ≤ w.length → (tail = true ∨ n < w.length) →
    (openPhotons (↑(w.take n))).Nonempty

/-- The multiplicities in a word with the photons `Z` once and `U` twice. -/
private theorem counts_of_eq_endInventory {Z U : Finset Photon} (hz : Disjoint Z U)
    {w : List Photon} (he : (w : Multiset Photon) = endInventory Z U) :
    w.toFinset = Z ∪ U ∧ (∀ i ∈ Z, w.count i = 1) ∧ (∀ i ∈ U, w.count i = 2) := by
  have h (i : Photon) := congrArg (Multiset.count i) he
  simp only [Multiset.coe_count, count_endInventory] at h
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
  · change (w : Multiset Photon).toFinset = _
    rw [he, toFinset_endInventory]
  · simpa only [ite_eq_left hi, ite_eq_right (Finset.disjoint_left.mp hz hi), add_zero] using h i
  · simpa only [ite_eq_left hi, ite_eq_right (Finset.disjoint_right.mp hz hi), zero_add] using h i

/-- The multiplicities determine the photons of a word. -/
private theorem eq_endInventory_of_counts {Z U : Finset Photon} (hz : Disjoint Z U)
    {w : List Photon} (hs : w.toFinset = Z ∪ U) (h₁ : ∀ i ∈ Z, w.count i = 1)
    (h₂ : ∀ i ∈ U, w.count i = 2) : (w : Multiset Photon) = endInventory Z U := by
  apply Multiset.ext.mpr
  intro i
  rw [Multiset.coe_count, count_endInventory]
  by_cases hi : i ∈ Z
  · simpa only [ite_eq_left hi, ite_eq_right (Finset.disjoint_left.mp hz hi), add_zero] using
      h₁ i hi
  · by_cases hu : i ∈ U
    · simpa only [ite_eq_right hi, ite_eq_left hu, zero_add] using h₂ i hu
    · have hn : i ∉ w := by rw [← List.mem_toFinset, hs, Finset.mem_union]; tauto
      simp [List.count_eq_zero.mpr hn, hi, hu]

/-- The condition on the open photons, with the photons of the word. -/
private theorem hasOpenPrefixes_iff {S : Finset Photon} {w : List Photon} (hs : w.toFinset = S)
    (tail : Bool) :
    HasOpenPrefixes tail w ↔ ∀ n, 0 < n → n ≤ w.length → (tail = true ∨ n < w.length) →
      ∃ i ∈ S, (w.take n).count i = 1 := by
  constructor
  · intro h n hn hn' hn''
    obtain ⟨i, hi⟩ := h n hn hn' hn''
    have hcount := (mem_openPhotons _ _).mp hi
    rw [Multiset.coe_count] at hcount
    have hp : 0 < (w.take n).count i := by omega
    exact ⟨i, hs ▸ List.mem_toFinset.mpr (List.mem_of_mem_take (List.count_pos_iff.mp hp)), hcount⟩
  · intro h n hn hn' hn''
    obtain ⟨i, _, hi⟩ := h n hn hn' hn''
    exact ⟨i, (mem_openPhotons _ _).mpr (by rwa [Multiset.coe_count])⟩

/-- The words of a half are the words with the right photons and with an open photon at each
position. -/
private theorem mem_halfWords_iff {Z U : Finset Photon} (h : Disjoint Z U)
    (f : Fin (Z.card + 2 * U.card) → Photon) :
    f ∈ halfWords Z U ↔ ((List.ofFn f : List Photon) : Multiset Photon) = endInventory Z U ∧
      HasOpenPrefixes true (List.ofFn f) := by
  rw [halfWords, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hs, h₁, h₂, h₃⟩
    exact ⟨eq_endInventory_of_counts h hs h₁ h₂,
      (hasOpenPrefixes_iff hs true).mpr (fun n hn hlen _ => h₃ n hn hlen)⟩
  · rintro ⟨he, hp⟩
    obtain ⟨hs, h₁, h₂⟩ := counts_of_eq_endInventory h he
    exact ⟨hs, h₁, h₂, fun n hn hlen => (hasOpenPrefixes_iff hs true).mp hp n hn hlen (Or.inl rfl)⟩

/-- The irreducible words are the closed words with an open photon at each inner position. -/
private theorem mem_irreducibleWords_iff {U : Finset Photon} (hu : U.Nonempty)
    (f : Fin (2 * U.card) → Photon) :
    f ∈ irreducibleWords U ↔ ((List.ofFn f : List Photon) : Multiset Photon) = endInventory ∅ U ∧
      HasOpenPrefixes false (List.ofFn f) := by
  rw [irreducibleWords, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, IsIrreducibleWord]
  constructor
  · rintro ⟨_, hs, h₂, hp⟩
    have hs' : (List.ofFn f).toFinset = ∅ ∪ U := by simpa
    refine ⟨eq_endInventory_of_counts (by simp) hs' (by simp) h₂,
      (hasOpenPrefixes_iff hs false).mpr ?_⟩
    rintro n hn _ (h | h)
    · contradiction
    · exact hp n hn h
  · rintro ⟨he, hp⟩
    obtain ⟨hs, _, h₂⟩ := counts_of_eq_endInventory (by simp) he
    simp only [Finset.empty_union] at hs
    exact ⟨hu, hs, h₂, fun n hn hn' => (hasOpenPrefixes_iff hs false).mp hp n hn hn'.le
      (Or.inr hn')⟩

private theorem pack_ne_nil {bs : List PhotonBlock} (h : bs ≠ []) : pack bs ≠ [] := by
  cases bs <;> simp_all [pack]

/-- If no photon is open at some position, the product is zero. -/
private theorem evalWord_pack_eq_zero_of_prefix {C : Type} [MonoidWithZero C] {tail : Bool}
    {L : Finset Photon → C} (hl : L ∅ = 0) (G : WordItem → C) (bs : List PhotonBlock)
    (hn : ¬ HasOpenPrefixes tail (bs.map Prod.fst)) :
    evalWord tail L G 0 (pack bs) = 0 := by
  simp only [HasOpenPrefixes, not_forall] at hn
  obtain ⟨n, hn, hlen, hcut, hh⟩ := hn
  rw [← List.map_take, ← photonEnds_pack] at hh
  have hp : pack (bs.take n) ≠ [] := pack_ne_nil (by
    intro h
    have he := congrArg List.length h
    simp only [List.length_map] at hlen
    simp [List.length_take, min_eq_left hlen] at he
    omega)
  have hq : tail = true ∨ pack (bs.drop n) ≠ [] := hcut.imp_right fun h =>
    pack_ne_nil (by
      intro h'
      have he := congrArg List.length h'
      simp only [List.length_map] at h
      simp [List.length_drop] at he
      omega)
  have he : pack (bs.take n) ++ pack (bs.drop n) = pack bs := by
    rw [← pack_append, List.take_append_drop]
  rw [← he]
  exact evalWord_eq_zero hl G 0 _ _ hp
    (by simpa only [zero_add] using Finset.not_nonempty_iff_eq_empty.mp hh) tail hq

/-- A mass insertion behind the last photon of a closed word gives zero. -/
private theorem evalWord_pack_eq_zero_of_last {C : Type} [MonoidWithZero C] {L : Finset Photon → C}
    (hl : L ∅ = 0) (G : WordItem → C) (bs : List PhotonBlock)
    (hs : openPhotons (photonEnds (pack bs)) = ∅) (h : ¬ LastBlockHasNoMass bs) :
    evalWord false L G 0 (pack bs) = 0 := by
  induction bs using List.reverseRecOn with
  | nil => exact False.elim (h rfl)
  | append_singleton pre a _ =>
    have ha : a.2 ≠ [] := by
      intro ha
      apply h
      simp [LastBlockHasNoMass, ha]
    let p := pack pre ++ [Sum.inl a.1]
    let w : List WordItem := a.2.map Sum.inr
    have he : pack (pre ++ [a]) = p ++ w := by simp [p, w, pack]
    rw [he] at hs ⊢
    rw [photonEnds_append, photonEnds_map_inr, add_zero] at hs
    exact evalWord_eq_zero hl G 0 p w (by simp [p]) (by rwa [zero_add]) false
      (Or.inr (by simpa [w]))

/-- A word without a layout gives zero. -/
private theorem evalWord_eq_zero_of_not_hasLayout {C : Type} [MonoidWithZero C]
    {L : Finset Photon → C} (hl : L ∅ = 0) (G : WordItem → C) (tail : Bool) (w : List WordItem)
    (hw : photonEnds w ≠ 0) (hc : tail = false → openPhotons (photonEnds w) = ∅)
    (hn : ¬ HasLayout (HasOpenPrefixes tail) tail w) : evalWord tail L G 0 w = 0 := by
  have he := pack_unpack w
  rcases h : (unpack w).1 with _ | ⟨a, ms⟩
  · have he : pack (unpack w).2 = w := by simpa only [h, List.map_nil, List.nil_append] using he
    by_cases hp : HasOpenPrefixes tail ((unpack w).2.map Prod.fst)
    · have hh : ¬(tail = true ∨ LastBlockHasNoMass (unpack w).2) :=
        fun hb => hn ⟨h, hp, hb⟩
      have hcut : tail = false := Bool.eq_false_iff.mpr fun h => hh (Or.inl h)
      subst tail
      have ho : openPhotons (photonEnds (pack (unpack w).2)) = ∅ := by rw [he]; exact hc rfl
      exact he ▸ evalWord_pack_eq_zero_of_last hl G (unpack w).2 ho (fun h => hh (Or.inr h))
    · rw [← he]
      exact evalWord_pack_eq_zero_of_prefix hl G _ hp
  · rw [h] at he
    let s := ms.map Sum.inr ++ pack (unpack w).2
    have he' : Sum.inr a :: s = w := he
    have hs : s ≠ [] := by
      intro hnil
      rw [← he', hnil] at hw
      exact hw (by simp [itemEnds])
    rw [← he']
    exact evalWord_eq_zero hl G 0 [Sum.inr a] s (by simp) (by simp [itemEnds]) tail (Or.inr hs)

/-- The mass of an item, and one for a photon. -/
private def massFactor (m : Series) : WordItem → ℂ
  | .inl _ => 1
  | .inr s => m s.val

/-- The product of these factors is the weight of the mass insertions. -/
private theorem prod_massFactor (m : Series) (w : List WordItem) :
    (w.map (massFactor m)).prod = massWeight m (massSupports w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl i => exact (one_mul _).trans ih
    | inr s => change m s.val * (w.map (massFactor m)).prod = m s.val * _
               rw [ih]; rfl

/-- The masses can be taken out of the product. -/
private theorem evalWord_smul {C : Type} [Ring C] [Algebra ℂ C] (tail : Bool)
    (L : Finset Photon → C) (G : WordItem → C) (m : Series) (s : Multiset Photon)
    (w : List WordItem) :
    evalWord tail L (fun a => massFactor m a • G a) s w =
      massWeight m (massSupports w) • evalWord tail L G s w := by
  rw [← prod_massFactor]
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    simp only [evalWord, List.map_cons, List.prod_cons, ih, mul_smul_comm, smul_mul_assoc,
      smul_smul]

/-- The product of a word as a product over its positions. -/
private theorem evalWord_eq_prod_ofFn {C : Type} [Monoid C] (tail : Bool) (L : Finset Photon → C)
    (G : WordItem → C) (s : Multiset Photon) (w : List WordItem) :
    evalWord tail L G s w =
    (List.ofFn fun j : Fin w.length =>
      (if tail = true ∨ j.val + 1 < w.length then L
        (openPhotons (s + photonEnds (w.take (j.val + 1)))) else 1) *
        G (w.get j)).reverse.prod := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    have h0 : ((tail || !w.isEmpty) = true) ↔ (tail = true ∨ 0 < w.length) := by
      cases w <;> simp
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    simp only [evalWord, h0, List.length_cons, Fin.val_zero, Nat.zero_add, List.take_succ_cons,
      List.take_zero, photonEnds_cons, photonEnds_nil, add_zero, List.get_cons_zero, ih,
        Fin.val_succ, add_assoc]
    simp only [show 1 < w.length + 1 ↔ 0 < w.length by omega]
    congr 1
    apply congrArg (fun l : List C => l.reverse.prod)
    apply congrArg List.ofFn
    funext j
    change _ = (if tail = true ∨ (j.val + 1) + 1 < w.length + 1 then
      L (openPhotons (s + photonEnds ((a :: w).take ((j.val + 1) + 1)))) else 1) * G (w.get j)
    simp only [Nat.add_lt_add_iff_right, List.take_succ_cons, photonEnds_cons]

/-- Mass insertions give a power of the line. -/
private theorem evalWord_map_inr {C : Type} [Monoid C] (L : Finset Photon → C) (G : WordItem → C)
    (hg : ∀ s, G (Sum.inr s) = 1) (s : Multiset Photon) (ms : List MassSupport) :
    evalWord true L G s (ms.map Sum.inr) = L (openPhotons s) ^ ms.length := by
  induction ms with
  | nil => simp
  | cons a ms ih => simp [itemEnds, hg, ih, pow_succ]

/-- The photons of a list, by its first element. -/
private theorem coe_cons_eq_add (i : Photon) (w : List Photon) :
    ((i :: w : List Photon) : Multiset Photon) = {i} + (w : Multiset Photon) := by simp

/-- The mass insertions behind a photon raise the power of the line behind it. -/
private theorem evalWord_pack {C : Type} [Monoid C] (L : Finset Photon → C) (G : WordItem → C)
    (hg : ∀ s, G (Sum.inr s) = 1) (s : Multiset Photon) (bs : List PhotonBlock) :
    evalWord true L G s (pack bs) =
    (List.ofFn fun j : Fin bs.length =>
      L (openPhotons (s + ↑((bs.map Prod.fst).take (j.val + 1)))) ^
        ((bs.get j).2.length + 1) * G (Sum.inl (bs.get j).1)).reverse.prod := by
  induction bs generalizing s with
  | nil => simp [pack]
  | cons a bs ih =>
    have he : pack (a :: bs) = (Sum.inl a.1 :: a.2.map Sum.inr) ++ pack bs := by simp [pack]
    rw [he, evalWord_append _ _ _ _ _ _ (Or.inl rfl), List.ofFn_succ, List.reverse_cons,
      List.prod_append, List.prod_singleton]
    simp only [photonEnds_cons, photonEnds_map_inr, itemEnds, add_zero, ih, evalWord_cons,
      evalWord_map_inr _ _ hg, List.map_cons, List.take_succ_cons, Fin.val_zero, Fin.val_succ,
        List.take_zero, coe_cons_eq_add, add_assoc, mul_assoc, pow_succ, List.get_cons_zero]
    rfl

/-- The point of the word that belongs to an item. -/
private def toPoint : WordItem → Point 4
  | .inl i => .photon i
  | .inr _ => .unit

/-- The multiplicity of a photon among the points. -/
private theorem count_map_toPoint (w : List WordItem) (i : Photon) :
    (w.map toPoint).count (.photon i) = (photonEnds w).count i := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases a with
    | inl j =>
      by_cases h : i = j
      · subst j
        simp [toPoint, itemEnds, ih, Nat.add_comm]
      · simp [toPoint, itemEnds, ih, h, Ne.symm h]
    | inr s => simp [toPoint, itemEnds, ih]

/-- The photons over a line are the open photons. -/
private theorem photonsOver_map_toPoint (w : List WordItem) (j : ℕ) :
    photonsOver (w.map toPoint) j = openPhotons (photonEnds (w.take (j + 1))) := by
  ext i
  simp [photonsOver, ← List.map_take, count_map_toPoint]

/-- Without the photon sets of the mass insertions this is the word with inserted units. -/
private theorem map_toPoint_pack_allocateMasses {w : List Photon} (a : Fin w.length → Fin 5)
    {ms : List MassSupport} (h : ms.length = (massCounts w a).sum) :
    let a' : Fin (markedWord w none).length → Fin 5 := a ∘ Fin.cast (by simp [markedWord])
    (pack (allocateMasses w a ms)).map toPoint = insertUnits (markedWord w none) a' := by
  dsimp only
  let bs := allocateMasses w a ms
  have hf := allocateMasses_fst w a ms
  have hd := allocateMasses_lengths a h
  have he (bs : List PhotonBlock) : (pack bs).map toPoint =
      (bs.map fun b => Point.photon b.1 :: List.replicate b.2.length Point.unit).flatten := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change (toPoint (.inl b.1) :: ((b.2.map Sum.inr ++ pack bs).map toPoint)) = _
      simp only [List.map_append, List.map_map, toPoint, ih, List.map_cons, List.flatten_cons,
        List.cons_append]
      congr 2
      simp [Function.comp_def, toPoint]
  rw [he, insertUnits]
  have hl : bs.length = (markedWord w none).length := by
    simpa [markedWord] using congrArg List.length hf
  change ((bs.map _).flatten) = _
  congr 1
  rw [← List.ofFn_getElem_eq_map, List.ofFn_congr hl]
  apply congrArg List.ofFn
  funext i
  have hb : i.val < bs.length := hl.symm ▸ i.isLt
  have hf' := List.getElem_of_eq hf (i := i.val) (by simpa using hb)
  have hd' := List.getElem_of_eq hd (i := i.val) (by simpa using hb)
  simp only [List.getElem_map, massCounts, List.getElem_ofFn] at hf' hd'
  have hi : i.val < w.length := by simpa [markedWord] using i.isLt
  change Point.photon bs[i.val].1 :: List.replicate bs[i.val].2.length Point.unit =
    Point.ofMark ((markedWord w none).get i) :: List.replicate (a ⟨i.val, hi⟩).val Point.unit
  have hm : (markedWord w none).get i = some w[i.val] := by
    change (w.map some)[i.val] = _
    exact List.getElem_map some
  rw [hm, Point.ofMark]
  exact congrArg₂ (fun j n => Point.photon j :: List.replicate n Point.unit) hf' hd'

end WordLayouts

section Comparison
variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]
variable {t u : Times}

/-- The average as one integral over a sum over the indices. -/
private theorem photonAverage_eq_integral (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (x : MomentumSample D) (U : Finset Photon) (F : Kernel D 𝔅) :
    photonAverage 𝔅 ht hu x U F =
      ∫ y, densityProduct t u U y • ∑ r : U →
        Fin D, F.val (insertValues U r 0) (insertValues U y x) := by
  simp only [photonAverage, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
  symm
  exact integral_finsetSum _ (fun r _ => integrable_kernel ht hu x U (insertValues U r 0) F)

/-- The mass of a vertex as a factor. -/
private theorem vertexKernel_eq_smul (T : LineAlgebra D 𝔅) (m : Series) (U : Finset Photon)
    (v : Photon → 𝔅) (a : WordItem) :
    vertexKernel T m U v a = massFactor m a • vertexKernel T (fun _ => 1) U v a := by
  cases a with
  | inl i => simp [massFactor, vertexKernel]
  | inr s =>
    refine kernel_ext fun r y => ?_
    change m s.val • (1 : 𝔅) = m s.val • (1 : ℂ) • (1 : 𝔅)
    rw [one_smul]

/-- All masses of a word as a factor. -/
private theorem evalWord_vertexKernel_eq_smul (T : LineAlgebra D 𝔅) (m : Series) (U : Finset Photon)
    (v : Photon → 𝔅) (tail : Bool) (L : Finset Photon → Kernel D 𝔅) (w : List WordItem) :
    evalWord tail L (vertexKernel T m U v) 0 w =
      massWeight m (massSupports w) • evalWord tail L (vertexKernel T (fun _ => 1) U v) 0 w := by
  have he : vertexKernel T m U v = fun a => massFactor m a • vertexKernel T (fun _ => 1) U v a :=
    funext (vertexKernel_eq_smul T m U v)
  rw [he]
  exact evalWord_smul tail L _ m 0 w

/-- A sum over words with masses is a sum over lists of photons with powers of the mass series, if
words without a layout give zero. -/
private theorem sum_massedWords_eq_sum_layouts {C : Type} [AddCommMonoid C] [Module ℂ C]
    (Z U M : Finset Photon) (tail : Bool) (m : Series) (hm : m ∅ = 0) (J : List WordItem → C)
    (F : (w : List Photon) → (Fin w.length → Fin 5) → C)
    (hz : ∀ w ∈ massedWords Z U M, ¬ HasLayout (HasOpenPrefixes tail) tail w → J w = 0)
    (hr : ∀ a ∈ layouts Z U M tail (HasOpenPrefixes tail),
      ∀ ms ∈ massPartitions M (massCounts (List.ofFn a.1) a.2).sum,
        J (pack (allocateMasses (List.ofFn a.1) a.2 ms)) = massWeight m ms •
          F (List.ofFn a.1) a.2) :
    (∑ w ∈ massedWords Z U M, J w) =
      ∑ a ∈ layouts Z U M tail (HasOpenPrefixes tail),
        Series.pow m (massCounts (List.ofFn a.1) a.2).sum M • F (List.ofFn a.1) a.2 := by
  have hf : (∑ w ∈ massedWords Z U M with HasLayout (HasOpenPrefixes tail) tail w, J w) =
      ∑ w ∈ massedWords Z U M, J w :=
    Finset.sum_subset (Finset.filter_subset _ _) fun w hw h => hz w hw
      (fun hgood => h (Finset.mem_filter.mpr ⟨hw, hgood⟩))
  rw [← hf, sum_hasLayout]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [pow_eq_sum_massPartitions m hm, Finset.sum_smul]
  exact Finset.sum_congr rfl fun ms hms => hr a ha ms hms

/-- The average of one word of a half is its integral. -/
private theorem photonAverage_pack_eq_halfWordIntegral (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (U : Finset Photon)
    (v : Photon → 𝔅) {w : List Photon} (hp : HasOpenPrefixes true w) (a : Fin w.length → Fin 5)
    {ms : List MassSupport} (hm : ms.length = (massCounts w a).sum) :
    photonAverage 𝔅 ht hu x U
      (evalWord true (lineKernel T hT hu) (vertexKernel T (fun _ => 1) U v) 0
        (pack (allocateMasses w a ms))) = halfWordIntegral T t u x v U w a := by
  rw [photonAverage_eq_integral, halfWordIntegral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change densityProduct t u U y • _ = densityProduct t u U y • _
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  change evalAt (insertValues U r 0) (insertValues U y x) (evalWord true _ _ 0 _) = _
  rw [map_evalWord]
  rw [evalWord_pack _ _ (fun _ => by simp [evalAt, vertexKernel, constKernel])]
  let bs := allocateMasses w a ms
  have hf := allocateMasses_fst w a ms
  have hd := allocateMasses_lengths a hm
  have hlen : bs.length = w.length := by simpa using congrArg List.length hf
  rw [List.ofFn_congr hlen]
  congr 2
  apply congrArg List.ofFn
  funext j
  have hj : j.val + 1 ≤ w.length := j.isLt
  have hgap := hp (j.val + 1) (Nat.succ_pos _) hj (Or.inl rfl)
  have hb : j.val < bs.length := hlen.symm ▸ j.isLt
  have hfst : (bs.get (Fin.cast hlen.symm j)).1 = w.get j := by
    have h := List.getElem_of_eq hf (i := j.val) (by simpa using hb)
    rw [List.getElem_map] at h
    exact h
  have hsnd : (bs.get (Fin.cast hlen.symm j)).2.length = (a j).val := by
    have h := List.getElem_of_eq hd (i := j.val) (by simpa using hb)
    simp only [List.getElem_map, massCounts, List.getElem_ofFn] at h
    exact h
  simp only [Fin.val_cast, zero_add, hf]
  have hL : (lineKernel T hT hu (openPhotons (↑(w.take (j.val + 1))))).val
      (insertValues U r 0) (insertValues U y x) =
      T.line (∑ i : Photon, if (w.take (j.val + 1)).count i =
        1 then scaledMomentum (u i) (insertValues U y x i) else 0) := by
    rw [lineKernel_apply, ite_eq_left hgap, openMomentum, openPhotons, Finset.sum_filter]
    simp only [Multiset.coe_count]
  change (lineKernel T hT hu (openPhotons (↑(w.take (j.val + 1))))).val (insertValues U r 0)
    (insertValues U y x) ^
      ((bs.get (Fin.cast hlen.symm j)).2.length + 1) *
      (vertexKernel T (fun _ => 1) U v (.inl (bs.get (Fin.cast hlen.symm j)).1)).val
        (insertValues U r 0) (insertValues U y x) = _
  rw [hsnd, hfst, hL]
  by_cases hj' : w[j.val] ∈ U
  · simp [vertexKernel, hj', gammaKernel, insertValues]
  · simp [vertexKernel, hj', constKernel, insertValues]

/-- The comparison for a half with crossing photons. -/
private theorem taggedHalf_eq_of_nonempty (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (Z B : Finset Photon)
    (hZ : Z.Nonempty) (hZB : Disjoint Z B) (v : Photon → 𝔅) :
    taggedHalf T hT ht hu x Z B v = halfSeries T t u x Z B v := by
  rw [taggedHalf, wordConfigs, Finset.sum_sigma, halfSeries, ite_eq_right hZ.ne_empty]
  refine Finset.sum_congr rfl fun U hU => ?_
  let m := sideMass D t u
  let L := lineKernel T hT hu
  let J := fun w => photonAverage 𝔅 ht hu x U
      (evalWord true L (vertexKernel T m U v) 0 w)
  have hz (w) (hw : w ∈ massedWords Z U (B \ U)) (hn : ¬ HasLayout (HasOpenPrefixes true) true w) :
      J w = 0 := by
    have hne : photonEnds w ≠ 0 := by
      rw [(mem_massedWords.mp hw).1]
      obtain ⟨i, hi⟩ := hZ
      intro he
      have h := congrArg (Multiset.count i) he
      rw [count_endInventory, ite_eq_left hi, Multiset.count_zero] at h
      omega
    dsimp only [J]
    rw [evalWord_eq_zero_of_not_hasLayout (lineKernel_empty T hT hu) _ _ _ hne (by simp) hn,
      map_zero]
  have hr (a) (ha : a ∈ layouts Z U (B \ U) true (HasOpenPrefixes true))
      (ms) (hms : ms ∈ massPartitions (B \ U) (massCounts (List.ofFn a.1) a.2).sum) :
      J (pack (allocateMasses (List.ofFn a.1) a.2 ms)) =
        massWeight m ms • halfWordIntegral T t u x v U (List.ofFn a.1) a.2 := by
    have hl := (mem_massPartitions.mp hms).1
    dsimp only [J]
    rw [evalWord_vertexKernel_eq_smul, map_smul, massSupports_pack, allocateMasses_flatten a.2 hl,
      photonAverage_pack_eq_halfWordIntegral T hT ht hu x U v (mem_layouts.mp ha).1.2 a.2 hl]
  change (∑ w ∈ massedWords Z U (B \ U), J w) = _
  rw [sum_massedWords_eq_sum_layouts Z U (B \ U) true m (sideMass_empty D t u) J _ hz hr]
  have hZU := hZB.mono_right (Finset.mem_powerset.mp hU)
  simp only [layouts, ← mem_halfWords_iff hZU, Finset.sum_sigma, Finset.sum_filter, true_or,
    and_true, sum_massCounts]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun f => f ∈ halfWords Z U) = halfWords Z U := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he]
  rfl

/-- Without crossing photons only the empty word contributes. -/
private theorem taggedHalf_eq_of_empty [CompleteSpace 𝔅] (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (B : Finset Photon)
    (v : Photon → 𝔅) : taggedHalf T hT ht hu x ∅ B v = halfSeries T t u x ∅ B v := by
  rw [taggedHalf, halfSeries, ite_eq_left rfl]
  have he (c : WordConfig) (hc : c ∈ wordConfigs ∅ B) (h : c.2 ≠ []) :
      evalWord true (lineKernel T hT hu) (vertexKernel T (sideMass D t u) c.1 v) 0 c.2 = 0 := by
    rw [evalWord_eq_line_mul _ _ _ h, zero_add, (mem_wordConfigs.mp hc).2.1,
      openPhotons_endInventory ∅ _ (by simp), lineKernel_empty, zero_mul]
  let z : WordConfig := ⟨∅, []⟩
  have hn (c : WordConfig) (hc : c ∈ wordConfigs ∅ B) (h : c.2 = []) : c = z ∧ B = ∅ := by
    obtain ⟨hU, he, hm⟩ := mem_wordConfigs.mp hc
    simp only [h, photonEnds_nil, massPhotons_nil] at he hm
    have hc' : c.1 = ∅ := by simpa [endInventory] using he.symm
    have hB : B = ∅ := by
      rw [hc', Finset.sdiff_empty] at hm
      exact Finset.val_injective hm.symm
    refine ⟨?_, hB⟩
    rcases c with ⟨U, w⟩
    change U = ∅ at hc'
    change w = [] at h
    subst U
    subst w
    rfl
  by_cases hB : B = ∅
  · subst B
    rw [ite_eq_left rfl, Finset.sum_eq_single z]
    · simp only [z, evalWord_nil]
      rw [photonAverage_empty]
      rfl
    · intro c hc hn'
      rw [he c hc (fun h => hn' (hn c hc h).1), map_zero]
    · exact fun h => False.elim (h (mem_wordConfigs.mpr (by simp [z, endInventory])))
  · rw [ite_eq_right hB]
    exact Finset.sum_eq_zero fun c hc => by rw [he c hc (fun h => hB (hn c hc h).2), map_zero]

/-- **The sum over words with masses is the half.** -/
private theorem taggedHalf_eq_halfSeries [CompleteSpace 𝔅] (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (Z B : Finset Photon)
    (hZB : Disjoint Z B) (v : Photon → 𝔅) :
    taggedHalf T hT ht hu x Z B v = halfSeries T t u x Z B v := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · exact taggedHalf_eq_of_empty T hT ht hu x B v
  · exact taggedHalf_eq_of_nonempty T hT ht hu x Z B hZ hZB v

/-- The numbers of mass insertions behind the photons, for the word with its points. -/
private def markedAllocation (w : List Photon) :
    (Fin w.length → Fin 5) ≃ (Fin (markedWord w none).length → Fin 5) where
  toFun a := a ∘ Fin.cast (by simp [markedWord])
  invFun a := a ∘ Fin.cast (by simp [markedWord])
  left_inv a := by funext i; rfl
  right_inv a := by funext i; rfl

/-- The admissible numbers of mass insertions in a closed word. -/
private theorem markedAllocation_mem_massOrders (w : List Photon) (a : Fin w.length → Fin 5)
    (j : ℕ) :
    markedAllocation w a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0 ↔
      EndsWithoutMass a ∧ (massCounts w a).sum = j := by
  have hlen : (markedWord w none).length = w.length := by simp [markedWord]
  let e := finCongr hlen
  have hsum : ∑ i, ((markedAllocation w a) i).val = ∑ i, (a i).val :=
    e.sum_comp (fun i => (a i).val)
  rw [Reference.massOrders, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, show ∀ i : Fin (markedWord w none).length,
    i.val < (markedWord w none).length from fun i => i.isLt, show ∀ i :
      Fin (markedWord w none).length, ¬ (markedWord w none).length ≤ i.val from fun i =>
        i.isLt.not_ge, ↓reduceIte, Finset.sum_const_zero, and_true, hsum, sum_massCounts]
  refine and_congr ?_ Iff.rfl
  change (∀ i : Fin (markedWord w none).length, i.val + 1 = (markedWord w none).length →
    markedAllocation w a i = 0) ↔ EndsWithoutMass a
  exact ⟨fun h i hi => h (e.symm i) (by simpa [e, hlen] using hi),
    fun h i hi => h (e i) (by simpa [e, hlen] using hi)⟩

/-- An inner position of a closed word lies behind some of its photons, not all. -/
private theorem exists_prefix_of_take_pack (bs : List PhotonBlock) (k : ℕ) (hk : 0 < k)
    (hk' : k < (pack bs).length) (hlast : LastBlockHasNoMass bs) :
    ∃ j, 0 < j ∧ j < bs.length ∧ photonEnds ((pack bs).take k) = ↑((bs.map Prod.fst).take j) := by
  induction bs generalizing k with
  | nil => simp [pack] at hk'
  | cons a bs ih =>
    let l : List WordItem := Sum.inl a.1 :: a.2.map Sum.inr
    have hx : pack (a :: bs) = l ++ pack bs := by simp [l, pack]
    rw [hx, List.length_append] at hk'
    have hlast' : LastBlockHasNoMass bs := by cases bs <;> simp_all [LastBlockHasNoMass]
    by_cases h : k ≤ l.length
    · have hbs : bs ≠ [] := by
        intro hbs
        subst bs
        have ha0 : a.2.length = 0 := by simpa [LastBlockHasNoMass] using hlast
        simp [l, pack, ha0] at hk'
        omega
      refine ⟨1, by decide, by simpa using List.length_pos_iff.mpr hbs, ?_⟩
      rw [hx, List.take_append_of_le_length h]
      have hk0 : k - 1 + 1 = k := by omega
      rw [← hk0]
      simp [l, itemEnds, ← List.map_take, photonEnds_map_inr]
    · obtain ⟨j, hj, hj', hh⟩ := ih (k - l.length) (by omega) (by omega) hlast'
      refine ⟨j + 1, by omega, by simpa using hj', ?_⟩
      rw [hx, List.take_append, List.take_of_length_le (by omega : l.length ≤ k), photonEnds_append,
        hh]
      simp [l, itemEnds, photonEnds_map_inr, Multiset.singleton_add]

/-- The average of one closed word is its integral. -/
private theorem photonAverage_pack_eq_closedWordIntegral (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (U : Finset Photon)
    {w : List Photon} (he : (w : Multiset Photon) = endInventory ∅ U) (hp : HasOpenPrefixes false w)
    (a : Fin w.length → Fin 5) (ha : EndsWithoutMass a) {ms : List MassSupport}
    (hm : ms.length = (massCounts w a).sum) :
    photonAverage 𝔅 ht hu x U
      (evalWord false (lineKernel T hT hu) (vertexKernel T (fun _ => 1) U 0) 0
        (pack (allocateMasses w a ms))) =
      closedWordIntegral T t u U 0 (insertUnits (markedWord w none) (markedAllocation w a)) 0 := by
  let bs := allocateMasses w a ms
  let p := pack bs
  have hp' : p.map toPoint = insertUnits (markedWord w none) (markedAllocation w a) :=
    map_toPoint_pack_allocateMasses a hm
  have he' : photonEnds p = endInventory ∅ U := by
    rw [show p = pack bs from rfl, photonEnds_pack, allocateMasses_fst, he]
  have hs : (photonEnds p).toFinset = U := by rw [he', toFinset_endInventory, Finset.empty_union]
  have hpos : ∀ e < p.length - 1, (openPhotons (photonEnds (p.take (e + 1)))).Nonempty := by
    intro e he
    have hn : e + 1 < (pack bs).length := by change e + 1 < p.length; omega
    obtain ⟨j, hj, hj', hh⟩ := exists_prefix_of_take_pack bs (e + 1) (Nat.succ_pos _)
      hn ((lastBlockHasNoMass_allocateMasses a hm).mpr ha)
    change (openPhotons (photonEnds ((pack bs).take (e + 1)))).Nonempty
    rw [hh]
    change (openPhotons (↑(((allocateMasses w a ms).map Prod.fst).take j))).Nonempty
    rw [allocateMasses_fst]
    have hlen : bs.length = w.length := by
      simpa using congrArg List.length (allocateMasses_fst w a ms)
    rw [hlen] at hj'
    exact hp j hj hj'.le (Or.inr hj')
  rw [photonAverage_eq_integral, closedWordIntegral, ← hp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change densityProduct t u U y • _ = densityProduct t u U y • _
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  change evalAt (insertValues U r 0) (insertValues U y x) (evalWord false _ _ 0 p) = _
  rw [map_evalWord, evalWord_eq_prod_ofFn, wordMatrix]
  have hlen : p.length = (p.map toPoint).length := by simp
  rw [List.ofFn_congr hlen]
  congr 2
  apply congrArg List.ofFn
  funext j
  let j' : Fin p.length := Fin.cast hlen.symm j
  have hk : (p.map toPoint).get j = toPoint (p.get j') := by
    change (p.map toPoint)[j.val] = toPoint p[j.val]
    exact List.getElem_map toPoint
  have hgap : (j.val + 1 < p.length) ↔ j.val < lineCount (p.map toPoint) := by
    simp only [lineCount, List.length_map]
    omega
  have hV : (vertexKernel T (fun _ => 1) U 0 (p.get j')).val (insertValues U r 0)
      (insertValues U y x) =
      match toPoint (p.get j') with
      | .photon i => if h : i ∈ U then T.gamma (r ⟨i, h⟩) else 0
      | .external => 0
      | _ => 1 := by
    generalize p.get j' = a
    cases a with
    | inr s => simp [toPoint, vertexKernel, constKernel]
    | inl i =>
      by_cases hi : i ∈ U <;> simp [toPoint, vertexKernel, hi, gammaKernel, insertValues,
        constKernel]
  simp only [Bool.false_eq_true, false_or, zero_add, Fin.val_cast, hgap, hk, evalAt,
    MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1
  by_cases hj : j.val < lineCount (p.map toPoint)
  · have ho : (openPhotons (photonEnds (p.take (j.val + 1)))).Nonempty :=
      hpos _ (by simpa [lineCount] using hj)
    have hsub : openPhotons (photonEnds (p.take (j.val + 1))) ⊆ U :=
      (openPhotons_subset _).trans ((photonEnds_take_subset p _).trans (by rw [hs]))
    rw [ite_eq_left hj, ite_eq_left hj, lineKernel_apply, ite_eq_left ho, photonsOver_map_toPoint,
      openMomentum]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by simp [hsub hi]
  · simp only [ite_eq_right hj]

/-- The orders in the masses as a sum over the numbers of mass insertions. -/
private theorem sum_massOrders_eq_sum_allocations (T : LineAlgebra D 𝔅) (U M : Finset Photon)
    (w : List Photon) :
    (∑ j ∈ Finset.range 5, Series.pow (sideMass D t u) j M •
      ∑ a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0,
        closedWordIntegral T t u U 0 (insertUnits (markedWord w none) a) 0) =
    ∑ a : Fin w.length → Fin 5,
      if (massCounts w a).sum ≤ M.card ∧ EndsWithoutMass a then
        Series.pow (sideMass D t u) (massCounts w a).sum M •
          closedWordIntegral T t u U 0 (insertUnits (markedWord w none) (markedAllocation w a)) 0
            else 0 := by
  let K := fun a : Fin w.length → Fin 5 =>
    closedWordIntegral T t u U 0 (insertUnits (markedWord w none) (markedAllocation w a)) 0
  have hr (j : ℕ) :
      (∑ a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0,
        closedWordIntegral T t u U 0 (insertUnits (markedWord w none) a) 0) =
      ∑ a : Fin w.length → Fin 5, if EndsWithoutMass a ∧
        (massCounts w a).sum = j then K a else 0 := by
    unfold Reference.massOrders
    rw [Finset.sum_filter, ← (markedAllocation w).sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [K, ← markedAllocation_mem_massOrders w a j, Reference.massOrders, Finset.mem_filter,
      Finset.mem_univ, true_and]
  simp_rw [hr, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let n := (massCounts w a).sum
  by_cases hn : n ≤ M.card ∧ EndsWithoutMass a
  · have hM : M.card ≤ 4 := Finset.card_le_univ _
    have hn' : n < 5 := by omega
    rw [ite_eq_left hn, Finset.sum_eq_single n]
    · simp [n, hn.2, K]
    · intro j _ hj
      simp [n, Ne.symm hj]
    · exact fun hh => False.elim (hh (Finset.mem_range.mpr hn'))
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun j _ => ?_
    split
    · rename_i hj
      rw [← hj.2, pow_eq_zero_of_card_lt _ (sideMass_empty D t u)
        (lt_of_not_ge (fun h => hn ⟨h, hj.1⟩)), zero_smul]
    · rfl

/-- The words without photons give the mass term: only a single mass insertion remains. -/
private theorem sum_massWords_eq [CompleteSpace 𝔅] (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (B : Finset Photon) :
    (∑ w ∈ massedWords ∅ ∅ B with w ≠ [], photonAverage 𝔅 ht hu x ∅
      (evalWord false (lineKernel T hT hu) (vertexKernel T (sideMass D t u) ∅ 0) 0 w)) =
      sideMass D t u B • (1 : 𝔅) := by
  let L := lineKernel T hT hu
  let G := vertexKernel T (sideMass D t u) ∅ (0 : Photon → 𝔅)
  let av := photonAverage 𝔅 ht hu x ∅
  have vanish (w : List WordItem) (hw : w ∈ massedWords ∅ ∅ B) (hne : w ≠ [])
      (h : ∀ a : MassSupport, w ≠ [.inr a]) : av (evalWord false L G 0 w) = 0 := by
    cases w with
    | nil => contradiction
    | cons a w =>
      have he : photonEnds (a :: w) = 0 := by simpa [endInventory] using (mem_massedWords.mp hw).1
      cases a with
      | inl i =>
        have hc := congrArg (Multiset.count i) he
        simp [itemEnds] at hc
      | inr s =>
        have hw' : w ≠ [] := fun h' => h s (by rw [h'])
        have hz : evalWord false L G 0 (Sum.inr s :: w) = 0 :=
          evalWord_eq_zero (L := L) (lineKernel_empty T hT hu) G 0 [Sum.inr s] w (by simp)
            (by simp [itemEnds]) false (Or.inr hw')
        rw [hz, map_zero]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [sideMass_empty, zero_smul]
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨hw, hne⟩ := Finset.mem_filter.mp hw
    exact vanish w hw hne fun a h => by
      have ha := (mem_massedWords.mp hw).2
      rw [h, massPhotons_cons, massPhotons_nil, add_zero, itemMasses] at ha
      exact a.property.ne_empty (Finset.val_injective ha)
  · let a : MassSupport := ⟨B, hB⟩
    rw [Finset.sum_eq_single [Sum.inr a]]
    · rw [evalWord_singleton, photonAverage_empty]
      rfl
    · intro w hw hne
      obtain ⟨hw, hw'⟩ := Finset.mem_filter.mp hw
      exact vanish w hw hw' fun s h => by
        have hs := (mem_massedWords.mp hw).2
        rw [h, massPhotons_cons, massPhotons_nil, add_zero, itemMasses] at hs
        exact hne (h.trans (by rw [show s = a from Subtype.ext (Finset.val_injective hs)]))
    · intro h
      exact False.elim (h (Finset.mem_filter.mpr
        ⟨mem_massedWords.mpr (by simp [a, endInventory, itemEnds, itemMasses]), by simp⟩))

/-- A sum over lists of a given length. -/
private theorem sum_ofFn_congr {C : Type} [AddCommMonoid C] {n k : ℕ}
    (h : n = k) (G : List Photon → C) :
    (∑ f : Fin n → Photon, G (List.ofFn f)) = ∑ f : Fin k → Photon, G (List.ofFn f) := by
  subst k
  rfl

/-- The closed words with photons give the self-energy. -/
private theorem sum_closedWords_eq (T : LineAlgebra D 𝔅) (hT : T.IsRegular) (ht : t ∈ orth Photon)
    (hu : u ∈ unitScales) (x : MomentumSample D) (U B : Finset Photon) (hU : U.Nonempty) :
    (∑ w ∈ massedWords ∅ U (B \ U) with w ≠ [], photonAverage 𝔅 ht hu x U
      (evalWord false (lineKernel T hT hu) (vertexKernel T (sideMass D t u) U 0) 0 w)) =
      ∑ f ∈ irreducibleWords U,
        ∑ j ∈ Finset.range 5, Series.pow (sideMass D t u) j (B \ U) •
          ∑ a ∈ Reference.massOrders (markedWord (List.ofFn f) none)
            (markedWord (List.ofFn f) none).length j 0,
            closedWordIntegral T t u U 0 (insertUnits (markedWord (List.ofFn f) none) a) 0 := by
  let m := sideMass D t u
  let L := lineKernel T hT hu
  let J := fun w => photonAverage 𝔅 ht hu x U (evalWord false L (vertexKernel T m U 0) 0 w)
  have hn (w) (hw : w ∈ massedWords ∅ U (B \ U)) : photonEnds w ≠ 0 := by
    rw [(mem_massedWords.mp hw).1]
    obtain ⟨i, hi⟩ := hU
    intro he
    have h := congrArg (Multiset.count i) he
    simp [count_endInventory, hi] at h
  have hz (w) (hw : w ∈ massedWords ∅ U (B \ U)) (h : ¬HasLayout (HasOpenPrefixes false) false w) :
      J w = 0 := by
    dsimp only [J]
    rw [evalWord_eq_zero_of_not_hasLayout (lineKernel_empty T hT hu) _ _ _ (hn w hw)
      (fun _ => by rw [(mem_massedWords.mp hw).1, openPhotons_endInventory ∅ _ (by simp)]) h,
        map_zero]
  have hr (a) (ha : a ∈ layouts ∅ U (B \ U) false (HasOpenPrefixes false)) (ms)
      (hms : ms ∈ massPartitions (B \ U) (massCounts (List.ofFn a.1) a.2).sum) :
      J (pack (allocateMasses (List.ofFn a.1) a.2 ms)) = massWeight m ms •
        closedWordIntegral T t u U 0 (insertUnits (markedWord (List.ofFn a.1) none)
          (markedAllocation (List.ofFn a.1) a.2)) 0 := by
    have hl := (mem_massPartitions.mp hms).1
    obtain ⟨⟨he, hp⟩, _, hlast | hlast⟩ := mem_layouts.mp ha
    · contradiction
    · dsimp only [J]
      rw [evalWord_vertexKernel_eq_smul, map_smul, massSupports_pack, allocateMasses_flatten a.2 hl,
        photonAverage_pack_eq_closedWordIntegral T hT ht hu x U he hp a.2 hlast hl]
  have hh : (massedWords ∅ U (B \ U)).filter (fun w => w ≠ []) = massedWords ∅ U (B \ U) := by
    apply Finset.filter_true_of_mem
    exact fun w hw h => hn w hw (h ▸ photonEnds_nil)
  let F := fun (w : List Photon) (a : Fin w.length → Fin 5) =>
    closedWordIntegral T t u U 0 (insertUnits (markedWord w none) (markedAllocation w a)) 0
  change (∑ w ∈ (massedWords ∅ U (B \ U)).filter (fun w => w ≠ []), J w) = _
  rw [hh, sum_massedWords_eq_sum_layouts ∅ U (B \ U) false m (sideMass_empty D t u) J F hz hr]
  simp only [layouts, Finset.sum_sigma, Finset.sum_filter, Bool.false_eq_true, false_or]
  let K := fun w : List Photon => if (w : Multiset Photon) = endInventory ∅ U ∧
      HasOpenPrefixes false w then
    ∑ a : Fin w.length → Fin 5, if (massCounts w a).sum ≤ (B \ U).card ∧ EndsWithoutMass a then
      Series.pow m (massCounts w a).sum (B \ U) • F w a else 0
    else 0
  change (∑ f : Fin ((∅ : Finset Photon).card + 2 * U.card) → Photon, K (List.ofFn f)) = _
  have hlen : (∅ : Finset Photon).card + 2 * U.card = 2 * U.card := by simp
  rw [sum_ofFn_congr hlen K]
  simp only [K, ← mem_irreducibleWords_iff hU, ← Finset.sum_filter]
  have he : Finset.univ.filter (fun f => f ∈ irreducibleWords U) = irreducibleWords U := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_filter]
  exact (sum_massOrders_eq_sum_allocations (t := t) (u := u) T U (B \ U) (List.ofFn f)).symm

/-- **The sum over closed words with masses is the subtracted self-energy.** -/
private theorem taggedSelfEnergy_eq [CompleteSpace 𝔅] (T : LineAlgebra D 𝔅) (hT : T.IsRegular)
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (x : MomentumSample D) (B : Finset Photon) :
    taggedSelfEnergy T hT ht hu x B = subtractedSelfEnergy T t u B 0 := by
  rw [taggedSelfEnergy, closedWordConfigs, wordConfigs, Finset.sum_filter, Finset.sum_sigma]
  simp_rw [← Finset.sum_filter]
  rw [subtractedSelfEnergy, properSelfEnergy]
  have hn : irreducibleWords ∅ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f h
    exact Finset.not_nonempty_empty (Finset.mem_filter.mp h).2.1
  rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset B),
    ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset B)]
  simp only [Finset.sdiff_empty, hn, Finset.sum_empty, add_zero]
  rw [sum_massWords_eq T hT ht hu x B]
  congr 1
  exact Finset.sum_congr rfl fun U hU => sum_closedWords_eq T hT ht hu x U B
    (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1)

end Comparison

end WardWords

open WardWords

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [FiniteDimensional ℂ 𝔄]

/-- **The Ward identity for the halves**, next to the projector. -/
theorem GammaRep.hasWardIdentity (hD : Even D) (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0)
    (hs : R.IsOnShellAt j) : R.HasWardIdentity j := by
  intro t ht u hu x Z B hZB i hi v
  have : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  let T := R.dualLines j
  have hT : T.IsRegular := (R.isRegular_lines hD).2 j hj
  have hshell (C : Finset Photon) : taggedSelfEnergy T hT ht hu x C * T.shellProj = 0 := by
    rw [taggedSelfEnergy_eq]
    exact ((hs t ht u hu).1 C).2
  have hZ : Disjoint (Z.erase i) B := hZB.mono_left (Finset.erase_subset _ _)
  have hiB := Finset.disjoint_left.mp hZB hi
  have h := taggedHalf_ward T hT ht hu x (Z.erase i) B hZ i (by simp) hiB v hshell
  rw [Finset.insert_erase hi, taggedHalf_eq_halfSeries T hT ht hu x Z B hZB,
    taggedHalf_eq_halfSeries T hT ht hu x (Z.erase i) B hZ] at h
  exact h

end

end QED.FourLoop.GroupV.SoftLimit
