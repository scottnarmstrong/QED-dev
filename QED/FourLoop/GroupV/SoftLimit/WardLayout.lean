/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.WardWords
public import Mathlib.Data.List.SplitLengths

/-!
# Mass insertions on given positions

The halves and the self-energies are defined with powers of the lines and of the mass series. In the
Ward identity (`WardHalf`) each mass insertion is an item of the word, with its own photons. This
file compares the two descriptions.

* `pow_eq_sum_massPartitions`: the power `j` of the mass series on `M` is a sum over the ordered
  partitions of `M` into `j` nonempty sets.
* `pack`, `unpack`: a word is a list of blocks. Each block is one end of a photon with the mass
  insertions behind it.
* `sum_hasLayout`: a sum over the words with masses is a sum over the lists of photons, the numbers
  of mass insertions behind the photons, and the ordered partitions.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace WardWords

section MassExpansion

/-- The photons of a list of mass insertions. -/
def supportPhotons (ms : List MassSupport) : Multiset Photon := (ms.map fun s => s.val.val).sum

/-- The product of the masses of a list. -/
def massWeight (m : Series) (ms : List MassSupport) : ℂ := (ms.map fun s => m s.val).prod

/-- The lists of `j` mass insertions that use each photon of `M` once. -/
def massPartitions (M : Finset Photon) (j : ℕ) : Finset (List MassSupport) :=
  (listsUpTo j).filter fun ms => ms.length = j ∧ supportPhotons ms = M.val

/-- The conditions on such a list. -/
theorem mem_massPartitions {M : Finset Photon} {j : ℕ} {ms : List MassSupport} :
    ms ∈ massPartitions M j ↔ ms.length = j ∧ supportPhotons ms = M.val := by
  rw [massPartitions, Finset.mem_filter, mem_listsUpTo]
  exact ⟨And.right, fun h => ⟨h.1.le, h⟩⟩

/-- Each mass insertion has at least one photon. -/
private theorem length_le_card_supportPhotons (ms : List MassSupport) :
    ms.length ≤ (supportPhotons ms).card := by
  induction ms with
  | nil => simp [supportPhotons]
  | cons a ms ih =>
    have ha := Finset.card_pos.mpr a.property
    change 0 < a.val.val.card at ha
    change ms.length + 1 ≤ (a.val.val + supportPhotons ms).card
    rw [Multiset.card_add]
    omega

private theorem le_card_of_mem_massPartitions {j : ℕ} {M : Finset Photon} {ms : List MassSupport}
    (h : ms ∈ massPartitions M j) : j ≤ M.card := by
  obtain ⟨hj, hm⟩ := mem_massPartitions.mp h
  rw [← hj]
  exact (length_le_card_supportPhotons ms).trans_eq (congrArg Multiset.card hm)

private theorem cons_mem_massPartitions {M : Finset Photon} {j : ℕ} {a : MassSupport}
    {ms : List MassSupport} :
    a :: ms ∈ massPartitions M (j + 1) ↔ a.val ⊆ M ∧ ms ∈ massPartitions (M \ a.val) j := by
  rw [mem_massPartitions, mem_massPartitions, List.length_cons, Nat.add_right_cancel_iff]
  change (_ ∧ a.val.val + supportPhotons ms = M.val) ↔ _
  constructor
  · rintro ⟨hj, hm⟩
    have h : a.val.val ≤ M.val := hm ▸ Multiset.le_add_right _ _
    exact ⟨Finset.val_le_iff.mp h, hj, by rw [Finset.sdiff_val, ← hm, add_tsub_cancel_left]⟩
  · rintro ⟨ha, hj, hm⟩
    exact ⟨hj, by rw [hm, Finset.sdiff_val, add_tsub_cancel_of_le (Finset.val_le_iff.mpr ha)]⟩

/-- A power of a series without constant term is a sum over ordered partitions. -/
theorem pow_eq_sum_massPartitions (m : Series) (hm : m ∅ = 0) (M : Finset Photon) (j : ℕ) :
    Series.pow m j M = ∑ ms ∈ massPartitions M j, massWeight m ms := by
  induction j generalizing M with
  | zero =>
    by_cases hM : M = ∅
    · subst M
      have h : massPartitions ∅ 0 = {[]} := by
        ext ms; cases ms <;> simp [mem_massPartitions, supportPhotons]
      simp [Series.pow, Series.one, h, massWeight]
    · have h : massPartitions M 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro ms h
        obtain ⟨hl, hs⟩ := mem_massPartitions.mp h
        rw [List.length_eq_zero_iff.mp hl] at hs
        exact hM (Finset.val_injective hs.symm)
      simp [Series.pow, Series.one, hM, h]
  | succ j ih =>
    rw [Series.pow, Series.mul]
    have h₀ : (∑ U ∈ M.powerset with U.Nonempty, m U * Series.pow m j (M \ U)) =
        ∑ U ∈ M.powerset, m U * Series.pow m j (M \ U) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      rcases U.eq_empty_or_nonempty with rfl | h
      · simp [hm]
      · simp [h]
    rw [← h₀]
    let s : Finset MassSupport := Finset.univ.filter fun U => U.val ⊆ M
    have h₁ : (∑ U ∈ M.powerset with U.Nonempty, m U * Series.pow m j (M \ U)) =
        ∑ a ∈ s, m a.val * Series.pow m j (M \ a.val) := by
      symm
      refine Finset.sum_nbij Subtype.val ?_ (fun _ _ _ _ => Subtype.ext) ?_ (fun _ _ => rfl)
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.mem_filter.mp ha).2,
          a.property⟩
      · intro U h
        obtain ⟨hU, hn⟩ := Finset.mem_filter.mp h
        exact ⟨⟨U, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hU⟩, rfl⟩
    rw [h₁]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun a : Σ _ : MassSupport, List MassSupport => a.1 :: a.2) ?_ ?_ ?_
      (fun _ _ => rfl)
    · rintro ⟨a, ms⟩ ha
      obtain ⟨ha, hms⟩ := Finset.mem_sigma.mp ha
      exact cons_mem_massPartitions.mpr ⟨(Finset.mem_filter.mp ha).2, hms⟩
    · rintro ⟨a, ms⟩ _ ⟨b, ns⟩ _ hab
      simpa using hab
    · intro ms h
      cases ms with
      | nil => simp [mem_massPartitions] at h
      | cons a ms =>
        obtain ⟨ha, hms⟩ := cons_mem_massPartitions.mp h
        exact ⟨⟨a, ms⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hms⟩,
          rfl⟩

/-- A power with more factors than photons is zero. -/
theorem pow_eq_zero_of_card_lt (m : Series) (hm : m ∅ = 0) {M : Finset Photon} {j : ℕ}
    (h : M.card < j) : Series.pow m j M = 0 := by
  rw [pow_eq_sum_massPartitions m hm]
  exact Finset.sum_eq_zero fun ms hms => False.elim (h.not_ge (le_card_of_mem_massPartitions hms))

/-- The mass series has no constant term. -/
theorem sideMass_empty (D : ℕ) (t u : Times) : sideMass D t u ∅ = 0 := by
  have hw : irreducibleWords ∅ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact Finset.not_nonempty_empty (Finset.mem_filter.mp hf).2.1
  let p := bareSelfEnergy wickWords D (fun i => t i / u i ^ 2) (fun _ => Side.before) Side.before
  have hp (m : Series) : Series.subst p m ∅ = 0 := by
    simp only [Series.subst, Finset.sum_apply, Series.mul, Finset.powerset_empty,
      Finset.sum_singleton, Finset.sdiff_empty]
    apply Finset.sum_eq_zero
    intro k _
    simp only [p, bareSelfEnergy, hw, Finset.sum_empty, ite_self, zero_mul]
  have h (j : ℕ) : ((fun m => -Series.subst p m)^[j] 0) ∅ = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp [Function.iterate_succ_apply', hp]
  simpa [sideMass, scaledSeries, massShift, Series.massSolution, p] using h 4

end MassExpansion

section Layout

/-- One end of a photon and the mass insertions behind it. -/
abbrev PhotonBlock := Photon × List MassSupport

/-- The word of a list of blocks. -/
def pack (bs : List PhotonBlock) : List WordItem :=
  bs.flatMap fun b => .inl b.1 :: b.2.map Sum.inr

/-- The mass insertions before the first photon, and the blocks of a word. -/
def unpack : List WordItem → List MassSupport × List PhotonBlock
  | [] => ([], [])
  | .inl i :: w => ([], (i, (unpack w).1) :: (unpack w).2)
  | .inr s :: w => (s :: (unpack w).1, (unpack w).2)

private theorem unpack_map_inr_append (ms : List MassSupport) (w : List WordItem) :
    unpack (ms.map Sum.inr ++ w) = (ms ++ (unpack w).1, (unpack w).2) := by
  induction ms with
  | nil => rfl
  | cons a ms ih => simp [unpack, ih]

/-- A word is determined by its leading mass insertions and its blocks. -/
theorem pack_unpack (w : List WordItem) :
    (unpack w).1.map Sum.inr ++ pack (unpack w).2 = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl i => change Sum.inl i :: ((unpack w).1.map Sum.inr ++ pack (unpack w).2) = _
               rw [ih]
    | inr q => change Sum.inr q :: ((unpack w).1.map Sum.inr ++ pack (unpack w).2) = _
               rw [ih]

private theorem unpack_pack (bs : List PhotonBlock) : unpack (pack bs) = ([], bs) := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    change unpack (Sum.inl a.1 :: (a.2.map Sum.inr ++ pack bs)) = _
    simp only [unpack, unpack_map_inr_append, ih, List.append_nil]

/-- The mass insertions of a word. -/
def massSupports (w : List WordItem) : List MassSupport :=
  w.filterMap (Sum.elim (fun _ => none) some)

private theorem massPhotons_eq_supportPhotons (w : List WordItem) :
    massPhotons w = supportPhotons (massSupports w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl i => exact Eq.trans (zero_add (massPhotons w)) ih
    | inr q => change q.val.val + massPhotons w = q.val.val + supportPhotons (massSupports w)
               rw [ih]

/-- Mass insertions have no photon ends. -/
theorem photonEnds_map_inr (ms : List MassSupport) : photonEnds (ms.map Sum.inr) = 0 := by
  induction ms <;> simp [*, itemEnds]

/-- The photons of a list of blocks. -/
theorem photonEnds_pack (bs : List PhotonBlock) : photonEnds (pack bs) = ↑(bs.map Prod.fst) := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    change photonEnds (Sum.inl a.1 :: (a.2.map Sum.inr ++ pack bs)) = _
    simp [itemEnds, photonEnds_map_inr, ih, Multiset.singleton_add]

/-- The mass insertions of a list of blocks. -/
theorem massSupports_pack (bs : List PhotonBlock) :
    massSupports (pack bs) = (bs.map Prod.snd).flatten := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    have hs (ms : List MassSupport) : massSupports (ms.map Sum.inr) = ms := by
      induction ms <;> simp [massSupports, *]
    change massSupports (a.2.map Sum.inr ++ pack bs) = _
    have happ (p w : List WordItem) : massSupports (p ++ w) = massSupports p ++ massSupports w :=
      List.filterMap_append
    rw [happ, hs, ih]
    rfl

/-- The word of two lists of blocks. -/
theorem pack_append (a b : List PhotonBlock) : pack (a ++ b) = pack a ++ pack b := by
  simp [pack]

/-- The numbers of mass insertions behind the photons, as a list. -/
def massCounts (w : List Photon) (a : Fin w.length → Fin 5) : List ℕ :=
  List.ofFn fun i => (a i).val

/-- The number of all mass insertions. -/
theorem sum_massCounts (w : List Photon) (a : Fin w.length → Fin 5) :
    (massCounts w a).sum = ∑ i, (a i).val := List.sum_ofFn

/-- The blocks with the photons `w` and the mass insertions `ms`, of which `a i` stand behind the
photon `i`. -/
def allocateMasses (w : List Photon) (a : Fin w.length → Fin 5) (ms : List MassSupport) :
    List PhotonBlock := w.zip ((massCounts w a).splitLengths ms)

/-- The photons of these blocks. -/
theorem allocateMasses_fst (w : List Photon) (a : Fin w.length → Fin 5) (ms : List MassSupport) :
    (allocateMasses w a ms).map Prod.fst = w := by
  unfold allocateMasses
  exact List.map_fst_zip (by simp [massCounts])

private theorem allocateMasses_snd (w : List Photon) (a : Fin w.length → Fin 5)
    (ms : List MassSupport) :
    (allocateMasses w a ms).map Prod.snd = (massCounts w a).splitLengths ms := by
  unfold allocateMasses
  exact List.map_snd_zip (by simp [massCounts])

/-- The numbers of mass insertions in these blocks. -/
theorem allocateMasses_lengths {w : List Photon} (a : Fin w.length → Fin 5) {ms : List MassSupport}
    (h : ms.length = (massCounts w a).sum) :
    ((allocateMasses w a ms).map Prod.snd).map List.length = massCounts w a := by
  rw [allocateMasses_snd, List.map_splitLengths_length _ _ h.ge]

/-- The mass insertions of these blocks. -/
theorem allocateMasses_flatten {w : List Photon} (a : Fin w.length → Fin 5) {ms : List MassSupport}
    (h : ms.length = (massCounts w a).sum) :
    ((allocateMasses w a ms).map Prod.snd).flatten = ms := by
  rw [allocateMasses_snd, List.flatten_splitLengths _ _ h.le]

private theorem length_flatten_eq {E : Type} (bs : List (List E)) :
    bs.flatten.length = (bs.map List.length).sum := by
  induction bs <;> simp [*]

private theorem splitLengths_flatten {E : Type} (bs : List (List E)) :
    (bs.map List.length).splitLengths bs.flatten = bs := by
  induction bs <;> simp [List.splitLengths_cons, *]

private theorem allocateMasses_flatten_snd (bs : List PhotonBlock)
    (a : Fin (bs.map Prod.fst).length → Fin 5)
    (h : massCounts (bs.map Prod.fst) a = (bs.map Prod.snd).map List.length) :
    allocateMasses (bs.map Prod.fst) a (bs.map Prod.snd).flatten = bs := by
  rw [allocateMasses, h, splitLengths_flatten]
  clear h a
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    cases a
    simp [ih]

private theorem blockLength_lt_five (bs : List PhotonBlock) {M : Finset Photon}
    (h : massPhotons (pack bs) = M.val) (i : Fin (bs.map Prod.fst).length) :
    (((bs.map Prod.snd).map List.length)[i.val]'(by simpa using i.isLt)) < 5 := by
  have hm : supportPhotons (bs.map Prod.snd).flatten = M.val := by
    rw [← massSupports_pack, ← massPhotons_eq_supportPhotons, h]
  have h₁ : ((bs.map Prod.snd).flatten).length ≤ M.card := by
    exact (length_le_card_supportPhotons _).trans_eq (congrArg Multiset.card hm)
  rw [length_flatten_eq] at h₁
  have hg : i.val < ((bs.map Prod.snd).map List.length).length := by simpa using i.isLt
  have h₂ := List.le_sum_of_mem (List.getElem_mem hg)
  have h₃ : M.card ≤ 4 := Finset.card_le_univ _
  omega

private theorem exists_massCounts_eq (bs : List PhotonBlock) {M : Finset Photon}
    (hm : massPhotons (pack bs) = M.val) :
    ∃ a : Fin (bs.map Prod.fst).length → Fin 5,
      massCounts (bs.map Prod.fst) a = (bs.map Prod.snd).map List.length := by
  let a : Fin (bs.map Prod.fst).length → Fin 5 :=
    fun i => ⟨((bs.map Prod.snd).map List.length)[i.val]'(by simpa using i.isLt),
      blockLength_lt_five bs hm i⟩
  refine ⟨a, ?_⟩
  apply List.ext_getElem
  · simp [massCounts]
  · simp [massCounts, a]

/-- There is no mass insertion behind the last photon. -/
def EndsWithoutMass {w : List Photon} (a : Fin w.length → Fin 5) : Prop :=
  ∀ i : Fin w.length, i.val + 1 = w.length → a i = 0

private theorem endsWithoutMass_iff {w : List Photon} (a : Fin w.length → Fin 5) :
    EndsWithoutMass a ↔ ((massCounts w a).getLast?).getD 0 = 0 := by
  by_cases hn : w.length = 0
  · have hw : w = [] := List.length_eq_zero_iff.mp hn
    subst w
    exact ⟨fun _ => rfl, fun _ i => Fin.elim0 i⟩
  · let j : Fin w.length := ⟨w.length - 1, by omega⟩
    have hj : j.val + 1 = w.length := by dsimp [j]; omega
    have hl : ((massCounts w a).getLast?).getD 0 = (a j).val := by
      rw [List.getLast?_eq_getElem?]
      simp [massCounts, j, show w.length - 1 < w.length by omega]
    rw [hl]
    exact ⟨fun h => congrArg Fin.val (h j hj), fun h i hi => Fin.ext
      (by rwa [show i = j by exact Fin.ext (by omega)])⟩

/-- The last block has no mass insertion. -/
def LastBlockHasNoMass (bs : List PhotonBlock) : Prop :=
  ((((bs.map Prod.snd).map List.length).getLast?).getD 0) = 0

/-- The two conditions on the last photon agree. -/
theorem lastBlockHasNoMass_allocateMasses {w : List Photon} (a : Fin w.length → Fin 5)
    {ms : List MassSupport} (h : ms.length = (massCounts w a).sum) :
    LastBlockHasNoMass (allocateMasses w a ms) ↔ EndsWithoutMass a := by
  rw [LastBlockHasNoMass, allocateMasses_lengths a h, endsWithoutMass_iff]

/-- The word begins with a photon, its photons satisfy `P`, and without a last line there is no mass
insertion at the end. -/
def HasLayout (P : List Photon → Prop) (tail : Bool) (w : List WordItem) : Prop :=
  (unpack w).1 = [] ∧ P ((unpack w).2.map Prod.fst) ∧
    (tail = true ∨ LastBlockHasNoMass (unpack w).2)

/-- A list of `n` photons with the numbers of mass insertions behind them. -/
abbrev LayoutIndex (n : ℕ) := Σ f : Fin n → Photon, (Fin (List.ofFn f).length → Fin 5)

/-- The lists of photons with the property `P`, and the numbers of mass insertions behind them. -/
def layouts (Z U M : Finset Photon) (tail : Bool) (P : List Photon → Prop) :
    Finset (LayoutIndex (Z.card + 2 * U.card)) :=
  (Finset.univ.filter fun f => ((List.ofFn f : List Photon) : Multiset Photon) = endInventory Z U ∧
    P (List.ofFn f)).sigma fun f =>
      Finset.univ.filter fun a => (massCounts (List.ofFn f) a).sum ≤ M.card ∧
        (tail = true ∨ EndsWithoutMass a)

/-- The conditions on such a list. -/
theorem mem_layouts {Z U M : Finset Photon} {tail : Bool} {P : List Photon → Prop}
    {x : LayoutIndex (Z.card + 2 * U.card)} :
    x ∈ layouts Z U M tail P ↔
      (((List.ofFn x.1 : List Photon) : Multiset Photon) = endInventory Z U ∧ P (List.ofFn x.1)) ∧
      (massCounts (List.ofFn x.1) x.2).sum ≤ M.card ∧ (tail = true ∨ EndsWithoutMass x.2) := by
  simp [layouts]

/-- **The words with a layout**: each is given once by its photons, the numbers of mass insertions
and the list of these insertions. -/
theorem sum_hasLayout {A : Type} [AddCommMonoid A] (Z U M : Finset Photon) (tail : Bool)
    (P : List Photon → Prop) (F : List WordItem → A) :
    (∑ w ∈ massedWords Z U M with HasLayout P tail w, F w) =
    ∑ a ∈ layouts Z U M tail P,
      ∑ ms ∈ massPartitions M (massCounts (List.ofFn a.1) a.2).sum,
        F (pack (allocateMasses (List.ofFn a.1) a.2 ms)) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun a _ => pack (allocateMasses (List.ofFn a.1.1) a.1.2 a.2)) ?_ ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨a, ms⟩ ha
    obtain ⟨ha, hms⟩ := Finset.mem_sigma.mp ha
    obtain ⟨⟨he, hP⟩, _, hlast⟩ := mem_layouts.mp ha
    obtain ⟨hml, hmb⟩ := mem_massPartitions.mp hms
    apply Finset.mem_filter.mpr
    refine ⟨mem_massedWords.mpr ?_, ?_⟩
    · rw [photonEnds_pack, allocateMasses_fst, massPhotons_eq_supportPhotons, massSupports_pack,
        allocateMasses_flatten a.2 hml]
      exact ⟨he, hmb⟩
    · rw [HasLayout, unpack_pack]
      exact ⟨rfl, by rwa [allocateMasses_fst],
        hlast.imp_right (lastBlockHasNoMass_allocateMasses a.2 hml).mpr⟩
  · rintro ⟨⟨f, a⟩, ms⟩ h₁ ⟨⟨g, b⟩, ns⟩ h₂ hab
    obtain ⟨_, hms⟩ := Finset.mem_sigma.mp h₁
    obtain ⟨hb, hns⟩ := Finset.mem_sigma.mp h₂
    have hm := (mem_massPartitions.mp hms).1
    have hn := (mem_massPartitions.mp hns).1
    have h : allocateMasses (List.ofFn f) a ms = allocateMasses (List.ofFn g) b ns := by
      simpa only [unpack_pack] using congrArg (fun w => (unpack w).2) hab
    have hag : f = g :=
        List.ofFn_injective
          (by simpa only [allocateMasses_fst] using congrArg (List.map Prod.fst) h)
    subst g
    have hbn : a = b := by
      have hh := congrArg (fun bs => (bs.map Prod.snd).map List.length) h
      rw [allocateMasses_lengths a hm, allocateMasses_lengths b hn] at hh
      funext i
      exact Fin.ext (congrFun (List.ofFn_injective hh) i)
    have hmn : ms = ns := by
      have hh := congrArg (fun bs => (bs.map Prod.snd).flatten) h
      rwa [allocateMasses_flatten a hm, allocateMasses_flatten b hn] at hh
    subst b
    subst ns
    rfl
  · intro w hw
    obtain ⟨hw, hlead, hp, hlast⟩ := Finset.mem_filter.mp hw
    let bs := (unpack w).2
    have hw' : pack bs = w := by
      simpa only [hlead, List.map_nil, List.nil_append] using pack_unpack w
    have he := (mem_massedWords.mp hw).1
    have hm := (mem_massedWords.mp hw).2
    rw [← hw', photonEnds_pack] at he
    have hlen : (bs.map Prod.fst).length = Z.card + 2 * U.card := by
      have h := congrArg Multiset.card he
      simpa [endInventory, two_mul, add_assoc] using h
    let f : Fin (Z.card + 2 * U.card) → Photon := (bs.map Prod.fst).get ∘ Fin.cast hlen.symm
    have hf : List.ofFn f = bs.map Prod.fst := by
      rw [List.ofFn_congr hlen.symm]
      simp [f, Function.comp_def]
    have hm' : massPhotons (pack bs) = M.val := hw' ▸ hm
    have select : ∃ a : Fin (List.ofFn f).length → Fin 5,
        massCounts (List.ofFn f) a = (bs.map Prod.snd).map List.length :=
          hf ▸ exists_massCounts_eq bs hm'
    obtain ⟨a, ha⟩ := select
    let ms := (bs.map Prod.snd).flatten
    have hml : ms.length = (massCounts (List.ofFn f) a).sum := by rw [ha, ← length_flatten_eq]
    have hmb : supportPhotons ms = M.val := by
      dsimp only [ms]
      rw [← massSupports_pack, ← massPhotons_eq_supportPhotons, hm']
    have hms := mem_massPartitions.mpr ⟨hml, hmb⟩
    refine ⟨⟨⟨f, a⟩, ms⟩, Finset.mem_sigma.mpr ⟨?_, hms⟩, ?_⟩
    · refine mem_layouts.mpr ⟨⟨by rwa [hf], by rwa [hf]⟩, le_card_of_mem_massPartitions hms,
        hlast.imp_right ?_⟩
      intro hh
      rw [endsWithoutMass_iff, ha]
      exact hh
    · rw [← hw']
      congr 1
      change allocateMasses (List.ofFn f) a ms = bs
      have hround (w : List Photon) (a : Fin w.length → Fin 5) (hw : w = bs.map Prod.fst)
          (ha : massCounts w a = (bs.map Prod.snd).map List.length) :
            allocateMasses w a ms = bs := by
        subst w
        exact allocateMasses_flatten_snd bs a ha
      exact hround _ a hf ha

end Layout

end WardWords

end

end QED.FourLoop.GroupV.SoftLimit
