/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.EntryJets
public import QED.FourLoop.GroupV.Link.SelfEnergyRouting

/-!
# The lines and vertices of a self-energy graph in the order of its word
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.OrderNine.Campaign.Source
open QED.ChainProof.SetCLink (RepC ctParamsLevel)
open QED.ChainProof.SetEEnum (seKTree seTree isOpenLineOnly_of_seLine)
open QED.ChainProof.SetEFixed (VertexFun gammaVertex)
open QED.ChainPilot.KS (Physical)
open QED.OpenCatalogue.Routing (Soft single_tree)
open QED.ThreeLoopD.SetDTrace (sdRestSpinSum)
open QED.TwoLoop.PauliZero (restMomentum)
open scoped QED.TwoLoop.Enumeration Classical
open QED QED.WickModel QED.OrderNine
open QED.TwoLoop QED.TwoLoop.Routing QED.TwoLoop.Relabel
open QED.ChainProof.SetANest
open QED.OpenCatalogue.Routing (tube telescope)
open QED.ThreeLoopD.SetDTrace (sdRestSpinSum sdTraceMetricSign)
open QED.ThreeLoopE.SetETrace (SeSpinMatrix)
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.ChainProof.SetECtLine (lineProd sum_lineProd vMat vertexFactor_eq_vMat)
open QED.ChainProof.SetECtNumLink (vtxM vMat_eq_vtxM)
open QED.OpenCatalogue.Routing.Levels (localParams level)
open QED.TwoLoop.Insertion (photonScalar photonPropagator_eq_metric_mul)
open QED.TwoLoop.VPHalfAtAssembly (photonScalar_neg)
open QED.TwoLoop.LoopBound (apply_inr_head photonKey_lt_head)
open QED.Algebra.DiracTrace (dotV slashV)
open QED.ThreeLoopE.SetETrace (SeCtDual)

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-! ## Comparison with the decorated word -/

/-- The canonical tags of a key form an initial segment. -/
private theorem key_tags {u : PlacedWord} (hm : u ∈ representatives false u.photonCount) :
    u.photons = firstPhotons u.photonCount := by
  have hs := congrArg List.toFinset (Finset.mem_filter.mp hm).2.2
  have he : u.w.eraseDups.toFinset = u.photons := by
    ext i
    simp [PlacedWord.photons, List.mem_eraseDups]
  rw [he, Finset.sort_toFinset] at hs
  exact hs

/-- The numbering of the photons of a word with photons `0, …, n - 1`. -/
def keyNumber (u : PlacedWord) (ht : u.photons = firstPhotons u.photonCount) (hL :
    u.photonCount ≤ 4) :
    ↥u.photons ≃ Fin u.photonCount where
  toFun i := ⟨i.val.val, by
    have hi : i.val ∈ firstPhotons u.photonCount := ht ▸ i.property
    exact (Finset.mem_filter.mp hi).2⟩
  invFun j := ⟨⟨j.val, j.isLt.trans_le hL⟩,
    ht.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩
  left_inv i := Subtype.ext (Fin.ext rfl)
  right_inv j := Fin.ext rfl

/-- Each photon at a vertex of the expanded word is a photon of the word. -/
theorem node_tag_mem {u : PlacedWord} {r : Contacts} (hp : u.p = none) {j : ℕ} {i : Photon}
    (hi : (readNode u r j).2 = some i) : i ∈ u.photons := by
  unfold readNode at hi
  cases hj : (nodes u r)[j]? with
  | none => simp [hj] at hi
  | some a =>
    have ha := List.mem_of_getElem? (l := nodes u r) hj
    change a ∈ (u.sites.zip r).flatMap expandBlock at ha
    obtain ⟨site, hm, hs⟩ := List.mem_flatMap.mp ha
    have he : a.2 = some i := by simpa only [hj, Option.getD_some] using hi
    rcases List.mem_cons.mp hs with rfl | hcontact
    · change site.1 = some i at he
      have hx : site.1 ∈ u.sites := (List.of_mem_zip hm).1
      rw [he] at hx
      apply List.mem_toFinset.mpr
      simpa [PlacedWord.sites, hp, markedWord] using hx
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hcontact
      cases he

/-- A real momentum as a complex one. -/
abbrev cmom (p : Momentum) : Reference.ComplexMomentum := fun μ => (p μ : ℂ)

/-- The momentum of a photon in the word is minus its integration variable. -/
theorem realMom_tag (u : PlacedWord) (ht : u.photons = firstPhotons u.photonCount) (hL :
    u.photonCount ≤ 4)
    (y : Fin u.photonCount → Momentum) (i : ↥u.photons) :
    unrotatedMomenta u.photonCount y i.val = cmom (-y (keyNumber u ht hL i)) := by
  funext μ
  have h : i.val.val < u.photonCount := (keyNumber u ht hL i).isLt
  simp only [unrotatedMomenta, dite_eq_left h, cmom, Pi.neg_apply, Complex.ofReal_neg]
  rfl

/-- The first dual component is the ordinary propagator including its phase. -/
private theorem eFactor_fst (P : Params) (ε : ℝ) (p : Momentum) (c : ℂ) (b : Fin 3) :
    (electronFactor P ε (cmom p) c b).fst =
      (1 / Complex.I) • OneLoop.electronPropagator P.m ε p := by
  have hdot : dotV (cmom p) (cmom p) = (Minkowski.dot p p : ℂ) := by
    simp only [cmom, dotV, Minkowski.dot, Complex.ofReal_sum, Complex.ofReal_mul]
  have hslash : slashV (cmom p) = Dirac.slash p := by
    simp only [cmom, slashV, Dirac.slash, Minkowski.lower, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [electronFactor, hdot, hslash, OneLoop.electronPropagator, Complex.ofReal_add,
      Complex.ofReal_pow]
  rfl

/-- The two forms of the regulated photon propagator agree, with the momentum reversed. -/
theorem photonScalar_cast (P : Params) (ε : ℝ) (p : Momentum) :
    photonScalar P.mγ P.Λ ε p = photonDifference P ε (cmom (-p)) := by
  have hdot (q : Momentum) : dotV (cmom q) (cmom q) = (Minkowski.dot q q : ℂ) := by
    simp only [cmom, dotV, Minkowski.dot, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← photonScalar_neg]
  simp only [photonDifference, photonScalar, hdot, Complex.ofReal_add, Complex.ofReal_pow]

section WordMatch

variable {m : ℕ} {κ : Fin (m+1) → Wick.VertexKind} {C : Contraction 1 0 κ}

/-- A self-energy graph and a word with counterterms that describes it: at each position of the
open line they have the same order and the same photon. -/
structure SelfMatch (B : SelfBackbone C) (hk : ∀ t, κ t ≠ .photonCt)
    (g : Graded.Grading κ) (u : PlacedWord) (r : Contacts) where
  tags : u.photons = firstPhotons u.photonCount
  bound : u.photonCount ≤ 4
  unmarked : u.p = none
  decoration : r.length = u.sites.length
  last_empty : ∀ t, r.getLast? = some t → t.2 = []
  length : (nodes u r).length = m+1
  phot : ↥u.photons ≃ PhotonLine C
  costs (j : Fin (m+1)) : OpenCatalogue.cost g (B.vertex j).val = (readNode u r j).1
  ends (t : ↥u.photons) (j : Fin (m+1)) :
    (readNode u r j).2 = some t.val ↔ j = B.start hk (phot t) ∨ j = B.stop hk (phot t)
  openAt (t : ↥u.photons) (j : Fin (m+1)) :
    (((nodes u r).take (j.val+1)).map Prod.snd).count (some t.val) = 1 ↔
      min (B.start hk (phot t)) (B.stop hk (phot t)) ≤ j ∧
        j < max (B.start hk (phot t)) (B.stop hk (phot t))

/-- The place of a vertex in the list of vertices is its position on the electron line. -/
theorem order_idx (B : SelfBackbone C) (hk : ∀ t, κ t ≠ .photonCt) {l : List (Fin (m+1))}
    (hn : l.Nodup) (hl : l = List.ofFn (fun j => (B.vertex j).val)) (t : Fin (m+1)) :
    l.idxOf t = (B.index hk t).val := by
  subst l
  let j := B.index hk t
  have h : j.val < (List.ofFn (fun a => (B.vertex a).val)).length := by
    simpa only [List.length_ofFn] using j.isLt
  have he := hn.idxOf_getElem j.val h
  rw [List.getElem_ofFn] at he
  have ht : (B.vertex j).val = t := (B.orderEquiv hk).apply_symm_apply t
  change (List.ofFn (fun a => (B.vertex a).val)).idxOf (B.vertex j).val = j.val at he
  rwa [ht] at he

/-- If a graph has the photon lines of a word with counterterms, the word describes the graph
position by position. -/
theorem match_of_wired (B : SelfBackbone C) (hk : ∀ t, κ t ≠ .photonCt)
    {g : Graded.Grading κ} {u : PlacedWord} {r : Contacts} {n : ℕ}
    (hr : IsOrderFor .self n) (hm : IsEntry .self n u r) (hf : u.IsFor .self)
    (ho : (⟨m+1, κ, C, g⟩ : CatalogueEntry 0).lineOrder = List.ofFn (fun j => (B.vertex j).val))
    (hw : HasWiring (⟨m+1, κ, C, g⟩ : CatalogueEntry 0) u r) :
    Nonempty (SelfMatch B hk g u r) := by
  obtain ⟨hperm, hl, hc, ρ, hρ⟩ := hw
  have hN : (nodes u r).length = m+1 := hl.symm
  have hn : n ≤ 3 := hr.2
  have hm' := hm.2.1
  obtain ⟨hdec, hlast⟩ := decs_shape hm.2.2.2
  have hnone : u.p = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hf.2.2)
  refine ⟨⟨key_tags hm.2.2.1, by omega, hnone, hdec, hlast, hN, ρ, ?_, ?_, ?_⟩⟩
  · intro j
    have hh := congrArg (fun xs : List ℕ => xs[j.val]?) hc
    rw [ho] at hh
    simp only [List.getElem?_map, List.getElem?_ofFn, j.isLt, dite_true, Option.map_some] at hh
    cases he : (nodes u r)[j.val]? with
    | none =>
      have hj : j.val < (nodes u r).length := hN.symm ▸ j.isLt
      simp [List.getElem?_eq_getElem hj] at he
    | some a =>
      rw [he, Option.map_some] at hh
      simpa only [readNode, he, Option.getD_some] using Option.some.inj hh
  · intro t j
    have hh := (hρ t).1 j j.isLt
    have hi := order_idx B hk (hperm.nodup_iff.mpr (List.nodup_finRange _)) ho
    rw [hi, hi] at hh
    simpa only [readNode, SelfBackbone.start, SelfBackbone.stop, Fin.val_inj] using hh
  · intro t j
    have hh := (hρ t).2 j j.isLt
    have hi := order_idx B hk (hperm.nodup_iff.mpr (List.nodup_finRange _)) ho
    rw [hi, hi] at hh
    simpa only [SelfBackbone.start, SelfBackbone.stop, Fin.le_def, Fin.lt_def,
      Fin.val_min, Fin.val_max] using hh

variable {B : SelfBackbone C} {hk : ∀ t, κ t ≠ .photonCt} {g : Graded.Grading κ}

variable {u : PlacedWord} {r : Contacts} (X : SelfMatch B hk g u r)

/-- The numbering of the photons of the word. -/
def SelfMatch.number : ↥u.photons ≃ Fin u.photonCount := keyNumber u X.tags X.bound

/-- The photon lines of the graph in this numbering. -/
def SelfMatch.lines : Fin u.photonCount ≃ PhotonLine C := X.number.symm.trans X.phot

/-- The momentum after the vertex `j` of the graph. -/
private def SelfMatch.nodeMom (u : PlacedWord) (r : Contacts) (b : ℝ) (y : Fin u.photonCount →
    Momentum) (j : ℕ) : Reference.ComplexMomentum :=
  Pi.single (0 : Fin 4) (b : ℂ) -
    ∑ t : ↥u.photons, if (((nodes u r).take (j+1)).map Prod.snd).count (some t.val) = 1
      then unrotatedMomenta u.photonCount y t.val else 0

/-- The cut indicator uses exactly the tags occurring once in the prefix. -/
private theorem SelfMatch.cut_row (j : Fin m) (t : ↥u.photons) :
    B.row hk X.lines (.inl (B.edge j)) (X.number t) =
      if (((nodes u r).take (j.val+1)).map Prod.snd).count (some t.val) = 1 then 1 else 0 := by
  have hp : X.lines (X.number t) = X.phot t := by simp [SelfMatch.lines]
  simp only [SelfBackbone.row, B.edge.symm_apply_apply, hp, tube, ← X.openAt t j.castSucc,
    Fin.val_castSucc]

/-- The real momentum along each gap is the bridge's complex momentum after casting. -/
private theorem SelfMatch.gap_momentum (b : ℝ) (y : Fin u.photonCount → Momentum) (j : Fin m) :
    cmom (B.route hk X.lines (restMomentum b) y (.inl (B.edge j))) =
      SelfMatch.nodeMom u r b y j.val := by
  have hrest : Pi.single (0 : Fin 4) (b : ℂ) = cmom (restMomentum b) := by
    funext μ
    fin_cases μ <;> simp [restMomentum, cmom]
  rw [SelfBackbone.route, SelfBackbone.shift, one_smul]
  rw [← X.number.sum_comp (fun k => B.row hk X.lines (.inl (B.edge j)) k • y k)]
  unfold SelfMatch.nodeMom
  rw [hrest, sub_eq_add_neg]
  funext μ
  simp only [cmom, Pi.add_apply, Complex.ofReal_add, Finset.sum_apply, Complex.ofReal_sum,
    Pi.neg_apply]
  apply congrArg ((restMomentum b μ : ℂ) + ·)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [X.cut_row, realMom_tag u X.tags X.bound]
  change (↑(((if _ then (1 : ℤ) else 0) • y (X.number t)) μ) : ℂ) = _
  split_ifs <;> simp [cmom, SelfMatch.number]

include X in
/-- Every gap in a site's block has the same momentum as the gap of the compressed word. -/
private theorem SelfMatch.block_momentum (b : ℝ) (y : Fin u.photonCount → Momentum)
    (i : Fin (u.sites.zip r).length) (k : Fin (expandBlock (u.sites.zip r)[i]).length) :
    SelfMatch.nodeMom u r b y (blockStart expandBlock (u.sites.zip r) i + k.val) =
      lineMomentum u b (unrotatedMomenta u.photonCount y) i.val := by
  unfold SelfMatch.nodeMom lineMomentum
  simp only [count_at_block u r X.decoration]

/-- A read label identifies the line at a photon slot of the corresponding vertex. -/
private theorem SelfMatch.tag_at_slot (j : Fin (m+1)) (a : Wick.PhotonSlot κ)
    (ha : a.1 = (B.vertex j).val) :
    (readNode u r j).2 = some (X.number.symm (photonTag X.lines a)).val := by
  let k := photonTag X.lines a
  let t := X.number.symm k
  have h := (photon_coverage X.lines a).choose_spec
  change a = (X.lines k).val ∨ a = (X.lines k).head at h
  apply (X.ends t j).mpr
  rcases h with h | h
  · apply Or.inl
    have he := (B.index_vertex hk j).symm
    rw [← ha, h] at he
    exact he
  · apply Or.inr
    have he := (B.index_vertex hk j).symm
    rw [← ha, h] at he
    exact he

include X in
/-- An unlabelled node cannot have a photon slot and is a fermion contact. -/
private theorem SelfMatch.kind_of_contact (j : Fin (m+1)) (h : (readNode u r j).2 = none) :
    κ (B.vertex j).val = .fermionCt := by
  have hno : ¬ 0 < (κ (B.vertex j).val).photonSlots := by
    intro hp
    have H := X.tag_at_slot j ⟨(B.vertex j).val, ⟨0, hp⟩⟩ rfl
    rw [h] at H
    cases H
  have hn := hk (B.vertex j).val
  cases hk' : κ (B.vertex j).val <;> simp_all [Wick.VertexKind.photonSlots]

include X in
/-- A labelled node carries a gauge or charge-counterterm vertex. -/
private theorem SelfMatch.kind_of_label {j : Fin (m+1)} {t : Photon}
    (h : (readNode u r j).2 = some t) :
    κ (B.vertex j).val = .gauge ∨ κ (B.vertex j).val = .gaugeCt := by
  let a : ↥u.photons := ⟨t, node_tag_mem X.unmarked h⟩
  have hslot : ∃ b : Wick.PhotonSlot κ, b.1 = (B.vertex j).val := by
    rcases (X.ends a j).mp h with h | h
    · refine ⟨(X.phot a).val, ?_⟩
      rw [h]
      exact ((B.orderEquiv hk).apply_symm_apply (X.phot a).val.1).symm
    · refine ⟨(X.phot a).head, ?_⟩
      rw [h]
      exact ((B.orderEquiv hk).apply_symm_apply (X.phot a).head.1).symm
  obtain ⟨b, hb⟩ := hslot
  have hp : 0 < (κ (B.vertex j).val).photonSlots := by
    rw [← hb]
    exact Nat.zero_lt_of_lt b.2.isLt
  have hn := hk (B.vertex j).val
  cases hk' : κ (B.vertex j).val <;> simp_all [Wick.VertexKind.photonSlots]

end WordMatch

section SpinMatch

variable {m : ℕ} {κ : Fin (m+1) → Wick.VertexKind} {C : Contraction 1 0 κ}

variable {B : SelfBackbone C} {hk : ∀ t, κ t ≠ .photonCt} {g : Graded.Grading κ}

variable {u : PlacedWord} {r : Contacts}

variable (X : SelfMatch B hk g u r)

/-- The matrix of the vertex `j` of the graph. -/
def SelfMatch.G (P : Params) (D : Ct) (b ε : ℝ) (y : Fin u.photonCount → Momentum)
    (σ : Fin u.photonCount → Fin 4) (j : Fin (m+1)) : SeSpinMatrix :=
  vMat (localParams {P with ε := ε} (flavors P) D g (B.vertex j).val) κ
    (fun a => σ (photonTag X.lines a))
    (psiMomentum₂ C ![restMomentum b] (B.route hk X.lines (restMomentum b) y))
    (B.vertex j).val

/-- The matrix of the line `j` of the graph. -/
def SelfMatch.E (P : Params) (b ε : ℝ) (y : Fin u.photonCount → Momentum)
    (j : Fin m) : SeSpinMatrix :=
  (1 / Complex.I) • OneLoop.electronPropagator P.m ε
    (B.route hk X.lines (restMomentum b) y (.inl (B.edge j)))

include X in
/-- After the last vertex of the word there is no electron counterterm. -/
theorem SelfMatch.last_contacts (i : Fin (u.sites.zip r).length) (hi : i.val+1 = u.sites.length) :
    (contactsAt r i).2 = [] := by
  have hl : r.length-1 = i.val := by rw [X.decoration, ← hi]; omega
  have hv := List.lt_length_right_of_zip i.isLt
  have he : r.getLast? = some (contactsAt r i) := by
    rw [List.getLast?_eq_getElem?, hl, contactsAt, List.getElem?_eq_getElem hv, Option.getD_some]
  exact X.last_empty _ he

include X in
/-- A line follows each vertex and each counterterm, except the last vertex. -/
theorem SelfMatch.block_has_gap (i : Fin (u.sites.zip r).length)
    (k : Fin (expandBlock (u.sites.zip r)[i.val]).length) :
    blockStart expandBlock (u.sites.zip r) i + k.val < m ↔ i.val+1 ≠ u.sites.length := by
  let l := u.sites.zip r
  have hl : l.length = u.sites.length := by simp [l, X.decoration]
  constructor
  · intro hgap hlast
    have hsize : (expandBlock l[i.val]).length = 1 := by
      change (expandBlock (u.sites.zip r)[i.val]).length = 1
      rw [zip_site u r i]
      simp [expandBlock, X.last_contacts i hlast]
    have hk0 : k.val = 0 := by
      have hlt : k.val < 1 := lt_of_lt_of_eq k.isLt hsize
      omega
    have h := blockStart_succ expandBlock l i
    have hf : blockStart expandBlock l (i.val+1) = m+1 := by
      rw [hlast.trans hl.symm]
      change ((l.take l.length).flatMap expandBlock).length = m+1
      rw [List.take_length]
      exact X.length
    rw [hf, hsize] at h
    change blockStart expandBlock l i + k.val < m at hgap
    omega
  · intro hlast
    have hi := i.isLt
    change i.val < l.length at hi
    let j : Fin l.length := ⟨i.val+1, by omega⟩
    let z : Fin (expandBlock l[j.val]).length := ⟨0, by simp [expandBlock]⟩
    have hj := block_lt_length expandBlock l j z
    change blockStart expandBlock l (i.val+1) + 0 < (nodes u r).length at hj
    rw [X.length, blockStart_succ expandBlock l i] at hj
    have hki : k.val < (expandBlock l[i.val]).length := k.isLt
    change blockStart expandBlock l i + k.val < m
    omega

/-- The matrix of a vertex of the word. -/
def SelfMatch.siteVertex (P : Params) (D : Ct) (σ : ↥u.photons → Fin 4)
    (i : Fin (u.sites.zip r).length) : SeSpinMatrix :=
  let a := match u.sites[i.val]'(List.lt_length_left_of_zip i.isLt) with
    | none => 0
    | some l => if hl : l ∈ u.photons then σ ⟨l,hl⟩ else 0
  vertexFactor P D r i • Dirac.gamma a

/-- The matrix of a line of the word. -/
def SelfMatch.siteProp (P : Params) (b ε : ℝ) (y : Fin u.photonCount → Momentum) (i : ℕ) :
    SeSpinMatrix :=
  (electronFactor P ε (lineMomentum u b (unrotatedMomenta u.photonCount y) i) (transferCoeff u i)
      0).fst

/-- The matrix of a counterterm on a line of the word. -/
def SelfMatch.siteContact (P : Params) (D : Ct) (b : ℝ)
    (y : Fin u.photonCount → Momentum) (i k : ℕ) : SeSpinMatrix :=
  (insertionFactor P D (lineMomentum u b (unrotatedMomenta u.photonCount y) i) (transferCoeff u i)
      0 k).fst

/-- The matrix of a line of the graph is the matrix of the line of the word that it belongs to. -/
theorem SelfMatch.gap_at_block (P : Params) (b ε : ℝ) (y : Fin u.photonCount → Momentum)
    (i : Fin (u.sites.zip r).length) (k : Fin (expandBlock (u.sites.zip r)[i]).length)
    (j : Fin m) (hj : j.val = blockStart expandBlock (u.sites.zip r) i + k.val) :
    X.E P b ε y j = SelfMatch.siteProp (u := u) P b ε y i := by
  unfold SelfMatch.E SelfMatch.siteProp
  rw [← eFactor_fst _ _ _ (transferCoeff u i) 0, X.gap_momentum, hj, X.block_momentum]

/-- The local charge factor is determined by the odd graded cost. -/
private theorem SelfMatch.charge_factor (P : Params) (D : Ct)
    (v : Fin (m+1)) (k : ℕ) (q : Momentum) (ν : Fin 4)
    (hc : OpenCatalogue.cost g v = 2*k+1)
    (hv : κ v = .gauge ∨ κ v = .gaugeCt) :
    vtxM (localParams P (flavors P) D g v) (κ v) ν q =
      (Complex.I * (P.e : ℂ) * (if k = 0 then 1 else gradedCounterterm P D.d₁ k)) • Dirac.gamma ν
          := by
  rcases hv with h | h
  · have hk0 : k = 0 := by
      rw [OpenCatalogue.cost, dite_eq_right (not_not.mpr h), add_zero] at hc
      have hn : (κ v).order = 1 := by rw [h]; rfl
      omega
    subst k
    simp only [h, vtxM, ite_true, mul_one]
    rfl
  · have hne : κ v ≠ .gauge := by rw [h]; decide
    have hh : 3 + 2 * g ⟨v,hne⟩ = 2*k+1 := by
      rw [OpenCatalogue.cost, dite_eq_left hne] at hc
      simpa only [show (κ v).order = 3 by rw [h]; rfl] using hc
    have hk0 : 0 < k := by omega
    have hl : level g v = k-1 := by
      rw [level, dite_eq_right hne]
      omega
    simp only [h, vtxM, localParams, hl, ctParamsLevel, gradedCounterterm, ite_eq_right hk0.ne',
      Nat.sub_add_cancel hk0, Complex.ofReal_mul, Complex.ofReal_pow,
      show (flavors P).openLine = electron from rfl]
    congr 1
    ring

/-- The matrix of a vertex of the graph is the matrix of the vertex of the word. -/
theorem SelfMatch.vertex_at_block (P : Params) (D : Ct) (b ε : ℝ) (y : Fin u.photonCount → Momentum)
    (σ : Fin u.photonCount → Fin 4) (i : Fin (u.sites.zip r).length) (j : Fin (m+1))
    (hj : j.val = blockStart expandBlock (u.sites.zip r) i) :
    X.G P D b ε y σ j = SelfMatch.siteVertex P D (σ ∘ X.number) i := by
  let k : Fin (expandBlock (u.sites.zip r)[i]).length := ⟨0, by simp [expandBlock]⟩
  have hnode : readNode u r j =
      (2*(contactsAt r i).1+1, u.sites[i.val]'(List.lt_length_left_of_zip i.isLt)) := by
    rw [hj]
    simpa only [k, Fin.val_mk, Nat.add_zero, expandBlock, List.getElem_cons_zero, zip_site]
      using readNode_block u r i k
  obtain ⟨t, ht⟩ : ∃ t, u.sites[i.val]'(List.lt_length_left_of_zip i.isLt) = some t := by
    have hi := List.lt_length_left_of_zip i.isLt
    simp only [PlacedWord.sites, X.unmarked, markedWord, List.length_map] at hi
    exact ⟨u.w[i.val], by simp [PlacedWord.sites, X.unmarked, markedWord]⟩
  have htag : (readNode u r j).2 = some t := by rw [hnode, ht]
  let t' : ↥u.photons := ⟨t, node_tag_mem X.unmarked htag⟩
  have hl (a : Wick.PhotonSlot κ) (ha : a.1 = (B.vertex j).val) :
      σ (photonTag X.lines a) = σ (X.number t') := by
    have hh := X.tag_at_slot j a ha
    rw [htag] at hh
    have he : X.number.symm (photonTag X.lines a) = t' := Subtype.ext (Option.some.inj hh).symm
    rw [← he, X.number.apply_symm_apply]
  have hc : OpenCatalogue.cost g (B.vertex j).val = 2*(contactsAt r i).1+1 := by
    rw [X.costs, hnode]
  unfold SelfMatch.G
  rw [vMat_eq_vtxM _ _ _ _ (hk _) (σ (X.number t')) hl]
  have hv (q : Momentum) := SelfMatch.charge_factor {P with ε := ε} D _ _ q (σ (X.number t')) hc
    (X.kind_of_label htag)
  rw [show flavors {P with ε := ε} = flavors P from rfl] at hv
  rw [hv]
  simp only [SelfMatch.siteVertex, ht]
  rw [dite_eq_left t'.property]
  rfl

/-- The even degree prescribes a fermion counterterm at the indicated level. -/
private theorem SelfMatch.contact_factor (P : Params) (D : Ct)
    (v : Fin (m+1)) (k : ℕ) (q : Momentum) (ν : Fin 4)
    (hv : κ v = .fermionCt) (hc : OpenCatalogue.cost g v = 2*k) :
    vtxM (localParams P (flavors P) D g v) (κ v) ν q =
      (insertionFactor P D (cmom q) 0 0 k).fst := by
  have hne : κ v ≠ .gauge := by rw [hv]; decide
  have hh : 2 + 2 * g ⟨v,hne⟩ = 2*k := by
    rw [OpenCatalogue.cost, dite_eq_left hne] at hc
    simpa only [show (κ v).order = 2 by rw [hv]; rfl] using hc
  have hk0 : 0 < k := by omega
  have hl : level g v = k-1 := by rw [level, dite_eq_right hne]; omega
  have hs : slashV (cmom q) = Dirac.slash q := by
    simp only [cmom, slashV, Dirac.slash, Minkowski.lower, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [hv, vtxM, localParams, hl, ctParamsLevel, insertionFactor,
    TwoLoop.Insertion.fermionCtMatrix, gradedCounterterm, ite_eq_right hk0.ne',
        Nat.sub_add_cancel hk0, hs,
    Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

/-- The matrix of an electron counterterm of the graph is that of the counterterm on the line of
the word. -/
theorem SelfMatch.vertex_at_contact (P : Params) (D : Ct) (b ε : ℝ) (y : Fin u.photonCount →
    Momentum)
    (σ : Fin u.photonCount → Fin 4) (i : Fin (u.sites.zip r).length)
    (k : Fin (expandBlock (u.sites.zip r)[i]).length) (hpos : 0 < k.val)
    (j : Fin (m+1)) (hj : j.val = blockStart expandBlock (u.sites.zip r) i + k.val)
    (hl : k.val-1 < (contactsAt r i).2.length) :
    X.G P D b ε y σ j = SelfMatch.siteContact P D (u := u) b y i (contactsAt r i).2[k.val-1] := by
  let v := (contactsAt r i).2[k.val-1]
  have hnode : readNode u r j = (2*v, none) := by
    rw [hj, readNode_block u r i k]
    rcases k with ⟨_ | k, hlen⟩
    · exact (Nat.not_lt_zero 0 hpos).elim
    · change (expandBlock (u.sites.zip r)[i.val])[k+1]'hlen = _
      have he' : (expandBlock (u.sites.zip r)[i.val])[k+1]? = some (2*v, none) := by
        rw [zip_site u r i]
        have hkl : k < (contactsAt r i).2.length := by simpa only [Nat.add_sub_cancel] using hl
        simp only [expandBlock, List.getElem?_cons_succ, List.getElem?_map,
          List.getElem?_eq_getElem hkl, Option.map_some]
        rfl
      exact Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans he')
  have hk' : κ (B.vertex j).val = .fermionCt := X.kind_of_contact j (congrArg Prod.snd hnode)
  let prev : Fin m := ⟨j.val-1, by have := j.isLt; omega⟩
  let off : Fin (expandBlock (u.sites.zip r)[i]).length :=
    ⟨k.val-1, lt_of_le_of_lt (Nat.sub_le ..) k.isLt⟩
  have he : prev.val = blockStart expandBlock (u.sites.zip r) i + off.val := by
    dsimp [prev, off]
    omega
  have hs : prev.succ = j := Fin.ext (by dsimp [prev]; omega)
  have hc : OpenCatalogue.cost g (B.vertex j).val = 2*v := by rw [X.costs, hnode]
  have hz (a : Wick.PhotonSlot κ) (ha : a.1 = (B.vertex j).val) :
      σ (photonTag X.lines a) = 0 := by
    have hb : 0 < (κ (B.vertex j).val).photonSlots := by
      rw [← ha]
      exact Nat.zero_lt_of_lt a.2.isLt
    rw [hk'] at hb
    exact (Nat.not_lt_zero _ hb).elim
  unfold SelfMatch.G
  rw [vMat_eq_vtxM _ _ _ _ (hk _) 0 hz]
  have hv (q : Momentum) := SelfMatch.contact_factor {P with ε := ε} D _ _ q 0 hk' hc
  rw [show flavors {P with ε := ε} = flavors P from rfl] at hv
  rw [hv]
  have hψ (k : Line C → Momentum) :
      psiMomentum₂ C ![restMomentum b] k (B.vertex j) = k (.inl (B.edge prev)) := by
    rw [← hs, ← B.head prev, psiMomentum₂_of_isRight (B.edge prev).2]
  rw [hψ, X.gap_momentum, he, X.block_momentum]
  unfold SelfMatch.siteContact insertionFactor
  rfl

end SpinMatch

/-- The product along the electron line, as a product of the pairs of a vertex and the line after
it, in reverse order. -/
theorem lineProd_reverse (n : ℕ) (G : Fin (n+1) → SeSpinMatrix)
    (E : Fin n → SeSpinMatrix) :
    lineProd n G E = (List.ofFn fun j : Fin (n+1) =>
      (if hj : j.val < n then E ⟨j.val,hj⟩ else 1) * G j).reverse.prod := by
  induction n with
  | zero => simp [lineProd, List.ofFn_succ]
  | succ n ih =>
    have ht : (fun j : Fin (n+1) =>
        (if hj : j.succ.val < n+1 then E ⟨j.succ.val,hj⟩ else 1) * G j.succ) =
        fun j => (if hj : j.val < n then E ((⟨j.val,hj⟩ : Fin n).succ) else 1) * G j.succ := by
      funext j
      by_cases hj : j.val < n <;> simp [hj]
    rw [lineProd, ih]
    conv_rhs => rw [List.ofFn_succ, ht]
    simp [List.prod_append, mul_assoc]

/-- The first component of a product is the product of the first components. -/
theorem fst_list_prod (l : List SeCtDual) : l.prod.fst = (l.map (·.fst)).prod := by
  induction l with
  | nil => exact TrivSqZeroExt.fst_one
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, TrivSqZeroExt.fst_mul, ih]

/-- The first component of a line with counterterms is a product of matrices. -/
theorem fst_string (a : SeCtDual) (B : ℕ → SeCtDual) (l : List ℕ) :
    (lineWithContacts a B l).fst = a.fst * (l.map (fun k => (B k).fst * a.fst)).reverse.prod := by
  simp only [lineWithContacts, TrivSqZeroExt.fst_mul, fst_list_prod, List.map_reverse,
    List.map_map, Function.comp_def]

end

end QED.FourLoop.GroupV.Link
