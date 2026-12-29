/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# Self-energy graphs: the order of the vertices, the momenta and the traces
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

/-! ## Open-line ordering, conservation, and change of routing -/

/-- The inverse fermion permutation visits the vertices in the order of the sample. -/
private theorem traversal {s : CatalogueEntry 0} (h : s.lineOrder.Perm (List.finRange s.N)) :
    ∃ v : Fin s.N ≃ Wick.FermionVertex s.kinds,
      (∀ j, (s.C.1.1.symm^[j.val+1]) (.inl 0) = .inr (v j)) ∧
        s.lineOrder = List.ofFn (fun j => (v j).val) := by
  let f (j : ℕ) : Option (Fin s.N) :=
    Sum.elim (fun _ => none) (fun t => some t.val) ((s.C.1.1.symm^[j+1]) (.inl 0))
  have hl : ((List.range s.N).filterMap f).length = (List.range s.N).length :=
    h.length_eq.trans (by simp)
  have hhit (j : Fin s.N) :
      ∃ t : Wick.FermionVertex s.kinds, (s.C.1.1.symm^[j.val+1]) (.inl 0) = .inr t := by
    cases he : (s.C.1.1.symm^[j.val+1]) (.inl 0) with
    | inl a =>
      have hf : f j.val = none := by simp only [f, he, Sum.elim_inl]
      have hn := List.length_filterMap_lt_length_iff_exists.mpr
        ⟨j.val, List.mem_range.mpr j.isLt, hf⟩
      omega
    | inr t => exact ⟨t, rfl⟩
  choose v hv using hhit
  have he : s.lineOrder = List.ofFn (fun j => (v j).val) := by
    have hr : List.range s.N = (List.finRange s.N).map Fin.val := by
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        simp
    change (List.range s.N).filterMap f = _
    rw [hr, List.filterMap_map]
    have hmap : f ∘ Fin.val = fun j => some (v j).val := by
      funext j
      simp only [Function.comp_apply, f, hv, Sum.elim_inr]
    rw [hmap, List.filterMap_eq_map', List.ofFn_eq_map]
  have hinj : Function.Injective (fun j => (v j).val) :=
    List.nodup_ofFn.mp (he ▸ (h.nodup_iff.mpr (List.nodup_finRange _)))
  have hvb : Function.Bijective v := by
    refine ⟨fun i j hh => hinj (congrArg Subtype.val hh), ?_⟩
    intro t
    have hm : t.val ∈ s.lineOrder := h.mem_iff.mpr (List.mem_finRange t.val)
    rw [he, List.mem_ofFn] at hm
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, Subtype.ext hj⟩
  exact ⟨Equiv.ofBijective v hvb, hv, he⟩

/-- The vertices and lines of an open electron line, numbered from the incoming end. -/
structure SelfBackbone {m : ℕ} {κ : Fin (m+1) → Wick.VertexKind}
    (C : Contraction 1 0 κ) where
  vertex : Fin (m+1) ≃ Wick.FermionVertex κ
  edge : Fin m ≃ FermionLine C
  head (i : Fin m) : (edge i).val = vertex i.succ
  tail (i : Fin m) : (edge i).tail = vertex i.castSucc
  incoming : C.1.1 (.inr (vertex 0)) = .inl 0
  outgoing : C.1.1 (.inl 0) = .inr (vertex (Fin.last m))

/-- If `lineOrder` contains each vertex once, the vertices and lines of the electron line can be
numbered in this order. -/
theorem backbone {m : ℕ} {κ : Fin (m+1) → Wick.VertexKind}
    {C : Contraction 1 0 κ} (hA : ExternalsAttached C) (g : Graded.Grading κ)
    (h : (⟨m+1, κ, C, g⟩ : CatalogueEntry 0).lineOrder.Perm (List.finRange (m+1))) :
    ∃ B : SelfBackbone C,
      (⟨m+1, κ, C, g⟩ : CatalogueEntry 0).lineOrder = List.ofFn (fun j => (B.vertex j).val) := by
  obtain ⟨v, hv, ho⟩ := traversal h
  change ∀ j : Fin (m+1), (C.1.1.symm^[j.val+1]) (.inl 0) = .inr (v j) at hv
  have hin : C.1.1 (.inr (v 0)) = .inl 0 :=
    C.1.1.eq_symm_apply.mp ((Function.iterate_one _ ▸ hv 0).symm)
  have hstep (i : Fin m) : C.1.1 (.inr (v i.succ)) = .inr (v i.castSucc) := by
    have hh := hv i.succ
    change (C.1.1.symm^[i.val+1+1]) (.inl 0) = .inr (v i.succ) at hh
    have hprev := hv i.castSucc
    change (C.1.1.symm^[i.val+1]) (.inl 0) = .inr (v i.castSucc) at hprev
    rw [Function.iterate_succ_apply', hprev] at hh
    exact C.1.1.eq_symm_apply.mp hh.symm
  let edge (i : Fin m) : FermionLine C := ⟨v i.succ, by rw [hstep]; rfl⟩
  have he (i : Fin m) : (edge i).tail = v i.castSucc :=
    Sum.inr_injective ((edge i).apply_eq_inr_tail.symm.trans (hstep i))
  have hb : Function.Bijective edge := by
    constructor
    · intro i j hh
      exact Fin.succ_inj.mp (v.injective (congrArg Subtype.val hh))
    · intro f
      obtain ⟨j, hj⟩ := v.surjective f.val
      refine Fin.cases ?_ (fun i hi => ⟨i, Subtype.ext hi⟩) j hj
      intro hz
      have hh := f.apply_eq_inr_tail
      rw [← hz, hin] at hh
      cases hh
  have hout : C.1.1 (.inl 0) = .inr (v (Fin.last m)) := by
    rcases hh : C.1.1 (.inl 0) with a | t
    · exact (hA.1 0 a hh).elim
    obtain ⟨j, rfl⟩ := v.surjective t
    refine Fin.lastCases (fun _ => rfl) (fun i hi => ?_) j hh
    exact (Sum.inl_ne_inr (C.1.1.injective (hi.trans (hstep i).symm))).elim
  exact ⟨⟨v, Equiv.ofBijective edge hb, fun _ => rfl, he, hin, hout⟩, ho⟩

/-- The coefficient of the cut before the vertex `j`. -/
private abbrev cutMark {k : ℕ} (i j : Fin (k+1)) : ℤ := QED.OpenCatalogue.Routing.mark i j

variable {m L : ℕ} {κ : Fin (m+1) → Wick.VertexKind}

variable {C : Contraction 1 0 κ} (B : SelfBackbone C)

variable (hk : ∀ t, κ t ≠ .photonCt)

/-- The vertices of the graph in the order of the electron line. -/
def SelfBackbone.orderEquiv : Fin (m+1) ≃ Fin (m+1) :=
  B.vertex.trans (Equiv.subtypeUnivEquiv hk)

/-- The position of a vertex on the electron line. -/
abbrev SelfBackbone.index (t : Fin (m+1)) : Fin (m+1) :=
  (B.orderEquiv hk).symm t

/-- The position of the vertex number `i` is `i`. -/
theorem SelfBackbone.index_vertex (i : Fin (m+1)) : B.index hk (B.vertex i).val = i :=
  (B.orderEquiv hk).symm_apply_apply i

/-- The position of the first end of a photon line. -/
def SelfBackbone.start (g : PhotonLine C) : Fin (m+1) := B.index hk g.val.1

/-- The position of the second end of a photon line. -/
def SelfBackbone.stop (g : PhotonLine C) : Fin (m+1) := B.index hk g.head.1

/-- The incidence matrix of the graph. -/
private def SelfBackbone.incidence (v : Fin (m+1)) (f : Line C) : ℤ :=
  cutMark v (B.index hk f.ends.2) - cutMark v (B.index hk f.ends.1)

/-- The part of the external momentum on each line: all of it runs along the electron line. -/
def SelfBackbone.shift : Line C → ℤ
  | .inl _ => 1
  | .inr _ => 0

/-- The sign with which the integration variable of a photon runs through its line, so that it is
added to the momentum of each electron line below the photon. -/
def SelfBackbone.sign (g : PhotonLine C) : ℤ :=
  if B.start hk g < B.stop hk g then -1 else 1

/-- The coefficients of the photon momenta on each line. -/
def SelfBackbone.row (d : Fin L ≃ PhotonLine C) : Line C → Fin L → ℤ
  | .inl f => fun i => tube (min (B.start hk (d i)) (B.stop hk (d i)))
      (max (B.start hk (d i)) (B.stop hk (d i))) (B.edge.symm f).castSucc
  | .inr g => fun i => if d.symm g = i then B.sign hk g else 0

/-- The momentum of each line. -/
def SelfBackbone.route (d : Fin L ≃ PhotonLine C) (p : Momentum) (y : Fin L → Momentum)
    (f : Line C) : Momentum := SelfBackbone.shift f • p + ∑ i, B.row hk d f i • y i

@[simp] private theorem SelfBackbone.incidence_edge (v : Fin (m+1)) (i : Fin m) :
    B.incidence hk v (.inl (B.edge i)) = cutMark v i.succ - cutMark v i.castSucc := by
  simp only [SelfBackbone.incidence, Line.ends, B.head, B.tail, B.index_vertex]

@[simp] private theorem SelfBackbone.incidence_photon (v : Fin (m+1)) (g : PhotonLine C) :
    B.incidence hk v (.inr g) = cutMark v (B.stop hk g) - cutMark v (B.start hk g) := rfl

/-- The common external momentum gives a boundary term at the two ends. -/
private theorem SelfBackbone.shift_balance (v : Fin (m+1)) :
    ∑ f, B.incidence hk v f * SelfBackbone.shift f = cutMark v (Fin.last m) - cutMark v 0 := by
  rw [Fintype.sum_sum_type]
  rw [← B.edge.sum_comp (fun f => B.incidence hk v (.inl f) * SelfBackbone.shift (.inl f))]
  simp only [SelfBackbone.shift, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
      SelfBackbone.incidence_edge,
    Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ (fun i : Fin (m+1) => cutMark v i)
  have h2 := Fin.sum_univ_castSucc (fun i : Fin (m+1) => cutMark v i)
  omega

/-- The difference of the cut indicators cancels the two photon incidences. -/
private theorem SelfBackbone.row_balance (d : Fin L ≃ PhotonLine C) (v : Fin (m+1)) (i : Fin L) :
    ∑ f, B.incidence hk v f * B.row hk d f i = 0 := by
  rw [Fintype.sum_sum_type]
  rw [← B.edge.sum_comp (fun f => B.incidence hk v (.inl f) * B.row hk d (.inl f) i)]
  rw [← d.sum_comp (fun f => B.incidence hk v (.inr f) * B.row hk d (.inr f) i)]
  let a := B.start hk (d i)
  let b := B.stop hk (d i)
  have he (j : Fin m) : B.incidence hk v (.inl (B.edge j)) * B.row hk d (.inl (B.edge j)) i =
      -((cutMark v j.castSucc - cutMark v j.succ) * tube (min a b) (max a b) j.castSucc) := by
    simp only [SelfBackbone.incidence_edge, SelfBackbone.row, Equiv.symm_apply_apply, a, b]
    ring
  have hg (j : Fin L) : B.incidence hk v (.inr (d j)) * B.row hk d (.inr (d j)) i =
      if j = i then (cutMark v b - cutMark v a) * B.sign hk (d i) else 0 := by
    by_cases hj : j = i
    · subst j
      simp only [SelfBackbone.incidence_photon, SelfBackbone.row, Equiv.symm_apply_apply, ite_true,
          a, b]
    · simp only [SelfBackbone.row, Equiv.symm_apply_apply, ite_eq_right hj, mul_zero]
  simp only [he, hg, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [telescope v _ _ (min_le_max : min a b ≤ max a b)]
  change -(cutMark v (min a b) - cutMark v (max a b)) +
    (cutMark v b - cutMark v a) * (if a < b then -1 else 1) = 0
  by_cases hab : a < b
  · rw [min_eq_left hab.le, max_eq_right hab.le, ite_eq_left hab]
    ring
  · have hba := le_of_not_gt hab
    rw [min_eq_right hba, max_eq_left hba, ite_eq_right hab]
    ring

/-- An integer incidence acts by one or zero according to the end of the line. -/
private theorem SelfBackbone.mark_smul_vertex (v w : Fin (m+1)) (p : Momentum) :
    cutMark v (B.index hk w) • p = if w = B.orderEquiv hk v then p else 0 := by
  by_cases h : B.index hk w = v
  · have he : w = B.orderEquiv hk v := ((B.orderEquiv hk).symm_apply_eq).mp h
    rw [cutMark, QED.OpenCatalogue.Routing.mark, ite_eq_left h, ite_eq_left he, one_smul]
  · have he : w ≠ B.orderEquiv hk v := fun he => h (((B.orderEquiv hk).symm_apply_eq).mpr he)
    rw [cutMark, QED.OpenCatalogue.Routing.mark, ite_eq_right h, ite_eq_right he, zero_smul]

/-- The external injections are the difference of the incoming and outgoing marks. -/
private theorem SelfBackbone.external (v : Fin (m+1)) (p : Momentum) :
    externalMomentum C ![p] ![p] ![] (B.orderEquiv hk v) =
      (cutMark v 0 - cutMark v (Fin.last m)) • p := by
  have hi (t : Wick.FermionVertex κ) : C.1.1 (.inr t) = .inl 0 ↔ t = B.vertex 0 :=
    ⟨fun h => Sum.inr_injective (C.1.1.injective (h.trans B.incoming.symm)),
      fun h => h ▸ B.incoming⟩
  unfold externalMomentum
  simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, hi, B.outgoing,
    Sum.inr.injEq, exists_eq_right, exists_eq_right', Matrix.cons_val_zero, add_zero, sub_smul]
  have hmark (i : Fin (m+1)) :
      cutMark v i • p = if (B.vertex i).val = B.orderEquiv hk v then p else 0 := by
    simpa only [B.index_vertex] using B.mark_smul_vertex hk v (B.vertex i).val p
  rw [hmark 0, hmark (Fin.last m)]

/-- Incidence sums distribute over the common momentum and each photon coordinate. -/
private theorem SelfBackbone.sum_route (d : Fin L ≃ PhotonLine C) (p : Momentum) (y : Fin L →
    Momentum)
    (c : Line C → ℤ) :
    (∑ f, c f • B.route hk d p y f) =
      (∑ f, c f * SelfBackbone.shift f) • p + ∑ i, (∑ f, c f * B.row hk d f i) • y i := by
  simp only [SelfBackbone.route, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm

/-- Convert the real incidence sum to integer incidence coefficients. -/
private theorem SelfBackbone.inflow_coeff (k : Line C → Momentum) (v : Fin (m+1)) :
    inflow k (B.orderEquiv hk v) = ∑ f, B.incidence hk v f • k f := by
  let F (f : Line C) : Momentum :=
    (if f.ends.2 = B.orderEquiv hk v then k f else 0) -
      (if f.ends.1 = B.orderEquiv hk v then k f else 0)
  have hf (f : Line C) : F f = B.incidence hk v f • k f := by
    simp only [F, SelfBackbone.incidence, sub_smul, B.mark_smul_vertex]
  have hs : inflow k (B.orderEquiv hk v) = ∑ f, F f := by
    unfold inflow
    congr 1
    ext f
    simp only [Finset.mem_univ]
  exact hs.trans (Finset.sum_congr rfl fun f _ => hf f)

/-- The cut routing conserves the line momenta at every vertex. -/
private theorem SelfBackbone.conserved (d : Fin L ≃ PhotonLine C) (p : Momentum) (y : Fin L →
    Momentum) :
    IsConserved C ![p] ![p] ![] (B.route hk d p y) := by
  intro w
  obtain ⟨v, rfl⟩ := (B.orderEquiv hk).surjective w
  rw [B.inflow_coeff hk, B.external, B.sum_route, B.shift_balance]
  simp only [B.row_balance, zero_smul, Finset.sum_const_zero, add_zero]
  rw [← add_smul, sub_add_sub_cancel, sub_self, zero_smul]

/-- The momentum of a photon line is its integration variable, up to the sign. -/
theorem SelfBackbone.route_photon (d : Fin L ≃ PhotonLine C) (p : Momentum)
    (y : Fin L → Momentum) (i : Fin L) :
    B.route hk d p y (.inr (d i)) = B.sign hk (d i) • y i := by
  simp only [SelfBackbone.route, SelfBackbone.shift, SelfBackbone.row, Equiv.symm_apply_apply,
      zero_smul, zero_add, ite_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- An open fermion line accounts for all but the photon contribution to the loop count. -/
private theorem SelfBackbone.loop_count (B : SelfBackbone C) (d : Fin L ≃ PhotonLine C) (hC :
    IsOnePI C) :
    loopCount C = L := by
  have hc := LoopBoundTwo.loopCount_add_eq hC.2.1 (by omega)
  rw [Nat.card_sum, ← Nat.card_congr B.edge, ← Nat.card_congr d, Nat.card_fin, Nat.card_fin] at hc
  omega

/-- The line that carries the loop momentum `i` in the general routing. -/
private def SelfBackbone.chord (hL : loopCount C = L) (i : Fin L) : Line C :=
  ((chordEquiv (C := C)).symm (Fin.cast hL.symm i)).val

/-- The change between the two choices of loop momenta. -/
private def SelfBackbone.routingMatrix (d : Fin L ≃ PhotonLine C) (hL : loopCount C = L) :
    Matrix (Fin L) (Fin L) ℤ := Matrix.of fun i => B.row hk d (SelfBackbone.chord hL i)

/-- The shift between the two choices of loop momenta. -/
private def SelfBackbone.offset (hL : loopCount C = L) (p : Momentum) (i : Fin L) : Momentum :=
  SelfBackbone.shift (SelfBackbone.chord hL i) • p

/-- Evaluating a cut routing on the frozen chords gives its affine change of coordinates. -/
private theorem SelfBackbone.map_chord (d : Fin L ≃ PhotonLine C) (hL : loopCount C = L)
    (p : Momentum) (y : Fin L → Momentum) (f : Line C) (hf : IsChord f) :
    B.route hk d p y f =
      chordMomentum (matAct (B.routingMatrix hk d hL) y + SelfBackbone.offset hL p) f := by
  have h : chordValues hL (B.route hk d p y) =
      matAct (B.routingMatrix hk d hL) y + SelfBackbone.offset hL p := by
    funext i
    exact add_comm _ _
  rw [← h, chordMomentum_chordValues hL _ hf]

/-- The two routings agree after the affine change on the frozen chords. -/
private theorem SelfBackbone.frozen (d : Fin L ≃ PhotonLine C) (hL : loopCount C = L)
    (p : Momentum) (y : Fin L → Momentum) (f : Line C) :
    B.route hk d p y f =
      lineMomentum₂ C ![p] ![p] ![] (matAct (B.routingMatrix hk d hL) y +
          SelfBackbone.offset hL p) f :=
  eq_lineMomentum₂_of_isConserved (B.conserved hk d p y) (B.map_chord hk d hL p y) f

/-- Reading the oriented photon lines in the frozen coordinates provides an integer left inverse.
-/
private theorem SelfBackbone.det_unit (d : Fin L ≃ PhotonLine C) (hL : loopCount C = L) :
    IsUnit (B.routingMatrix hk d hL).det := by
  let k (y : Fin L → Momentum) (i : Fin L) :=
    lineMomentum₂ C ![0] ![0] ![] y (.inr (d i))
  have hAffine (i : Fin L) : IsIntAffine fun y => B.sign hk (d i) • k y i := by
    have h := IsIntAffine.lineMomentum₂ (L := L) C ![0] ![0] ![] (.inr (d i))
    by_cases hdir : B.start hk (d i) < B.stop hk (d i)
    · simpa only [SelfBackbone.sign, ite_eq_left hdir, neg_smul, one_smul, k] using h.neg
    · simpa only [SelfBackbone.sign, ite_eq_right hdir, one_smul, k] using h
  choose a b ha using hAffine
  let H : Matrix (Fin L) (Fin L) ℤ := Matrix.of a
  let M := B.routingMatrix hk d hL
  have hzero : SelfBackbone.offset hL 0 = 0 := by funext i; simp [SelfBackbone.offset]
  have hread (y : Fin L → Momentum) (i : Fin L) : y i = matAct H (matAct M y) i + b i := by
    have hroute := B.frozen hk d hL 0 y (.inr (d i))
    rw [B.route_photon, hzero, add_zero] at hroute
    change B.sign hk (d i) • y i = k (matAct M y) i at hroute
    have hleft : B.sign hk (d i) • k (matAct M y) i =
        matAct H (matAct M y) i + b i := ha i (matAct M y)
    rw [← hroute] at hleft
    by_cases hdir : B.start hk (d i) < B.stop hk (d i)
    · simpa only [SelfBackbone.sign, ite_eq_left hdir, neg_smul, one_smul, neg_neg] using hleft
    · simpa only [SelfBackbone.sign, ite_eq_right hdir, one_smul] using hleft
  have hHM : H * M = 1 := by
    apply eq_one_of_matAct
    intro y
    rw [← matAct_matAct]
    funext i
    have hb := hread 0 i
    simp only [matAct, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add] at hb
    simpa only [← hb, add_zero] using (hread y i).symm
  have hd : H.det * M.det = 1 := by rw [← Matrix.det_mul, hHM, Matrix.det_one]
  exact ⟨⟨_, H.det, (mul_comm _ _).trans hd, hd⟩, rfl⟩

/-- Every fermion vertex has the open-line flavor. -/
private theorem open_flavor (P : Params) {m : ℕ} {κ : Fin (m+1) → Wick.VertexKind}
    {C : Contraction 1 0 κ} (ho : IsOpenSelfEnergy C) (φ : Graded.Flavoring Fields κ)
    (hφ : Graded.Preserves (flavors P) C φ) (t : Wick.FermionVertex κ) :
    φ t = (flavors P).openLine := by
  obtain ⟨u, hu, hc⟩ := ho t.val
  have ht : u = t := Subtype.ext hu
  subst u
  exact GradedProof.VP2.fermionFlavor_eq_of_sameCycle (flavors P) hφ hc.symm

/-- The value of a self-energy graph is the integral over the photon momenta, with the energies
integrated first, and both integrations converge. -/
theorem routed_entry (P : Params) (D : Ct) (hP : Physical P)
    {m L : ℕ} {κ : Fin (m+1) → Wick.VertexKind} {C : Contraction 1 0 κ}
    (hC : IsOnePI C) (ho : IsOpenSelfEnergy C) (hk : ∀ t, κ t ≠ .photonCt) (B : SelfBackbone C)
    (d : Fin L ≃ PhotonLine C) (g : Graded.Grading κ) (p : Momentum) (ε : ℝ)
    (hε : 0 < ε) (i j : Fin 4) :
    let A := fun y => routedIntegrand {P with ε := ε} (flavors P) D C g L ![p] ![]
      (B.route hk d p y) ![i] ![j] ![]
    jointEnergyFirstIntegrable L A ∧
      Graded.contractionValue {P with ε := ε} (flavors P) D C g ![p] ![p] ![] ![i] ![j] ![] =
        jointEnergyFirstIntegral L A := by
  let Q : Params := {P with ε := ε}
  have hshared : PowerCounting.Shared (flavors P) D g C := by
    intro φ hφ f _
    rw [open_flavor P ho φ hφ]
    exact ⟨rfl, rfl, rfl⟩
  have hreg := PowerCounting.regularity Q (flavors P) D g ![p] ![] ![i] ![j] ![] ![p]
    (PowerCounting.External.of_one hC (by decide)) hshared (PowerCounting.moments hP.ha hP.hb) hε
  have hL := B.loop_count d hC
  have hdet := B.det_unit hk d hL
  exact ⟨jointEnergyFirstIntegrable_of_routing Q (flavors P) D C g hL (B.route hk d p)
      (B.conserved hk d p) _ hdet _ (B.map_chord hk d hL p) ![i] ![j] ![]
      (TwoLoop.ClassLimit.jointEnergyFirstIntegrable_const_mul _ hreg),
    contractionValue_eq_of_routing Q (flavors P) D C g hL (B.route hk d p)
      (B.conserved hk d p) _ hdet _ (B.map_chord hk d hL p) ![i] ![j] ![]⟩

/-! ## Spin and Lorentz contractions -/

section SelfSpin

variable {m L : ℕ} {κ : Fin (m+1) → Wick.VertexKind} {C : Contraction 1 0 κ}

/-- An open fermion cycle leaves a single flavoring and no closed-loop weights. -/
private theorem open_amplitude (P : Params) (D : Ct) (ho : IsOpenSelfEnergy C) (g :
    Graded.Grading κ)
    (p : Momentum) (k : Line C → Momentum) (i j : Fin 4) :
    Graded.regulatedAmplitude P (flavors P) D C g ![p] ![] k ![i] ![j] ![] =
      Graded.contractionAmplitude P (flavors P) D C (fun _ => (flavors P).openLine)
        g ![p] ![] k ![i] ![j] ![] := by
  have hcyc (a : Fin 1 ⊕ Wick.FermionVertex κ) : C.1.1.SameCycle a (.inl 0) := by
    rcases a with i | t
    · rw [Subsingleton.elim i 0]
    obtain ⟨u, hu, hc⟩ := ho t.val
    have ht : t = u := Subtype.ext hu.symm
    exact ht ▸ hc.symm
  have he : IsEmpty (ClosedLoop C) := ⟨fun q => q.2 0 ((Quotient.sound
    (s := Equiv.Perm.SameCycle.setoid C.1.1) (hcyc q.1.out).symm).trans (Quotient.out_eq _))⟩
  have hp : (Finset.univ : Finset (Graded.Flavoring Fields κ)).filter (Graded.Preserves (flavors P)
      C) =
      {fun _ => (flavors P).openLine} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and]
    refine ⟨fun hφ => funext (open_flavor P ho φ hφ), ?_⟩
    rintro rfl a
    cases a <;> cases h : C.1.1 _ <;> rfl
  rw [Graded.regulatedAmplitude, hp, Finset.sum_singleton, Graded.loopWeight,
    Fintype.prod_empty, Complex.ofReal_one, one_mul]

/-- Reindex the product of graded vertex factors along the electron order. -/
private theorem spin_vertices (P : Params) (D : Ct) (hk : ∀ t, κ t ≠ .photonCt)
    (B : SelfBackbone C) (g : Graded.Grading κ) (p : Momentum) (k : Line C → Momentum)
    (lor : Wick.PhotonSlot κ → Fin 4) (α β : Wick.FermionVertex κ → Fin 4) :
    (∏ t, Wick.vertexFactor P.e (localParams P (flavors P) D g t).δ₁
    (localParams P (flavors P) D g t).δ₂ (localParams P (flavors P) D g t).δm
    (localParams P (flavors P) D g t).δ₃ ((flavors P).mass (flavors P).openLine) α β lor
    (psiMomentum₂ C ![p] k) (photonMomentum₂ C ![] k) t) =
    ∏ a, vMat (localParams P (flavors P) D g (B.vertex a).val) κ lor
      (psiMomentum₂ C ![p] k) (B.vertex a).val (α (B.vertex a)) (β (B.vertex a)) := by
  rw [← (B.orderEquiv hk).prod_comp]
  exact Finset.prod_congr rfl fun a _ =>
    vertexFactor_eq_vMat (localParams P (flavors P) D g (B.vertex a).val) α β lor _ _
      (B.vertex a).val (hk _)

/-- Reindex the electron propagators by their consecutive positions. -/
private theorem spin_edges (P : Params) (B : SelfBackbone C) (k : Line C → Momentum)
    (α β : Wick.FermionVertex κ → Fin 4) :
    (∏ f : FermionLine C, (1 / Complex.I) *
    OneLoop.electronPropagator P.m P.ε (k (.inl f)) (β f.val) (α f.tail)) =
    ∏ a, ((1 / Complex.I) • OneLoop.electronPropagator P.m P.ε (k (.inl (B.edge a))))
      (β (B.vertex a.succ)) (α (B.vertex a.castSucc)) := by
  rw [← B.edge.prod_comp]
  simp only [B.head, B.tail, Matrix.smul_apply, smul_eq_mul]

/-- The spin boundary constraints may be applied as separate scalar factors. -/
private theorem spin_weight (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)]
    (a b c : ℂ) :
    (if p ∧ q then 1 else 0) * (a * b * c) =
      c * ((if p then 1 else 0) * (if q then 1 else 0) * (a * b)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, mul_comm c]

/-- The electron line, summed over the photon indices. -/
private def spinBody {T : Type} [Fintype T] (v : Fin (m+1) ≃ T)
    (A : Fin (m+1) → SeSpinMatrix) (U : Fin m → SeSpinMatrix) (i j : Fin 4) (c : ℂ) : ℂ :=
  ∑ α : T → Fin 4, ∑ β : T → Fin 4,
    (if α (v (Fin.last m)) = i ∧ β (v 0) = j then 1 else 0) *
      (((∏ a, A a (α (v a)) (β (v a))) * ∏ a, U a (β (v a.succ)) (α (v a.castSucc))) * c)

/-- The spin sum becomes the ordered product after numbering the vertices along the line. -/
private theorem spin_body_eq {T : Type} [Fintype T] (v : Fin (m+1) ≃ T)
    (A : Fin (m+1) → SeSpinMatrix) (U : Fin m → SeSpinMatrix) (i j : Fin 4) (c : ℂ) :
    spinBody v A U i j c = c * lineProd m A U i j := by
  let e := Equiv.arrowCongr v.symm (Equiv.refl (Fin 4))
  have he (α : T → Fin 4) (a : Fin (m+1)) : e α a = α (v a) := rfl
  unfold spinBody
  rw [← sum_lineProd, Finset.mul_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [he]
  exact spin_weight (α (v (Fin.last m)) = i) (β (v 0) = j) _ _ _

/-- With the spin boundary constraints explicit, the amplitude splits over Lorentz indices. -/
private theorem spin_form (P : Params) (D : Ct) (ho : IsOpenSelfEnergy C)
    (hk : ∀ t, κ t ≠ .photonCt) (B : SelfBackbone C) (g : Graded.Grading κ)
    (p : Momentum) (k : Line C → Momentum) (i j : Fin 4) :
    Graded.regulatedAmplitude P (flavors P) D C g ![p] ![] k ![i] ![j] ![] =
      ∑ lor : Wick.PhotonSlot κ → Fin 4,
        spinBody B.vertex (fun a => vMat (localParams P (flavors P) D g (B.vertex a).val) κ lor
          (psiMomentum₂ C ![p] k) (B.vertex a).val)
          (fun a => (1 / Complex.I) • OneLoop.electronPropagator P.m P.ε (k (.inl (B.edge a)))) i j
          (∏ f : PhotonLine C, (1 / Complex.I) *
            OneLoop.photonPropagator P.mγ P.Λ P.ε (k (.inr f)) (lor f.val) (lor f.head)) := by
  have hout (t : Wick.FermionVertex κ) :
      C.1.1 (.inl 0) = .inr t ↔ t = B.vertex (Fin.last m) :=
    ⟨fun h => Sum.inr_injective (h.symm.trans B.outgoing), fun h => h ▸ B.outgoing⟩
  have hin (t : Wick.FermionVertex κ) :
      C.1.1 (.inr t) = .inl 0 ↔ t = B.vertex 0 :=
    ⟨fun h => Sum.inr_injective (C.1.1.injective (h.trans B.incoming.symm)),
      fun h => h ▸ B.incoming⟩
  have h₁ (α : Wick.FermionVertex κ → Fin 4) :
      (∀ (a : Fin 1) t, C.1.1 (.inl a) = .inr t → α t = (![i] : Fin 1 → Fin 4) a) ↔
        α (B.vertex (Fin.last m)) = i := by
    constructor
    · intro h
      exact h 0 _ B.outgoing
    · intro h a t ht
      obtain rfl : a = 0 := Subsingleton.elim a 0
      rw [(hout t).mp ht]
      exact h
  have h₂ (β : Wick.FermionVertex κ → Fin 4) :
      (∀ t (a : Fin 1), C.1.1 (.inr t) = .inl a → β t = (![j] : Fin 1 → Fin 4) a) ↔
        β (B.vertex 0) = j := by
    constructor
    · intro h
      exact h _ 0 B.incoming
    · intro h t a ht
      obtain rfl : a = 0 := Subsingleton.elim a 0
      rw [(hin t).mp ht]
      exact h
  have h₃ (lor : Wick.PhotonSlot κ → Fin 4) :
      (∀ (a : Fin 0) t, C.1.2 (.inl a) = .inr t → lor t = ![] a) ↔ True :=
    ⟨fun _ => trivial, fun _ a => a.elim0⟩
  rw [open_amplitude P D ho]
  unfold Graded.contractionAmplitude
  simp only [dite_eq_ite, ite_self]
  rw [(Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun lor _ => ?_
  unfold spinBody
  refine Finset.sum_congr (by ext α; simp only [Finset.mem_univ]) fun α _ => ?_
  refine Finset.sum_congr (by ext β; simp only [Finset.mem_univ]) fun β _ => ?_
  have hv := spin_vertices P D hk B g p k lor α β
  have hl := spin_edges P B k α β
  erw [hv, hl]
  simp only [h₁, h₂, h₃, and_true]
  by_cases ha : α (B.vertex (Fin.last m)) = i <;> by_cases hb : β (B.vertex 0) = j <;>
    simp only [ha, hb, true_and, false_and, ite_true, ite_false, one_mul, zero_mul]
  congr 2
  all_goals
    ext f
    simp only [Finset.mem_univ]

/-- The sum over the spin indices of the vertices and the lines is a product of matrices. -/
theorem spin_sum (P : Params) (D : Ct) (ho : IsOpenSelfEnergy C)
    (hk : ∀ t, κ t ≠ .photonCt) (B : SelfBackbone C) (g : Graded.Grading κ)
    (p : Momentum) (k : Line C → Momentum) (i j : Fin 4) :
    Graded.regulatedAmplitude P (flavors P) D C g ![p] ![] k ![i] ![j] ![] =
      ∑ lor : Wick.PhotonSlot κ → Fin 4,
        (∏ f : PhotonLine C, (1 / Complex.I) *
          OneLoop.photonPropagator P.mγ P.Λ P.ε (k (.inr f)) (lor f.val) (lor f.head)) *
        lineProd m (fun a => vMat (localParams P (flavors P) D g (B.vertex a).val) κ lor
          (psiMomentum₂ C ![p] k) (B.vertex a).val)
          (fun a => (1 / Complex.I) • OneLoop.electronPropagator P.m P.ε (k (.inl (B.edge a)))) i j
              := by
  simp only [spin_form P D ho hk B g p k i j, spin_body_eq]

/-- Each photon end at a vertex belongs to one of the numbered photon lines. -/
theorem photon_coverage (d : Fin L ≃ PhotonLine C) (a : Wick.PhotonSlot κ) :
    ∃ j, a = (d j).val ∨ a = (d j).head := by
  rcases he : C.1.2 (.inr a) with i | b
  · exact i.elim0
  have hn : a ≠ b := by
    rintro rfl
    exact (C.2 _).2 he
  refine ⟨d.symm (photonLineOfPair he hn), ?_⟩
  rw [d.apply_symm_apply]
  rcases photonLineOfPair_spec he hn with h | h
  · exact Or.inl h.1.symm
  · exact Or.inr h.2.symm

/-- A photon end at a vertex belongs to only one photon line. -/
theorem ends_unique {f g : PhotonLine C} {a : Wick.PhotonSlot κ}
    (hf : a = f.val ∨ a = f.head) (hg : a = g.val ∨ a = g.head) : f = g := by
  have sep (x y : PhotonLine C) (he : x.val = y.head) : False := by
    have hp := x.apply_eq_inr_head
    rw [he, apply_inr_head] at hp
    have hh := Sum.inr_injective hp
    have hx := photonKey_lt_head x
    rw [he, ← hh] at hx
    exact lt_asymm hx (photonKey_lt_head y)
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact Subtype.ext (hf.symm.trans hg)
  · exact (sep f g (hf.symm.trans hg)).elim
  · exact (sep g f (hg.symm.trans hf)).elim
  · have hh := hf.symm.trans hg
    have hp := apply_inr_head f
    rw [hh, apply_inr_head] at hp
    exact Subtype.ext (Sum.inr_injective hp.symm)

/-- The number of the photon line at a photon end. -/
def photonTag (d : Fin L ≃ PhotonLine C) (a : Wick.PhotonSlot κ) : Fin L :=
  (photon_coverage d a).choose

private theorem photonTag_left (d : Fin L ≃ PhotonLine C) (i : Fin L) :
    photonTag d (d i).val = i :=
  d.injective (ends_unique (photon_coverage d (d i).val).choose_spec (Or.inl rfl))

private theorem photonTag_right (d : Fin L ≃ PhotonLine C) (i : Fin L) :
    photonTag d (d i).head = i :=
  d.injective (ends_unique (photon_coverage d (d i).head).choose_spec (Or.inr rfl))

/-- The metric is diagonal, so the sum over the Lorentz indices has one index for each photon line,
with the sign of the metric. -/
theorem diagonal_sum (d : Fin L ≃ PhotonLine C) (z : Fin L → ℂ)
    (F : (Wick.PhotonSlot κ → Fin 4) → ℂ) :
    ∑ lor, (∏ c, z c * ((Minkowski.metric (lor (d c).val) (lor (d c).head) : ℝ) : ℂ)) *
      F lor = (∏ c, z c) * ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
        F (fun a => r (photonTag d a)) := by
  let e : (Fin L → Fin 4) → (Wick.PhotonSlot κ → Fin 4) := fun r a => r (photonTag d a)
  have hleft (r : Fin L → Fin 4) (c : Fin L) : e r (d c).val = r c := by
    simp only [e, photonTag_left]
  have hright (r : Fin L → Fin 4) (c : Fin L) : e r (d c).head = r c := by
    simp only [e, photonTag_right]
  have hinj : Function.Injective e := fun r r' h => funext fun c => by
    rw [← hleft r c, h, hleft]
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective e hinj _ _ (fun lor hlor => ?_) fun r => ?_).symm
  · by_contra hz
    have hp := left_ne_zero_of_mul hz
    have hdiag (c : Fin L) : lor (d c).val = lor (d c).head := by
      have hc := Finset.prod_ne_zero_iff.mp hp c (Finset.mem_univ _)
      by_contra h
      simp [QED.ChainProof.SetECtNumLink.OpenData.metric_eq, h] at hc
    refine hlor ⟨fun c => lor (d c).val, funext fun a => ?_⟩
    rcases photon_coverage d a with ⟨c, rfl | rfl⟩
    · exact hleft (fun i => lor (d i).val) c
    · exact (hright (fun i => lor (d i).val) c).trans (hdiag c)
  · simp only [hleft, hright, QED.ChainProof.SetECtNumLink.OpenData.metric_eq, ite_true,
      Finset.prod_mul_distrib, mul_assoc, e]

end SelfSpin

end

end QED.FourLoop.GroupV.Link
