/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# The graphs without photons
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

/-! ## Zero-loop entries and projections -/

/-- Every vertex on the open electron line occurs in the list `lineOrder`. -/
theorem mem_order_of_cycle {v : ℕ} (s : CatalogueEntry v)
    (t : Wick.FermionVertex s.kinds) (ht : s.C.1.1.SameCycle (.inl 0) (.inr t)) :
    t.val ∈ s.lineOrder := by
  let π : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex s.kinds) := s.C.1.1.symm
  have hc : π.SameCycle (.inl 0) (.inr t) := (Equiv.Perm.sameCycle_inv).mpr ht
  have hmove : (.inl 0 : Fin 1 ⊕ Wick.FermionVertex s.kinds) ∈ π.support :=
    Equiv.Perm.mem_support.mpr fun h => Sum.inl_ne_inr (hc.eq_of_left h)
  obtain ⟨i, hi, he⟩ := hc.exists_pow_eq_of_mem_support hmove
  have hcard : (π.cycleOf (.inl 0)).support.card ≤ s.N + 1 := by
    calc
      _ ≤ Fintype.card (Fin 1 ⊕ Wick.FermionVertex s.kinds) := Finset.card_le_univ _
      _ ≤ s.N + 1 := by
        have hv := Fintype.card_le_of_injective
          (fun t : Wick.FermionVertex s.kinds => t.val) Subtype.val_injective
        simpa [add_comm] using Nat.add_le_add_left hv 1
  have hp : 0 < i := by
    by_contra! h
    have hi0 : i = 0 := by omega
    simp [hi0] at he
  unfold CatalogueEntry.lineOrder
  refine List.mem_filterMap.mpr ⟨i - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hp]
  change (Sum.elim (fun _ => none) (fun t => some t.val)
    ((π^[i]) (.inl 0))) = some t.val
  rw [← Equiv.Perm.coe_pow, he]
  rfl

/-- If all vertices are on the open electron line, `lineOrder` has as many members as there are
vertices. -/
theorem order_length {v : ℕ} (s : CatalogueEntry v)
    (hs : ∀ i : Fin s.N, ∃ t : Wick.FermionVertex s.kinds,
      t.val = i ∧ s.C.1.1.SameCycle (.inl 0) (.inr t)) :
    s.lineOrder.length = s.N := by
  have hu : s.lineOrder.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨t, rfl, ht⟩ := hs i
    exact List.mem_toFinset.mpr (mem_order_of_cycle s t ht)
  apply le_antisymm
  · simpa only [CatalogueEntry.lineOrder, List.length_range] using
      (List.length_filterMap_le (l := List.range s.N)
        (f := fun j => Sum.elim (fun _ => none) (fun t => some t.val)
          ((s.C.1.1.symm^[j+1]) (.inl 0))))
  · simpa only [hu, Finset.card_univ, Fintype.card_fin] using List.toFinset_card_le s.lineOrder

/-- A singleton code gives exactly one vertex when the fermion line covers the graph. -/
private theorem tree_size {v n : ℕ} {b : Bool} {s : CatalogueEntry v}
    (hs : ∀ i : Fin s.N, ∃ t : Wick.FermionVertex s.kinds,
      t.val = i ∧ s.C.1.1.SameCycle (.inl 0) (.inr t))
    (hc : s.code = treeCode b n) : s.N = 1 := by
  have hlen := congrArg List.length hc
  simpa only [CatalogueEntry.code, List.length_map, treeCode, List.length_cons,
    List.length_nil, Nat.zero_add, order_length s hs] using hlen

/-- The self-energy graph without photons. -/
private def selfTreeSample (n : ℕ) : CatalogueEntry 0 :=
  ⟨1, oneVertex .fermionCt, selfEnergyTree, fun _ => n - 1⟩

/-- A table member retains irreducibility, openness, and the table's degree. -/
private theorem table_props {k : ℕ} {T : QED.OrderNine.Campaign.Source.Table 1 0 k}
    {s : CatalogueEntry 0}
    (hs : s ∈ openRows T) : IsOnePI s.C ∧ IsOpenSelfEnergy s.C ∧ Graded.gradedOrder s.kinds s.g =
        k := by
  unfold openRows at hs
  obtain ⟨N, _, hN⟩ := List.mem_flatMap.mp hs
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hN
  exact ⟨row.irreducible, of_decide_eq_true (List.mem_filter.mp hr).2, row.degree⟩

/-- At first order the small catalogue contains only open graphs of degree two. -/
private theorem first_order_props {s : CatalogueEntry 0} (hs : s ∈ selfEnergyCatalogue 1) :
    IsOnePI s.C ∧ IsOpenSelfEnergy s.C ∧ Graded.gradedOrder s.kinds s.g = 2 := by
  change s ∈ firstRows 1 .fermionCt ++ firstRows 2 .gauge at hs
  have unpack {N : ℕ} {k : Wick.VertexKind} (h : s ∈ firstRows N k) :
      ∃ C : Contraction 1 0 (fun _ : Fin N => k), s = ⟨N, fun _ => k, C, 0⟩ ∧
        IsOnePI C ∧ IsOpenSelfEnergy C := by
    unfold firstRows at h
    obtain ⟨hmem, hf⟩ := List.mem_filter.mp h
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hmem
    have hh := of_decide_eq_true hf
    exact ⟨C, rfl, hh.1, hh.2.1⟩
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨C, rfl, hi, ho⟩ := unpack h
    refine ⟨hi, ho, ?_⟩
    change Graded.gradedOrder (oneVertex .fermionCt) 0 = 2
    decide +kernel
  · obtain ⟨C, rfl, hi, ho⟩ := unpack h
    refine ⟨hi, ho, ?_⟩
    change Graded.gradedOrder (fun _ : Fin 2 => Wick.VertexKind.gauge) 0 = 2
    decide +kernel

/-- Each self-energy graph of the catalogue is irreducible, has one open line and no closed loop,
and has the order `2 n` in `e`. -/
theorem self_catalogue_props {n : ℕ} (hn : IsOrderFor .self n)
    {s : CatalogueEntry 0} (hs : s ∈ selfEnergyCatalogue n) :
    IsOnePI s.C ∧ IsOpenSelfEnergy s.C ∧ Graded.gradedOrder s.kinds s.g = 2 * n := by
  have hlo := hn.1
  have hhi : n ≤ 3 := hn.2
  obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · exact first_order_props hs
  · exact table_props (T := SigmaTwo.table) hs
  · exact table_props (T := Sigma.table) hs

/-- The degree of the self-energy tree fixes its counterterm level. -/
private theorem self_tree_grading {g : Graded.Grading (oneVertex .fermionCt)} {n : ℕ}
    (hg : Graded.gradedOrder (oneVertex .fermionCt) g = 2 * n) :
    g = fun _ => n - 1 := by
  funext t
  have hs : ∑ s : Graded.CtVertex (oneVertex .fermionCt), 2 * g s = 2 * g t :=
    Fintype.sum_eq_single t fun s hst => (hst (Subtype.ext (Subsingleton.elim _ _))).elim
  simp only [Graded.gradedOrder, Fin.sum_univ_one, Wick.VertexKind.order, hs] at hg
  omega

/-- A one-vertex 1PI self-energy of the given degree is the electron counterterm tree. -/
private theorem self_tree_eq {s : CatalogueEntry 0} {n : ℕ} (hN : s.N = 1)
    (hi : IsOnePI s.C) (hg : Graded.gradedOrder s.kinds s.g = 2 * n) :
    s = selfTreeSample n := by
  obtain ⟨N, κ, C, g⟩ := s
  change N = 1 at hN
  subst N
  change IsOnePI C at hi
  change Graded.gradedOrder κ g = 2 * n at hg
  obtain ⟨k, rfl⟩ : ∃ k, κ = oneVertex k := ⟨κ 0, eq_oneVertex κ⟩
  have hk : k = .fermionCt := by
    by_contra h
    exact not_isOnePI_oneVertex_selfEnergy h C hi
  subst k
  have hrep := (isOnePI_iff_eq_selfEnergyTree C).mp hi
  have hgrade := self_tree_grading hg
  subst C
  subst g
  rfl

/-- The zero-loop self-energy value is the electron vertex factor at its level. -/
private theorem graded_self_tree_value (P : Params) (D : Ct) (ε : ℝ) (level : ℕ)
    (p : Momentum) (i j : Fin 4) :
    Graded.contractionValue {P with ε := ε} (flavors P) D selfEnergyTree (fun _ => level)
      ![p] ![p] ![] ![i] ![j] ![] =
        -Complex.I * ((((P.e : ℂ) ^ (2 * (level + 1)) * (D.d₂ electron level : ℂ)) •
          Dirac.slash p + ((P.e : ℂ) ^ (2 * (level + 1)) * (D.dm electron level : ℂ) *
          (P.m : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) i j) := by
  let Q : Params := {P with ε := ε}
  let T := ctParamsLevel Q (flavors P) D level
  have hR := Lepton.Proof.reaches_of_one_zero
    (show ∑ t : Fin 1, ((oneVertex .fermionCt) t).order ≤ 3 by decide) selfEnergyTree
    ((isOnePI_iff_eq_selfEnergyTree selfEnergyTree).mpr rfl)
  have hloops : loopCount selfEnergyTree ≤ 1 := by
    simp [loopCount, Finset.univ_eq_empty]
  rw [GradedProof.contractionValue_eq_of_grading Q T (flavors P) D selfEnergyTree
    (fun t _ => hR t) (fun _ => level) rfl rfl rfl rfl (fun _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl)]
  rw [GradedProof.lepton_contractionValue₂_eq_of_reaches T (flavors P) rfl _ hR,
    TwoLoop.contractionValue₂_eq_contractionValue_of_loopCount_le_one T _ hloops,
    WickModel.contractionValue_selfEnergyTree]
  simp [T, Q, ctParamsLevel, show (flavors P).openLine = electron from rfl,
    show (flavors P).mass electron = P.m from rfl]

/-- The bridge trace is the rest-spin trace used for the zero-loop matrix. -/
private theorem self_trace_eq (A : Matrix (Fin 4) (Fin 4) ℂ) : restTrace A = Shares.restOf A := by
  unfold restTrace Shares.restOf sdRestSpinSum
  rw [Matrix.trace_mul_comm]

/-- The rest trace of a single electron contact reads the mass and time components. -/
private theorem self_tree_projection (a b : ℂ) (m z : ℝ) :
    restTrace (-(a • Dirac.slash (restMomentum (m*z)) +
      (b * (m : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) =
      (m : ℂ) * ((z : ℂ) * a - b) := by
  rw [self_trace_eq, neg_add, ← neg_smul, ← neg_smul, Shares.rest_add, Shares.rest_smul,
    Shares.rest_smul, show restMomentum (m*z) = Shares.still (m*z) from rfl,
    Shares.rest_slash, Shares.rest_one, Complex.ofReal_mul]
  ring

/-- The powers of the loop normalization cancel in a positive-degree counterterm. -/
private theorem scaled_ct (P : Params) (d : Fields → ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    loopFactor P ^ n * countertermCoeff d n = (P.e : ℂ) ^ (2 * n) * (d electron (n - 1) : ℂ) := by
  simp only [loopFactor, countertermCoeff, ite_eq_right (Nat.ne_of_gt hn), div_pow, pow_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : (16 * (Real.pi : ℂ) ^ 2) ^ n ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  rw [← mul_assoc, div_mul_cancel₀ _ h]

/-- The self-energy tree contributes the prescribed mass and field counterterms. -/
private theorem self_tree_value (P : Params) (D : Ct) (z ε : ℝ) {n : ℕ} (hn : 0 < n) :
    entrySelfEnergy P D (selfTreeSample n) z ε = unitFactor P .self n * treeValue D .self z n := by
  let c : ℂ := (P.e : ℂ) ^ (2 * n)
  let p := restMomentum (P.m*z)
  have hs : n - 1 + 1 = n := by omega
  have hI : (1 / Complex.I) * (-Complex.I) = (-1 : ℂ) := by field_simp
  have hm : (Matrix.of fun i j => (1 / Complex.I) *
      Graded.contractionValue {P with ε := ε} (flavors P) D selfEnergyTree
        (fun _ => n - 1) ![p] ![p] ![] ![i] ![j] ![]) =
      -((c * (D.d₂ electron (n - 1) : ℂ)) • Dirac.slash p +
        ((c * (D.dm electron (n - 1) : ℂ)) * (P.m : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    ext i j
    rw [Matrix.of_apply, graded_self_tree_value, hs, ← mul_assoc, hI, neg_one_mul]
    rfl
  simp only [entrySelfEnergy, selfTreeSample]
  rw [show restMomentum (P.m*z) = p from rfl, hm,
    show p = restMomentum (P.m*z) from rfl, self_tree_projection]
  change (P.m : ℂ) * ((z : ℂ) * (c * D.d₂ electron (n-1)) - c * D.dm electron (n-1)) =
    (-(P.m : ℂ) * loopFactor P ^ n) * (countertermCoeff D.dm n - (z : ℂ) * countertermCoeff D.d₂ n)
  dsimp only [c]
  rw [← scaled_ct P D.dm hn, ← scaled_ct P D.d₂ hn]
  ring

/-- The vertex graph without photons. -/
private def vertexTreeSample (n : ℕ) : CatalogueEntry 1 :=
  ⟨1, seKTree, seTree, fun _ => n - 1⟩

/-- The standard catalogue for one charge-counterterm vertex is a singleton. -/
private theorem standard_vertex_tree {κ : Fin 1 → Wick.VertexKind}
    (hk : κ = seKTree) {C : Contraction 1 1 κ} (hC : C ∈ OpenCatalogue.standard κ)
    {g : Graded.Grading κ} {n : ℕ} (hg : ∀ t, g t = n - 1) :
    (⟨1, κ, C, g⟩ : CatalogueEntry 1) = vertexTreeSample n := by
  subst κ
  have hstd : OpenCatalogue.standard seKTree = [seTree] := by decide +kernel
  rw [hstd, List.mem_singleton] at hC
  subst C
  have he : g = fun _ => n - 1 := funext hg
  subst g
  rfl

/-- The singleton vertex code selects the charge counterterm of the given degree. -/
private theorem vertex_tree_eq {n : ℕ} (hn : 1 ≤ n) {s : CatalogueEntry 1}
    (hs : s ∈ vertexCatalogue n) (hc : s.code = treeCode true n) : s = vertexTreeSample n := by
  unfold vertexCatalogue at hs
  obtain ⟨N, _, hN⟩ := List.mem_flatMap.mp hs
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hN
  have hprops := OpenCatalogue.entry_props (K := 2*n+1) (by omega) R hR
  have hsize := tree_size (isOpenLineOnly_of_seLine hprops.2.1) hc
  change N = 1 at hsize
  subst N
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp hR
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h
  have hc0 : w 0 = 2*n+1 := by
    simpa only [Fin.sum_univ_one] using ((OpenCatalogue.mem_codes w).mp hw).2
  have hwc (i : Fin 1) : w i = 2*n+1 := Subsingleton.elim i 0 ▸ hc0
  have hk : OpenCatalogue.kinds w = seKTree := by
    funext i
    change OpenCatalogue.kind (w i) = .gaugeCt
    have hne : 2*n+1 ≠ 1 := by omega
    have hodd : (2*n+1) % 2 ≠ 0 := by omega
    simp only [hwc, OpenCatalogue.kind, ite_eq_right hne, ite_eq_right hodd]
  apply standard_vertex_tree hk hC
  intro t
  change w t.val / 2 - 1 = n - 1
  rw [hwc]
  omega

/-- After division by i, the vertex tree is a constant gamma vertex. -/
private theorem vertex_tree_value (P : Params) (D : Ct) {n : ℕ} (hn : 0 < n) :
    entryVertex P D (vertexTreeSample n) =
      gammaVertex ((P.e : ℂ) * ((P.e : ℂ) ^ (2 * n) * (D.d₁ electron (n-1) : ℂ))) := by
  have hs : n - 1 + 1 = n := by omega
  have hI : (1 / Complex.I) * Complex.I = 1 := by field_simp
  funext ε p' p μ
  ext i j
  change (Matrix.of fun a b => (1 / Complex.I) *
    Graded.contractionValue {P with ε := ε} (flavors P) D seTree (fun _ => n-1)
      (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => a) (fun _ => b) (fun _ => μ)) i j =
    (((P.e : ℂ) * ((P.e : ℂ) ^ (2 * n) * (D.d₁ electron (n-1) : ℂ))) • Dirac.gamma μ) i j
  rw [Matrix.of_apply, single_tree, hs]
  change (1 / Complex.I) * (Complex.I *
    ((P.e ^ (2*n) * D.d₁ electron (n-1) * P.e : ℝ) : ℂ) * Dirac.gamma μ i j) = _
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, hI, one_mul]
  ring

/-- The normalized trace of the temporal gamma matrix equals one. -/
private theorem trace_gamma_time : restTrace (Dirac.gamma 0) = 1 := by
  simp [restTrace, sdRestSpinSum, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Dirac.gamma]
  norm_num

/-- The temporal projection reads the scalar coefficient of a constant gamma vertex. -/
private theorem temporal_gamma (m : ℝ) (c : ℂ) (ε : ℝ) : chargeTrace m (gammaVertex c) ε = c := by
  change restTrace (c • Dirac.gamma 0) = c
  have hc : restTrace (c • Dirac.gamma 0) = c * restTrace (Dirac.gamma 0) := by
    simp only [restTrace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  rw [hc, trace_gamma_time, mul_one]

/-- The graphs without photons: their self-energy, their charge, and their magnetic moment, which
is zero. -/
theorem entry_treeCode : EntryTreeCode := by
  intro P D hP
  constructor
  · intro n hn s hs hc z _ ε _
    obtain ⟨hi, ho, hg⟩ := self_catalogue_props hn hs
    rw [self_tree_eq (tree_size ho hc) hi hg, self_tree_value P D z ε hn.1]
  · intro n hn _ s hs hc
    rw [vertex_tree_eq hn hs hc, vertex_tree_value P D hn]
    constructor
    · intro ε _
      rw [temporal_gamma]
      change (P.e : ℂ) * ((P.e : ℂ) ^ (2 * n) * D.d₁ electron (n-1)) =
        ((P.e : ℂ) * loopFactor P ^ n) * (unitCoefficients n + countertermCoeff D.d₁ n)
      simp only [unitCoefficients, ite_eq_right (Nat.ne_of_gt hn), zero_add, mul_assoc,
          scaled_ct P D.d₁ hn]
    · exact Soft.element hP.hm _

end

end QED.FourLoop.GroupV.Link
