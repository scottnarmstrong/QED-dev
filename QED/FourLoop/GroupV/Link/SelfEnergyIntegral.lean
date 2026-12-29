/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.EntryPointwise
public import QED.FourLoop.GroupV.Link.BareEntries
public import QED.FourLoop.GroupV.Link.SelfEnergyMatch

/-!
# The self-energy of a graph is the integral of its word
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

section MatrixParts

variable {m : ℕ} {κ : Fin (m+1) → Wick.VertexKind} {C : Contraction 1 0 κ}

variable {B : SelfBackbone C} {hk : ∀ t, κ t ≠ .photonCt} {g : Graded.Grading κ}

variable {u : PlacedWord} {r : Contacts}

variable (X : SelfMatch B hk g u r)

/-- The factor of the vertex `j` of the graph and of the line after it. -/
private def SelfMatch.expandedFactor (P : Params) (D : Ct) (b ε : ℝ) (y : Fin u.photonCount →
    Momentum)
    (σ : Fin u.photonCount → Fin 4) (j : ℕ) : SeSpinMatrix :=
  if hj : j < m+1 then (if he : j < m then X.E P b ε y ⟨j,he⟩ else 1) *
      X.G P D b ε y σ ⟨j,hj⟩ else 1

/-- The factors of a vertex of the word and of the counterterms after it. -/
private def SelfMatch.blockFactors (P : Params) (D : Ct) (b ε : ℝ) (y : Fin u.photonCount →
    Momentum)
    (σ : ↥u.photons → Fin 4) (i : Fin (u.sites.zip r).length) : List SeSpinMatrix :=
  let V := SelfMatch.siteVertex P D σ i
  let E := SelfMatch.siteProp (u := u) P b ε y i
  if i.val+1 = u.sites.length then [V] else
    (E * V) :: (contactsAt r i).2.map (fun k => E * SelfMatch.siteContact (u := u) P D b y i k)

/-- A site's expanded factors are its gauge vertex and the consecutive contact factors. -/
private theorem SelfMatch.expanded_block (P : Params) (D : Ct) (b ε : ℝ) (y : Fin u.photonCount →
    Momentum)
    (σ : Fin u.photonCount → Fin 4) (i : Fin (u.sites.zip r).length) :
    (List.ofFn fun k : Fin (expandBlock (u.sites.zip r)[i.val]).length =>
      X.expandedFactor P D b ε y σ (blockStart expandBlock (u.sites.zip r) i + k.val)) =
        SelfMatch.blockFactors P D b ε y (σ ∘ X.number) i := by
  let l := u.sites.zip r
  have hlen : (expandBlock l[i.val]).length = (contactsAt r i).2.length+1 := by
    change (expandBlock (u.sites.zip r)[i.val]).length = _
    rw [zip_site u r i]
    simp [expandBlock, Nat.add_comm]
  have hb (k : Fin (expandBlock l[i.val]).length) :
      blockStart expandBlock l i + k.val < m+1 := by
    have H : blockStart expandBlock l i + k.val < (nodes u r).length :=
      block_lt_length expandBlock l i k
    rwa [X.length] at H
  by_cases hlast : i.val+1 = u.sites.length
  · have hnil := X.last_contacts i hlast
    have hz : (expandBlock l[i.val]).length = 1 := by simp [hlen, hnil]
    rw [SelfMatch.blockFactors, ite_eq_left hlast]
    apply List.ext_getElem
    · simpa only [List.length_ofFn, List.length_singleton] using hz
    · intro k hk₁ hk₂
      have hv : k = 0 := by
        have hlt : k < 1 := hk₂
        omega
      subst k
      rw [List.getElem_ofFn, List.getElem_cons_zero]
      let k : Fin (expandBlock l[i.val]).length := ⟨0, by rw [hz]; decide⟩
      let j := blockStart expandBlock l i + k.val
      have hj : j < m+1 := hb k
      have hnogap : ¬j < m := fun H => ((X.block_has_gap i k).mp H) hlast
      change X.expandedFactor P D b ε y σ j = _
      rw [SelfMatch.expandedFactor, dite_eq_left hj, dite_eq_right hnogap, one_mul]
      exact X.vertex_at_block P D b ε y σ i ⟨j,hj⟩ (Nat.add_zero _)
  · rw [SelfMatch.blockFactors, ite_eq_right hlast]
    apply List.ext_getElem
    · simpa only [List.length_ofFn, List.length_cons, List.length_map] using hlen
    · intro k hk₁ hk₂
      rw [List.getElem_ofFn]
      let ki : Fin (expandBlock l[i.val]).length := ⟨k, by simpa only [List.length_ofFn] using hk₁⟩
      let j := blockStart expandBlock l i + ki.val
      have hg : j < m := (X.block_has_gap i ki).mpr hlast
      have hj : j < m+1 := hb ki
      change X.expandedFactor P D b ε y σ j = _
      rw [SelfMatch.expandedFactor, dite_eq_left hj, dite_eq_left hg,
        X.gap_at_block P b ε y i ki ⟨j,hg⟩ rfl]
      cases k with
      | zero =>
        rw [List.getElem_cons_zero, X.vertex_at_block P D b ε y σ i ⟨j,hj⟩ (Nat.add_zero _)]
      | succ k =>
        simp only [List.getElem_cons_succ, List.getElem_map]
        have hk₃ : ki.val-1 < (contactsAt r i).2.length := by
          have hh : k+1 < (expandBlock l[i.val]).length := ki.isLt
          rw [hlen] at hh
          change k+1-1 < _
          omega
        rw [X.vertex_at_contact P D b ε y σ i ki (Nat.succ_pos _) ⟨j,hj⟩ rfl hk₃]
        rfl

/-- The reverse product in one block multiplies its electron string by its gauge vertex. -/
private theorem SelfMatch.blockFactors_prod (P : Params) (D : Ct) (b ε : ℝ) (y :
    Fin u.photonCount → Momentum)
    (σ : ↥u.photons → Fin 4) (i : Fin (u.sites.zip r).length) :
    (SelfMatch.blockFactors P D b ε y σ i).reverse.prod =
      if i.val+1 = u.sites.length then SelfMatch.siteVertex P D σ i else
        (physicalLine P D r ε i (lineMomentum u b (unrotatedMomenta u.photonCount y) i)
            (transferCoeff u i) 0).fst *
          SelfMatch.siteVertex P D σ i := by
  by_cases hi : i.val+1 = u.sites.length
  · simp [SelfMatch.blockFactors, hi]
  · simp only [SelfMatch.blockFactors, hi, ite_false, List.reverse_cons, List.prod_append,
      List.prod_cons,
      List.prod_nil, mul_one]
    rw [← mul_assoc, reverse_contacts]
    simp only [physicalLine, fst_string, SelfMatch.siteProp, SelfMatch.siteContact]

/-- The full ordered product regroups by the sites of the decorated key. -/
private theorem SelfMatch.word_product (P : Params) (D : Ct) (b ε : ℝ) (y : Fin u.photonCount →
    Momentum)
    (σ : Fin u.photonCount → Fin 4) :
    lineProd m (X.G P D b ε y σ) (X.E P b ε y) =
      (List.ofFn fun i : Fin u.sites.length =>
        let σ' := σ ∘ X.number
        let a := match u.sites.get i with
          | none => 0
          | some l => if hl : l ∈ u.photons then σ' ⟨l,hl⟩ else 0
        let V : SeSpinMatrix := vertexFactor P D r i • Dirac.gamma a
        if i.val+1 = u.sites.length then V else
          (physicalLine P D r ε i (lineMomentum u b (unrotatedMomenta u.photonCount y) i)
              (transferCoeff u i) 0).fst * V).reverse.prod := by
  rw [lineProd_reverse]
  have hlist : (List.ofFn fun j : Fin (m+1) =>
      (if hj : j.val < m then X.E P b ε y ⟨j.val,hj⟩ else 1) * X.G P D b ε y σ j) =
      (List.range' 0 (nodes u r).length).map (X.expandedFactor P D b ε y σ) := by
    rw [X.length, range_map_ofFn]
    congr 1
    funext j
    simp only [zero_add, SelfMatch.expandedFactor, j.isLt, dite_true]
  rw [hlist]
  change (((List.range' 0 (((u.sites.zip r).flatMap expandBlock).length)).map
      (X.expandedFactor P D b ε y σ)).reverse.prod) = _
  rw [ofFn_flatMap]
  simp only [zero_add, X.expanded_block, reverse_flatten_prod, List.map_ofFn, Function.comp_def,
    SelfMatch.blockFactors_prod]
  congr 2
  apply List.ext_getElem
  · simp [X.decoration]
  · intro i hi hj
    simp only [List.getElem_ofFn]
    rfl

/-- The contracted first component is the sum of the open-line matrix products. -/
private theorem SelfMatch.matrix_fst (P : Params) (D : Ct) (b ε : ℝ) (y : Fin u.photonCount →
    Momentum) :
    (lineMatrix u b (unrotatedMomenta u.photonCount y) (vertexFactor P D r) (physicalLine P D r ε)
        0 0).fst =
      ∑ σ : Fin u.photonCount → Fin 4, (∏ i, sdTraceMetricSign (σ i)) •
        lineProd m (X.G P D b ε y σ) (X.E P b ε y) := by
  unfold lineMatrix
  rw [TrivSqZeroExt.fst_sum]
  let e : (Fin u.photonCount → Fin 4) ≃ (↥u.photons → Fin 4) :=
    Equiv.arrowCongr X.number.symm (Equiv.refl _)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he : e σ = σ ∘ X.number := rfl
  rw [he, TrivSqZeroExt.fst_smul, fst_list_prod, List.map_reverse, List.map_ofFn,
    ← X.number.prod_comp (fun i => sdTraceMetricSign (σ i)), X.word_product]
  congr 3
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  split_ifs <;> rfl

/-- The regulated propagator of the photon `i`. -/
private def SelfMatch.photonCoeff (P : Params) (ε : ℝ) (y : Fin u.photonCount → Momentum) (i :
    Fin u.photonCount) : ℂ :=
  (1 / Complex.I) * photonDifference P ε (cmom (-y i))

/-- The oriented photon factors are the scalar Pauli–Villars factors times the metric. -/
private theorem SelfMatch.photon_product (P : Params) (b ε : ℝ) (y : Fin u.photonCount → Momentum)
    (lor : Wick.PhotonSlot κ → Fin 4) :
    (∏ f : PhotonLine C, (1 / Complex.I) * OneLoop.photonPropagator P.mγ P.Λ ε
      (B.route hk X.lines (restMomentum b) y (.inr f)) (lor f.val) (lor f.head)) =
      ∏ i, SelfMatch.photonCoeff P ε y i *
        ((Minkowski.metric (lor (X.lines i).val) (lor (X.lines i).head) : ℝ) : ℂ) := by
  rw [← X.lines.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [photonPropagator_eq_metric_mul, B.route_photon]
  have h :
      photonScalar P.mγ P.Λ ε (B.sign hk (X.lines i) • y i) =
        photonScalar P.mγ P.Λ ε (y i) := by
    unfold SelfBackbone.sign
    split_ifs <;> simp [neg_smul, photonScalar_neg]
  rw [h, photonScalar_cast, SelfMatch.photonCoeff]
  ring

/-- At real momenta the amplitude factors into photon scalars and the bridge matrix. -/
private theorem SelfMatch.regulated_formula (P : Params) (D : Ct) (ho : IsOpenSelfEnergy C)
    (b ε : ℝ) (y : Fin u.photonCount → Momentum) (i j : Fin 4) :
    Graded.regulatedAmplitude {P with ε := ε} (flavors P) D C g ![restMomentum b] ![]
      (B.route hk X.lines (restMomentum b) y) ![i] ![j] ![] =
      ((∏ t : ↥u.photons, (1 / Complex.I) * photonDifference P ε (unrotatedMomenta u.photonCount y
          t.val)) •
        (lineMatrix u b (unrotatedMomenta u.photonCount y) (vertexFactor P D r) (physicalLine P D r
            ε) 0 0).fst) i j := by
  have hs := spin_sum {P with ε := ε} D ho hk B g (restMomentum b)
    (B.route hk X.lines (restMomentum b) y) i j
  rw [show flavors {P with ε := ε} = flavors P from rfl] at hs
  rw [hs]
  have hp (lor : Wick.PhotonSlot κ → Fin 4) := X.photon_product P b ε y lor
  simp only [hp]
  rw [diagonal_sum X.lines, X.matrix_fst]
  have he : (∏ t : ↥u.photons, (1 / Complex.I) * photonDifference P ε (unrotatedMomenta
      u.photonCount y t.val)) =
      ∏ k, SelfMatch.photonCoeff P ε y k := by
    rw [← X.number.prod_comp]
    exact Finset.prod_congr rfl fun t _ =>
        by rw [SelfMatch.photonCoeff, realMom_tag u X.tags X.bound]; rfl
  rw [he]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rfl

end MatrixParts

/-- Integration commutes with the spin trace of an entrywise integrable matrix. -/
private theorem joint_selfTrace {L : ℕ} (F : (Fin L → Momentum) → SeSpinMatrix)
    (hF : ∀ i j, TwoLoop.jointEnergyFirstIntegrable L fun y => F y i j) :
    TwoLoop.jointEnergyFirstIntegrable L (fun y => restTrace ((1 / Complex.I) • F y)) ∧
    restTrace (Matrix.of fun i j => (1 / Complex.I) *
      TwoLoop.jointEnergyFirstIntegral L (fun y => F y i j)) =
        TwoLoop.jointEnergyFirstIntegral L (fun y => restTrace ((1 / Complex.I) • F y)) := by
  let w : Fin 4 × Fin 4 → ℂ := fun ij =>
    (sdRestSpinSum ij.1 ij.2 * (1 / Complex.I)) / 4
  let G : Fin 4 × Fin 4 → (Fin L → Momentum) → ℂ := fun ij y => F y ij.2 ij.1
  have h (A : SeSpinMatrix) :
      restTrace ((1 / Complex.I) • A) = ∑ ij, w ij * A ij.2 ij.1 := by
    simp only [restTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_div, Fintype.sum_prod_type, w]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [h]
  refine ⟨GradedProof.SE2.jointEnergyFirstIntegrable_sum _ w G (fun ij _ => hF ij.2 ij.1), ?_⟩
  rw [GradedProof.SE2.jointEnergyFirstIntegral_sum _ w G (fun ij _ => hF ij.2 ij.1)]
  exact h (Matrix.of fun i j => TwoLoop.jointEnergyFirstIntegral L (fun y => F y i j))

/-- The spin trace is complex linear in the matrix entries. -/
private theorem selfTrace_smul (c : ℂ) (A : SeSpinMatrix) :
    restTrace (c • A) = c * restTrace A := by
  rw [restTrace, Matrix.mul_smul, Matrix.trace_smul, restTrace, smul_eq_mul]
  ring

/-- The expansion parameter `x = e²/(16π²)`. -/
private def loopFactor_aux (L : ℕ) : ℂ := (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹

private theorem phase_eq (L : ℕ) :
    (1 / Complex.I) / (2 * (Real.pi : ℂ)) ^ (4 * L) =
      (1 / Complex.I) * loopFactor_aux L := by
  simp only [loopFactor_aux, div_eq_mul_inv, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat]

private theorem project_self (f : Fin 3 → Fin 4 → SeCtDual) :
    projection .self f = restTrace (f 0 0).fst := rfl

section MatchedEntry

variable {m : ℕ} {κ : Fin (m+1) → Wick.VertexKind} {C : Contraction 1 0 κ}

variable {B : SelfBackbone C} {hk : ∀ t, κ t ≠ .photonCt} {g : Graded.Grading κ}

variable {u : PlacedWord} {r : Contacts}

variable (X : SelfMatch B hk g u r)

/-- The integrand of the graph as a matrix. -/
private def SelfMatch.routedMatrix (P : Params) (D : Ct) (b ε : ℝ) (y : Fin u.photonCount →
    Momentum) :
    SeSpinMatrix :=
  Matrix.of fun i j => routedIntegrand {P with ε := ε} (flavors P) D C g u.photonCount
    ![restMomentum b] ![] (B.route hk X.lines (restMomentum b) y) ![i] ![j] ![]

/-- The real kernel is the normalized spin trace of the rerouted contraction integrand. -/
private theorem SelfMatch.directed_trace (P : Params) (D : Ct) (ho : IsOpenSelfEnergy C)
    (z ε : ℝ) (y : Fin u.photonCount → Momentum) :
    unrotatedIntegrand P D .self z u r ε y = restTrace ((1 / Complex.I) • X.routedMatrix P D
        (P.m*z) ε y) := by
  have hm : X.routedMatrix P D (P.m*z) ε y =
      (loopFactor_aux u.photonCount * ∏ t : ↥u.photons,
          (1 / Complex.I) * photonDifference P ε (unrotatedMomenta u.photonCount y t.val)) •
        (lineMatrix u (P.m*z) (unrotatedMomenta u.photonCount y) (vertexFactor P D r) (physicalLine
            P D r ε) 0 0).fst := by
    ext i j
    simp only [SelfMatch.routedMatrix, Matrix.of_apply, routedIntegrand, X.regulated_formula P D ho,
      loopFactor_aux, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hm, smul_smul, selfTrace_smul, unrotatedIntegrand, physicalKernel, phase_eq, project_self]
  ring

/-- The self-energy entry uses the energy-first integrals of the routed matrix entries. -/
private theorem SelfMatch.matrix_integrals (P : Params) (D : Ct) (hP : Physical P)
    (hC : IsOnePI C) (ho : IsOpenSelfEnergy C) (z ε : ℝ) (hε : 0 < ε) :
    entrySelfEnergy P D (⟨m+1, κ, C, g⟩ : CatalogueEntry 0) z ε =
      restTrace (Matrix.of fun i j => (1 / Complex.I) *
        jointEnergyFirstIntegral u.photonCount (fun y => X.routedMatrix P D (P.m*z) ε y i j)) := by
  unfold entrySelfEnergy
  apply congrArg restTrace
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply, SelfMatch.routedMatrix]
  exact congrArg ((1 / Complex.I) * ·)
    (routed_entry P D hP hC ho hk B X.lines g (restMomentum (P.m*z)) ε hε i j).2

include X in
/-- The energy-first comparison follows entrywise and then passes through the trace. -/
private theorem SelfMatch.integral_formula (P : Params) (D : Ct) (hP : Physical P)
    (hC : IsOnePI C) (ho : IsOpenSelfEnergy C) (z ε : ℝ) (hε : 0 < ε) :
    jointEnergyFirstIntegrable u.photonCount (unrotatedIntegrand P D .self z u r ε) ∧
      entrySelfEnergy P D (⟨m+1, κ, C, g⟩ : CatalogueEntry 0) z ε =
        jointEnergyFirstIntegral u.photonCount (unrotatedIntegrand P D .self z u r ε) := by
  let A := X.routedMatrix P D (P.m*z) ε
  have hA (i j : Fin 4) := routed_entry P D hP hC ho hk B X.lines g (restMomentum (P.m*z)) ε hε i j
  have hi (i j : Fin 4) : jointEnergyFirstIntegrable u.photonCount (fun y => A y i j) := (hA i j).1
  have ht := joint_selfTrace A hi
  have he : unrotatedIntegrand P D .self z u r ε = fun y => restTrace ((1 / Complex.I) • A y) :=
    funext (X.directed_trace P D ho z ε)
  exact ⟨Eq.mpr (congrArg (jointEnergyFirstIntegrable u.photonCount) he) ht.1,
    (X.matrix_integrals P D hP hC ho z ε hε).trans
      (ht.2.trans (congrArg (jointEnergyFirstIntegral u.photonCount) he.symm))⟩

end MatchedEntry

/-! ## Wiring from the catalogue code -/

/-- Two different endpoint positions give one open photon exactly between the two endpoints. -/
private theorem label_prefix {m : ℕ} {u : PlacedWord} {r : Contacts}
    (hl : (nodes u r).length = m+1) (l : Photon) (a b : Fin (m+1)) (hne : a ≠ b)
    (hread : ∀ i : Fin (m+1), (readNode u r i).2 = some l ↔ i = a ∨ i = b) (j : ℕ) :
    (((nodes u r).take (j+1)).map Prod.snd).count (some l) = 1 ↔
      min a.val b.val ≤ j ∧ j < max a.val b.val := by
  let v := (nodes u r).map Prod.snd
  have hv : v.length = m+1 := by simpa [v] using hl
  let ac := a.cast hv.symm
  let bc := b.cast hv.symm
  have he (i : Fin v.length) : v[i] = some l ↔ i = ac ∨ i = bc := by
    have hi : i.val < (nodes u r).length := by simpa [v] using i.isLt
    have hep := hread (i.cast hv)
    unfold readNode at hep
    rw [Fin.val_cast, List.getElem?_eq_getElem hi, Option.getD_some] at hep
    change ((nodes u r).map Prod.snd)[i.val] = _ ↔ _
    rw [List.getElem_map]
    simpa only [Fin.ext_iff, Fin.val_cast, ac, bc] using hep
  rw [List.map_take]
  change (v.take (j+1)).count (some l) = 1 ↔ _
  rw [count_take_positions]
  simp_rw [he]
  have hf : (Finset.univ.filter fun i : Fin v.length => i.val < j+1 ∧ (i = ac ∨ i = bc)) =
      ({ac,bc} : Finset (Fin v.length)).filter (fun i => i.val < j+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    exact and_comm
  rw [hf]
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [min_eq_left (show a.val ≤ b.val from hab.le), max_eq_right (show a.val ≤ b.val from hab.le)]
    exact filter_pair_card_one ac bc hab j
  · rw [Finset.pair_comm, min_eq_right (show b.val ≤ a.val from hba.le),
      max_eq_left (show b.val ≤ a.val from hba.le)]
    exact filter_pair_card_one bc ac hba j

/-- The self-energy catalogue keys are unmarked proper words. -/
private theorem self_fits {n : ℕ} {u : PlacedWord} {r : Contacts} (hm : IsEntry .self n u r) :
    u.IsFor .self := by
  have h := (Finset.mem_filter.mp hm.2.2.1).1
  unfold placedWords at h
  obtain ⟨w, hw, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
  have hp' : p = none := by simpa [places, isVertex] using hp
  subst p
  have hw' := (Finset.mem_filter.mp hw).2
  rw [← he]
  exact ⟨by simpa only [PlacedWord.photons, hw'.2.1] using hw', trivial, rfl⟩

section Code

variable {m : ℕ} {κ : Fin (m+1) → Wick.VertexKind} {C : Contraction 1 0 κ}

/-- A self-energy graph as an entry of the catalogue. -/
private abbrev selfSample (C : Contraction 1 0 κ) (g : Graded.Grading κ) : CatalogueEntry 0 :=
  ⟨m+1, κ, C, g⟩

/-- The code gives the cost and one-based partner number at every vertex position. -/
private theorem self_code_at (B : SelfBackbone C) {g : Graded.Grading κ} {u : PlacedWord} {r :
    Contacts}
    (ho : (selfSample C g).lineOrder = List.ofFn (fun j => (B.vertex j).val))
    (hc : (selfSample C g).code = wordCode u r) :
    (nodes u r).length = m+1 ∧ ∀ i : Fin (m+1),
      (OpenCatalogue.cost g (B.vertex i).val, (selfSample C g).partner (B.vertex i).val) =
        ((readNode u r i).1, nodePartner u r i) := by
  have hl : (nodes u r).length = m+1 := by
    have he := congrArg List.length hc
    simpa only [CatalogueEntry.code, ho, List.length_map, List.length_ofFn, wordCode,
        List.length_range] using he.symm
  refine ⟨hl, fun i => ?_⟩
  have hi : i.val < (nodes u r).length := hl.symm ▸ i.isLt
  have hleft : (selfSample C g).code[i.val]? =
      some (OpenCatalogue.cost g (B.vertex i).val, (selfSample C g).partner (B.vertex i).val) := by
    simp only [CatalogueEntry.code, ho, List.getElem?_map, List.getElem?_ofFn, i.isLt,
      dite_true, Option.map_some]
  have hright : (wordCode u r)[i.val]? = some ((readNode u r i).1, nodePartner u r i) := by
    unfold wordCode
    rw [List.getElem?_map, List.getElem?_range hi]
    rfl
  exact Option.some.inj (hleft.symm.trans ((congrArg (fun l => l[i.val]?) hc).trans hright))

/-- Each non-photon-counterterm vertex has at most one photon slot. -/
private theorem self_slot_inj (hk : ∀ t, κ t ≠ .photonCt) :
    Function.Injective (fun a : Wick.PhotonSlot κ => a.1) := by
  rintro ⟨t, a⟩ ⟨s, b⟩ he
  change t = s at he
  subst s
  have h : (κ t).photonSlots ≤ 1 := by
    cases ht : κ t <;> first | decide | exact (hk t ht).elim
  have he : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
  subst b
  rfl

/-- Photon slots occur exactly at vertices of odd graded degree. -/
private theorem cost_odd_iff_aux (g : Graded.Grading κ) (hk : ∀ t, κ t ≠ .photonCt)
    (t : Fin (m+1)) : OpenCatalogue.cost g t % 2 = 1 ↔ 0 < (κ t).photonSlots := by
  have hp := hk t
  unfold OpenCatalogue.cost
  by_cases he : κ t = .gauge
  · simp [he, Wick.VertexKind.order, Wick.VertexKind.photonSlots]
  · rw [dite_eq_left he]
    generalize g ⟨t, he⟩ = k
    cases ht : κ t <;> simp_all [Wick.VertexKind.order, Wick.VertexKind.photonSlots]

/-- For a paired photon slot the partner number is the far endpoint position plus one. -/
private theorem self_partner (B : SelfBackbone C) (hk : ∀ t, κ t ≠ .photonCt)
    (g : Graded.Grading κ) (ho : (selfSample C g).lineOrder = List.ofFn (fun j => (B.vertex j).val))
    (hp : (selfSample C g).lineOrder.Perm (List.finRange (m+1))) (f : PhotonLine C) :
    (selfSample C g).partner f.val.1 = (B.stop hk f).val + 1 := by
  have hpos : 0 < (κ f.val.1).photonSlots := Nat.zero_lt_of_lt f.val.2.isLt
  have hslot : (⟨f.val.1, ⟨0, hpos⟩⟩ : Wick.PhotonSlot κ) = f.val :=
    self_slot_inj hk rfl
  simp only [CatalogueEntry.partner, dite_eq_left hpos, hslot, f.apply_eq_inr_head, Sum.elim_inr]
  rw [order_idx B hk (hp.nodup_iff.mpr (List.nodup_finRange _)) ho]
  rfl

/-- Equal photon partners match the two endpoints to one tag. -/
private theorem photon_name (B : SelfBackbone C) (hk : ∀ t, κ t ≠ .photonCt)
    {g : Graded.Grading κ} {u : PlacedWord} {r : Contacts} (hf : u.IsFor .self)
    (hr : r.length = u.sites.length) (hp : (selfSample C g).lineOrder.Perm (List.finRange (m+1)))
    (ho : (selfSample C g).lineOrder = List.ofFn (fun j => (B.vertex j).val))
    (hc : (selfSample C g).code = wordCode u r) (f : PhotonLine C) :
    ∃ t : ↥u.photons, ∀ i : Fin (m+1),
      (readNode u r i).2 = some t.val ↔ i = B.start hk f ∨ i = B.stop hk f := by
  obtain ⟨hl, hc⟩ := self_code_at B ho hc
  have hnone := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hf.2.2)
  have hcode := congrArg Prod.snd (hc (B.start hk f))
  change (selfSample C g).partner ((B.orderEquiv hk) (B.start hk f)) =
    nodePartner u r (B.start hk f) at hcode
  have hstart : (B.orderEquiv hk) (B.start hk f) = f.val.1 := (B.orderEquiv hk).apply_symm_apply _
  rw [hstart, self_partner B hk g ho hp f] at hcode
  obtain ⟨l, ha, hb⟩ := nodePartner_some u r _ _ hcode.symm
  let t : ↥u.photons := ⟨l, node_tag_mem hnone ha⟩
  obtain ⟨a, b, hab, hs⟩ := label_positions u r hf.1 hr hl t
  have hne : B.start hk f ≠ B.stop hk f := fun eq => by
    have hn : f.val = f.head := self_slot_inj hk ((B.orderEquiv hk).symm.injective eq)
    exact (ne_of_lt (photonKey_lt_head f)) (congrArg Wick.photonKey hn)
  refine ⟨t, fun i => (hs i).trans ?_⟩
  rcases (hs _).mp ha with ha' | ha' <;> rcases (hs _).mp hb with hb' | hb'
  · exact (hne (ha'.trans hb'.symm)).elim
  · rw [ha', hb']
  · rw [ha', hb', or_comm]
  · exact (hne (ha'.trans hb'.symm)).elim

/-- The wiring of a self-energy entry follows from equality of the codes. -/
private theorem self_wired (B : SelfBackbone C) (hk : ∀ t, κ t ≠ .photonCt)
    {g : Graded.Grading κ} {u : PlacedWord} {r : Contacts} (hf : u.IsFor .self) (hr : r.length =
        u.sites.length)
    (hp : (selfSample C g).lineOrder.Perm (List.finRange (m+1)))
    (ho : (selfSample C g).lineOrder = List.ofFn (fun j => (B.vertex j).val))
    (hc : (selfSample C g).code = wordCode u r) : HasWiring (selfSample C g) u r := by
  obtain ⟨hl, he⟩ := self_code_at B ho hc
  choose name hname using photon_name B hk hf hr hp ho hc
  have hinj : Function.Injective name := by
    intro a b eq
    have ha := (hname a (B.start hk a)).mpr (.inl rfl)
    rw [eq] at ha
    have hb : a.val = b.val ∨ a.val = b.head := by
      rcases (hname b _).mp ha with h | h
      · exact Or.inl (self_slot_inj hk ((B.orderEquiv hk).symm.injective h))
      · exact Or.inr (self_slot_inj hk ((B.orderEquiv hk).symm.injective h))
    exact ends_unique (Or.inl rfl) hb
  have hsurj : Function.Surjective name := by
    intro l
    obtain ⟨i, j, _, hi⟩ := label_positions u r hf.1 hr hl l
    have hai := (hi i).mpr (.inl rfl)
    have ho := node_label_odd u r hai
    rw [← congrArg Prod.fst (he i)] at ho
    let a : Wick.PhotonSlot κ := ⟨(B.vertex i).val, ⟨0, (cost_odd_iff_aux g hk _).mp ho⟩⟩
    let d : Fin (Fintype.card (PhotonLine C)) ≃ PhotonLine C := (Fintype.equivFin _).symm
    obtain ⟨j, hj⟩ := photon_coverage d a
    have hidx : B.index hk a.1 = i := B.index_vertex hk i
    have hpos : i = B.start hk (d j) ∨ i = B.stop hk (d j) := by
      rcases hj with h | h
      · exact Or.inl (hidx.symm.trans (congrArg (fun b : Wick.PhotonSlot κ => B.index hk b.1) h))
      · exact Or.inr (hidx.symm.trans (congrArg (fun b : Wick.PhotonSlot κ => B.index hk b.1) h))
    exact ⟨d j, Subtype.ext (Option.some.inj (((hname _ i).mpr hpos).symm.trans hai))⟩
  let ρ : ↥u.photons ≃ PhotonLine C := (Equiv.ofBijective name ⟨hinj,hsurj⟩).symm
  refine ⟨hp, hl.symm, ?_, ρ, ?_⟩
  · rw [ho, List.map_ofFn]
    apply List.ext_getElem
    · simpa only [List.length_ofFn, List.length_map] using hl.symm
    · intro i hi hj
      have hh := congrArg Prod.fst (he ⟨i, by simpa only [List.length_ofFn] using hi⟩)
      have hj' : i < (nodes u r).length := by simpa only [List.length_map] using hj
      simpa only [List.getElem_ofFn, List.getElem_map, Function.comp_apply, readNode,
        List.getElem?_eq_getElem hj', Option.getD_some] using hh
  · intro l
    have hρ : name (ρ l) = l := ρ.symm_apply_apply l
    have hh (j : Fin (m+1)) : (readNode u r j).2 = some l.val ↔
        j = B.start hk (ρ l) ∨ j = B.stop hk (ρ l) := by
      simpa only [hρ] using hname (ρ l) j
    have hne : B.start hk (ρ l) ≠ B.stop hk (ρ l) := fun eq => by
      have hn := self_slot_inj hk ((B.orderEquiv hk).symm.injective eq)
      exact (ne_of_lt (photonKey_lt_head (ρ l))) (congrArg Wick.photonKey hn)
    dsimp only
    have hid := order_idx B hk (hp.nodup_iff.mpr (List.nodup_finRange _)) ho
    rw [hid, hid]
    refine ⟨fun j hj => ?_, fun j _ => ?_⟩
    · simpa only [readNode, SelfBackbone.start, SelfBackbone.stop, Fin.ext_iff] using hh ⟨j,hj⟩
    · exact label_prefix hl _ _ _ hne hh j

end Code

/-- The external cycle gives a permutation of all vertex positions. -/
private theorem self_order_perm (s : CatalogueEntry 0) (hs : IsOpenSelfEnergy s.C) :
    s.lineOrder.Perm (List.finRange s.N) := by
  have hm (i : Fin s.N) : i ∈ s.lineOrder := by
    obtain ⟨t, rfl, ht⟩ := hs i
    exact mem_order_of_cycle s t ht
  have hu : s.lineOrder.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hm i)
  have hcard : s.lineOrder.toFinset.card = s.lineOrder.length := by
    rw [hu, Finset.card_univ, Fintype.card_fin, order_length s hs]
  have hn : s.lineOrder.Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := (s.lineOrder : Multiset (Fin s.N)))).mp hcard
  exact (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).mpr
    fun i => ⟨fun _ => List.mem_finRange i, fun _ => hm i⟩

/-- **The self-energy of a graph is the integral of its word** at the Feynman prescription `ε`,
with the energies integrated first. -/
theorem entrySelfEnergy_eq_integral : EntrySelfEnergyEqIntegral := by
  intro P D hP n hn u r hm s hs hc z _ ε hε
  obtain ⟨hC, ho, _⟩ := self_catalogue_props hn hs
  have hp := self_order_perm s ho
  have hf := self_fits hm
  have hr := (decs_shape hm.2.2.2).1
  have hpos : 0 < s.N := by
    cases h : s.C.1.1 (.inl 0) with
    | inl a => exact (hC.1.1 0 a h).elim
    | inr t => exact Nat.zero_lt_of_lt t.val.isLt
  obtain ⟨N, κ, C, g⟩ := s
  change 0 < N at hpos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hk (t : Fin (m+1)) : κ t ≠ .photonCt := by
    obtain ⟨v, hv, _⟩ := ho t
    exact hv ▸ v.property
  obtain ⟨B, hB⟩ := backbone hC.1 g hp
  have hw := self_wired B hk hf hr hp hB hc
  obtain ⟨X⟩ := match_of_wired B hk hn hm hf hB hw
  exact X.integral_formula P D hP hC ho z ε hε

end

end QED.FourLoop.GroupV.Link
