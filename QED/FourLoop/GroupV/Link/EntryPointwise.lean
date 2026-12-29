/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Tactic.Module
public import QED.FourLoop.GroupV.Link.EntryJets

/-!
# The integrand of a catalogue graph is that of its word
-/

@[expose] public section

open QED.OrderNine MeasureTheory
open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainProof.SetCLink QED.OpenCatalogue.Routing
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj QED.ChainProof.SetECtLine
open QED.ChainPilot.KS (Physical)
open QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open scoped Classical
open QED.ChainProof.SetECtNumLink QED.ThreeLoopE.SetETrace QED.ThreeLoopD.SetDTrace QED.Dirac
open QED.OpenCatalogue.Routing QED.Algebra.DiracTrace
open QED.ChainProof.SetECtProj

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- A numbering of the photons with a change of sign of all momenta preserves the volume. -/
theorem measurePreserving_neg_reindex : MeasurePreservingNegReindex := by
  intro u π
  have hneg : MeasurePreserving (fun y : Fin u.photonCount → Momentum => -y) volume volume :=
    Measure.measurePreserving_neg _
  have hperm : (MeasurableEquiv.piCongrLeft (fun _ => Momentum) π : _ → _) =
      fun (y : Reference.PhotonMomenta u.w) j => y (π.symm j) := by
    funext y j
    simpa only [π.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) π y (π.symm j)
  have hcomp := hneg.comp (volume_measurePreserving_piCongrLeft (fun _ => Momentum) π)
  rw [hperm] at hcomp
  exact hcomp

/-! ## The rational integrand and Pauli projection -/

section

/-- The photon propagators with the factor of the loop integrals. -/
def photonWeightLoops (P : Params) {L : ℕ} (w : Fin L → Reference.ComplexMomentum) : ℂ :=
  ((2 * (Real.pi : ℂ))^(4*L))⁻¹ * ∏ j, (1/Complex.I) * photonDifference P 0 (w j)

private theorem pv_fraction (P : Params) (q : Reference.ComplexMomentum)
    (hl : dotV q q + (P.Λ : ℂ)^2 ≠ 0) (hg : dotV q q + (P.mγ : ℂ)^2 ≠ 0) :
    ((P.Λ : ℂ)^2 - (P.mγ : ℂ)^2) *
      ((dotV q q + (P.Λ : ℂ)^2)⁻¹ * (dotV q q + (P.mγ : ℂ)^2)⁻¹) = photonDifference P 0 q := by
  simp only [photonDifference, Complex.ofReal_zero, zero_mul, sub_zero]
  field_simp
  ring

variable {m : ℕ} {R : RepC (m+1)} {h : Standard R.rep} {u : PlacedWord} {r : Contacts}

variable (X : MatchedLayout R h u r)

/-- The counterterms at the vertices. -/
abbrev MatchedLayout.localFactors (P : Params) (D : Ct) := Levels.localParams P (flavors P) D R.grad

/-- The electron line of the graph, before the derivative. -/
private def MatchedLayout.electronProduct (P : Params) (D : Ct) (y : Reference.PhotonMomenta u.w)
    (a : Fin 3) (μ : Fin 4) (t : ℂ) : SeSpinMatrix :=
  ∑ σ : Fin u.photonCount → Fin 4, (∏ j, sdTraceMetricSign (σ j)) •
    lineProd m
      (fun i => vtxC (MatchedLayout.localFactors (R :=
          R) P D (X.data.ord i)) (R.kinds (X.data.ord i))
        (X.data.lab μ σ (X.data.ord i))
        (OpenData.prev 0 (fun j => (X.lines P).qx a t (X.loops P y) (.inl j)) i))
      (fun j => complexElectron P ((X.lines P).qx a t (X.loops P y) (.inl j)))

/-- The electron line with its derivative in the momentum transfer. -/
def MatchedLayout.expandedMatrix (P : Params) (D : Ct) (y : Reference.PhotonMomenta u.w) (a :
    Fin 3) (μ : Fin 4) : SeCtDual :=
  ∑ σ : Fin u.photonCount → Fin 4, (∏ j, sdTraceMetricSign (σ j)) •
    dualProd m (X.vertexJet P D y a μ σ) (X.gapJet P y a)

/-- The two photon denominators together give the Pauli–Villars difference. -/
private theorem MatchedLayout.photon_den_product (P : Params) (hP : Physical P) (hL :
    u.photonCount ≤ 4)
    (y : Reference.PhotonMomenta u.w) (a : Fin 3) (t : ℂ) :
    (∏ _ : Fin u.photonCount, (1 / Complex.I) * ((P.Λ : ℂ)^2 - (P.mγ : ℂ)^2)) *
        (∏ j : Fin u.photonCount × Bool, ((X.lines P).den a 0 t (X.loops P y) (.inr j))⁻¹) =
      ∏ j, (1 / Complex.I) * photonDifference P 0 (X.loops P y j) := by
  have hden (t : ℂ) (j : Fin u.photonCount) (b : Bool) :
      (X.lines P).den a 0 t (X.loops P y) (.inr (j,b)) =
        dotV (X.loops P y j) (X.loops P y j) + ((if b then P.Λ else P.mγ : ℝ) : ℂ)^2 := by
    have he := proj_qx_photon h X.photons X.marked P a t (X.loops P y) j b
    simp only [ProjLines.den, he, Complex.ofReal_zero, zero_mul, sub_zero]
    rfl
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool, hden t j true, hden t j false]
  have hl := X.denominator_ne P hP hL y a (.inr (j,true))
  have hg := X.denominator_ne P hP hL y a (.inr (j,false))
  rw [hden 0 j true] at hl
  rw [hden 0 j false] at hg
  simp only [Bool.false_eq_true, ite_true, ite_false, mul_assoc]
  rw [pv_fraction P _ (by simpa using hl) (by simpa using hg)]

/-- The rational expression factors into the photon weight and the electron product. -/
private theorem MatchedLayout.ratF_eq_product (P : Params) (D : Ct) (hP : Physical P) (hL :
    u.photonCount ≤ 4)
    (y : Reference.PhotonMomenta u.w) (a : Fin 3) (μ i j : Fin 4) (t : ℂ) :
    (X.lines P).ratF a (Motion.poly X.data P (MatchedLayout.localFactors (R :=
        R) P D) (X.lines P) a μ i j) 0 t
        (X.loops P y) = photonWeightLoops P (X.loops P y) * X.electronProduct P D y a μ t i j := by
  let S := X.lines P
  let w := X.loops P y
  let E := fun k : Fin m => (-(1 / Complex.I)) • slashV (S.qx a t w (.inl k)) +
    ((1 / Complex.I) * (P.m : ℂ)) • (1 : SeSpinMatrix)
  let de := fun k : Fin m => (S.den a 0 t w (.inl k))⁻¹
  have hE (k : Fin m) : complexElectron P (S.qx a t w (.inl k)) = de k • E k := by
    simp only [complexElectron, E, de, S, ProjLines.den, Complex.ofReal_zero, zero_mul, sub_zero,
      projLines, Sum.elim_inl]
  let G := fun (σ : Fin u.photonCount → Fin 4) (l : Fin (m+1)) =>
    vtxC (MatchedLayout.localFactors (R := R) P D (X.data.ord l)) (R.kinds (X.data.ord l))
      (X.data.lab μ σ (X.data.ord l))
      (OpenData.prev 0 (fun j => (X.lines P).qx a t (X.loops P y) (.inl j)) l)
  have hEntry : X.electronProduct P D y a μ t i j =
      (∏ k, de k) * ∑ σ : Fin u.photonCount → Fin 4, (∏ c, sdTraceMetricSign (σ c)) *
        lineProd m (G σ) E i j := by
    unfold MatchedLayout.electronProduct
    rw [show (fun k : Fin m => complexElectron P ((X.lines P).qx a t (X.loops P y) (.inl k))) =
        (fun k => de k • E k) from funext hE]
    simp only [Matrix.sum_apply, lineProd_smul, smul_smul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change (∏ c, sdTraceMetricSign (σ c)) * (∏ k, de k) * lineProd m (G σ) E i j = _
    ring
  rw [hEntry]
  unfold photonWeightLoops
  rw [← X.photon_den_product P hP hL y a t]
  simp only [ProjLines.ratF, Motion.poly, Fintype.prod_sum_type, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  change (((2 * (Real.pi : ℂ))^(4*u.photonCount))⁻¹ *
      (∏ _ : Fin u.photonCount, (1/Complex.I) * ((P.Λ : ℂ)^2 - (P.mγ : ℂ)^2)) *
      (∑ σ : Fin u.photonCount → Fin 4, (∏ c, sdTraceMetricSign (σ c)) * lineProd m (G σ) E i j)) *
        ((∏ k, de k) * ∏ j : Fin u.photonCount × Bool, (S.den a 0 t w (.inr j))⁻¹) = _
  ring

/-- Entrywise differentiation of the product gives the sum of dual matrix products. -/
private theorem MatchedLayout.matrix_jet (P : Params) (D : Ct) (hP : Physical P) (hL :
    u.photonCount ≤ 4)
    (y : Reference.PhotonMomenta u.w) (a : Fin 3) (μ : Fin 4) :
    Jet (fun t : ℝ => X.electronProduct P D y a μ (↑(P.m*t))) (X.expandedMatrix P D y a μ) := by
  unfold MatchedLayout.electronProduct MatchedLayout.expandedMatrix
  apply Jet.sum
  intro σ
  apply Jet.smul
  exact Jet.lineProd m (X.vertex_factor_jet P D y a μ σ) (X.gap_factor_jet P hP hL y a)

/-- To first order in the transfer the rational integrand is the electron line times the photon
weight. -/
theorem MatchedLayout.rational_matrix_jet (P : Params) (D : Ct) (hP : Physical P) (hL :
    u.photonCount ≤ 4)
    (y : Reference.PhotonMomenta u.w) (a : Fin 3) (μ : Fin 4) :
    Jet (fun t : ℝ => Matrix.of fun i j => (X.lines P).ratF a
      (Motion.poly X.data P (MatchedLayout.localFactors (R := R) P D) (X.lines P) a μ i j)
      0 (↑(P.m*t)) (X.loops P y))
        (photonWeightLoops P (X.loops P y) • X.expandedMatrix P D y a μ) := by
  have he : (fun t : ℝ => Matrix.of fun i j => (X.lines P).ratF a
      (Motion.poly X.data P (MatchedLayout.localFactors (R := R) P D) (X.lines P) a μ i j)
      0 (↑(P.m*t)) (X.loops P y)) = (fun t : ℝ => photonWeightLoops P (X.loops P y) •
        X.electronProduct P D y a μ (↑(P.m*t))) := by
    funext t
    ext i j
    exact X.ratF_eq_product P D hP hL y a μ i j _
  rw [he]
  exact (X.matrix_jet P D hP hL y a μ).smul _

/-- Composition with the mass rescaling multiplies the transfer derivative by the mass. -/
private theorem MatchedLayout.hasDerivAt_scaled_ratF {L : ℕ} {ι : Type} [Fintype ι]
    (S : ProjLines L ι) (a : Fin 3) (N : ℂ → (Fin L → Reference.ComplexMomentum) → ℂ) {d}
    (hN : S.Numer a N d) (w : Fin L → Reference.ComplexMomentum) (hw : ∀ i,
        S.den a 0 0 w i ≠ 0) (mass : ℝ) :
    HasDerivAt (fun t : ℝ => S.ratF a N 0 (↑(mass*t)) w) ((mass : ℂ) * S.dratF a N w) 0 := by
  have hd := ProjLines.hasDerivAt_ratF_point (a := a) hN hw
  have hd₁ := hd.comp_of_eq 0 ((hasDerivAt_id' (0 : ℂ)).const_mul (mass : ℂ)) (by simp)
  have hd₂ := hd₁.comp_ofReal (z := 0)
  simpa only [Function.comp_def, Complex.ofReal_mul, mul_comm, one_mul, mul_one] using hd₂

/-- The entries of the matrix that `seLin` uses are those of the electron line, times the photon
weight. -/
private theorem MatchedLayout.projected_eq_jet (P : Params) (D : Ct) (hP : Physical P) (hL :
    u.photonCount ≤ 4)
    (y : Reference.PhotonMomenta u.w) :
    Motion.projected X.data P (MatchedLayout.localFactors (R :=
        R) P D) (row X.photons) (h.side X.data) (X.loops P y) =
      photonWeightLoops P (X.loops P y) * projection .pauli (X.expandedMatrix P D y) := by
  let w := X.loops P y
  let S := X.lines P
  let N := Motion.poly X.data P (MatchedLayout.localFactors (R := R) P D) S
  let Z := photonWeightLoops P w
  let F : ProjIx → ℂ := Sum.elim (fun k => (X.expandedMatrix P D y 0 k.1).fst k.2.1 k.2.2)
    (fun k => (X.expandedMatrix P D y k.1 k.2.1).snd k.2.2.1 k.2.2.2)
  have hb : Motion.bundle X.data P (MatchedLayout.localFactors (R :=
      R) P D) (row X.photons) (h.side X.data) w =
      Z • F := by
    funext k
    rcases k with ⟨μ,i,j⟩ | ⟨a,μ,i,j⟩
    · change S.ratF 0 (N 0 μ i j) 0 0 w = Z * (X.expandedMatrix P D y 0 μ).fst i j
      have H := congrArg (fun A : SeSpinMatrix => A i j) (X.rational_matrix_jet P D hP hL y 0 μ).1
      simpa only [Matrix.of_apply, mul_zero, Complex.ofReal_zero, TrivSqZeroExt.fst_smul,
        Matrix.smul_apply, smul_eq_mul] using H
    · change (P.m : ℂ) * S.dratF a (N a μ i j) w = Z * (X.expandedMatrix P D y a μ).snd i j
      have hd := MatchedLayout.hasDerivAt_scaled_ratF S a (N a μ i j)
        (Motion.numer X.data P (MatchedLayout.localFactors (R := R) P D) S a μ i j) w
        (X.denominator_ne P hP hL y a) P.m
      have H := (X.rational_matrix_jet P D hP hL y a μ).2 i j
      simp only [Matrix.of_apply, TrivSqZeroExt.snd_smul, Matrix.smul_apply, smul_eq_mul] at H
      exact hd.unique H
  unfold Motion.projected
  rw [hb, map_smul, smul_eq_mul]
  rfl

end

/-! ## Regrouping the ordered dual matrix product -/

section

/-- In the ordered product each line follows its vertex. -/
private theorem dualProd_reverse (n : ℕ) (G : Fin (n+1) → SeCtDual) (E : Fin n → SeCtDual) :
    dualProd n G E = (List.ofFn fun j : Fin (n+1) =>
      (if hj : j.val < n then E ⟨j.val,hj⟩ else 1) * G j).reverse.prod := by
  induction n with
  | zero => simp [dualProd, List.ofFn_succ]
  | succ n ih =>
    have ht : (fun j : Fin (n+1) =>
        (if hj : j.succ.val < n+1 then E ⟨j.succ.val,hj⟩ else 1) * G j.succ) =
        fun j => (if hj : j.val < n then E ((⟨j.val,hj⟩ : Fin n).succ) else 1) * G j.succ := by
      funext j
      by_cases hj : j.val < n <;> simp [hj]
    rw [dualProd, ih]
    conv_rhs => rw [List.ofFn_succ, ht]
    simp [List.prod_append, mul_assoc]

/-- An indexed range is the list of the same function on finite indices. -/
theorem range_map_ofFn {α : Type} (f : ℕ → α) (off len : ℕ) :
    (List.range' off len).map f = List.ofFn (fun i : Fin len => f (off+i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- Flattening indexed vertex factors groups the factors into consecutive blocks. -/
theorem ofFn_flatMap {α γ δ : Type} (f : α → List γ) (l : List α)
    (G : ℕ → δ) (off : ℕ) :
    (List.range' off (l.flatMap f).length).map G =
      (List.ofFn fun i : Fin l.length => List.ofFn fun k : Fin (f l[i.val]).length =>
        G (off + blockStart f l i + k.val)).flatten := by
  induction l generalizing off with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.ofFn_succ,
      List.flatten_cons]
    rw [← List.range'_append_1, List.map_append, range_map_ofFn, ih]
    simp [blockStart, Nat.add_assoc]
    rfl

/-- Reverse multiplication of a flattening multiplies the reversed block products. -/
theorem reverse_flatten_prod {A : Type} [Monoid A] (l : List (List A)) :
    l.flatten.reverse.prod = (l.map fun t => t.reverse.prod).reverse.prod := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [List.prod_append, ih]

/-- A line with contacts has a propagator on both sides of each contact. -/
theorem reverse_contacts {A : Type} [Monoid A] (E : A) (B : ℕ → A) (L : List ℕ) :
    (L.map (fun k => E * B k)).reverse.prod * E =
      E * (L.map (fun k => B k * E)).reverse.prod := by
  induction L with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    rw [show ((ks.map (fun k => E * B k)).reverse.prod * (E * B k)) * E =
        ((ks.map (fun k => E * B k)).reverse.prod * E) * (B k * E) by simp only [mul_assoc],
      ih, mul_assoc]

variable {m : ℕ} {R : RepC (m+1)} {h : Standard R.rep} {u : PlacedWord} {r : Contacts}

variable (X : MatchedLayout R h u r)

/-- The factor of a vertex of the word. -/
private def MatchedLayout.keyVertex (P : Params) (D : Ct) (μ : Fin 4) (σ : ↥u.photons → Fin 4)
    (i : Fin (u.sites.zip r).length) : SeCtDual :=
  let g := match u.sites[i.val]'(List.lt_length_left_of_zip i.isLt) with
    | none => μ
    | some l => if hl : l ∈ u.photons then σ ⟨l,hl⟩ else μ
  TrivSqZeroExt.inl (vertexFactor P D r i • gamma g)

/-- The factor of a line of the word. -/
private def MatchedLayout.keyGap (P : Params) (y : Reference.PhotonMomenta u.w) (a : Fin 3) (i :
    ℕ) : SeCtDual :=
  electronFactor P 0 (lineMomentum u (P.m*1) (shiftedMomenta u.w (P.m*contourShift P) y) i)
      (transferCoeff u i) a

/-- The factor of a counterterm on a line of the word. -/
private def MatchedLayout.keyContact (P : Params) (D : Ct) (y : Reference.PhotonMomenta u.w) (a :
    Fin 3) (i k : ℕ) : SeCtDual :=
  insertionFactor P D (lineMomentum u (P.m*1) (shiftedMomenta u.w (P.m*contourShift P) y) i)
      (transferCoeff u i) a k

include X in
/-- There are no contacts after the last vertex. -/
private theorem MatchedLayout.last_contacts (i : Fin (u.sites.zip r).length) (hi : i.val+1 =
    u.sites.length) :
    (contactsAt r i).2 = [] := by
  have hl : r.length-1 = i.val := by rw [X.length_eq, ← hi]; omega
  have hv := List.lt_length_right_of_zip i.isLt
  have he : r.getLast? = some (contactsAt r i) := by
    rw [List.getLast?_eq_getElem?, hl, contactsAt, List.getElem?_eq_getElem hv, Option.getD_some]
  exact X.last_empty _ he

include X in
/-- A block contributes a following propagator exactly when its site is nonfinal. -/
private theorem MatchedLayout.block_has_gap (i : Fin (u.sites.zip r).length)
    (k : Fin (expandBlock (u.sites.zip r)[i.val]).length) :
    blockStart expandBlock (u.sites.zip r) i + k.val < m ↔ i.val+1 ≠ u.sites.length := by
  let l := u.sites.zip r
  have hl : l.length = u.sites.length := by simp [l, X.length_eq]
  have hp : blockStart expandBlock l i + k.val < (nodes u r).length :=
    block_lt_length expandBlock l i k
  rw [X.word.length_eq] at hp
  constructor
  · intro hgap hlast
    have hcontacts := X.last_contacts i hlast
    have hlength : (expandBlock l[i.val]).length = 1 := by
      change (expandBlock (u.sites.zip r)[i.val]).length = 1
      rw [zip_site u r i]
      simp [expandBlock,hcontacts]
    have hk : k.val = 0 := by
      have hlt : k.val < 1 := lt_of_lt_of_eq k.isLt hlength
      omega
    have h := blockStart_succ expandBlock l i
    have hf : blockStart expandBlock l (i.val+1) = m+1 := by
      have he : i.val+1 = l.length := hlast.trans hl.symm
      rw [he]
      change ((l.take l.length).flatMap expandBlock).length = m+1
      rw [List.take_length]
      exact X.word.length_eq
    rw [hf] at h
    rw [hlength] at h
    change blockStart expandBlock l i + k.val < m at hgap
    omega
  · intro hlast
    have hi := i.isLt
    change i.val < l.length at hi
    let j : Fin l.length := ⟨i.val+1, by omega⟩
    let z : Fin (expandBlock l[j.val]).length := ⟨0, by simp [expandBlock]⟩
    have hj := block_lt_length expandBlock l j z
    change blockStart expandBlock l (i.val+1) + 0 < (nodes u r).length at hj
    rw [X.word.length_eq, blockStart_succ expandBlock l i] at hj
    have hk : k.val < (expandBlock l[i.val]).length := k.isLt
    change blockStart expandBlock l i + k.val < m
    omega

/-- The propagator at a block offset has the common momentum and coefficient of that block. -/
private theorem MatchedLayout.gap_at_block (P : Params) (y : Reference.PhotonMomenta u.w) (a :
    Fin 3)
    (i : Fin (u.sites.zip r).length) (k : Fin (expandBlock (u.sites.zip r)[i.val]).length)
    (j : Fin m) (hj : j.val = blockStart expandBlock (u.sites.zip r) i + k.val) :
    X.gapJet P y a j = MatchedLayout.keyGap P y a i := by
  unfold MatchedLayout.gapJet MatchedLayout.keyGap MatchedLayout.coefficient
  rw [coef_eq_at_block X.word X.photons X.marked X.cut X.probe_eq X.cut_lt X.length_eq i k j hj,
    hj, expandedMom_at_block P u r X.length_eq y i k]

/-- The first position of a block is the graded gamma vertex for that site. -/
private theorem MatchedLayout.vertex_at_block_start (P : Params) (D : Ct) (y :
    Reference.PhotonMomenta u.w)
    (a : Fin 3) (μ : Fin 4) (σ : Fin u.photonCount → Fin 4)
    (i : Fin (u.sites.zip r).length) (j : Fin (m+1))
    (hj : j.val = blockStart expandBlock (u.sites.zip r) i) :
    X.vertexJet P D y a μ σ j = MatchedLayout.keyVertex P D μ (σ ∘ X.number) i := by
  let z : Fin (expandBlock (u.sites.zip r)[i.val]).length := ⟨0, by simp [expandBlock]⟩
  have hnode : readNode u r j =
      (2*(contactsAt r i).1+1, u.sites[i.val]'(List.lt_length_left_of_zip i.isLt)) := by
    have H := readNode_block u r i z
    rw [hj]
    simpa only [z, Fin.val_mk, Nat.add_zero, expandBlock, List.getElem_cons_zero, zip_site] using H
  have ho : (readNode u r j).1%2 = 1 := by rw [hnode]; simp
  unfold MatchedLayout.vertexJet
  rw [ite_eq_left ho, X.vertex_label j ho, hnode]
  have he : (2*(contactsAt r i).1+1)/2 = (contactsAt r i).1 := by omega
  rw [he]
  rfl

/-- The later positions of a block are contacts, and the momentum does not change there. -/
private theorem MatchedLayout.vertex_at_block_contact (P : Params) (D : Ct) (y :
    Reference.PhotonMomenta u.w)
    (a : Fin 3) (μ : Fin 4) (σ : Fin u.photonCount → Fin 4)
    (i : Fin (u.sites.zip r).length) (k : Fin (expandBlock (u.sites.zip r)[i.val]).length)
    (hk : 0 < k.val) (j : Fin (m+1))
    (hj : j.val = blockStart expandBlock (u.sites.zip r) i + k.val)
    (hl : k.val-1 < (contactsAt r i).2.length) :
    X.vertexJet P D y a μ σ j = MatchedLayout.keyContact P D y a i (contactsAt r i).2[k.val-1] := by
  let v := (contactsAt r i).2[k.val-1]
  have hnode : readNode u r j = (2*v, none) := by
    rw [hj, readNode_block u r i k]
    rcases k with ⟨_ | k, hlen⟩
    · exact (Nat.not_lt_zero 0 hk).elim
    · change (expandBlock (u.sites.zip r)[i.val])[k+1]'hlen = _
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hlen, zip_site u r i]
      have hkl : k < (contactsAt r i).2.length := by simpa only [Nat.add_sub_cancel] using hl
      simp only [expandBlock, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_eq_getElem hkl, Option.map_some]
      rfl
  have hpos : 0 < j.val := by omega
  let prev : Fin m := ⟨j.val-1, by have := j.isLt; omega⟩
  let off : Fin (expandBlock (u.sites.zip r)[i.val]).length :=
    ⟨k.val-1, lt_of_le_of_lt (Nat.sub_le ..) k.isLt⟩
  have he : prev.val = blockStart expandBlock (u.sites.zip r) i + off.val := by
    dsimp [prev, off]
    omega
  have hz : (2*v)/2 = v := by omega
  unfold MatchedLayout.vertexJet
  simp only [hnode, Nat.mul_mod_right, dite_eq_left hpos, hz]
  change insertionFactor P D (expandedMom P u r y prev) (X.coefficient prev) a v = _
  unfold MatchedLayout.coefficient MatchedLayout.keyContact
  rw [coef_eq_at_block X.word X.photons X.marked X.cut X.probe_eq X.cut_lt X.length_eq i off prev
      he,
    he, expandedMom_at_block P u r X.length_eq y i off]

/-- The factor of the vertex `j` of the graph and of the line after it. -/
private def MatchedLayout.expandedFactor (P : Params) (D : Ct) (y : Reference.PhotonMomenta u.w)
    (a : Fin 3) (μ : Fin 4) (σ : Fin u.photonCount → Fin 4) (j : ℕ) : SeCtDual :=
  if hj : j < m+1 then
    (if hj' : j < m then X.gapJet P y a ⟨j,hj'⟩ else 1) *
      X.vertexJet P D y a μ σ ⟨j,hj⟩
  else 1

/-- The factors of a vertex of the word and of the counterterms after it. -/
private def MatchedLayout.blockFactors (P : Params) (D : Ct) (y : Reference.PhotonMomenta u.w) (a :
    Fin 3)
    (μ : Fin 4) (σ : ↥u.photons → Fin 4) (i : Fin (u.sites.zip r).length) : List SeCtDual :=
  let V := MatchedLayout.keyVertex P D μ σ i
  let E := MatchedLayout.keyGap P y a i
  if i.val+1 = u.sites.length then [V] else
    (E * V) :: (contactsAt r i).2.map (fun k => E * MatchedLayout.keyContact P D y a i k)

/-- The factors of one block are the factor of the vertex and of the line with its contacts. -/
private theorem MatchedLayout.expanded_block (P : Params) (D : Ct) (y : Reference.PhotonMomenta u.w)
    (a : Fin 3) (μ : Fin 4) (σ : Fin u.photonCount → Fin 4) (i : Fin (u.sites.zip r).length) :
    (List.ofFn fun k : Fin (expandBlock (u.sites.zip r)[i.val]).length =>
      X.expandedFactor P D y a μ σ (blockStart expandBlock (u.sites.zip r) i + k.val)) =
        MatchedLayout.blockFactors P D y a μ (σ ∘ X.number) i := by
  let L := u.sites.zip r
  have hlen : (expandBlock L[i.val]).length = (contactsAt r i).2.length+1 := by
    change (expandBlock (u.sites.zip r)[i.val]).length = _
    rw [zip_site u r i]
    simp [expandBlock, Nat.add_comm]
  have hb (k : Fin (expandBlock L[i.val]).length) :
      blockStart expandBlock L i + k.val < m+1 := by
    have H : blockStart expandBlock L i + k.val < (nodes u r).length :=
      block_lt_length expandBlock L i k
    rwa [X.word.length_eq] at H
  by_cases hlast : i.val+1 = u.sites.length
  · have hnil := X.last_contacts i hlast
    have hz : (expandBlock L[i.val]).length = 1 := by simp [hlen,hnil]
    rw [MatchedLayout.blockFactors, ite_eq_left hlast]
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_singleton]
      exact hz
    · intro k hk hk'
      have hv : k = 0 := by
        have hlt : k < 1 := hk'
        omega
      subst k
      rw [List.getElem_ofFn, List.getElem_cons_zero]
      let k : Fin (expandBlock L[i.val]).length := ⟨0, by rw [hz]; decide⟩
      let j := blockStart expandBlock L i + k.val
      have hj : j < m+1 := hb k
      have hnogap : ¬j < m := fun H => ((X.block_has_gap i k).mp H) hlast
      change X.expandedFactor P D y a μ σ j = _
      rw [MatchedLayout.expandedFactor, dite_eq_left hj, dite_eq_right hnogap, one_mul]
      exact X.vertex_at_block_start P D y a μ σ i ⟨j,hj⟩ (Nat.add_zero _)
  · rw [MatchedLayout.blockFactors, ite_eq_right hlast]
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_cons, List.length_map]
      exact hlen
    · intro k hk hk'
      rw [List.getElem_ofFn]
      let ki : Fin (expandBlock L[i.val]).length := ⟨k, by simpa only [List.length_ofFn] using hk⟩
      let j := blockStart expandBlock L i + ki.val
      have hg : j < m := (X.block_has_gap i ki).mpr hlast
      have hj : j < m+1 := hb ki
      change X.expandedFactor P D y a μ σ j = _
      rw [MatchedLayout.expandedFactor, dite_eq_left hj, dite_eq_left hg]
      rw [X.gap_at_block P y a i ki ⟨j,hg⟩ rfl]
      cases k with
      | zero =>
        rw [List.getElem_cons_zero, X.vertex_at_block_start P D y a μ σ i ⟨j,hj⟩ (Nat.add_zero _)]
      | succ k =>
        simp only [List.getElem_cons_succ, List.getElem_map]
        have hk'': ki.val-1 < (contactsAt r i).2.length := by
          have hh : k+1 < (expandBlock L[i.val]).length := ki.isLt
          rw [hlen] at hh
          change k+1-1 < _
          omega
        rw [X.vertex_at_block_contact P D y a μ σ i ki (Nat.succ_pos _) ⟨j,hj⟩ rfl hk'']
        rfl

/-- Multiplication inside a compressed block gives its electron string times its vertex. -/
private theorem MatchedLayout.blockFactors_prod (P : Params) (D : Ct) (y :
    Reference.PhotonMomenta u.w) (a : Fin 3)
    (μ : Fin 4) (σ : ↥u.photons → Fin 4) (i : Fin (u.sites.zip r).length) :
    (MatchedLayout.blockFactors P D y a μ σ i).reverse.prod =
      if i.val+1 = u.sites.length then MatchedLayout.keyVertex P D μ σ i else
        physicalLine P D r 0 i (lineMomentum u (P.m*1) (shiftedMomenta u.w (P.m*contourShift P) y)
            i) (transferCoeff u i) a *
          MatchedLayout.keyVertex P D μ σ i := by
  by_cases hi : i.val+1 = u.sites.length
  · simp [MatchedLayout.blockFactors, hi]
  · simp only [MatchedLayout.blockFactors, hi, ite_false, List.reverse_cons, List.prod_append,
      List.prod_cons,
      List.prod_nil, mul_one]
    rw [← mul_assoc, reverse_contacts]
    simp only [physicalLine, lineWithContacts, MatchedLayout.keyGap, MatchedLayout.keyContact,
        mul_one]

/-- The product along the graph is the ordered product of the word with its counterterms. -/
private theorem MatchedLayout.expanded_line_eq (P : Params) (D : Ct) (y :
    Reference.PhotonMomenta u.w) (a : Fin 3)
    (μ : Fin 4) (σ : Fin u.photonCount → Fin 4) :
    dualProd m (X.vertexJet P D y a μ σ) (X.gapJet P y a) =
      (List.ofFn fun i : Fin u.sites.length =>
        let σ' := σ ∘ X.number
        let g := match u.sites.get i with
          | none => μ
          | some l => if hl : l ∈ u.photons then σ' ⟨l,hl⟩ else μ
        let V : SeCtDual := TrivSqZeroExt.inl (vertexFactor P D r i • gamma g)
        if i.val+1 = u.sites.length then V else
          physicalLine P D r 0 i (lineMomentum u (P.m*1) (shiftedMomenta u.w (P.m*contourShift P)
              y) i) (transferCoeff u i) a * V).reverse.prod := by
  rw [dualProd_reverse]
  have hlist : (List.ofFn fun j : Fin (m+1) =>
      (if hj : j.val < m then X.gapJet P y a ⟨j.val,hj⟩ else 1) * X.vertexJet P D y a μ σ j) =
      (List.range' 0 (nodes u r).length).map (X.expandedFactor P D y a μ σ) := by
    rw [X.word.length_eq, range_map_ofFn]
    congr 1
    funext j
    simp [MatchedLayout.expandedFactor, j.isLt]
  rw [hlist]
  change (((List.range' 0 (((u.sites.zip r).flatMap expandBlock).length)).map
      (X.expandedFactor P D y a μ σ)).reverse.prod) = _
  rw [ofFn_flatMap]
  simp only [zero_add, X.expanded_block, reverse_flatten_prod, List.map_ofFn, Function.comp_def,
    MatchedLayout.blockFactors_prod]
  congr 2
  apply List.ext_getElem
  · simp [X.length_eq]
  · intro i hi hj
    simp only [List.getElem_ofFn]
    rfl

/-- Reindexing the photon assignments identifies the two contracted dual matrices. -/
theorem MatchedLayout.expandedMatrix_eq (P : Params) (D : Ct) (y :
    Reference.PhotonMomenta u.w) (a : Fin 3) (μ : Fin 4) :
    X.expandedMatrix P D y a μ =
      lineMatrix u (P.m*1) (shiftedMomenta u.w (P.m*contourShift P) y) (vertexFactor P D r)
          (physicalLine P D r 0) a μ := by
  unfold MatchedLayout.expandedMatrix lineMatrix
  let e : (Fin u.photonCount → Fin 4) ≃ (↥u.photons → Fin 4) :=
    Equiv.arrowCongr X.number.symm (Equiv.refl _)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he : e σ = σ ∘ X.number := rfl
  rw [he, X.expanded_line_eq]
  congr 1
  exact (X.number.prod_comp (fun j => sdTraceMetricSign (σ j))).symm

end

/-! ## Pointwise comparison -/

/-- Reflecting a photon momentum preserves its regulator factor. -/
private theorem pvAt_neg (P : Params) (p : Reference.ComplexMomentum) : photonDifference P 0 (-p) =
    photonDifference P 0 p := by
  simp only [photonDifference, ProjLines.dotV_self, Pi.neg_apply, neg_sq]

/-- The loop prefactor is invariant under the chosen numbering and reflection. -/
theorem photonWeight_reflect {m : ℕ} {R : ChainProof.SetCLink.RepC (m+1)}
    {h : Standard R.rep} {u : PlacedWord} {r : Contacts} (X : MatchedLayout R h u r)
    (P : Params) (y : Reference.PhotonMomenta u.w) :
    photonWeightLoops P (X.loops P y) =
      ((2 * (Real.pi : ℂ))^(4*u.photonCount))⁻¹ *
        ∏ l : ↥u.photons, (1/Complex.I) * photonDifference P 0 (shiftedMomenta u.w (P.m *
            contourShift P) y l) := by
  unfold photonWeightLoops
  congr 1
  rw [← X.number.prod_comp]
  refine Finset.prod_congr rfl fun l _ => ?_
  change (1/Complex.I) * photonDifference P 0
      (shiftPt Complex.I (fun _ => -(P.m * contourShift P)) (fun j => -y (X.number.symm j))
          (X.number l)) = _
  rw [shiftedPhoton, X.number.symm_apply_apply, pvAt_neg]

/-- **The integrand of a graph is that of its word**: for an entry of the catalogue with the code
of `(u, r)`, the integrand of `Standard.soft` on the shifted contour is `physicalIntegrand`, after
a numbering of the photons and a change of sign of all momenta. -/
theorem integrand_eq_physicalIntegrand : IntegrandEqPhysicalIntegrand := by
  intro P D hP n hn u r hu m R _ hc h
  obtain ⟨hr, hlast⟩ := decs_shape hu.2.2.2
  obtain ⟨hp, p, hprobe, hpl⟩ := member_shape hu
  obtain ⟨M⟩ := wordMatch_of_code R h u r hp hr hc
  let π : ↥u.photons ≃ Fin u.photonCount := u.photons.equivFin
  have hpos : 0 < u.photonCount := hu.1
  obtain ⟨tag, ht⟩ := h.numbering_exists (π.symm.trans M.photon) hpos
  let X : MatchedLayout R h u r := ⟨M,hr,hlast,p,hprobe,hpl,π,tag,ht⟩
  refine ⟨π, X.photons, tag, X.marked, fun y => ?_⟩
  have hL : u.photonCount ≤ 4 := hu.2.1.trans (by simpa [IsOrderFor] using hn.2)
  have hQ : Index.physical P (flavors P) = P := by cases P; rfl
  unfold Standard.integrand
  rw [hQ]
  change (1/Complex.I) * Complex.I^u.photonCount *
      Motion.projected X.data P (Levels.localParams P (flavors P) D R.grad) (row X.photons)
        (h.side X.data) (X.loops P y) = _
  have he : X.expandedMatrix P D y =
      lineMatrix u (P.m * 1) (shiftedMomenta u.w (P.m * contourShift P) y) (vertexFactor P D r)
          (physicalLine P D r 0) := by
    funext a μ
    exact X.expandedMatrix_eq P D y a μ
  rw [X.projected_eq_jet P D hP hL y, he, photonWeight_reflect X]
  unfold physicalIntegrand physicalKernel
  simp only [div_eq_mul_inv]
  ring

end

end QED.FourLoop.GroupV.Link
