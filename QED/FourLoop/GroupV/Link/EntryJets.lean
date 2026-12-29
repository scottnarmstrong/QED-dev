/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.EntryMatch

/-!
# Momenta, vertices and lines of a catalogue graph in the order of its word
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainProof.SetCLink QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetECtProj QED.OpenCatalogue.Routing
open QED.Algebra.DiracTrace QED.Dirac QED.ThreeLoopE.SetETrace
open Complex
open scoped Classical
open QED.ChainProof.SetCLink QED.OpenCatalogue.Routing QED.TwoLoop.LoopBound
open QED.ChainProof.SetECtProj QED.ChainProof.SetECtNumLink
open QED.ChainPilot.KS (Physical)
open QED.Algebra.DiracTrace
open QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj
open QED.Dirac QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-! ## Transfer jets of the individual factors -/

/-- A transfer in a single spatial direction. -/
private def shiftTransfer (p : Reference.ComplexMomentum) (c : ℂ) (a : Fin 3) (t : ℂ) :
    Reference.ComplexMomentum :=
  p + (t*c) • Pi.single a.succ 1

/-- The slash of a spatial transfer contributes the indicated Dirac matrix. -/
private theorem slash_shiftTransfer (p : Reference.ComplexMomentum) (c : ℂ) (a : Fin 3) (t : ℂ) :
    slashV (shiftTransfer p c a t) = slashV p + (t*c) • gamma a.succ := by
  rw [shiftTransfer, Check.slashV_add, Check.slashV_smul]
  congr 2
  fin_cases a <;> simp [slashV, Minkowski.metric, Pi.single_apply]

/-- The rotated denominator is quadratic in the spatial transfer. -/
private theorem dot_shiftTransfer (p : Reference.ComplexMomentum) (c : ℂ) (a : Fin 3) (t : ℂ) :
    dotV (shiftTransfer p c a t) (shiftTransfer p c a t) =
      dotV p p + t * (2 * p a.succ * c) + t^2 * c^2 := by
  simp only [ProjLines.dotV_self, shiftTransfer, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases a <;> simp [Fin.sum_univ_three, Pi.single_apply] <;> ring

/-- The dual number of an affine matrix consists of its constant and its linear term. -/
private theorem jet_affine (A B : SeSpinMatrix) :
    Jet (fun t : ℝ => A + (t : ℂ) • B) ⟨A,B⟩ := by
  refine ⟨by simp [TrivSqZeroExt.fst], fun i j => ?_⟩
  simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TrivSqZeroExt.snd] using
    (((hasDerivAt_id' (0 : ℂ)).mul_const (B i j)).const_add (A i j)).comp_ofReal (z := 0)

/-- The quotient rule entrywise for an affine numerator and quadratic denominator. -/
private theorem jet_inv_smul_affine (A B : SeSpinMatrix) (d k q : ℂ) (hd : d ≠ 0) :
    Jet (fun t : ℝ => (d + (t : ℂ)*k + (t : ℂ)^2*q)⁻¹ • (A + (t : ℂ) • B))
      ⟨d⁻¹ • A, d⁻¹ • B - (k / d) • (d⁻¹ • A)⟩ := by
  refine ⟨by simp [TrivSqZeroExt.fst], fun i j => ?_⟩
  have h : HasDerivAt (fun t : ℂ => d + t*k + t^2*q) k 0 := by
    have h := (((hasDerivAt_id' (0 : ℂ)).mul_const k).const_add d).add
      (((hasDerivAt_id' (0 : ℂ)).pow 2).mul_const q)
    apply h.congr_deriv
    norm_num
  have hn := ((hasDerivAt_id' (0 : ℂ)).mul_const (B i j)).const_add (A i j)
  have hD : d + (0 : ℂ)*k + (0 : ℂ)^2*q ≠ 0 := by simpa using hd
  have H := ((h.fun_inv hD).mul hn).comp_ofReal (z := 0)
  simp only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, one_mul] at H
  convert H using 1
  · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · simp only [TrivSqZeroExt.snd, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- The complexified electron propagator with its contraction factor. -/
def complexElectron (P : Params) (p : Reference.ComplexMomentum) : SeSpinMatrix :=
  (dotV p p + (P.m : ℂ)^2)⁻¹ •
    ((-(1 / Complex.I)) • slashV p + ((1 / Complex.I) * (P.m : ℂ)) • (1 : SeSpinMatrix))

/-- With the transfer in units of the mass, the electron propagator to first order is the dual
number of the reference integrand. -/
private theorem electron_jet (P : Params) (p : Reference.ComplexMomentum) (c : ℂ) (a : Fin 3)
    (hd : dotV p p + (P.m : ℂ)^2 ≠ 0) :
    Jet (fun t : ℝ => complexElectron P (shiftTransfer p ((P.m : ℂ)*c) a t))
      (electronFactor P 0 p c a) := by
  let m : ℂ := P.m
  let d := dotV p p + m^2
  let A : SeSpinMatrix := m • 1 - slashV p
  let B : SeSpinMatrix := (-(m*c)) • gamma a.succ
  have h := (jet_inv_smul_affine A B d (2 * p a.succ * (m*c)) ((m*c)^2) hd).smul (1 / Complex.I)
  have hfun : (fun t : ℝ => complexElectron P (shiftTransfer p (m*c) a t)) =
      (fun t : ℝ => (1/Complex.I : ℂ) •
        ((d + (t : ℂ)*(2 * p a.succ * (m*c)) + (t : ℂ)^2*(m*c)^2)⁻¹ • (A + (t : ℂ) • B))) := by
    funext t
    simp only [complexElectron, dot_shiftTransfer, slash_shiftTransfer, d, A, B]
    rw [show dotV p p + (t:ℂ)*(2*p a.succ*(m*c)) + (t:ℂ)^2*(m*c)^2 + (P.m:ℂ)^2 =
        dotV p p + m^2 + (t:ℂ)*(2*p a.succ*(m*c)) + (t:ℂ)^2*(m*c)^2 by
      dsimp [m]
      ring]
    module
  rw [hfun]
  convert h using 1
  unfold electronFactor
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  congr 1
  apply TrivSqZeroExt.ext
  · rfl
  · change (-(m*c) / d) • gamma a.succ - (2 * p a.succ * m * c / d) • (d⁻¹ • A) =
      d⁻¹ • B - (2 * p a.succ * (m*c) / d) • (d⁻¹ • A)
    dsimp [B]
    module

/-- A positive grade carries the counterterm of level one less than that grade. -/
private theorem contact_jet (P : Params) (D : Ct) (p : Reference.ComplexMomentum) (c : ℂ) (a :
    Fin 3)
    (k : ℕ) (hk : 0 < k) (μ : Fin 4) :
    Jet (fun t : ℝ => vtxC (ctParamsLevel P (flavors P) D (k-1)) .fermionCt μ
      (shiftTransfer p ((P.m : ℂ)*c) a t)) (insertionFactor P D p c a k) := by
  have hk' : k - 1 + 1 = k := by omega
  have ha := (jet_affine
      (gradedCounterterm P D.d₂ k • slashV p + (gradedCounterterm P D.dm k * (P.m : ℂ)) • (1 :
          SeSpinMatrix))
      ((gradedCounterterm P D.d₂ k * (P.m : ℂ) * c) • gamma a.succ)).smul (-Complex.I)
  convert ha using 1
  funext t
  simp only [vtxC, ctParamsLevel, hk', gradedCounterterm, Nat.ne_of_gt hk, ite_false,
    slash_shiftTransfer, Complex.ofReal_mul, Complex.ofReal_pow]
  have hflavor : (flavors P).openLine = electron := rfl
  have hmass : (flavors P).mass (flavors P).openLine = P.m := rfl
  rw [hmass, hflavor]
  change _ = (-Complex.I : ℂ) •
    (((P.e : ℂ) ^ (2 * k) * D.d₂ electron (k - 1)) • slashV p +
      ((P.e : ℂ) ^ (2 * k) * D.dm electron (k - 1) * (P.m : ℂ)) • (1 : SeSpinMatrix) +
      (t : ℂ) • (((P.e : ℂ) ^ (2 * k) * D.d₂ electron (k - 1) * (P.m : ℂ) * c) • gamma a.succ))
  module
  rfl

/-! ## Routing on the shifted contour -/

/-- The momentum after the vertex `j` of the graph. -/
def expandedMom (P : Params) (u : PlacedWord) (r : Contacts) (y : Reference.PhotonMomenta u.w) (j :
    ℕ) : Reference.ComplexMomentum :=
  Pi.single 0 (P.m : ℂ) -
    ∑ l : ↥u.photons, if (((nodes u r).take (j+1)).map Prod.snd).count (some l.val) = 1 then
      shiftedMomenta u.w (P.m * contourShift P) y l else 0

/-- The momentum is the same after a vertex and after each of its contacts. -/
theorem expandedMom_at_block (P : Params) (u : PlacedWord) (r : Contacts)
    (hr : r.length = u.sites.length) (y : Reference.PhotonMomenta u.w)
    (i : Fin (u.sites.zip r).length) (k : Fin (expandBlock (u.sites.zip r)[i]).length) :
    expandedMom P u r y (blockStart expandBlock (u.sites.zip r) i + k) =
      lineMomentum u (P.m * 1) (shiftedMomenta u.w (P.m * contourShift P) y) i := by
  simp only [expandedMom, lineMomentum, mul_one]
  simp_rw [count_at_block u r hr i k]

/-- After the reflection and the shift of the contour the photon momenta are the negatives of those
of the reference integrand. -/
theorem shiftedPhoton (P : Params) (u : PlacedWord) (π : ↥u.photons ≃ Fin u.photonCount)
    (y : Reference.PhotonMomenta u.w) (j : Fin u.photonCount) :
    shiftPt Complex.I (fun _ => -(P.m * contourShift P)) (fun j => -y (π.symm j)) j =
      -shiftedMomenta u.w (P.m * contourShift P) y (π.symm j).val := by
  have hm : (π.symm j).val ∈ u.w.toFinset := (π.symm j).2
  funext μ
  refine Fin.cases ?_ (fun μ => ?_) μ
  · simp [shiftPt, shiftedMomenta, hm, shiftedBy, add_comm]
    rfl
  · simp [shiftPt, shiftedMomenta, hm, shiftedBy]
    rfl

/-- Coefficient one in the catalogue routing means that the photon is open. -/
private theorem row_eq_open {m : ℕ} {R : RepC (m+1)} {h : Standard R.rep}
    {u r} (M : WordMatch R h u r) (π : ↥u.photons ≃ Fin u.photonCount)
    {tag : Fin (m+1) → Fin u.photonCount} (ht : Marked (π.symm.trans M.photon) tag)
    (i : Fin m) (l : ↥u.photons) :
    row (π.symm.trans M.photon) (.inl ((h.layout _ ht).line i)) (π l) =
      if (((nodes u r).take (i.val+1)).map Prod.snd).count (some l.val) = 1 then 1 else 0 := by
  simp only [M.open_iff, row, tube]
  change (if (M.photon (π.symm (π l))).1.1 ≤ (h.strand i.rev).1.1 ∧
      (h.strand i.rev).1.1 < (M.photon (π.symm (π l))).head.1 then (1 : ℤ) else 0) = _
  rw [π.symm_apply_apply, h.head_at]
  have he : (M.photon l).1.1 ≤ i.rev.castSucc ∧ i.rev.castSucc < (M.photon l).head.1 ↔
      (M.photon l).head.1.rev.val ≤ i.val ∧ i.val < (M.photon l).1.1.rev.val := by
    simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_rev]
    have h₁ := (M.photon l).1.1.isLt
    have h₂ := (M.photon l).head.1.isLt
    have h₃ := i.isLt
    omega
  simp only [he]

/-- Each photon line, for either regulator mass, sees its own loop momentum. -/
theorem proj_qx_photon {m L : ℕ} {κ : Fin (m+1) → Wick.VertexKind}
    {C : Contraction 1 1 κ} (h : Standard C) (d : Fin L ≃ PhotonLine C)
    {tag : Fin (m+1) → Fin L} (ht : Marked d tag) (P : Params) (a : Fin 3)
    (t : ℂ) (w : Fin L → Reference.ComplexMomentum) (j : Fin L) (b : Bool) :
    (projLines (h.layout d ht) P (row d) (h.side (h.layout d ht))).qx a t w (.inr (j,b)) =
      w j := by
  funext μ
  simp only [ProjLines.qx, projLines, Sum.elim_inr, Standard.layout, photon_row,
    Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply, Complex.ofReal_zero, add_zero,
        mul_zero, zero_mul]

/-- The momentum of an electron line of the graph is the one of the word, with the transfer
coefficient of the catalogue. -/
private theorem proj_qx_electron {m : ℕ} {R : RepC (m+1)} {h : Standard R.rep}
    {u r} (M : WordMatch R h u r) (π : ↥u.photons ≃ Fin u.photonCount)
    {tag : Fin (m+1) → Fin u.photonCount} (ht : Marked (π.symm.trans M.photon) tag)
    (P : Params) (y : Reference.PhotonMomenta u.w) (a : Fin 3) (t : ℂ) (i : Fin m) :
    let d := π.symm.trans M.photon
    let O := h.layout d ht
    let w := shiftPt Complex.I (fun _ => -(P.m * contourShift P)) (fun j => -y (π.symm j))
    (projLines O P (row d) (h.side O)).qx a t w (.inl i) =
      shiftTransfer (expandedMom P u r y i) (OpenData.coef (h.side O i)) a t := by
  dsimp only
  funext μ
  simp only [ProjLines.qx, projLines, Sum.elim_inl, shiftTransfer, expandedMom,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply]
  have hsum :
      (∑ j : Fin u.photonCount,
          (row (π.symm.trans M.photon) (.inl ((h.layout _ ht).line i)) j : ℂ) *
            shiftPt Complex.I (fun _ => -(P.m * contourShift P)) (fun j => -y (π.symm j)) j μ) =
        -(∑ l : ↥u.photons, (if (((nodes u r).take (i.val+1)).map Prod.snd).count (some l.val) = 1
          then shiftedMomenta u.w (P.m * contourShift P) y l else 0) μ) := by
    rw [← π.sum_comp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [row_eq_open M π ht i l, shiftedPhoton, π.symm_apply_apply]
    split_ifs <;> simp
  rw [hsum]
  have hrest :
      (QED.TwoLoop.PauliZero.restMomentum P.m μ : ℂ) =
        if μ = 0 then (P.m : ℂ) else 0 := by
    fin_cases μ <;> simp [QED.TwoLoop.PauliZero.restMomentum]
  rw [hrest]
  split_ifs <;> ring

/-- The prescribed tilt is inside the safe range for at most four photons. -/
theorem safe_beta (P : Params) (hP : Physical P) (L : ℕ) (hL : L ≤ 4) :
    Safe P (fun _ : Fin L => -(P.m * contourShift P)) := by
  have hm := hP.hm
  have hg := hP.hγ
  have hβpos : 0 < contourShift P := by unfold contourShift; positivity
  have hβ : contourShift P ≤ 1/16 := min_le_left _ _
  have hγ : contourShift P * P.m ≤ P.mγ / 2 := by
    have h := min_le_right (1/16 : ℝ) (P.mγ / (2 * P.m))
    have hb := (le_div_iff₀ (by positivity : 0 < 2 * P.m)).mp h
    unfold contourShift
    linarith
  have hlt : P.m * contourShift P < P.mγ := by linarith [hP.hγ]
  have hpos : 0 < P.m * contourShift P := mul_pos hP.hm hβpos
  refine ⟨hP.hm, fun _ => neg_neg_of_pos hpos, fun _ => by simpa using hlt,
    fun _ => by simpa using hlt.trans hP.hL, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbound := mul_le_mul_of_nonneg_right (show (L : ℝ) ≤ 4 by exact_mod_cast hL) hpos.le
  have hmass := mul_le_mul_of_nonneg_left hβ hP.hm.le
  linarith [hP.hm]

/-- On the shifted contour no denominator vanishes at zero transfer. -/
private theorem shifted_den_ne {ι : Type} {L : ℕ} {S : ProjLines L ι} {b : Fin L → ℝ}
    (hS : S.Gap b) (y : Fin L → Momentum) (a : Fin 3) (i : ι) :
    S.den a 0 0 (shiftPt Complex.I b y) i ≠ 0 := by
  obtain ⟨c,δ,hc,hδ,h⟩ := ProjLines.exists_le_norm_den_one (a := a) (hS i)
  refine norm_pos_iff.mp (lt_of_lt_of_le (b := c * (1 + ‖rowv (S.row i) y‖)^2) (by positivity) ?_)
  exact h Complex.I 0 0 y (by norm_num) (by norm_num) (by simp) (by simpa using hδ.le)

/-! ## The probe and the transfer coefficients -/

/-- The next block begins immediately after the present block. -/
theorem blockStart_succ {α γ : Type} (f : α → List γ) (l : List α) (i : Fin l.length) :
    blockStart f l (i.val+1) = blockStart f l i + (f l[i.val]).length := by
  unfold blockStart
  rw [List.take_succ_eq_append_getElem i.isLt]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append]

/-- Block starts are monotone in the site index. -/
private theorem blockStart_mono {α γ : Type} (f : α → List γ) (l : List α) :
    Monotone (blockStart f l) := by
  intro i j h
  exact ((List.take_prefix_take_left (l := l) h).flatMap f).length_le

/-- A position in a block comes after exactly the starts of that and earlier blocks. -/
private theorem blockStart_le_iff {α γ : Type} (f : α → List γ) (l : List α)
    (p i : Fin l.length) (k : Fin (f l[i.val]).length) :
    blockStart f l p ≤ blockStart f l i + k.val ↔ p.val ≤ i.val := by
  constructor
  · intro h
    by_contra! hi
    have hc := blockStart_mono f l (show i.val+1 ≤ p.val by omega)
    rw [blockStart_succ] at hc
    have hk := k.isLt
    omega
  · intro h
    exact (blockStart_mono f l h).trans (Nat.le_add_right ..)

/-- The global position of a local block offset is a valid node index. -/
theorem block_lt_length {α γ : Type} (f : α → List γ) (l : List α)
    (i : Fin l.length) (k : Fin (f l[i.val]).length) :
    blockStart f l i + k.val < (l.flatMap f).length := by
  have h := blockStart_mono f l (Nat.succ_le_of_lt i.isLt)
  rw [blockStart_succ] at h
  simp only [blockStart, List.take_length] at h
  have hk := k.isLt
  unfold blockStart
  omega

/-- Looking up a global node index recovers the corresponding block entry. -/
theorem readNode_block (u : PlacedWord) (r : Contacts) (i : Fin (u.sites.zip r).length)
    (k : Fin (expandBlock (u.sites.zip r)[i.val]).length) :
    readNode u r (blockStart expandBlock (u.sites.zip r) i + k) =
        (expandBlock (u.sites.zip r)[i.val])[k.val] := by
  let L := u.sites.zip r
  unfold readNode
  change (L.flatMap expandBlock)[blockStart expandBlock L i + k.val]?.getD _ = _
  rw [flatMap_split expandBlock L i]
  change ((((L.take i).flatMap expandBlock) ++ _)[((L.take i).flatMap expandBlock).length +
      k.val]?).getD _ = _
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  change ((expandBlock L[i.val] ++ (L.drop (i.val+1)).flatMap expandBlock)[k.val]?).getD _ = _
  have hk : k.val < (expandBlock L[i.val]).length := k.isLt
  rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk, Option.getD_some]

/-- The entry of the zipped list at a vertex is the vertex with its counterterms. -/
theorem zip_site (u : PlacedWord) (r : Contacts) (i : Fin (u.sites.zip r).length) :
    (u.sites.zip r)[i.val] = (u.sites[i.val]'(List.lt_length_left_of_zip i.isLt),
        contactsAt r i) := by
  change (u.sites.zip r)[i.val]'i.isLt = _
  rw [List.getElem_zip, contactsAt, List.getElem?_eq_getElem (List.lt_length_right_of_zip i.isLt),
    Option.getD_some]

/-- The external vertex is at its place in the word. -/
private theorem pts_probe (u : PlacedWord) (p : ℕ) (hp : u.p = some p) (hp' : p < u.w.length) :
    p < u.sites.length ∧ u.sites[p]? = some none := by
  have ht : (u.w.take p).length = p := by simp [Nat.min_eq_left hp'.le]
  have he : ((u.w.take p).map some).length = p := by simp only [List.length_map, ht]
  have hl : p < u.sites.length := by
    simp only [PlacedWord.sites, hp, markedWord, List.length_append, List.length_map, ht,
      List.length_singleton]
    omega
  refine ⟨hl, ?_⟩
  simp only [PlacedWord.sites, hp, markedWord, List.append_assoc, List.singleton_append]
  rw [List.getElem?_append_right he.le, he, Nat.sub_self]
  rfl

/-- An odd vertex with no internal photon partner is the external photon vertex. -/
private theorem unpaired_vertex {m : ℕ} {R : RepC (m+1)} {h : Standard R.rep}
    {u r} (M : WordMatch R h u r) (i : Fin (m+1)) (ho : (readNode u r i).1 % 2 = 1)
    (hn : (readNode u r i).2 = none) : i.rev = h.x0.1 := by
  have hg : OpenCatalogue.cost R.grad i.rev % 2 = 1 := by rwa [M.cost_eq i]
  have hh := (cost_odd_iff R h i.rev).mp hg
  let s : Wick.PhotonSlot R.kinds := ⟨i.rev, ⟨0, hh⟩⟩
  let d := M.photon
  rcases h.coverage h.numbering s with he | ⟨j,he | he⟩
  · exact congrArg Sigma.fst he
  · have e : i = (h.numbering j).1.1.rev := by rw [← he]; simp [s]
    let l := d.symm (h.numbering j)
    have he' : d l = h.numbering j := d.apply_symm_apply _
    have hx := (M.ends l i).mpr (.inl (by rw [he']; exact e))
    rw [hn] at hx
    cases hx
  · have e : i = (h.numbering j).head.1.rev := by rw [← he]; simp [s]
    let l := d.symm (h.numbering j)
    have he' : d l = h.numbering j := d.apply_symm_apply _
    have hx := (M.ends l i).mpr (.inr (by rw [he']; exact e))
    rw [hn] at hx
    cases hx

/-- The position of the external vertex in the graph is the start of its block. -/
private theorem probe_index {m : ℕ} {R : RepC (m+1)} {h : Standard R.rep}
    {u r} (M : WordMatch R h u r) (hr : r.length = u.sites.length)
    (p : ℕ) (hp : u.p = some p) (hp' : p < u.w.length) :
    h.x0.1.rev.val = blockStart expandBlock (u.sites.zip r) p := by
  obtain ⟨hpi, hnone⟩ := pts_probe u p hp hp'
  let i : Fin (u.sites.zip r).length := ⟨p,by simpa [hr] using hpi⟩
  let z : Fin (expandBlock (u.sites.zip r)[i.val]).length := ⟨0, by simp [expandBlock]⟩
  have hlt : blockStart expandBlock (u.sites.zip r) p < m+1 := by
    have H := block_lt_length expandBlock (u.sites.zip r) i z
    change blockStart expandBlock (u.sites.zip r) p + 0 < (nodes u r).length at H
    rwa [Nat.add_zero,M.length_eq] at H
  let j : Fin (m+1) := ⟨blockStart expandBlock (u.sites.zip r) p, hlt⟩
  have he := readNode_block u r i z
  have he' : readNode u r j = (2*(contactsAt r p).1+1, none) := by
    have hval : u.sites[p] = none := Option.some.inj ((List.getElem?_eq_getElem hpi).symm.trans
        hnone)
    simp only [z, Nat.add_zero, expandBlock, List.getElem_cons_zero, zip_site] at he
    simpa only [i, Fin.val_mk, hval] using he
  have he'' := unpaired_vertex M j (by rw [he']; simp) (by rw [he'])
  have e := congrArg Fin.rev he''
  rw [Fin.rev_rev] at e
  exact congrArg Fin.val e.symm

/-- The transfer coefficient of the catalogue is the one of the word. -/
theorem coef_eq_at_block {m : ℕ} {R : RepC (m+1)} {h : Standard R.rep}
    {u r} (M : WordMatch R h u r) {L : ℕ} (d : Fin L ≃ PhotonLine R.rep)
    {tag : Fin (m+1) → Fin L} (ht : Marked d tag)
    (p : ℕ) (hp : u.p = some p) (hp' : p < u.w.length) (hr : r.length = u.sites.length)
    (i : Fin (u.sites.zip r).length) (k : Fin (expandBlock (u.sites.zip r)[i.val]).length)
    (j : Fin m) (hj : j.val = blockStart expandBlock (u.sites.zip r) i + k.val) :
    (OpenData.coef (h.side (h.layout d ht) j) : ℂ) = transferCoeff u i := by
  have hj' : (h.strand j.rev).1.1 < h.x0.1 ↔ p ≤ i.val := by
    have he : (h.strand j.rev).1.1 < h.x0.1 ↔ h.x0.1.rev.val ≤ j.val := by
      rw [h.head_at]
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_rev]
      have h0 := h.x0.1.isLt
      have h1 := j.isLt
      omega
    have hpi := (pts_probe u p hp hp').1
    let pi : Fin (u.sites.zip r).length := ⟨p, by simpa [hr] using hpi⟩
    rw [he, probe_index M hr p hp hp', hj]
    exact blockStart_le_iff expandBlock (u.sites.zip r) pi i k
  change (OpenData.coef (decide ((h.strand j.rev).1.1 < h.x0.1)) : ℂ) = _
  by_cases hi : i.val < p
  · have hn : ¬(h.strand j.rev).1.1 < h.x0.1 := fun hh => (Nat.not_le_of_gt hi) (hj'.mp hh)
    simp [OpenData.coef, hn, transferCoeff, hp, PlacedWord.cut, hi]
  · simp [OpenData.coef, hj'.mpr (Nat.le_of_not_gt hi), transferCoeff, hp, PlacedWord.cut, hi]

/-! ## The jets in the matched catalogue layout -/

section

/-- A graph that matches a word with counterterms, with the position of the external vertex. -/
structure MatchedLayout {m : ℕ} (R : RepC (m+1)) (h : Standard R.rep)
    (u : PlacedWord) (r : Contacts) where
  word : WordMatch R h u r
  length_eq : r.length = u.sites.length
  last_empty : ∀ t, r.getLast? = some t → t.2 = []
  cut : ℕ
  probe_eq : u.p = some cut
  cut_lt : cut < u.w.length
  number : ↥u.photons ≃ Fin u.photonCount
  tag : Fin (m+1) → Fin u.photonCount
  marked : Marked (number.symm.trans word.photon) tag

variable {m : ℕ} {R : RepC (m+1)} {h : Standard R.rep} {u : PlacedWord} {r : Contacts}

variable (X : MatchedLayout R h u r)

/-- The numbering of the photon lines. -/
abbrev MatchedLayout.photons := X.number.symm.trans X.word.photon

/-- The layout of the graph with this numbering. -/
abbrev MatchedLayout.data := h.layout X.photons X.marked

/-- The electron lines of the graph in the order of the word. -/
abbrev MatchedLayout.lines (P : Params) := projLines X.data P (row X.photons) (h.side X.data)

/-- The numbering of the loops. -/
abbrev MatchedLayout.loops (P : Params) (y : Reference.PhotonMomenta u.w) :=
  shiftPt Complex.I (fun _ => -(P.m * contourShift P)) (fun j => -y (X.number.symm j))

/-- The coefficient of the counterterms. -/
def MatchedLayout.coefficient (j : Fin m) : ℂ := OpenData.coef (h.side X.data j)

/-- The electron input at dimensionless transfer t. -/
private theorem MatchedLayout.electron_input (P : Params) (y : Reference.PhotonMomenta u.w) (a :
    Fin 3) (t : ℝ) (i : Fin m) :
    (X.lines P).qx a (↑(P.m*t)) (X.loops P y) (.inl i) =
      shiftTransfer (expandedMom P u r y i) ((P.m : ℂ) * X.coefficient i) a t := by
  rw [proj_qx_electron X.word X.number X.marked]
  simp only [shiftTransfer, MatchedLayout.coefficient, Complex.ofReal_mul]
  simp only [mul_assoc, mul_left_comm (P.m : ℂ) (t : ℂ)]

/-- The matched layout satisfies the denominator condition on the prescribed contour. -/
theorem MatchedLayout.denominator_ne (P : Params) (hP : Physical P) (hL : u.photonCount ≤ 4)
    (y : Reference.PhotonMomenta u.w) (a : Fin 3) (i : Fin m ⊕ Fin u.photonCount × Bool) :
    (X.lines P).den a 0 0 (X.loops P y) i ≠ 0 :=
  shifted_den_ne (h.open_gap X.photons X.data P (h.side X.data) rfl (safe_beta P hP _ hL)) _ _ _

/-- A vertex has the index of its photon, or the external index. -/
theorem MatchedLayout.vertex_label (i : Fin (m+1)) (ho : (readNode u r i).1 % 2 = 1)
    (μ : Fin 4) (σ : Fin u.photonCount → Fin 4) :
    X.data.lab μ σ i.rev =
      match (readNode u r i).2 with
      | none => μ
      | some l => if hl : l ∈ u.photons then σ (X.number ⟨l,hl⟩) else μ := by
  cases hl : (readNode u r i).2 with
  | none => simp [OpenData.lab, Standard.layout, unpaired_vertex X.word i ho hl]
  | some l =>
    have hm := node_label_mem u r X.length_eq hl
    let ll : ↥u.photons := ⟨l,hm⟩
    have hi : i.rev ≠ h.x0.1 := by
      intro he
      have hi' : i = h.x0.1.rev := Fin.rev_injective (by simpa using he)
      rw [hi', X.word.probe] at hl
      cases hl
    change (if i.rev = h.x0.1 then μ else σ (X.tag i.rev)) =
      (if hp : l ∈ u.photons then σ (X.number ⟨l,hp⟩) else μ)
    simp only [hi, ite_false, dite_eq_left hm]
    congr 1
    have he : X.photons (X.number ll) = X.word.photon ll := by
      exact congrArg X.word.photon (X.number.symm_apply_apply ll)
    rcases (X.word.ends ll i).mp hl with hfirst | hsecond
    · have hrev := congrArg Fin.rev hfirst
      simp only [Fin.rev_rev] at hrev
      rw [hrev, ← he]
      exact X.marked.first _
    · have hrev := congrArg Fin.rev hsecond
      simp only [Fin.rev_rev] at hrev
      rw [hrev, ← he]
      exact X.marked.second _

/-- The factor of a line of the graph. -/
def MatchedLayout.gapJet (P : Params) (y : Reference.PhotonMomenta u.w) (a : Fin 3) (i : Fin m) :
    SeCtDual :=
  electronFactor P 0 (expandedMom P u r y i) (X.coefficient i) a

/-- The factor of a vertex of the graph. -/
def MatchedLayout.vertexJet (P : Params) (D : Ct) (y : Reference.PhotonMomenta u.w) (a : Fin 3)
    (μ : Fin 4) (σ : Fin u.photonCount → Fin 4) (i : Fin (m+1)) : SeCtDual :=
  let cp := (readNode u r i).1
  if cp % 2 = 1 then
    TrivSqZeroExt.inl ((Complex.I * (P.e : ℂ) *
      (if cp/2 = 0 then 1 else gradedCounterterm P D.d₁ (cp/2))) • gamma (X.data.lab μ σ i.rev))
  else
    let c := if hi : 0 < i.val then X.coefficient ⟨i.val-1,by omega⟩ else 0
    insertionFactor P D (expandedMom P u r y (i.val-1)) c a (cp/2)

/-- A catalogue vertex kind and level are read from its positive cost. -/
private theorem MatchedLayout.vertex_of_cost (h : Standard R.rep) (P : Params) (D : Ct) (g :
    Graded.Grading R.kinds)
    (v : Fin (m+1)) (μ : Fin 4) (p : Reference.ComplexMomentum) :
    let k := OpenCatalogue.cost g v
    vtxC (Levels.localParams P (flavors P) D g v) (R.kinds v) μ p =
      vtxC (ctParamsLevel P (flavors P) D (k/2-1)) (OpenCatalogue.kind k) μ p := by
  intro k
  have he := congrFun (OpenCatalogue.kind_cost h.hk g) v
  change OpenCatalogue.kind k = R.kinds v at he
  have hl : Levels.level g v = k/2-1 := by
    unfold Levels.level
    by_cases hg : R.kinds v = .gauge
    · simp [k, OpenCatalogue.cost, hg, Wick.VertexKind.order]
    · rw [dite_eq_right hg]
      dsimp only [k]
      rw [OpenCatalogue.cost, dite_eq_left hg]
      generalize g ⟨v,hg⟩ = z
      have hn := h.hk v
      cases hk : R.kinds v <;> simp_all [Wick.VertexKind.order]
      all_goals omega
  simp only [Levels.localParams, hl, he]

/-- A vertex of odd order is a gamma matrix, with the coefficient of the counterterm if there is
one. -/
private theorem MatchedLayout.odd_cost_vertex (P : Params) (D : Ct) (k : ℕ) (hk : k%2 = 1)
    (p : Reference.ComplexMomentum) (μ : Fin 4) :
    vtxC (ctParamsLevel P (flavors P) D (k/2-1)) (OpenCatalogue.kind k) μ p =
      (Complex.I * (P.e : ℂ) * (if k/2 = 0 then 1 else gradedCounterterm P D.d₁ (k/2))) • gamma μ
          := by
  by_cases h : k/2 = 0
  · have h1 : k = 1 := by omega
    simp [h1, vtxC, OpenCatalogue.kind, ctParamsLevel]
  · have h1 : k ≠ 1 := by omega
    have h2 : k%2 ≠ 0 := by omega
    have h3 : k/2-1+1 = k/2 := by omega
    simp only [OpenCatalogue.kind, h1, h2, ite_false, vtxC, ctParamsLevel, h3, gradedCounterterm, h,
      Complex.ofReal_mul, Complex.ofReal_pow]
    have he : (flavors P).openLine = electron := rfl
    rw [he]
    congr 1
    ring

/-- The factor of a vertex to first order in the transfer. -/
theorem MatchedLayout.vertex_factor_jet (P : Params) (D : Ct) (y :
    Reference.PhotonMomenta u.w) (a : Fin 3)
    (μ : Fin 4) (σ : Fin u.photonCount → Fin 4) (i : Fin (m+1)) :
    Jet (fun t : ℝ => vtxC (Levels.localParams P (flavors P) D R.grad (X.data.ord i))
      (R.kinds (X.data.ord i)) (X.data.lab μ σ (X.data.ord i))
      (OpenData.prev 0 (fun j => (X.lines P).qx a (↑(P.m*t)) (X.loops P y) (.inl j)) i))
      (X.vertexJet P D y a μ σ i) := by
  have hval : X.data.ord i = i.rev := rfl
  unfold MatchedLayout.vertexJet
  simp only [hval, MatchedLayout.vertex_of_cost (h := h), X.word.cost_eq]
  set cp := (readNode u r i).1 with hcp
  have hpos : 0 < cp := by rw [hcp, ← X.word.cost_eq i]; exact OpenCatalogue.positive R.grad i.rev
  by_cases hc : cp % 2 = 1
  · simp only [hc, ite_true, MatchedLayout.odd_cost_vertex P D cp hc]
    apply Jet.const
  · have h0 : cp % 2 = 0 := by omega
    have h1 : cp ≠ 1 := by omega
    have hk : 0 < cp/2 := by omega
    have hf : OpenCatalogue.kind cp = .fermionCt := by simp [OpenCatalogue.kind, h0, h1]
    have hi : 0 < i.val := by
      by_contra! hi
      have he : i = 0 := Fin.ext (by simpa only [Fin.val_zero] using Nat.eq_zero_of_le_zero hi)
      have he' := congrFun (OpenCatalogue.kind_cost h.hk R.grad) i.rev
      change OpenCatalogue.kind (OpenCatalogue.cost R.grad i.rev) = R.kinds i.rev at he'
      rw [X.word.cost_eq, ← hcp, hf, ← hval, he] at he'
      exact X.data.h0 he'.symm
    let j : Fin m := ⟨i.val-1, by have hi' := i.isLt; omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    simp only [hc, ite_false, dite_eq_left hi, hf]
    have hprev (f : Fin m → Reference.ComplexMomentum) : OpenData.prev 0 f i = f j := by
      rw [← hj]
      rfl
    simp only [hprev, X.electron_input]
    exact contact_jet P D _ _ a _ hk _

/-- The factor of a line to first order in the transfer. -/
theorem MatchedLayout.gap_factor_jet (P : Params) (hP : Physical P) (hL : u.photonCount ≤ 4)
    (y : Reference.PhotonMomenta u.w) (a : Fin 3) (i : Fin m) :
    Jet (fun t : ℝ => complexElectron P
        ((X.lines P).qx a (↑(P.m*t)) (X.loops P y) (.inl i))) (X.gapJet P y a i) := by
  simp only [X.electron_input, MatchedLayout.gapJet]
  apply electron_jet
  have hd := X.denominator_ne P hP hL y a (.inl i)
  have he := X.electron_input P y a 0 i
  simp only [mul_zero, Complex.ofReal_zero, shiftTransfer, zero_mul, zero_smul, add_zero] at he
  simp only [ProjLines.den, he, Complex.ofReal_zero, zero_mul, sub_zero] at hd
  exact hd

end

end

end QED.FourLoop.GroupV.Link
