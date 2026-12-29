/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Fin.Tuple.Finset
public import QED.FourLoop.GroupV.Link.Fubini
public import QED.FourLoop.GroupV.Link.Units

/-!
# Convergence and value of the momentum integral of a graph
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.Dirac QED.Algebra.DiracTrace
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainPilot.KS (Physical)
open MeasureTheory BigOperators
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The placed words satisfy the hypotheses of the contour bound. -/
private theorem fits_of_named_mem {q : Projection} {u : PlacedWord} {T : Finset Photon}
    (hu : u ∈ placedWords (isVertex q) T) : u.IsFor q := by
  obtain ⟨w, hw, hw'⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hw'
  subst u
  have hproper := (Finset.mem_filter.mp hw).2
  refine ⟨?_, ?_⟩
  · simpa only [PlacedWord.photons, hproper.2.1] using hproper
  · cases hv : isVertex q
    · have e : p = none := by simpa [places, hv] using hp
      subst p
      simp [IsPosition]
    · have hp' : p ∈ (Finset.Ico 1 (List.ofFn w).length).image some := by
        simpa [places, hv] using hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
      exact ⟨⟨hj₁, hj₂⟩, rfl⟩

/-- A list of contacts has at most as many entries as its total order. -/
private theorem piece_length_le_sum {L : List ℕ} (h : L ∈ lineContacts) : L.length ≤ L.sum := by
  simp [lineContacts] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Counterterms of a word have no contacts after the last vertex, and their total order bounds the
number of contacts. -/
private theorem decs_contacts {m d : ℕ} {r : Contacts} (hr : r ∈ contactsOfOrder m d) :
    (∀ i : Fin m, i.val + 1 = m → (contactsAt r i).2 = []) ∧
    (∑ i : Fin m, (contactsAt r i).2.length) ≤ d := by
  induction m generalizing d r with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      have he : r = [(d, [])] := by simpa [contactsOfOrder] using hr
      subst r
      simp [contactsAt]
    | succ m =>
      simp only [contactsOfOrder, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨t, ht, tail, htail, rfl⟩ := hr
      have ht' := List.mem_filter.mp ht
      have hcost : t.1 + t.2.sum ≤ d := of_decide_eq_true ht'.2
      obtain ⟨j, _, hpiece⟩ := List.mem_flatMap.mp ht'.1
      obtain ⟨L, hL, he⟩ := List.mem_map.mp hpiece
      have hlength : t.2.length ≤ t.2.sum := by
        rw [← he]
        exact piece_length_le_sum hL
      obtain ⟨hlast, hsum⟩ := ih htail
      constructor
      · intro i
        refine Fin.cases (by simp) (fun j hj => hlast j ?_) i
        change j.val + 1 + 1 = m + 1 + 1 at hj
        omega
      · rw [Fin.sum_univ_succ]
        change t.2.length + (∑ i : Fin (m + 1), (contactsAt tail i).2.length) ≤ d
        omega

/-- A single counterterm between propagators reduces to two powers. -/
private theorem contact_reduce (D : Ct) (p : Reference.ComplexMomentum) (c : ℂ) (b : Fin 3) (r : ℕ)
    (hp : dotV p p + 1 ≠ 0) :
    let Y := -seCtProp c p b
    Y * contactVertex D p c b r * Y = -(countertermCoeff D.d₂ r • Y) +
        insertionSeries D r • Y ^ 2 := by
  dsimp only
  rw [neg_mul, neg_mul_neg, smul_neg, neg_neg, pow_two (-seCtProp c p b), neg_mul_neg,
    ← pow_two]
  have h := seCtSlot_one hp (countertermCoeff D.d₂ r) (countertermCoeff D.dm r) c b
  change -(seCtProp c p b * contactVertex D p c b r * seCtProp c p b) = _ at h
  have he := congrArg (fun A : SeCtDual => -A) h
  simpa only [neg_neg, neg_add, ← neg_smul, neg_sub, Nat.zero_add, pow_one, insertionSeries,
      Pi.sub_apply]
    using he

/-- Coefficients above the number of contacts vanish. -/
private theorem lineCoeff_zero (D : Ct) (L : List ℕ) (k : ℕ) (hk : L.length < k) :
    insertionCoeff D L k = 0 := by
  induction L generalizing k with
  | nil =>
    change 0 < k at hk
    simp [insertionCoeff, unitCoefficients, hk.ne']
  | cons r L ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      simp [insertionCoeff, ih k hk, ih (k + 1) (by omega)]

/-- A line with contacts is a sum of powers of the propagator. -/
private theorem string_expand (D : Ct) (p : Reference.ComplexMomentum) (c : ℂ) (b : Fin 3) (L :
    List ℕ)
    (hp : dotV p p + 1 ≠ 0) :
    let Y := -seCtProp c p b
    lineWithContacts Y (contactVertex D p c b) L =
      ∑ k ∈ Finset.range (L.length + 1), insertionCoeff D L k • Y ^ (k + 1) := by
  let Y := -seCtProp c p b
  change lineWithContacts Y (contactVertex D p c b) L =
    ∑ k ∈ Finset.range (L.length + 1), insertionCoeff D L k • Y ^ (k + 1)
  induction L with
  | nil => simp [lineWithContacts, insertionCoeff, unitCoefficients]
  | cons r L ih =>
    have hstring :
        lineWithContacts Y (contactVertex D p c b) (r :: L) =
          lineWithContacts Y (contactVertex D p c b) L * contactVertex D p c b r * Y := by
      simp [lineWithContacts, mul_assoc]
    have hstep (k : ℕ) :
        Y ^ (k + 1) * contactVertex D p c b r * Y =
          (-countertermCoeff D.d₂ r) • Y ^ (k + 1) + insertionSeries D r • Y ^ (k + 1 + 1) := by
      calc
        _ = Y ^ k * (Y * contactVertex D p c b r * Y) := by
          rw [pow_succ Y k]
          simp only [mul_assoc]
        _ = _ := by
          have hcontact : Y * contactVertex D p c b r * Y =
              -(countertermCoeff D.d₂ r • Y) + insertionSeries D r • Y ^ 2 :=
                  contact_reduce D p c b r hp
          rw [hcontact, mul_add, mul_neg, mul_smul_comm, mul_smul_comm, ← pow_succ,
            ← pow_add, neg_smul]
    rw [hstring, ih]
    simp only [Finset.sum_mul, smul_mul_assoc, hstep, smul_add, smul_smul,
      insertionCoeff, List.length_cons, add_smul, Finset.sum_add_distrib]
    have hfirst :
        (∑ k ∈ Finset.range (L.length + 1),
          (insertionCoeff D L k * -countertermCoeff D.d₂ r) • Y ^ (k + 1)) =
        ∑ k ∈ Finset.range (L.length + 1 + 1),
          (-countertermCoeff D.d₂ r * insertionCoeff D L k) • Y ^ (k + 1) := by
      rw [Finset.sum_range_succ _ (L.length + 1)]
      rw [lineCoeff_zero D L (L.length + 1) (by omega), mul_zero, zero_smul, add_zero]
      simp only [mul_comm]
    have hsecond :
        (∑ k ∈ Finset.range (L.length + 1),
          (insertionCoeff D L k * insertionSeries D r) • Y ^ (k + 1 + 1)) =
        ∑ k ∈ Finset.range (L.length + 1 + 1),
          (if k = 0 then 0 else insertionSeries D r * insertionCoeff D L (k - 1)) • Y ^ (k + 1) :=
              by
      rw [Finset.sum_range_succ' _ (L.length + 1)]
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, zero_smul, add_zero,
        mul_comm]
    rw [hfirst, hsecond]

/-- Distribute the product in its original matrix order over all site choices. -/
private theorem reverse_prod_sum {α R : Type*} [DecidableEq α] [Semiring R] {m : ℕ}
    (s : Fin m → Finset α) (F : Fin m → α → R) :
    (List.ofFn (fun i => ∑ k ∈ s i, F i k)).reverse.prod =
      ∑ a ∈ Fintype.piFinset s, (List.ofFn fun i => F i (a i)).reverse.prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := Finset.filter_piFinset_eq_map_consEquiv s (fun _ => True)
    simp only [Finset.filter_true] at hs
    rw [hs, Finset.sum_map, Finset.sum_product]
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      Equiv.toEmbedding_apply, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    change (List.ofFn (fun i : Fin m => ∑ k ∈ Fin.tail s i, F i.succ k)).reverse.prod *
      (∑ k ∈ s 0, F 0 k) = _
    rw [ih (Fin.tail s) (fun i => F i.succ), Finset.sum_mul_sum, Finset.sum_comm]

/-- Scalars factor out of an ordered product of dual matrices. -/
private theorem reverse_prod_smul {m : ℕ} (c : Fin m → ℂ) (F : Fin m → SeCtDual) :
    (List.ofFn fun i => c i • F i).reverse.prod =
      (∏ i, c i) • (List.ofFn F).reverse.prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    rw [ih (fun i => c i.succ) (fun i => F i.succ), Fin.prod_univ_succ,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (c 0)]

/-- For one line, the numbers of mass insertions up to the number of its contacts. -/
private def gapPowers (u : PlacedWord) (r : Contacts) (i : Fin u.sites.length) : Finset (Fin 5) :=
  Finset.univ.filter fun k => k.val ≤ (contactsAt r i).2.length

/-- The sum over these numbers as a sum over natural numbers. -/
private theorem sum_gapPowers {R : Type*} [AddCommMonoid R] (u : PlacedWord) (r : Contacts)
    (i : Fin u.sites.length) (f : ℕ → R) (hi : (contactsAt r i).2.length ≤ 4) :
    (∑ k ∈ gapPowers u r i, f k.val) = ∑ k ∈ Finset.range ((contactsAt r i).2.length + 1), f k := by
  refine Finset.sum_nbij Fin.val ?_ (fun a _ b _ h => Fin.ext h) ?_ (fun _ _ => rfl)
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Nat.le_of_lt_succ hk'

/-- The factor of a vertex and, unless it is the last one, of the line after it. -/
private def siteFactor (u : PlacedWord) (i : Fin u.sites.length) (v : ℂ) (G : SeSpinMatrix)
    (Y : SeCtDual) : SeCtDual :=
  let A : SeCtDual := TrivSqZeroExt.inl (v • G)
  if i.val + 1 = u.sites.length then A else Y * A

/-- The factor of a vertex and its line as a sum over the powers of the propagator. -/
private theorem site_expand (D : Ct) (u : PlacedWord) (r : Contacts) (i : Fin u.sites.length)
    (p : Reference.ComplexMomentum) (c : ℂ) (b : Fin 3) (G : SeSpinMatrix)
    (hlast : i.val + 1 = u.sites.length → (contactsAt r i).2 = [])
    (hsmall : (contactsAt r i).2.length ≤ 4)
    (hnz : i.val + 1 < u.sites.length → dotV p p + 1 ≠ 0) :
    siteFactor u i (vertexSeries D (contactsAt r i).1) G (dressedLine D r i p c b) =
      ∑ k ∈ gapPowers u r i, (vertexSeries D (contactsAt r i).1 * insertionCoeff D (contactsAt r
          i).2 k.val) •
        siteFactor u i 1 G ((-seCtProp c p b) ^ (k.val + 1)) := by
  by_cases hi : i.val + 1 = u.sites.length
  · have hs : gapPowers u r i = {0} := by
      apply Finset.ext
      intro k
      simp only [gapPowers, Finset.mem_filter, Finset.mem_univ, true_and, hlast hi,
        List.length_nil, Nat.le_zero, Finset.mem_singleton]
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [siteFactor, hi, hlast hi, hs, insertionCoeff, unitCoefficients, TrivSqZeroExt.inl_smul]
  · have hp := hnz (by omega)
    simp only [siteFactor, hi, ite_false, dressedLine, one_smul, TrivSqZeroExt.inl_smul,
        mul_smul_comm]
    rw [string_expand D p c b (contactsAt r i).2 hp, Finset.sum_mul, Finset.smul_sum]
    simp only [smul_mul_assoc, smul_smul]
    exact (sum_gapPowers u r i _ hsmall).symm

/-- The gamma matrix of a vertex, from its photon or the external index. -/
private def siteGamma (u : PlacedWord) (g : ↥u.photons → Fin 4) (μ : Fin 4)
    (i : Fin u.sites.length) : SeSpinMatrix :=
  gamma (match u.sites.get i with
    | none => μ
    | some l => if h : l ∈ u.photons then g ⟨l, h⟩ else μ)

/-- Expose the ordered site factors in the matrix definition. -/
private theorem matrix_eq_site (u : PlacedWord) (z : ℝ) (ξ : Photon →
    Reference.ComplexMomentum) (V : ℕ → ℂ) (Y : LineFactor)
    (b : Fin 3) (μ : Fin 4) :
    lineMatrix u z ξ V Y b μ =
      ∑ g : ↥u.photons → Fin 4, (∏ l, sdTraceMetricSign (g l)) •
        (List.ofFn fun i : Fin u.sites.length => siteFactor u i (V i) (siteGamma u g μ i)
          (Y i (lineMomentum u z ξ i) (transferCoeff u i) b)).reverse.prod := rfl

/-- Expand the contracted matrix in choices of one propagator power per site. -/
private theorem matrix_expand (D : Ct) (u : PlacedWord) (r : Contacts) (z : ℝ) (ξ : Photon →
    Reference.ComplexMomentum)
    (b : Fin 3) (μ : Fin 4)
    (hlast : ∀ i : Fin u.sites.length, i.val + 1 = u.sites.length → (contactsAt r i).2 = [])
    (hsmall : ∀ i : Fin u.sites.length, (contactsAt r i).2.length ≤ 4)
    (hnz : ∀ i : Fin u.sites.length, i.val + 1 < u.sites.length →
      dotV (lineMomentum u z ξ i) (lineMomentum u z ξ i) + 1 ≠ 0) :
    lineMatrix u z ξ (fun i => vertexSeries D (contactsAt r i).1) (dressedLine D r) b μ =
      ∑ a ∈ Fintype.piFinset (gapPowers u r), insertionWeight D u r a •
        lineMatrix u z ξ 1 (bareLine u a) b μ := by
  let coeff (i : Fin u.sites.length) (k : Fin 5) :=
    vertexSeries D (contactsAt r i).1 * insertionCoeff D (contactsAt r i).2 k.val
  let F (g : ↥u.photons → Fin 4) (i : Fin u.sites.length) (k : Fin 5) :=
    siteFactor u i 1 (siteGamma u g μ i)
      ((-seCtProp (transferCoeff u i) (lineMomentum u z ξ i) b) ^ (k.val + 1))
  have hline (g : ↥u.photons → Fin 4) :
      (List.ofFn fun i : Fin u.sites.length => siteFactor u i (vertexSeries D (contactsAt r i).1)
        (siteGamma u g μ i) (dressedLine D r i (lineMomentum u z ξ i) (transferCoeff u i)
            b)).reverse.prod =
      ∑ a ∈ Fintype.piFinset (gapPowers u r), insertionWeight D u r a •
        (List.ofFn fun i : Fin u.sites.length => siteFactor u i ((1 : ℕ → ℂ) i)
          (siteGamma u g μ i) (bareLine u a i (lineMomentum u z ξ i) (transferCoeff u i)
              b)).reverse.prod := by
    have hs : (fun i : Fin u.sites.length => siteFactor u i (vertexSeries D (contactsAt r i).1)
        (siteGamma u g μ i) (dressedLine D r i (lineMomentum u z ξ i) (transferCoeff u i) b)) =
        fun i => ∑ k ∈ gapPowers u r i, coeff i k • F g i k := by
      funext i
      exact site_expand D u r i _ _ _ _ (hlast i) (hsmall i) (hnz i)
    rw [hs, reverse_prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hbase : (fun i => F g i (a i)) = fun i : Fin u.sites.length =>
        siteFactor u i ((1 : ℕ → ℂ) i) (siteGamma u g μ i)
          (bareLine u a i (lineMomentum u z ξ i) (transferCoeff u i) b) := by
      funext i
      simp [F, bareLine, i.isLt]
    rw [reverse_prod_smul, hbase]
    rfl
  simp only [matrix_eq_site, hline, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => smul_comm _ _ _

/-- Both spin projections are complex-linear in the contracted matrix. -/
private def projectLinear (q : Projection) : (Fin 3 → Fin 4 → SeCtDual) →ₗ[ℂ] ℂ where
  toFun := projection q
  map_add' f g := by
    by_cases h : q = .pauli
    · simpa only [projection, h, ite_true, Pi.add_apply, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_add, one_smul, one_mul] using
        seCovPauliValue_linear 1 1 (fun μ => (f 0 μ).fst) (fun μ => (g 0 μ).fst)
          (fun b μ => (f b μ).snd) (fun b μ => (g b μ).snd)
    · simp [projection, h, TrivSqZeroExt.fst_add, Matrix.mul_add, Matrix.trace_add, add_div]
  map_smul' a f := by
    by_cases h : q = .pauli
    · simpa only [projection, h, ite_true, RingHom.id_apply, Pi.smul_apply, TrivSqZeroExt.fst_smul,
        TrivSqZeroExt.snd_smul, zero_smul, add_zero, zero_mul, smul_eq_mul] using
        seCovPauliValue_linear a 0 (fun μ => (f 0 μ).fst) (fun μ => (f 0 μ).fst)
          (fun b μ => (f b μ).snd) (fun b μ => (f b μ).snd)
    · simp [projection, h, TrivSqZeroExt.fst_smul, Matrix.trace_smul,
        smul_eq_mul, mul_div_assoc']

/-- The integrand with counterterms is a finite linear combination of bare integrands. -/
private theorem row_expand (P : Params) (D : Ct) (q : Projection) (z : ℝ) (u : PlacedWord) (r :
    Contacts)
    (y : Reference.PhotonMomenta u.w)
    (hlast : ∀ i : Fin u.sites.length, i.val + 1 = u.sites.length → (contactsAt r i).2 = [])
    (hsmall : ∀ i : Fin u.sites.length, (contactsAt r i).2.length ≤ 4)
    (hnz : ∀ i : Fin u.sites.length, i.val + 1 < u.sites.length →
      let p := lineMomentum u z (shiftedMomenta u.w (contourShift P) y) i
      dotV p p + 1 ≠ 0) :
    entryIntegrand P D q z u r y = ∑ a ∈ Fintype.piFinset (gapPowers u r),
      insertionWeight D u r a * bareIntegrand P q z u a y := by
  let ξ := shiftedMomenta u.w (contourShift P) y
  have hmat : lineMatrix u z ξ (fun i => vertexSeries D (contactsAt r i).1) (dressedLine D r) =
      ∑ a ∈ Fintype.piFinset (gapPowers u r), insertionWeight D u r a •
        lineMatrix u z ξ 1 (bareLine u a) := by
    funext b μ
    simpa only [Finset.sum_apply, Pi.smul_apply] using
      matrix_expand D u r z ξ b μ hlast hsmall hnz
  have hspin : entrySpinFactor P D q z u r y = ∑ a ∈ Fintype.piFinset (gapPowers u r),
      insertionWeight D u r a * spinFactor q u a z (contourShift P) y := by
    change projectLinear q (lineMatrix u z ξ (fun i => vertexSeries D (contactsAt r i).1)
        (dressedLine D r)) =
      ∑ a ∈ Fintype.piFinset (gapPowers u r), insertionWeight D u r a *
        projectLinear q (lineMatrix u z ξ 1 (bareLine u a))
    rw [hmat, map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [entryIntegrand, hspin, Finset.mul_sum, bareIntegrand,
      mul_left_comm (regulatedPhotons P u y)]

/-- In each term of the expansion the number of mass insertions is at most the total order of the
counterterms. -/
private theorem allowed_of_gapPowers {u : PlacedWord} {r : Contacts} {d : ℕ} {a : u.Insertions}
    (ha : a ∈ Fintype.piFinset (gapPowers u r)) (hd : u.photonCount + d ≤ 4)
    (hlast : ∀ i : Fin u.sites.length, i.val + 1 = u.sites.length → (contactsAt r i).2 = [])
    (hsum : (∑ i : Fin u.sites.length, (contactsAt r i).2.length) ≤ d) : u.IsAllowed a := by
  have hle (i : Fin u.sites.length) : (a i).val ≤ (contactsAt r i).2.length :=
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha i)).2
  constructor
  · intro i hi
    have h := hle i
    rw [hlast i hi] at h
    exact Fin.ext (Nat.eq_zero_of_le_zero h)
  · have hextras : u.insertionCount a ≤ d :=
      (Finset.sum_le_sum fun i _ => hle i).trans hsum
    omega

/-- The integrand with counterterms is integrable if the bare integrands are. -/
private theorem row_integrable (h01 : ContourShiftBounds) (h02 : HalfShiftLeReDenominator) (h09 :
    IntegrableJointIntegrand)
    (P : Params) (D : Ct) (hP : Physical P) (q : Projection) (n : ℕ) (hn : IsOrderFor q n)
    (z : ℝ) (hz : IsNearShell P q z) (u : PlacedWord) (r : Contacts) (hr : IsEntry q n u r) :
    Integrable (entryIntegrand P D q z u r) := by
  have hn₄ : n ≤ 4 := by
    have h := hn.2
    split at h <;> omega
  have hfit : u.IsFor q := fits_of_named_mem (Finset.mem_filter.mp hr.2.2.1).1
  have hbudget : u.photonCount + (n - u.photonCount) ≤ 4 := by
    have h := hr.2.1
    omega
  obtain ⟨hlast, hsum⟩ := decs_contacts hr.2.2.2
  have hsmall (i : Fin u.sites.length) : (contactsAt r i).2.length ≤ 4 := by
    have hi : (contactsAt r i).2.length ≤ ∑ j : Fin u.sites.length, (contactsAt r j).2.length :=
      Finset.single_le_sum (f := fun j : Fin u.sites.length => (contactsAt r j).2.length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hnz (y : Reference.PhotonMomenta u.w) (i : Fin u.sites.length) (hi : i.val +
      1 < u.sites.length) :
      let p := lineMomentum u z (shiftedMomenta u.w (contourShift P) y) i
      dotV p p + 1 ≠ 0 := by
    have hβ := h01 P hP
    have hre := h02 q u hfit (contourShift P) z hβ.1 hβ.2.1 hz.1 y i hi
    dsimp only at hre ⊢
    intro hzero
    rw [hzero, Complex.zero_re] at hre
    exact (half_pos hβ.1).not_ge hre
  have he : entryIntegrand P D q z u r = fun y =>
      ∑ a ∈ Fintype.piFinset (gapPowers u r), insertionWeight D u r a * bareIntegrand P q z u a y :=
    funext fun y => row_expand P D q z u r y hlast hsmall (hnz y)
  rw [he]
  refine integrable_finsetSum _ fun a ha => ?_
  have ha' := allowed_of_gapPowers ha hbudget hlast hsum
  exact (h09 P hP q u hfit a ha' z hz).2.const_mul _

/-- Each photon in the word contributes four real loop coordinates. -/
private theorem loop_finrank (u : PlacedWord) : Module.finrank ℝ (Reference.PhotonMomenta u.w) =
    4 * u.photonCount := by
  simp [Reference.PhotonMomenta, Momentum, Module.finrank_pi_fintype, PlacedWord.photonCount,
      PlacedWord.photons, mul_comm]

/-- The momentum integral of an entry converges absolutely, and its value in physical units is
`unitFactor` times the value in units of the electron mass; from the statements it depends on. -/
private theorem physicalValue_eq_of : ContourShiftBounds → HalfShiftLeReDenominator →
    IntegrableJointIntegrand → PhysicalIntegrandSmul → PhysicalValueEq := by
  intro h01 h02 h09 h04 P D hP q n hn z hz u r hr
  let f := physicalIntegrand P D q z u r
  let g := entryIntegrand P D q z u r
  let C := (P.m : ℂ) ^ (4 * u.photonCount)
  let s := unitFactor P q n
  have hm : 0 < P.m := hP.hm
  have hC : C ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm.ne')
  have hg : Integrable g := row_integrable h01 h02 h09 P D hP q n hn z hz u r hr
  have he : (fun y => C * f (P.m • y)) = fun y => s * g y :=
    funext fun y => h04 P D hP q n hn z hz u r hr y
  have hCinv : (((P.m ^ (4 * u.photonCount))⁻¹ : ℝ) : ℂ) = C⁻¹ := by simp [C]
  constructor
  · apply (integrable_comp_smul_iff volume f hm.ne').mp
    have hf : (fun y => f (P.m • y)) = fun y => C⁻¹ * (s * g y) := by
      funext y
      rw [← congrFun he y, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
    rw [hf]
    exact (hg.const_mul s).const_mul C⁻¹
  · change (∫ y, f y) = s * (∫ y, g y)
    calc
      (∫ y, f y) = C * (∫ y, f (P.m • y)) := by
        rw [Measure.integral_comp_smul_of_nonneg volume f P.m (hR := hm.le), loop_finrank,
          Complex.real_smul, hCinv, ← mul_assoc, mul_inv_cancel₀ hC, one_mul]
      _ = s * (∫ y, g y) := by
        rw [← integral_const_mul, he, integral_const_mul]

/-- **The momentum integral of an entry converges absolutely**, and its value in physical units is
`unitFactor` times the value in units of the electron mass. -/
theorem physicalValue_eq : PhysicalValueEq := physicalValue_eq_of contourShift_bounds
    half_shift_le_re_denominator integrable_jointIntegrand physicalIntegrand_smul

end

end QED.FourLoop.GroupV.Link
