/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# The value of a graph with counterterms as a sum over mass insertions
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainPilot.KS (Physical)
open MeasureTheory
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The shift of the contour is positive and at most `1/16`. -/
private theorem beta_bounds (P : Params) (hP : Physical P) :
    0 < contourShift P ∧ contourShift P ≤ 1 / 16 := by
  unfold contourShift
  exact ⟨lt_min (by norm_num) (div_pos hP.hγ (mul_pos (by norm_num) hP.hm)),
    min_le_left _ _⟩

/-- A power above the number of contacts has zero coefficient. -/
private theorem lineCoeff_eq_zero_of_length_lt (D : Ct) (L : List ℕ) {k : ℕ}
    (hk : L.length < k) : insertionCoeff D L k = 0 := by
  induction L generalizing k with
  | nil =>
    have hk₀ : k ≠ 0 := Nat.ne_of_gt hk
    simp [insertionCoeff, unitCoefficients, hk₀]
  | cons j L ih =>
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ k =>
      have h : L.length < k := Nat.lt_of_succ_lt_succ hk
      simp [insertionCoeff, ih h, ih (Nat.lt_trans h (Nat.lt_succ_self k))]

/-- Each contact in a list has at least order one. -/
theorem pieces_length_le_sum {L : List ℕ} (hL : L ∈ lineContacts) :
    L.length ≤ L.sum := by
  simp [lineContacts] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The number of contacts is at most the total order, and there are none after the last vertex. -/
private theorem decs_contact_bounds :
    ∀ (m d : ℕ) (r : Contacts), r ∈ contactsOfOrder m d →
      (∑ i : Fin m, (contactsAt r i.val).2.length) ≤ d ∧
        (∀ i : Fin m, i.val + 1 = m → (contactsAt r i.val).2 = [])
  | 0, d, r, _ => ⟨by simp, fun i => i.elim0⟩
  | 1, d, r, hr => by
    simp only [contactsOfOrder, List.mem_singleton] at hr
    subst r
    refine ⟨by simp [contactsAt], ?_⟩
    intro i _
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  | m + 2, d, r, hr => by
    rw [contactsOfOrder] at hr
    obtain ⟨t, ht, htail⟩ := List.mem_flatMap.mp hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp htail
    have hbudget : t.1 + t.2.sum ≤ d := by
      simpa using (List.mem_filter.mp ht).2
    have hp : t.2 ∈ lineContacts := by
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp (List.mem_filter.mp ht).1
      obtain ⟨L, hL, htile⟩ := List.mem_map.mp hv
      rw [← htile]
      exact hL
    have hcount := pieces_length_le_sum hp
    obtain ⟨hsum, hlast⟩ := decs_contact_bounds (m + 1) _ _ hs
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      change t.2.length + (∑ i : Fin (m + 1), (contactsAt s i.val).2.length) ≤ d
      omega
    · intro i
      refine Fin.cases (by simp) (fun j hj => ?_) i
      change (j.val + 1) + 1 = m + 2 at hj
      exact hlast j (by omega)

/-- If the weight is not zero, the numbers of insertions are allowed. -/
private theorem weight_eq_zero_of_not_mem
    (D : Ct) (u : PlacedWord) (d : ℕ) (r : Contacts) (a : u.Insertions) (hd : u.photonCount + d ≤ 4)
    (hcount : (∑ i : Fin u.sites.length, (contactsAt r i.val).2.length) ≤ d)
    (hlast : ∀ i : Fin u.sites.length, i.val + 1 = u.sites.length → (contactsAt r i.val).2 = [])
    (ha : a ∉ insertionPatterns u d) : insertionWeight D u r a = 0 := by
  by_contra hw
  have hsite (i : Fin u.sites.length) : (a i).val ≤ (contactsAt r i.val).2.length := by
    by_contra! hi
    apply hw
    unfold insertionWeight
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [lineCoeff_eq_zero_of_length_lt D _ hi, mul_zero])
  have htotal : u.insertionCount a ≤ d :=
    (Finset.sum_le_sum fun i _ => hsite i).trans hcount
  apply ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨⟨?_, ?_⟩, htotal⟩⟩
  · intro i hi
    apply Fin.ext
    simpa [hlast i hi] using hsite i
  · omega

/-- A line with contacts is a sum over the five powers of the propagator, with zero coefficients for
the high ones. -/
private theorem string_sum_fin (hD : LineWithContactsEq) (D : Ct) (p :
    Reference.ComplexMomentum) (c : ℂ) (b : Fin 3)
    (L : List ℕ) (hp : dotV p p + 1 ≠ 0) (hL : L.length ≤ 4) :
    lineWithContacts (-seCtProp c p b) (contactVertex D p c b) L =
      ∑ k : Fin 5, insertionCoeff D L k.val • (-seCtProp c p b) ^ (k.val + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => insertionCoeff D L k • (-seCtProp c p b) ^ (k + 1))]
  refine (hD D p c b L hp).trans ?_
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  have h : L.length < k := Nat.le_of_not_gt fun hk' => hk (Finset.mem_range.mpr hk')
  rw [lineCoeff_eq_zero_of_length_lt D L h, zero_smul]

/-- Expand the reverse product by choosing one summand at each ordered site. -/
private theorem reverse_prod_sum {R κ : Type*} [Ring R] [Module ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [Fintype κ] :
    ∀ {n : ℕ} (c : Fin n → κ → ℂ) (f : Fin n → κ → R),
      (List.ofFn fun i => ∑ k, c i k • f i k).reverse.prod =
        ∑ a : Fin n → κ, (∏ i, c i (a i)) • (List.ofFn fun i => f i (a i)).reverse.prod
  | 0, _, _ => by simp
  | n + 1, c, f => by
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    rw [reverse_prod_sum (fun i : Fin n => c i.succ) (fun i : Fin n => f i.succ),
      Finset.mul_sum, ← (Fin.consEquiv fun _ : Fin (n + 1) => κ).sum_comp]
    simp only [Finset.sum_mul, Fintype.sum_prod_type, Fin.prod_univ_succ, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_smul_comm, mul_comm]

/-- Both projections in the plan are complex-linear. -/
private def projectLinear (q : Projection) : (Fin 3 → Fin 4 → SeCtDual) →ₗ[ℂ] ℂ where
  toFun := projection q
  map_add' f g := by
    by_cases h : q = .pauli
    · subst q
      simpa only [projection, ite_true, Pi.add_apply, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_add, one_smul, one_mul] using
        seCovPauliValue_linear 1 1 (fun μ => (f 0 μ).fst) (fun μ => (g 0 μ).fst)
          (fun b μ => (f b μ).snd) (fun b μ => (g b μ).snd)
    · simp only [projection, ite_eq_right h, Pi.add_apply, TrivSqZeroExt.fst_add,
        Matrix.mul_add, Matrix.trace_add, add_div]
  map_smul' c f := by
    by_cases h : q = .pauli
    · subst q
      simpa only [projection, ite_true, RingHom.id_apply, Pi.smul_apply,
        TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, smul_eq_mul,
        zero_smul, add_zero, zero_mul] using
        seCovPauliValue_linear c 0 (fun μ => (f 0 μ).fst) (fun μ => (f 0 μ).fst)
          (fun b μ => (f b μ).snd) (fun b μ => (f b μ).snd)
    · simp only [projection, ite_eq_right h, RingHom.id_apply, Pi.smul_apply,
        TrivSqZeroExt.fst_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

/-- The factor of a vertex and the line after it. -/
private def siteFactor (u : PlacedWord) (ρ : ↥u.photons → Fin 4) (μ : Fin 4)
    (i : Fin u.sites.length) (v : ℂ) (Y : SeCtDual) : SeCtDual :=
  let g := match u.sites.get i with
    | none => μ
    | some l => if h : l ∈ u.photons then ρ ⟨l, h⟩ else μ
  let G : SeCtDual := TrivSqZeroExt.inl (v • gamma g)
  if i.val + 1 = u.sites.length then G else Y * G

/-- The coefficient of a vertex and the line after it; their product is the weight. -/
private def siteCoeff (D : Ct) (r : Contacts) (i k : ℕ) : ℂ :=
  vertexSeries D (contactsAt r i).1 * insertionCoeff D (contactsAt r i).2 k

/-- The vertex multiplier is a scalar in either branch of the site factor. -/
private theorem siteFactor_smul (u : PlacedWord) (ρ : ↥u.photons → Fin 4) (μ : Fin 4)
    (i : Fin u.sites.length) (v : ℂ) (Y : SeCtDual) :
    siteFactor u ρ μ i v Y = v • siteFactor u ρ μ i 1 Y := by
  by_cases h : i.val + 1 = u.sites.length <;> simp [siteFactor, h, mul_smul_comm]

/-- The expansion of the line in powers of the propagator; after the last vertex there is only the
power zero. -/
private theorem siteFactor_expand (hD : LineWithContactsEq) (D : Ct) (u : PlacedWord) (r : Contacts)
    (ρ : ↥u.photons → Fin 4) (μ : Fin 4) (i : Fin u.sites.length) (p :
        Reference.ComplexMomentum) (c : ℂ) (b : Fin 3)
    (hL : (contactsAt r i.val).2.length ≤ 4)
    (hlast : i.val + 1 = u.sites.length → (contactsAt r i.val).2 = [])
    (hgap : i.val + 1 < u.sites.length → dotV p p + 1 ≠ 0) :
    siteFactor u ρ μ i (vertexSeries D (contactsAt r i.val).1) (dressedLine D r i.val p c b) =
      ∑ k : Fin 5, siteCoeff D r i.val k.val •
        siteFactor u ρ μ i 1 ((-seCtProp c p b) ^ (k.val + 1)) := by
  rw [siteFactor_smul]
  simp only [siteCoeff, ← smul_smul, ← Finset.smul_sum]
  congr 1
  by_cases h : i.val + 1 = u.sites.length
  · simp only [siteFactor, h, ite_true, hlast h]
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp [insertionCoeff, unitCoefficients]
    · intro k _ hk
      have hk₀ : k.val ≠ 0 := fun e => hk (Fin.ext e)
      simp [insertionCoeff, unitCoefficients, hk₀]
    · simp
  · have hi : i.val + 1 < u.sites.length := by
      have := i.isLt
      omega
    have hstring := string_sum_fin hD D p c b (contactsAt r i.val).2 (hgap hi) hL
    change dressedLine D r i.val p c b = _ at hstring
    simp only [siteFactor, ite_eq_right h]
    rw [hstring, Finset.sum_mul]
    simp only [smul_mul_assoc]

/-- Expose the ordered site factors in the matrix under the photon contraction. -/
private theorem matrix_eq_sites (u : PlacedWord) (z : ℝ) (ξ : Photon →
    Reference.ComplexMomentum) (V : ℕ → ℂ)
    (Y : LineFactor) (b : Fin 3) (μ : Fin 4) :
    lineMatrix u z ξ V Y b μ =
      ∑ ρ : ↥u.photons → Fin 4, (∏ l, sdTraceMetricSign (ρ l)) •
        (List.ofFn fun i : Fin u.sites.length =>
          siteFactor u ρ μ i (V i.val) (Y i.val (lineMomentum u z ξ i.val) (transferCoeff u i.val)
              b)).reverse.prod :=
  rfl

/-- Expand all sites and collect their scalar coefficients into the weight. -/
private theorem matrix_expand (hD : LineWithContactsEq) (D : Ct) (u : PlacedWord) (r :
    Contacts) (z : ℝ) (ξ : Photon → Reference.ComplexMomentum)
    (hcount : ∀ i : Fin u.sites.length, (contactsAt r i.val).2.length ≤ 4)
    (hlast : ∀ i : Fin u.sites.length, i.val + 1 = u.sites.length → (contactsAt r i.val).2 = [])
    (hgap : ∀ i : Fin u.sites.length, i.val + 1 < u.sites.length →
      dotV (lineMomentum u z ξ i.val) (lineMomentum u z ξ i.val) + 1 ≠ 0) :
    lineMatrix u z ξ (fun i => vertexSeries D (contactsAt r i).1) (dressedLine D r) =
      ∑ a : u.Insertions, insertionWeight D u r a • lineMatrix u z ξ 1 (bareLine u a) := by
  funext b μ
  have hbase (a : u.Insertions) (i : Fin u.sites.length) (p : Reference.ComplexMomentum) (c : ℂ) :
      bareLine u a i.val p c b = (-seCtProp c p b) ^ ((a i).val + 1) := by
    rw [bareLine, dite_eq_left i.isLt]
  have hsite (ρ : ↥u.photons → Fin 4) (i : Fin u.sites.length) :=
    siteFactor_expand hD D u r ρ μ i (lineMomentum u z ξ i.val) (transferCoeff u i.val) b
      (hcount i) (hlast i) (hgap i)
  have hprod (ρ : ↥u.photons → Fin 4) :
      (List.ofFn fun i : Fin u.sites.length =>
        siteFactor u ρ μ i (vertexSeries D (contactsAt r i.val).1)
          (dressedLine D r i.val (lineMomentum u z ξ i.val) (transferCoeff u i.val)
              b)).reverse.prod =
        ∑ a : u.Insertions, insertionWeight D u r a • (List.ofFn fun i : Fin u.sites.length =>
          siteFactor u ρ μ i 1 (bareLine u a i.val (lineMomentum u z ξ i.val) (transferCoeff u
              i.val) b)).reverse.prod := by
    simpa only [hsite, hbase, insertionWeight, siteCoeff] using
      reverse_prod_sum (fun (i : Fin u.sites.length) (k : Fin 5) => siteCoeff D r i.val k.val)
        (fun i k => siteFactor u ρ μ i 1
          ((-seCtProp (transferCoeff u i.val) (lineMomentum u z ξ i.val) b) ^ (k.val + 1)))
  simp only [Finset.sum_apply, Pi.smul_apply, matrix_eq_sites, Pi.one_apply, hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ρ _ => ?_
  exact smul_comm _ _ _

/-- The integrand of an entry is a sum over mass insertions; from the statements it depends on. -/
theorem entryIntegrand_eq_sum_of : HalfShiftLeReDenominator → LineWithContactsEq →
    EntryIntegrandEqSum := by
  intro hA hD P D hP q z hz u hu d hd r hr y
  obtain ⟨hcount, hlast⟩ := decs_contact_bounds u.sites.length d r hr
  have hsite (i : Fin u.sites.length) : (contactsAt r i.val).2.length ≤ 4 := by
    have hi := Finset.single_le_sum
      (f := fun j : Fin u.sites.length => (contactsAt r j.val).2.length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let ξ := shiftedMomenta u.w (contourShift P) y
  have hgap (i : Fin u.sites.length) (hi : i.val + 1 < u.sites.length) :
      dotV (lineMomentum u z ξ i.val) (lineMomentum u z ξ i.val) + 1 ≠ 0 := by
    obtain ⟨hβ, hcap⟩ := beta_bounds P hP
    have hre : contourShift P / 2 ≤ (dotV (lineMomentum u z ξ i.val) (lineMomentum u z ξ i.val) +
        1).re :=
      hA q u hu (contourShift P) z hβ hcap hz.1 y i.val hi
    intro hzero
    rw [hzero, Complex.zero_re] at hre
    exact (not_le_of_gt (half_pos hβ)) hre
  have hs : entrySpinFactor P D q z u r y =
      ∑ a : u.Insertions, insertionWeight D u r a * spinFactor q u a z (contourShift P) y := by
    change projectLinear q (lineMatrix u z ξ _ _) =
      ∑ a : u.Insertions, insertionWeight D u r a * projectLinear q (lineMatrix u z ξ 1 (bareLine u
          a))
    rw [matrix_expand hD D u r z ξ hsite hlast hgap]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [entryIntegrand, hs, Finset.mul_sum]
  calc
    _ = ∑ a : u.Insertions, insertionWeight D u r a * bareIntegrand P q z u a y := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact mul_left_comm _ _ _
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      rw [weight_eq_zero_of_not_mem D u d r a hd hcount hlast ha, zero_mul]

/-- The value of an entry with counterterms is a sum of values of its word with mass insertions;
from the statements it depends on. -/
theorem entryValue_eq_sum_of : IntegrableJointIntegrand → EntryIntegrandEqSum → EntryValueEqSum :=
    by
  intro hA hD P D hP q z hz u hu d hd r hr
  have hrow : entryIntegrand P D q z u r =
      fun y => ∑ a ∈ insertionPatterns u d, insertionWeight D u r a * bareIntegrand P q z u a y :=
    funext (hD P D hP q z hz u hu d hd r hr)
  have hterm (a : u.Insertions) (ha : a ∈ insertionPatterns u d) :
      Integrable (fun y => insertionWeight D u r a * bareIntegrand P q z u a y) := by
    have hallowed : u.IsAllowed a := (Finset.mem_filter.mp ha).2.1
    exact (hA P hP q u hu a hallowed z hz).2.const_mul _
  rw [entryValue, hrow]
  refine ⟨integrable_finsetSum _ hterm, ?_⟩
  rw [integral_finsetSum _ hterm]
  simp only [integral_const_mul, bareValue]

end

end QED.FourLoop.GroupV.Link
