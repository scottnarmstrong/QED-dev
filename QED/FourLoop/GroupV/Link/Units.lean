/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Bounds

/-!
# The integrand of a graph in units of the electron mass
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop QED.Dirac QED.Algebra.DiracTrace
open QED.ChainPilot.KS (Physical)
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The complex cast of π is nonzero. -/
private theorem pi_complex_ne_zero : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- The counterterms in powers of `x`. -/
private theorem gradedCounterterm_eq : GradedCountertermEq := by
  intro P _ r d
  by_cases hr : r = 0
  · simp [gradedCounterterm, countertermCoeff, hr]
  · have hbase : (16 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ pi_complex_ne_zero)
    simp only [gradedCounterterm, countertermCoeff, ite_eq_right hr, loopFactor, pow_mul, div_pow]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hbase)]

/-- The physical assumptions give a nonzero mass in the scalar field. -/
private theorem physical_mass_ne_zero {P : Params} (hP : Physical P) : (P.m : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hP.hm)

/-- Rescaling both arguments of the Minkowski product gives the square of the scalar. -/
private theorem dotV_scale (m : ℂ) (p : Reference.ComplexMomentum) :
    dotV (m • p) (m • p) = m ^ 2 * dotV p p := by
  rw [Check.dotV_smul_left, Check.dotV_smul_right]
  ring

/-- The Clifford relation simplifies a spatial gamma between the electron numerators. -/
private theorem numerator_sandwich (p : Reference.ComplexMomentum) (b : Fin 3) :
    sdUnitNumerator p * gamma b.succ * sdUnitNumerator p =
      (dotV p p + 1) • gamma b.succ + (2 * p b.succ) • sdUnitNumerator p := by
  have hs : slashV p * (gamma b.succ * slashV p) =
      dotV p p • gamma b.succ - (2 * p b.succ) • slashV p := by
    rw [Check.gamma_mul_slashV, mul_sub, mul_neg, ← mul_assoc, Check.slashV_sq]
    simp only [neg_smul, neg_mul, neg_neg, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  rw [← mul_assoc] at hs
  simp only [sdUnitNumerator, sub_mul, mul_sub, one_mul, mul_one, smul_sub, add_smul, one_smul]
  rw [hs, Check.gamma_mul_slashV]
  abel

/-- The electron propagator in units of the electron mass. -/
private theorem electronFactor_smul : ElectronFactorSmul := by
  intro P hP p c b hp
  let m : ℂ := P.m
  let d : ℂ := dotV p p + 1
  let N := sdUnitNumerator p
  have hm : m ≠ 0 := physical_mass_ne_zero hP
  have hd : d ≠ 0 := hp
  have hD : dotV (m • p) (m • p) + m ^ 2 = m ^ 2 * d := by
    rw [dotV_scale]
    change m ^ 2 * dotV p p + m ^ 2 = m ^ 2 * (dotV p p + 1)
    ring
  have hN : m • (1 : SeSpinMatrix) - slashV (m • p) = m • N := by
    simp only [Check.slashV_smul, N, sdUnitNumerator, smul_sub]
  have hA : (m ^ 2 * d)⁻¹ • (m • N) = (m⁻¹ * d⁻¹) • N := by
    rw [smul_smul]
    congr 1
    field_simp
  have hs : N * gamma b.succ * N = d • gamma b.succ + (2 * p b.succ) • N :=
    numerator_sandwich p b
  unfold electronFactor seCtProp
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  rw [hD, hN, hA]
  apply TrivSqZeroExt.ext
  · change (1 / Complex.I) • ((m⁻¹ * d⁻¹) • N) = (Complex.I / m) • -(d⁻¹ • N)
    simp only [smul_smul, ← neg_smul, one_div, Complex.inv_I]
    congr 1
    ring
  · change (1 / Complex.I) •
        ((-(m * c) / (m ^ 2 * d)) • gamma b.succ -
          (2 * (m • p) b.succ * m * c / (m ^ 2 * d)) • ((m⁻¹ * d⁻¹) • N)) =
      (Complex.I / m) • -(-(c • ((d⁻¹ • N) * gamma b.succ * (d⁻¹ • N))))
    simp only [neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, smul_add,
      sub_eq_add_neg, ← neg_smul, Pi.smul_apply, smul_eq_mul, one_div, Complex.inv_I]
    congr 1 <;> congr 1 <;> field_simp [hm, hd]

/-- A counterterm insertion scales by its grade and by the inverse propagator's scalar. -/
private theorem insertion_scale (h₁ : GradedCountertermEq) (P : Params) (D : Ct) (hP : Physical P)
    (p : Reference.ComplexMomentum) (c : ℂ) (b : Fin 3) (r : ℕ) :
    insertionFactor P D ((P.m : ℂ) • p) c b r =
      ((-Complex.I * (P.m : ℂ)) * loopFactor P ^ r) • contactVertex D p c b r := by
  unfold insertionFactor contactVertex
  simp only [h₁ P hP, Check.slashV_smul]
  let m : ℂ := P.m
  let k := loopFactor P ^ r
  apply TrivSqZeroExt.ext
  · change (-Complex.I) • ((k * countertermCoeff D.d₂ r) • (m • slashV p) +
        (k * countertermCoeff D.dm r * m) • (1 : SeSpinMatrix)) =
      (-Complex.I * m * k) • (countertermCoeff D.d₂ r • slashV p + countertermCoeff D.dm r • 1)
    simp only [smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring
  · change (-Complex.I) • ((k * countertermCoeff D.d₂ r * m * c) • gamma b.succ) =
      (-Complex.I * m * k) • ((countertermCoeff D.d₂ r * c) • gamma b.succ)
    simp only [smul_smul]
    congr 1
    ring

/-- Each contact cancels the scalar of its adjacent propagator and contributes its grade. -/
private theorem string_scale (a j X : ℂ) (ha : a * j = 1)
    (Y : SeCtDual) (B : ℕ → SeCtDual) (L : List ℕ) :
    lineWithContacts (a • Y) (fun k => (j * X ^ k) • B k) L =
      (a * X ^ L.sum) • lineWithContacts Y B L := by
  induction L with
  | nil => simp [lineWithContacts]
  | cons k L ih =>
    simp only [lineWithContacts, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, ← mul_assoc] at ih ⊢
    rw [ih]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, List.sum_cons, pow_add]
    congr 1
    calc
      _ = (a * j) * (a * (X ^ k * X ^ L.sum)) := by ring
      _ = _ := by rw [ha, one_mul]

/-- A line with its electron counterterms in units of the electron mass; from the statements it
depends on. -/
private theorem physicalLine_smul_of : ElectronFactorSmul → PhysicalLineSmul := by
  intro h₂ P D hP p c b r i hp
  have hm := physical_mass_ne_zero hP
  have ha : (Complex.I / (P.m : ℂ)) * (-Complex.I * (P.m : ℂ)) = 1 := by
    calc
      _ = -(Complex.I ^ 2) := by field_simp [hm]
      _ = 1 := by simp [Complex.I_sq]
  unfold physicalLine dressedLine
  rw [h₂ P hP p c b hp]
  rw [show insertionFactor P D ((P.m : ℂ) • p) c b =
      (fun k => ((-Complex.I * (P.m : ℂ)) * loopFactor P ^ k) • contactVertex D p c b k) from
    funext (insertion_scale gradedCounterterm_eq P D hP p c b)]
  exact string_scale _ _ _ ha _ _ _

/-! ### The word and its counterterm decoration -/

/-- A placed word has an allowed place of the external vertex, and each photon occurs twice in it.
-/
private theorem named_fits {q : Projection} {u : PlacedWord} {T : Finset Photon}
    (hu : u ∈ placedWords (isVertex q) T) :
    u.IsFor q ∧ u.w.length = 2 * u.photonCount := by
  obtain ⟨w, hw, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  have hproper : IsIrreducibleWord T (List.ofFn w) := (Finset.mem_filter.mp hw).2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [PlacedWord.photons, hproper.2.1] using hproper
  · change IsPosition (List.ofFn w) p ∧ p.isSome = isVertex q
    cases hq : isVertex q with
    | false =>
      have h : p = none := by simpa [places, hq] using hp
      simp [h, IsPosition]
    | true =>
      rw [places, hq, ite_eq_left rfl] at hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      have hj' := Finset.mem_Ico.mp hj
      exact ⟨⟨by omega, hj'.2⟩, rfl⟩
  · simp only [PlacedWord.photonCount, PlacedWord.photons, hproper.2.1, List.length_ofFn]

/-- A word has two vertices for each photon, and one more for the external vertex. -/
private theorem points_length {q : Projection} {u : PlacedWord} (hu : u.IsFor q)
    (hw : u.w.length = 2 * u.photonCount) :
    u.sites.length = if q = .self then 2 * u.photonCount else 2 * u.photonCount + 1 := by
  have hp := hu.2.2
  cases h : u.p with
  | none =>
    have hq : q = .self := by cases q <;> simp_all [isVertex]
    simp [PlacedWord.sites, markedWord, h, hq, hw]
  | some j =>
    have hq : q ≠ .self := by intro he; simp [h, he, isVertex] at hp
    have hj : 0 < j ∧ j < u.w.length := by simpa only [h, IsPosition] using hu.2.1
    simp only [PlacedWord.sites, markedWord, h, ite_eq_right hq, List.length_append,
      List.length_map, List.length_take, List.length_drop, List.length_cons, List.length_nil]
    omega

/-- The order of the counterterms at a vertex and on the line after it. -/
private def tileGrade (t : SiteContacts) : ℕ := t.1 + t.2.sum

/-- Counterterms of a word have the length and the total order that are prescribed, and there are
none after the last vertex. -/
private theorem decs_properties : ∀ {m d : ℕ} {r : Contacts}, r ∈ contactsOfOrder m d →
    r.length = m ∧ (r.map tileGrade).sum = d ∧
      ∀ i, i + 1 = m → (contactsAt r i).2 = []
  | 0, d, r, hr => by
    unfold contactsOfOrder at hr
    split at hr
    · rename_i hd
      have he : r = [] := List.mem_singleton.mp hr
      subst r
      simp [hd]
    · simp at hr
  | 1, d, r, hr => by
    have he : r = [(d, [])] := List.mem_singleton.mp hr
    subst r
    refine ⟨rfl, by simp [tileGrade], ?_⟩
    intro i hi
    have h : i = 0 := by omega
    simp [contactsAt, h]
  | m + 2, d, r, hr => by
    rw [contactsOfOrder, List.mem_flatMap] at hr
    obtain ⟨t, ht, hr⟩ := hr
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hlen, hgrade, hlast⟩ := decs_properties htail
    have ht' : tileGrade t ≤ d := ((List.mem_filter.mp ht).2 |> of_decide_eq_true)
    refine ⟨by simp [hlen], ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, hgrade, tileGrade] at ht' ⊢
      omega
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        simpa [contactsAt] using hlast i (by omega)

/-- The site grades can be summed over exactly the positions counted by `matrix`. -/
private theorem sum_atSite_grade {m d : ℕ} {r : Contacts} (hr : r ∈ contactsOfOrder m d) :
    (∑ i : Fin m, tileGrade (contactsAt r i)) = d := by
  obtain ⟨hlen, hsum, _⟩ := decs_properties hr
  subst m
  calc
    _ = ∑ i : Fin r.length, tileGrade r[i.val] := by
      exact Finset.sum_congr rfl fun i _ => by simp [contactsAt, i.isLt]
    _ = _ := (Fin.sum_univ_fun_getElem r tileGrade).trans hsum

/-! ### Pulling scalars out of the ordered matrix product -/

/-- The shifted loop momenta rescale with the incoming real momentum. -/
private theorem moved_scale (w : List Photon) (m b : ℝ) (y : Reference.PhotonMomenta w) :
    shiftedMomenta w (m * b) (m • y) = (m : ℂ) • shiftedMomenta w b y := by
  have hin (p : Momentum) : shiftedBy (m * b) (m • p) = (m : ℂ) • shiftedBy b p := by
    funext j
    simp only [shiftedBy, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    split <;> ring
  funext i
  by_cases hi : i ∈ w.toFinset
  · simpa only [shiftedMomenta, dite_eq_left hi, Pi.smul_apply] using hin (y ⟨i, hi⟩)
  · simp [shiftedMomenta, hi]

/-- The electron momentum rescales when its external and loop inputs do. -/
private theorem mom_scale (u : PlacedWord) (m z : ℝ) (ξ : Photon → Reference.ComplexMomentum) (i :
    ℕ) :
    lineMomentum u (m * z) ((m : ℂ) • ξ) i = (m : ℂ) • lineMomentum u z ξ i := by
  simp only [lineMomentum, Complex.ofReal_mul, smul_sub, Finset.smul_sum]
  congr 1
  · exact Pi.single_smul' _ (m : ℂ) (z : ℂ)
  · apply Finset.sum_congr rfl
    intro l _
    split
    · rfl
    · rw [smul_zero]

/-- Scalar multiplication factors out of a list product in its given order. -/
private theorem list_prod_smul {α : Type} (s : α → ℂ) (A : α → SeCtDual) (l : List α) :
    (l.map (fun i => s i • A i)).prod = (l.map s).prod • (l.map A).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- The list product can keep reverse site order while the scalar factors are counted by site. -/
private theorem reverse_ofFn_prod_scale {m : ℕ} (s : Fin m → ℂ)
    (A A' : Fin m → SeCtDual) (h : ∀ i, A' i = s i • A i) :
    (List.ofFn A').reverse.prod = (∏ i, s i) • (List.ofFn A).reverse.prod := by
  rw [show A' = (fun i => s i • A i) from funext h]
  simp only [List.ofFn_eq_map, ← List.map_reverse]
  have hs : ((List.finRange m).reverse.map s).prod = ∏ i, s i := by
    rw [List.map_reverse, List.prod_reverse, ← List.ofFn_eq_map, List.prod_ofFn]
  rw [list_prod_smul, hs]

/-- Each vertex contributes a scalar, and so does each line. -/
private theorem matrix_scale (u : PlacedWord) (m z : ℝ) (ξ : Photon → Reference.ComplexMomentum)
    (V V' s t : ℕ → ℂ) (Y Y' : LineFactor) (b : Fin 3) (μ : Fin 4)
    (hV : ∀ i, V' i = s i * V i)
    (hY : ∀ i, i + 1 < u.sites.length →
      Y' i ((m : ℂ) • lineMomentum u z ξ i) (transferCoeff u i) b =
          t i • Y i (lineMomentum u z ξ i) (transferCoeff u i) b) :
    lineMatrix u (m * z) ((m : ℂ) • ξ) V' Y' b μ =
      (∏ i : Fin u.sites.length, s i * (if i.val + 1 = u.sites.length then 1 else t i)) •
        lineMatrix u z ξ V Y b μ := by
  unfold lineMatrix
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro labels _
  rw [smul_comm (∏ i : Fin u.sites.length, s i * (if i.val + 1 = u.sites.length then 1 else t i))
    (∏ l, sdTraceMetricSign (labels l))]
  congr 1
  apply reverse_ofFn_prod_scale
  intro i
  dsimp only
  rw [hV, mul_smul, TrivSqZeroExt.inl_smul]
  by_cases hi : i.val + 1 = u.sites.length
  · simp only [hi, ite_true, mul_one]
  · have hi' : i.val + 1 < u.sites.length := by have := i.isLt; omega
    simp only [ite_eq_right hi, mom_scale, hY i hi', smul_mul_smul_comm, mul_comm (t i) (s i)]

/-- The projections are homogeneous in the matrix and its derivative in the transfer. -/
private theorem project_scale (q : Projection) (s : ℂ) (A : Fin 3 → Fin 4 → SeCtDual) :
    projection q (fun b μ => s • A b μ) = s * projection q A := by
  unfold projection
  split
  · simpa only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul] using
      QED.ChainProof.SetECtNumLink.seCovPauliValue_smul s
        (fun μ => (A 0 μ).fst) (fun b μ => (A b μ).snd)
  · simp only [TrivSqZeroExt.fst_smul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, mul_div_assoc']

/-- The constant factor of a line occurs at all vertices but the last. -/
private theorem gap_product (a : ℂ) (m : ℕ) :
    (∏ i : Fin m, if i.val + 1 = m then 1 else a) = a ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.prod_univ_castSucc]
    have hi (i : Fin m) : i.val ≠ m := Nat.ne_of_lt i.isLt
    simp [hi]

/-- The scalars of the vertices and lines give one power of `x` for each order of the counterterms.
-/
private theorem decoration_product (a j X : ℂ) {m d : ℕ} {r : Contacts}
    (hr : r ∈ contactsOfOrder m d) :
    (∏ i : Fin m, a * X ^ (contactsAt r i).1 *
      (if i.val + 1 = m then 1 else j * X ^ (contactsAt r i).2.sum)) =
      (a ^ m * j ^ (m - 1)) * X ^ d := by
  have hlast := (decs_properties hr).2.2
  calc
    _ = ∏ i : Fin m, (a * (if i.val + 1 = m then 1 else j)) * X ^ tileGrade (contactsAt r i) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i.val + 1 = m
      · simp [hi, tileGrade, hlast i hi]
      · simp only [ite_eq_right hi, tileGrade, pow_add]
        ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, gap_product, Finset.prod_pow_eq_pow_sum,
        sum_atSite_grade hr]

/-- Each physical vertex has the common bare factor and its own counterterm grade. -/
private theorem vFactor_scale (h₁ : GradedCountertermEq) (P : Params) (D : Ct) (hP : Physical P)
    (r : Contacts) (i : ℕ) :
    vertexFactor P D r i =
      (Complex.I * (P.e : ℂ) * loopFactor P ^ (contactsAt r i).1) * vertexSeries D (contactsAt r
          i).1 := by
  unfold vertexFactor
  dsimp only
  by_cases hi : (contactsAt r i).1 = 0
  · simp [hi, vertexSeries, unitCoefficients, countertermCoeff]
  · simp only [ite_eq_right hi, h₁ P hP, vertexSeries, Pi.add_apply, unitCoefficients, zero_add]
    ring

/-- The projected electron chain has the same scalar as its matrix product. -/
private theorem row_project_scale (h₁ : GradedCountertermEq) (h₃ : PhysicalLineSmul) (P :
    Params) (D : Ct)
    (hP : Physical P) (q : Projection) (u : PlacedWord) (r : Contacts) (z : ℝ) (y :
        Reference.PhotonMomenta u.w)
    {d : ℕ} (hr : r ∈ contactsOfOrder u.sites.length d)
    (hgap : ∀ i, i + 1 < u.sites.length →
      dotV (lineMomentum u z (shiftedMomenta u.w (contourShift P) y) i) (lineMomentum u z
          (shiftedMomenta u.w (contourShift P) y) i) + 1 ≠ 0) :
    projection q (lineMatrix u (P.m * z) ((P.m : ℂ) • shiftedMomenta u.w (contourShift P) y)
      (vertexFactor P D r) (physicalLine P D r 0)) =
      (((Complex.I * (P.e : ℂ)) ^ u.sites.length *
        (Complex.I / (P.m : ℂ)) ^ (u.sites.length - 1)) * loopFactor P ^ d) * entrySpinFactor P D q
            z u r y := by
  let S (i : ℕ) := Complex.I * (P.e : ℂ) * loopFactor P ^ (contactsAt r i).1
  let T (i : ℕ) := Complex.I / (P.m : ℂ) * loopFactor P ^ (contactsAt r i).2.sum
  let V (i : ℕ) := vertexSeries D (contactsAt r i).1
  let ξ := shiftedMomenta u.w (contourShift P) y
  have hmat : lineMatrix u (P.m * z) ((P.m : ℂ) • ξ) (vertexFactor P D r) (physicalLine P D r 0) =
      fun b μ =>
        (∏ i : Fin u.sites.length, S i * (if i.val + 1 = u.sites.length then 1 else T i)) •
          lineMatrix u z ξ V (dressedLine D r) b μ := by
    funext b μ
    exact matrix_scale u P.m z ξ V _ S T _ _ b μ (vFactor_scale h₁ P D hP r)
      (fun i hi => h₃ P D hP (lineMomentum u z ξ i) (transferCoeff u i) b r i (hgap i hi))
  rw [hmat, project_scale]
  dsimp only [S, T]
  rw [decoration_product _ _ _ hr]
  rfl

/-! ### Photon scaling and the overall scalar -/

/-- Rescaling the denominator of one photon term also rescales its inverse. -/
private theorem photon_inverse_scale (m a k : ℂ) (hm : m ≠ 0) :
    (m ^ 2 * k + a ^ 2)⁻¹ = (m ^ 2)⁻¹ * (k + (a / m) ^ 2)⁻¹ := by
  have h : m ^ 2 * k + a ^ 2 = m ^ 2 * (k + (a / m) ^ 2) := by
    field_simp [hm]
  rw [h, mul_inv_rev, mul_comm]

/-- The difference of the two photon denominators has a common mass factor. -/
private theorem pvAt_scale (P : Params) (hm : (P.m : ℂ) ≠ 0) (p : Reference.ComplexMomentum) :
    photonDifference P 0 ((P.m : ℂ) • p) = ((P.m : ℂ) ^ 2)⁻¹ *
      ((dotV p p + ((P.mγ / P.m : ℝ) : ℂ) ^ 2)⁻¹ -
        (dotV p p + ((P.Λ / P.m : ℝ) : ℂ) ^ 2)⁻¹) := by
  simp only [photonDifference, Complex.ofReal_zero, zero_mul, sub_zero, dotV_scale,
      Complex.ofReal_div,
    photon_inverse_scale _ _ _ hm, mul_sub]

/-- The photon propagators give one common scalar for each photon. -/
private theorem photon_product_scale (P : Params) (u : PlacedWord) (y : Reference.PhotonMomenta u.w)
    (hm : (P.m : ℂ) ≠ 0) :
    (∏ i : ↥u.photons, (1 / Complex.I) * photonDifference P 0 (((P.m :
        ℂ) • shiftedMomenta u.w (contourShift P) y) i)) =
      ((Real.pi : ℂ) ^ 2 / (Complex.I * (P.m : ℂ) ^ 2)) ^ u.photonCount * regulatedPhotons P u y :=
          by
  let m : ℂ := P.m
  let C := (Real.pi : ℂ) ^ 2 / (Complex.I * m ^ 2)
  let p (i : ↥u.photons) := shiftedBy (contourShift P) (y i)
  let f (i : ↥u.photons) := ((dotV (p i) (p i) + ((P.mγ / P.m : ℝ) : ℂ) ^ 2)⁻¹ -
    (dotV (p i) (p i) + ((P.Λ / P.m : ℝ) : ℂ) ^ 2)⁻¹) / (Real.pi : ℂ) ^ 2
  change _ = C ^ u.photonCount * ∏ i : ↥u.photons, f i
  have hprod : (∏ _ : ↥u.photons, C) = C ^ u.photonCount := by simp [PlacedWord.photonCount]
  rw [← hprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi : shiftedMomenta u.w (contourShift P) y i = p i := by
    have ht : i.val ∈ u.w.toFinset := i.property
    simp only [shiftedMomenta, p, dite_eq_left ht]
    exact congrArg (fun j : ↥u.w.toFinset => shiftedBy (contourShift P) (y j)) (Subtype.ext rfl)
  have hc (v : ℂ) : (1 / Complex.I) * (m ^ 2)⁻¹ * v =
      C * (v / (Real.pi : ℂ) ^ 2) := by
    dsimp only [C]
    field_simp [hm, pi_complex_ne_zero, Complex.I_ne_zero]
  rw [Pi.smul_apply, hi, pvAt_scale P hm, ← mul_assoc]
  exact hc _

/-- The photon scalar combines with the momentum rescaling and the measure normalization. -/
private theorem photon_prefactor_scale (m : ℂ) (hm : m ≠ 0) (l : ℕ) :
    m ^ (4 * l) * (Complex.I ^ l * ((1 / Complex.I) / (2 * (Real.pi : ℂ)) ^ (4 * l) *
      ((Real.pi : ℂ) ^ 2 / (Complex.I * m ^ 2)) ^ l)) =
      (1 / Complex.I) * (m ^ 2 / (16 * (Real.pi : ℂ) ^ 2)) ^ l := by
  have h : m ^ 4 * (Complex.I * ((2 * (Real.pi : ℂ)) ^ 4)⁻¹ *
      ((Real.pi : ℂ) ^ 2 / (Complex.I * m ^ 2))) = m ^ 2 / (16 * (Real.pi : ℂ) ^ 2) := by
    field_simp [hm, pi_complex_ne_zero, Complex.I_ne_zero]
    ring
  rw [← h]
  simp only [pow_mul, mul_pow, div_eq_mul_inv, inv_pow]
  ring

/-- The numbers of vertices and lines leave the factor of the mass for a self-energy and of the
charge for a vertex. -/
private theorem line_prefactor_scale (P : Params) (q : Projection) (l : ℕ) (hl : 1 ≤ l)
    (hm : (P.m : ℂ) ≠ 0) :
    let m : ℂ := P.m
    let s := if q = .self then 2 * l else 2 * l + 1
    (1 / Complex.I) * (m ^ 2 / (16 * (Real.pi : ℂ) ^ 2)) ^ l *
      ((Complex.I * (P.e : ℂ)) ^ s * (Complex.I / m) ^ (s - 1)) =
      (if q = .self then -m else P.e) * loopFactor P ^ l := by
  let m : ℂ := P.m
  let A := Complex.I * (P.e : ℂ)
  let B := Complex.I / m
  let C := m ^ 2 / (16 * (Real.pi : ℂ) ^ 2)
  let s := if q = .self then 2 * l else 2 * l + 1
  have hm' : m ≠ 0 := hm
  change (1 / Complex.I) * C ^ l * (A ^ s * B ^ (s - 1)) =
    (if q = .self then -m else (P.e : ℂ)) * loopFactor P ^ l
  have hpair : C * (A ^ 2 * B ^ 2) = loopFactor P := by
    have hAB : A * B = -((P.e : ℂ) / m) := by
      calc
        _ = Complex.I ^ 2 * ((P.e : ℂ) / m) := by dsimp only [A, B]; ring
        _ = _ := by rw [Complex.I_sq, neg_one_mul]
    rw [← mul_pow, hAB, neg_sq, loopFactor]
    dsimp only [C]
    field_simp [hm', pi_complex_ne_zero]
  have hp : C ^ l * (A ^ (2 * l) * B ^ (2 * l)) = loopFactor P ^ l := by
    rw [← hpair, mul_pow C, mul_pow (A ^ 2), pow_mul A, pow_mul B]
  by_cases hq : q = .self
  · simp only [s, ite_eq_left hq]
    have hphase : 1 / Complex.I = -m * B := by
      rw [one_div, Complex.inv_I]
      dsimp only [B]
      field_simp [hm']
    have hB : B ^ (2 * l) = B ^ (2 * l - 1) * B := by
      rw [← pow_succ, show 2 * l - 1 + 1 = 2 * l by omega]
    calc
      _ = -m * (C ^ l * (A ^ (2 * l) * B ^ (2 * l))) := by
        rw [hphase, hB]
        ring
      _ = _ := by rw [hp]
  · simp only [s, ite_eq_right hq, Nat.add_sub_cancel, pow_succ A]
    have hphase : (1 / Complex.I) * A = (P.e : ℂ) := by
      dsimp only [A]
      field_simp [Complex.I_ne_zero]
    calc
      _ = ((1 / Complex.I) * A) * (C ^ l * (A ^ (2 * l) * B ^ (2 * l))) := by ring
      _ = _ := by rw [hphase, hp]

/-- The integrand of an entry in units of the electron mass; from the statements it depends on. -/
private theorem physicalIntegrand_smul_of : ContourShiftBounds → HalfShiftLeReDenominator →
    GradedCountertermEq → PhysicalLineSmul → PhysicalIntegrandSmul := by
  intro hA₁ hA₂ hF₁ hF₃ P D hP q n _ z hz u r hr y
  obtain ⟨hl, hn, hu, hd⟩ := hr
  have hm := physical_mass_ne_zero hP
  have hnamed : u ∈ placedWords (isVertex q) (firstPhotons u.photonCount) :=
      (Finset.mem_filter.mp hu).1
  obtain ⟨hfits, hw⟩ := named_fits hnamed
  have hlen := points_length hfits hw
  obtain ⟨hβ, hβmax, _⟩ := hA₁ P hP
  have hgap (i : ℕ) (hi : i + 1 < u.sites.length) :
      dotV (lineMomentum u z (shiftedMomenta u.w (contourShift P) y) i) (lineMomentum u z
          (shiftedMomenta u.w (contourShift P) y) i) + 1 ≠ 0 := by
    have h := hA₂ q u hfits (contourShift P) z hβ hβmax hz.1 y i hi
    dsimp only at h
    intro he
    rw [he, Complex.zero_re] at h
    linarith
  have hline := line_prefactor_scale P q u.photonCount hl hm
  dsimp only at hline
  rw [← hlen] at hline
  let m : ℂ := P.m
  let l := u.photonCount
  let B := ((Real.pi : ℂ) ^ 2 / (Complex.I * m ^ 2)) ^ l
  let C := (1 / Complex.I) / (2 * (Real.pi : ℂ)) ^ (4 * l)
  let E := (Complex.I * (P.e : ℂ)) ^ u.sites.length *
    (Complex.I / m) ^ (u.sites.length - 1)
  unfold physicalIntegrand physicalKernel entryIntegrand
  rw [moved_scale, photon_product_scale P u y hm,
    row_project_scale hF₁ hF₃ P D hP q u r z y hd hgap]
  change m ^ (4 * l) * (Complex.I ^ l * (C *
    ((B * regulatedPhotons P u y) * ((E * loopFactor P ^ (n - l)) * entrySpinFactor P D q z u r
        y)))) = _
  calc
    _ = ((m ^ (4 * l) * (Complex.I ^ l * (C * B)) * E) * loopFactor P ^ (n - l)) *
        (regulatedPhotons P u y * entrySpinFactor P D q z u r y) := by ring
    _ = _ := by
      dsimp only [B, C, E, l, m]
      rw [photon_prefactor_scale _ hm, hline, unitFactor,
        mul_assoc (if q = .self then -(P.m : ℂ) else P.e), ← pow_add, Nat.add_sub_of_le hn]

/-- A line with its electron counterterms in units of the electron mass. -/
private theorem physicalLine_smul : PhysicalLineSmul := physicalLine_smul_of electronFactor_smul

/-- **The integrand of an entry in units of the electron mass.** -/
theorem physicalIntegrand_smul : PhysicalIntegrandSmul :=
    physicalIntegrand_smul_of contourShift_bounds half_shift_le_re_denominator gradedCounterterm_eq
        physicalLine_smul

end

end QED.FourLoop.GroupV.Link
