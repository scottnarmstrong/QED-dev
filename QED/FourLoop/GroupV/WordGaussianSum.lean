/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TracePolynomial
public import QED.FourLoop.GroupV.WordPlacement
public import QED.FourLoop.GroupV.DensityRegularity
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The renormalized moment as a finite sum of Gaussian loop integrals

A product of words is a finite sum of kernel integrals of one layout (`exists_prod_value_eq_sum`):
the numerator of each word is a sum of terms of Wick's rule, each term is integrable, and one term
of each word gives one Wick term of the layout. Hence the renormalized moment is a finite sum of
Gaussian loop integrals in every dimension from `4` on, with rational functions of the dimension as
coefficients (`isRationalGaussianSum_renormalizedMoment`). On the band it is a Gaussian sum
(`isGaussianSum_renormalizedMoment`), and the density of each set is measurable in the photon
parameters and continuous in the dimension.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF countF_append)
open QED.FourLoop.ProperTime (IsGaussianSum IsRationalGaussianSum Layout setIntegral_gapTimes)
open scoped Classical
open scoped BigOperators

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The volume on the positive orthant is the product measure that restricts each real coordinate to
the positive half-line. -/
private theorem restrict_orth_eq_pi (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).restrict (orth ι) =
      Measure.pi (fun _ : ι => (volume : Measure ℝ).restrict (Ioi 0)) :=
  Measure.restrict_pi_pi _ _

/-- Grouping coordinates by their sigma index preserves the product of restricted measures. -/
private theorem measurePreserving_piCurry_orth {ι : Type*} {κ : ι → Type*}
    [Fintype ι] [∀ i, Fintype (κ i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ))
      (Measure.pi (fun _ : Sigma κ => (volume : Measure ℝ).restrict (Ioi 0)))
      (Measure.pi (fun i : ι => (volume : Measure (κ i → ℝ)).restrict (orth (κ i)))) := by
  let E := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  refine MeasurePreserving.symm E.symm ⟨E.symm.measurable, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : Sigma κ => μ) (fun s _ => ?_)).symm
  have hpre : E.symm ⁻¹' (univ.pi s) = univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, E, MeasurableEquiv.coe_piCurry_symm,
      Sigma.uncurry]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h ij => h ij.1 ij.2⟩
  rw [E.symm.map_apply, hpre, Measure.pi_pi, Fintype.prod_sigma]
  simp_rw [restrict_orth_eq_pi, Measure.pi_pi]
  rfl

/-- Fubini for the lines of all pieces, numbered as the gaps of the layout. -/
private theorem prod_setIntegral {B : List Piece} {L : Layout}
    (e : (Σ b : Fin B.length, Fin (lineCount (B.get b).v)) ≃ Fin L.gapCount)
    (f : ∀ b : Fin B.length, (Fin (lineCount (B.get b).v) → ℝ) → ℝ) :
    ∏ b, ∫ s in orth (Fin (lineCount (B.get b).v)), f b s =
      ∫ u in orth (Fin L.gapCount), ∏ b, f b fun g => u (e ⟨b, g⟩) := by
  let κ := fun b : Fin B.length => Fin (lineCount (B.get b).v)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let E := MeasurableEquiv.piCongrLeft (fun _ : Sigma κ => ℝ) e.symm
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin L.gapCount => μ))
      (Measure.pi (fun _ : Sigma κ => μ)) :=
    measurePreserving_piCongrLeft (α := fun _ : Sigma κ => ℝ) (fun _ => μ) e.symm
  rw [restrict_orth_eq_pi]
  calc
    _ = ∫ x : (b : Fin B.length) → (κ b → ℝ), ∏ b, f b (x b)
        ∂Measure.pi (fun b => (volume : Measure (κ b → ℝ)).restrict (orth (κ b))) :=
      (integral_fin_nat_prod_eq_prod f).symm
    _ = ∫ x : Sigma κ → ℝ, ∏ b, f b (fun g => x ⟨b, g⟩) ∂Measure.pi (fun _ => μ) :=
      (measurePreserving_piCurry_orth.integral_comp' (fun x : (b : Fin B.length) →
        (κ b → ℝ) => ∏ b, f b (x b))).symm
    _ = ∫ u : Fin L.gapCount → ℝ, ∏ b, f b (fun g => E u ⟨b, g⟩) ∂Measure.pi (fun _ => μ) :=
      (hE.integral_comp' (fun x : Sigma κ → ℝ =>
      ∏ b, f b (fun g => x ⟨b, g⟩))).symm
    _ = _ := by simp [E, μ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- Distinct list positions of a fitting family use disjoint photon sets. -/
private theorem photons_disjoint {B : List Piece} {U : Finset Photon} {n : ℤ}
    (h : IsWordProduct U n B) {b c : Fin B.length} (hbc : b ≠ c) :
    Disjoint (B.get b).photons (B.get c).photons := by
  rcases lt_or_gt_of_ne hbc with hlt | hlt
  · exact List.pairwise_iff_get.mp h.2.1 b c hlt
  · exact (List.pairwise_iff_get.mp h.2.1 c b hlt).symm

/-- On shell the weight consists of the determinant factor and the single Gaussian exponential. -/
theorem gaussianWeight_one (v : List (Point 4)) (d : ℝ) (t : Times)
    (s : Fin (lineCount v) → ℝ) :
    gaussianWeight v d t 1 s = (gram v t s).det ^ (-d / 2) * Real.exp (-exponent v t s) := by
  simp [gaussianWeight]

/-- Multiplication by a row outer product returns a multiple of the row. -/
private theorem row_matrix_mulVec {κ : Type*} [Fintype κ] (t : Times) (r : κ → Times)
    (s : κ → ℝ) (y : Times) :
    (Matrix.diagonal t + ∑ j, s j • Matrix.vecMulVec (r j) (r j)).mulVec y =
      (Matrix.diagonal t).mulVec y + ∑ j, s j • ((dotProduct (r j) y) • r j) := by
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

/-- A positive definite matrix undoes its inverse. -/
private theorem mulVec_inv_mulVec_of_posDef {M : Matrix Photon Photon ℝ} (hM : M.PosDef) (y :
    Times) :
    M.mulVec (M⁻¹.mulVec y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM.det_pos.ne'),
    Matrix.one_mulVec]

/-- Choosing one representative of each two-cycle makes the two endpoint maps jointly injective. -/
private theorem involution_endpoints_injective {α : Type*} {p : α → Prop} {F : α → α}
    (hF : Function.Involutive F) (hplace : ∀ x, p x → ¬ p (F x)) :
    Function.Injective (fun x : Subtype p × Bool => if x.2 then F x.1.val else x.1.val) := by
  rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ hxy <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hxy
  · exact congrArg (fun z : Subtype p => (z, false)) (Subtype.ext hxy)
  · exact (hplace y y.property (hxy ▸ x.property)).elim
  · exact (hplace x x.property (hxy.symm ▸ y.property)).elim
  · exact congrArg (fun z : Subtype p => (z, true)) (Subtype.ext (hF.injective hxy))

/-- Put the ordered two-cycles and the chosen fixed points of all pieces in one layout term. -/
theorem exists_wickTerm {B : List Piece} {L : Layout}
    {e : (Σ b : Fin B.length, Fin (lineCount (B.get b).v)) ≃ Fin L.gapCount}
    (hB : IsWordProduct Finset.univ 1 B) (hplace : IsPlacement B L e)
    (σ : ∀ b : Fin B.length, Equiv.Perm (Fin (lineCount (B.get b).v)))
    (S : ∀ b : Fin B.length, Finset (Fin (lineCount (B.get b).v)))
    (hs : ∀ b, (∀ g, σ b (σ b g) = g) ∧ ∀ g ∈ S b, σ b g = g) :
    ∃ w : L.WickTerm, ∀ t ∈ orth Photon, ∀ u ∈ orth (Fin L.gapCount),
      L.moment w t u = ∏ b, pairingMonomial (B.get b).v (σ b) (S b) t fun g => u (e ⟨b, g⟩) := by
  let κ := fun b : Fin B.length => Fin (lineCount (B.get b).v)
  let R (x : Sigma κ) : Sigma κ := ⟨x.1, σ x.1 x.2⟩
  let p (x : Sigma κ) : Prop := x.2 < σ x.1 x.2
  have hR : Function.Involutive R := by
    rintro ⟨b, g⟩
    simp only [R, (hs b).1]
  have hpR (x : Sigma κ) : p x → ¬ p (R x) := by
    rcases x with ⟨b, g⟩
    intro h
    change ¬ σ b g < σ b (σ b g)
    rw [(hs b).1]
    exact not_lt_of_gt h
  let E := (Fintype.equivFin (Subtype p)).symm
  let ep (x : Subtype p × Bool) : Sigma κ := if x.2 then R x.1.val else x.1.val
  let P : Finset (Sigma κ) := Finset.univ.sigma S
  have hfix (x : Sigma κ) (hx : x ∈ P) : R x = x := by
    rcases x with ⟨b, g⟩
    have hm : g ∈ S b := (Finset.mem_sigma.mp hx).2
    change Sigma.mk b (σ b g) = Sigma.mk b g
    rw [(hs b).2 _ hm]
  let w : L.WickTerm :=
    { pairCount := Fintype.card (Subtype p)
      ends := ⟨fun k => e (ep (E k.1, k.2)), e.injective.comp
        ((involution_endpoints_injective hR hpR).comp (E.prodCongr (Equiv.refl Bool)).injective)⟩
      means := P.map e.toEmbedding
      ends_notMem := by
        rintro ⟨k, bit⟩ h
        rcases Finset.mem_map.mp h with ⟨x, hx, hxe⟩
        have he : x = ep (E k, bit) := e.injective hxe
        have hf := he ▸ hfix x hx
        have hn : R (E k).val ≠ (E k).val := by
          intro hr
          exact hpR (E k).val (E k).property (hr.symm ▸ (E k).property)
        cases bit
        · exact hn hf
        · exact hn (by simpa only [ep, Prod.fst, Prod.snd, ite_true, hR (E k).val] using hf.symm) }
  refine ⟨w, fun t ht u hu => ?_⟩
  rw [Layout.moment]
  simp only [pairingMonomial, Finset.prod_mul_distrib]
  congr 1
  · let f (x : Sigma κ) : ℝ := gramInv (B.get x.1).v t (fun g => u (e ⟨x.1, g⟩))
      (lineVector (B.get x.1).v x.2) (lineVector (B.get x.1).v (σ x.1 x.2))
    have hf (x : Sigma κ) : L.invForm t u (L.gapVec (e x)) (L.gapVec (e (R x))) = f x := by
      rcases x with ⟨b, g⟩
      exact (hplace.gaussian_data hB ht hu).2.2.2 b g (σ b g)
    change (∏ k, L.invForm t u (L.gapVec (e (E k).val)) (L.gapVec (e (R (E k).val)))) = _
    simp only [hf]
    rw [E.prod_comp (fun x : Subtype p => f x.val),
      ← Finset.prod_subtype (p := p) (Finset.univ.filter p) (fun x => by simp) f,
      Finset.prod_filter, Fintype.prod_sigma]
  · change (∏ j ∈ P.map e.toEmbedding, L.invForm t u (L.gapVec j) (L.source u)) = _
    rw [Finset.prod_map, Finset.prod_sigma]
    refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun g _ => ?_
    exact (hplace.gaussian_data hB ht hu).2.2.1 b g

/-- Expanding the quadratic form separates the positive diagonal and the squares of row evaluations.
-/
private theorem piece_quadratic_form (v : List (Point 4)) (t : Times)
    (s : Fin (lineCount v) → ℝ) (y : Times) :
    dotProduct y ((gram v t s).mulVec y) =
      (∑ i, photonTime v t i * (y i)^2) + ∑ g, s g * (dotProduct (lineVector v g) y)^2 := by
  rw [gram, row_matrix_mulVec, dotProduct_add, dotProduct_sum]
  congr 1
  · unfold dotProduct
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_diagonal]; ring
  · simp only [dotProduct_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun g _ => by rw [dotProduct_comm y (lineVector v g)]; ring

/-- The least photon time bounds the quadratic form from below. -/
private theorem piece_quadratic_floor (v : List (Point 4)) (t : Times) {δ : ℝ}
    (hδ : ∀ i, δ ≤ photonTime v t i) {s : Fin (lineCount v) → ℝ} (hs : ∀ j, 0 ≤ s j) (y : Times) :
    δ * (∑ i, (y i)^2) ≤ dotProduct y ((gram v t s).mulVec y) := by
  rw [piece_quadratic_form, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hδ i) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (hs j) (sq_nonneg _)))

/-- A positive lower bound on the quadratic form gives the fourth-power determinant bound. -/
private theorem det_floor_of_quadratic_floor {M : Matrix Photon Photon ℝ} (hM : M.PosDef)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfloor : ∀ y : Times, δ * (∑ i, (y i)^2) ≤ dotProduct y (M.mulVec y)) :
    δ ^ 4 ≤ M.det := by
  have heigen (i : Photon) : δ ≤ hM.isHermitian.eigenvalues i := by
    let y := hM.isHermitian.eigenvectorBasis i
    have hy : (∑ j, (y j)^2) = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hM.isHermitian.eigenvectorBasis.orthonormal.1 i,
          one_pow]
    have hf := hfloor (⇑y)
    rw [hM.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
      show dotProduct (⇑y) (⇑y) = ∑ j, (y j)^2 by simp [dotProduct, pow_two], hy, mul_one,
          mul_one] at hf
    exact hf
  calc
    δ ^ 4 = ∏ _ : Photon, δ := by simp [Photon]
    _ ≤ ∏ i, hM.isHermitian.eigenvalues i :=
      Finset.prod_le_prod₀ (fun _ _ => hδ) (fun i _ => heigen i)
    _ = M.det := by simpa using hM.isHermitian.det_eq_prod_eigenvalues.symm

/-- Cauchy–Schwarz and the lower quadratic bound give an upper bound on the inverse form. -/
private theorem inverse_quadratic_le {M : Matrix Photon Photon ℝ} (hM : M.PosDef) {δ : ℝ}
    (hδ : 0 < δ) (hfloor : ∀ y : Times, δ * (∑ i, (y i)^2) ≤ dotProduct y (M.mulVec y))
    (w : Times) : dotProduct w (M⁻¹.mulVec w) ≤ (∑ i, (w i)^2) / δ := by
  let y := M⁻¹.mulVec w
  let q := dotProduct w y
  have hq : 0 ≤ q := by simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg w
  have hf := hfloor y
  have hy : M.mulVec y = w := mulVec_inv_mulVec_of_posDef hM w
  rw [hy, dotProduct_comm y w] at hf
  have hcs : q^2 ≤ (∑ i, (w i)^2) * ∑ i, (y i)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w y
  have hmul : (q * δ) * q ≤ (∑ i, (w i)^2) * q := calc
    (q * δ) * q = δ * q^2 := by ring
    _ ≤ δ * ((∑ i, (w i)^2) * ∑ i, (y i)^2) := mul_le_mul_of_nonneg_left hcs hδ.le
    _ = (∑ i, (w i)^2) * (δ * ∑ i, (y i)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change q ≤ _
  apply (le_div_iff₀ hδ).2
  rcases hq.eq_or_lt with he | hlt
  · rw [← he, zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right hmul hlt

/-- Absolute inverse pairings are bounded by the coordinate bounds of their two vectors. -/
private theorem abs_inverse_pair_le {M : Matrix Photon Photon ℝ} (hM : M.PosDef) {δ : ℝ}
    (hδ : 0 < δ) (hfloor : ∀ y : Times, δ * (∑ i, (y i)^2) ≤ dotProduct y (M.mulVec y))
    {x y : Times} {a b : ℝ} (ha : ∀ i, |x i| ≤ a) (hb : ∀ i, |y i| ≤ b) :
    |dotProduct x (M⁻¹.mulVec y)| ≤ (4 / δ) * a * b := by
  have ha0 := (abs_nonneg (x 0)).trans (ha 0)
  have hb0 := (abs_nonneg (y 0)).trans (hb 0)
  have hself (w : Times) (r : ℝ) (hr : ∀ i, |w i| ≤ r) :
      dotProduct w (M⁻¹.mulVec w) ≤ (4 * r^2) / δ := by
    apply (inverse_quadratic_le hM hδ hfloor w).trans
    apply div_le_div_of_nonneg_right _ hδ.le
    calc
      _ ≤ ∑ _ : Photon, r^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (w i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hr i) _
      _ = _ := by simp [Photon]
  have hnonneg (w : Times) : 0 ≤ dotProduct w (M⁻¹.mulVec w) := by
    simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg w
  apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ (4 / δ) * a * b by positivity)).mp
  calc
    |dotProduct x (M⁻¹.mulVec y)|^2 ≤
        dotProduct x (M⁻¹.mulVec x) * dotProduct y (M⁻¹.mulVec y) := by
      simpa only [star_trivial, ← pow_two, sq_abs] using hM.inv.star_dotProduct_mulVec_mul_le x y
    _ ≤ (4 * a^2 / δ) * (4 * b^2 / δ) :=
      mul_le_mul (hself x a ha) (hself y b hb) (hnonneg y) (by positivity)
    _ = ((4 / δ) * a * b)^2 := by ring

/-- A row is a zero-one vector. -/
private theorem lineVector_bounds (v : List (Point 4)) (g : ℕ) (i : Photon) :
    0 ≤ lineVector v g i ∧ lineVector v g i ≤ 1 := by
  unfold lineVector
  split <;> norm_num

/-- A covered line has a row sum between one and four. -/
private theorem lineVector_sum_bounds (v : List (Point 4)) (g : ℕ) (hg :
    (photonsOver v g).Nonempty) :
    1 ≤ ∑ i, lineVector v g i ∧ ∑ i, lineVector v g i ≤ 4 := by
  obtain ⟨i, hi⟩ := hg
  constructor
  · rw [← show lineVector v g i = 1 by simp [lineVector, hi]]
    exact Finset.single_le_sum (fun j _ => (lineVector_bounds v g j).1) (Finset.mem_univ i)
  · calc
      _ ≤ ∑ _ : Photon, (1 : ℝ) := Finset.sum_le_sum fun i _ => (lineVector_bounds v g i).2
      _ = _ := by simp [Photon]

/-- Each coordinate of the source lies between zero and the total line length. -/
private theorem source_bounds (v : List (Point 4)) {s : Fin (lineCount v) → ℝ} (hs : ∀ j, 0 ≤
    s j) (i : Photon) :
    0 ≤ source v s i ∧ source v s i ≤ ∑ j, s j := by
  simp only [source, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hs j) (lineVector_bounds v j i).1),
    Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hs j) (lineVector_bounds v j i).2)⟩

/-- Cauchy–Schwarz against the all-ones vector bounds the shell exponent by a linear function. -/
private theorem exponent_growth (v : List (Point 4)) (hc : ∀ g < lineCount v,
    (photonsOver v g).Nonempty)
    {t : Times} (ht : t ∈ orth Photon) {s : Fin (lineCount v) → ℝ} (hs : ∀ j, 0 ≤ s j) :
    ((∑ j, s j) - 1) / ((∑ i, photonTime v t i) + 16) ≤ exponent v t s := by
  let R := ∑ j, s j
  let T := ∑ i, photonTime v t i
  let x : Times := fun _ => 1
  let y := (gram v t s)⁻¹.mulVec (source v s)
  have hA := gram_posDef v ht hs
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => (photonTime_pos v ht i).le
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => hs j
  have hy : (gram v t s).mulVec y = source v s := mulVec_inv_mulVec_of_posDef hA _
  have hq : 0 ≤ exponent v t s := by
    simpa only [exponent, gramInv,
        star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg (source v s)
  have hxsrc : R ≤ dotProduct x (source v s) := by
    rw [source, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul]
    exact Finset.sum_le_sum fun j _ => by
      have hj : 1 ≤ dotProduct x (lineVector v j) := by
        simpa [x, dotProduct] using (lineVector_sum_bounds v j (hc j j.isLt)).1
      exact le_mul_of_one_le_right (hs j) hj
  have hxx : dotProduct x ((gram v t s).mulVec x) ≤ T + 16 * R := by
    rw [piece_quadratic_form, Finset.mul_sum]
    simp only [x, one_pow, mul_one]
    apply add_le_add_right
    exact Finset.sum_le_sum fun j _ => by
      have hj : 0 ≤ dotProduct (lineVector v j) x ∧ dotProduct (lineVector v j) x ≤ 4 := by
        simpa [x, dotProduct] using
          ⟨zero_le_one.trans (lineVector_sum_bounds v j (hc j j.isLt)).1,
            (lineVector_sum_bounds v j (hc j j.isLt)).2⟩
      have hsq : (dotProduct (lineVector v j) x)^2 ≤ 16 :=
        (pow_le_pow_left₀ hj.1 hj.2 2).trans_eq (by norm_num)
      rw [mul_comm (16 : ℝ) (s j)]
      exact mul_le_mul_of_nonneg_left hsq (hs j)
  have hcs : (dotProduct x (source v s))^2 ≤ dotProduct x ((gram v t s).mulVec x) *
      exponent v t s := by
    have h := hA.star_dotProduct_mulVec_mul_le x y
    change _ ≤ _ * dotProduct (source v s) y
    rw [dotProduct_comm (source v s) y]
    simpa only [star_trivial, hy, ← pow_two] using h
  have hsq : R^2 ≤ (T + 16 * R) * exponent v t s :=
    ((pow_le_pow_left₀ hR hxsrc _).trans hcs).trans (mul_le_mul_of_nonneg_right hxx hq)
  change (R - 1) / (T + 16) ≤ exponent v t s
  apply (div_le_iff₀ (by linarith : 0 < T + 16)).2
  by_cases h : 1 ≤ R
  · have hle : T + 16 * R ≤ (T + 16) * R := by
      nlinarith [mul_nonneg hT (sub_nonneg.mpr h)]
    have hh : R * R ≤ (exponent v t s * (T + 16)) * R := by
      calc
        R * R = R^2 := by ring
        _ ≤ (T + 16 * R) * exponent v t s := hsq
        _ ≤ ((T + 16) * R) * exponent v t s := mul_le_mul_of_nonneg_right hle hq
        _ = _ := by ring
    exact (sub_le_self R zero_le_one).trans (le_of_mul_le_mul_right hh (by linarith))
  · exact (sub_nonpos.mpr (le_of_not_ge h)).trans (mul_nonneg hq (by positivity))

/-- The absolute value of a monomial grows at most polynomially in the total line length. -/
private theorem norm_pairingMonomial_le (v : List (Point 4)) {t : Times} (ht : t ∈ orth Photon)
    {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ i, δ ≤ photonTime v t i)
    (σ : Equiv.Perm (Fin (lineCount v))) (S : Finset (Fin (lineCount v)))
    {s : Fin (lineCount v) → ℝ} (hs : ∀ j, 0 ≤ s j) :
    ‖pairingMonomial v σ S t s‖ ≤
      (max 1 (4 / δ) * (1 + ∑ j, s j)) ^ (lineCount v + S.card) := by
  let R := ∑ j, s j
  let C := max 1 (4 / δ)
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => hs j
  have hC : 1 ≤ C := le_max_left _ _
  have hCR : 1 ≤ C * (1 + R) :=
    (le_mul_of_one_le_right (zero_le_one.trans hC) (by linarith)).trans' hC
  have hA := gram_posDef v ht hs
  have hfloor := piece_quadratic_floor v t hmin hs
  have hrow (j : Fin (lineCount v)) (i : Photon) : |lineVector v j i| ≤ 1 := by
    rw [abs_of_nonneg (lineVector_bounds v j i).1]
    exact (lineVector_bounds v j i).2
  have hsrc (i : Photon) : |source v s i| ≤ R := by
    rw [abs_of_nonneg (source_bounds v hs i).1]
    exact (source_bounds v hs i).2
  have hpair (j k : Fin (lineCount v)) : ‖gramInv v t s (lineVector v j) (lineVector v k)‖ ≤ C *
      (1 + R) := by
    rw [Real.norm_eq_abs, gramInv]
    have hb := abs_inverse_pair_le hA hδ hfloor (hrow j) (hrow k)
    exact (by simpa only [mul_one] using hb : _ ≤ 4 / δ).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (zero_le_one.trans hC) (by linarith)))
  have hmean (j : Fin (lineCount v)) : ‖gramInv v t s (lineVector v j) (source v s)‖ ≤ C * (1 +
      R) := by
    rw [Real.norm_eq_abs, gramInv]
    have hb := abs_inverse_pair_le hA hδ hfloor (hrow j) hsrc
    calc
      _ ≤ (4 / δ) * R := by simpa only [mul_one] using hb
      _ ≤ C * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hC)
  simp only [pairingMonomial, norm_mul, norm_prod]
  calc
    _ ≤ (∏ _ : Fin (lineCount v), C * (1 + R)) * ∏ _ ∈ S, C * (1 + R) := by
      apply mul_le_mul_of_nonneg
      · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        split
        · exact hpair j (σ j)
        · simpa only [norm_one] using hCR
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hmean j)
      · exact Finset.prod_nonneg fun _ _ => norm_nonneg _
      · exact Finset.prod_nonneg fun _ _ => zero_le_one.trans hCR
    _ = _ := by simp [Finset.prod_const, pow_add, C, R]

/-- The inverse matrix, the weight, and the scalar pairing factors are measurable. -/
private theorem measurable_weight_mul_monomial (v : List (Point 4)) (d : ℝ) (t : Times)
    (σ : Equiv.Perm (Fin (lineCount v))) (S : Finset (Fin (lineCount v))) :
    Measurable (fun s => gaussianWeight v d t 1 s * pairingMonomial v σ S t s) := by
  have hA : Continuous (gram v t) := by
    unfold gram
    exact continuous_const.add (continuous_finsetSum _ fun g _ =>
      (continuous_apply g).smul continuous_const)
  have hsrc : Continuous (source v : (Fin (lineCount v) → ℝ) → Times) := by
    unfold source
    exact continuous_finsetSum _ fun g _ => (continuous_apply g).smul continuous_const
  have hInv : Measurable (fun s => (gram v t s)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact hA.matrix_det.measurable.inv.smul hA.matrix_adjugate.measurable
  have hpair {a b : (Fin (lineCount v) → ℝ) → Times} (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun s => gramInv v t s (a s) (b s)) := by
    simp only [gramInv, dotProduct, Matrix.mulVec]
    fun_prop
  have hQ : Measurable (exponent v t) := hpair hsrc.measurable hsrc.measurable
  have hw : Measurable (gaussianWeight v d t 1) := by
    change Measurable (fun s => gaussianWeight v d t 1 s)
    simp only [gaussianWeight_one]
    exact (hA.matrix_det.measurable.pow_const _).mul (Real.measurable_exp.comp hQ.neg)
  apply hw.mul
  unfold pairingMonomial
  apply Measurable.mul
  · refine Finset.measurable_prod _ (fun g _ => ?_)
    split
    · exact hpair measurable_const measurable_const
    · exact measurable_const
  · exact Finset.measurable_prod _ (fun _ _ => hpair measurable_const hsrc.measurable)

/-- Half of an exponential decay rate absorbs any fixed power of one plus the line length. -/
private theorem pow_mul_exp_decay_le (n : ℕ) {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    (1 + R)^n * Real.exp (c - c * R) ≤
      ((n.factorial : ℝ) / (c / 2)^n) * Real.exp (c + c / 2) * Real.exp (-(c / 2) * R) := by
  have hc' : 0 < (c / 2)^n := by positivity
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have he := Real.pow_div_factorial_le_exp (c / 2 * (1 + R)) (by positivity) n
  have hplace : (1 + R)^n ≤ ((n.factorial : ℝ) / (c / 2)^n) * Real.exp (c / 2 * (1 + R)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc']
    calc
      (1 + R)^n * (c / 2)^n = (c / 2 * (1 + R))^n := by rw [mul_pow, mul_comm]
      _ ≤ Real.exp (c / 2 * (1 + R)) * (n.factorial : ℝ) := (div_le_iff₀ hf).mp he
      _ = _ := mul_comm _ _
  refine (mul_le_mul_of_nonneg_right hplace (Real.exp_pos _).le).trans_eq ?_
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A product of decaying exponentials is integrable on the positive coordinate orthant. -/
private theorem integrable_exp_product (ι : Type*) [Fintype ι] {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ι → ℝ => ∏ j, Real.exp (-c * s j)) (orth ι) := by
  rw [IntegrableOn, restrict_orth_eq_pi]
  exact Integrable.fintype_prod (fun _ => integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)

/-- A piece monomial is integrable by a determinant bound and exponential decay in the total length.
-/
private theorem integrableOn_monomial {x : Piece} (hx : x.IsAdmissible) {d : ℝ} (hd : 4 ≤ d)
    {t : Times}
    (ht : t ∈ orth Photon) (σ : Equiv.Perm (Fin (lineCount x.v))) (S :
        Finset (Fin (lineCount x.v))) :
    IntegrableOn (fun s => gaussianWeight x.v d t 1 s *
        pairingMonomial x.v σ S t s) (orth (Fin (lineCount x.v))) := by
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (photonTime x.v t) Finset.univ_nonempty
  let δ := photonTime x.v t i
  let c := ((∑ i, photonTime x.v t i) + 16)⁻¹
  let C := max 1 (4 / δ)
  let n := lineCount x.v + S.card
  let D := (δ^4) ^ (-d / 2)
  let K := D * C^n * (((n.factorial : ℝ) / (c / 2)^n) * Real.exp (c + c / 2))
  have hδ : 0 < δ := photonTime_pos x.v ht i
  have hδmin (j : Photon) : δ ≤ photonTime x.v t j := hmin j (Finset.mem_univ j)
  have hT : 0 ≤ ∑ i, photonTime x.v t i := Finset.sum_nonneg fun j _ => (photonTime_pos x.v ht j).le
  have hc : 0 < c := inv_pos.mpr (by linarith)
  have hd0 : -d / 2 ≤ 0 := by linarith
  have hmajor := (integrable_exp_product (Fin (lineCount x.v)) (half_pos hc)).const_mul K
  refine hmajor.mono' (measurable_weight_mul_monomial x.v d t σ S).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_orth (ι := Fin (lineCount x.v)))] with s hs
  let R := ∑ j, s j
  have hs0 (j : Fin (lineCount x.v)) : 0 ≤ s j := (mem_orth.mp hs j).le
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => hs0 j
  have hA := gram_posDef x.v ht hs0
  have hdet := det_floor_of_quadratic_floor hA hδ.le (piece_quadratic_floor x.v t hδmin hs0)
  have hD : (gram x.v t s).det ^ (-d / 2) ≤ D :=
    Real.rpow_le_rpow_of_nonpos (pow_pos hδ _) hdet hd0
  have hD0 : 0 ≤ D := Real.rpow_nonneg (pow_nonneg hδ.le _) _
  have hQ : (R - 1) / ((∑ i, photonTime x.v t i) + 16) ≤ exponent x.v t s :=
    exponent_growth x.v hx.2.2.1 ht hs0
  have he : Real.exp (-exponent x.v t s) ≤ Real.exp (c - c * R) := by
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv] at hQ
    change (R - 1) * c ≤ exponent x.v t s at hQ
    linarith
  have hm : ‖pairingMonomial x.v σ S t s‖ ≤ (C * (1 + R))^n :=
      norm_pairingMonomial_le x.v ht hδ hδmin σ S hs0
  change ‖gaussianWeight x.v d t 1 s * pairingMonomial x.v σ S t s‖ ≤
    K * ∏ j, Real.exp (-(c / 2) * s j)
  rw [norm_mul, gaussianWeight_one, norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hA.det_pos.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ D * Real.exp (c - c * R) * (C * (1 + R))^n :=
      mul_le_mul (mul_le_mul hD he (Real.exp_pos _).le hD0) hm (norm_nonneg _)
        (mul_nonneg hD0 (Real.exp_pos _).le)
    _ = (D * C^n) * ((1 + R)^n * Real.exp (c - c * R)) := by rw [mul_pow]; ring
    _ ≤ (D * C^n) * (((n.factorial : ℝ) / (c / 2)^n) *
        Real.exp (c + c / 2) * Real.exp (-(c / 2) * R)) :=
      mul_le_mul_of_nonneg_left (pow_mul_exp_decay_le n hc hR)
        (mul_nonneg hD0 (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum]; simp only [K, R, mul_assoc]

/-- The blocks account for exactly one factor of each photon time. -/
theorem prod_photons_eq {B : List Piece} (hB : IsWordProduct Finset.univ 1 B) (t : Times) :
    (∏ b : Fin B.length, ∏ i ∈ (B.get b).photons, t i) = ∏ i, t i := by
  have hu : Finset.univ.biUnion (fun b : Fin B.length => (B.get b).photons) = Finset.univ := by
    ext i
    refine ⟨fun _ => Finset.mem_univ _, fun hi => ?_⟩
    obtain ⟨x, hx, hix⟩ := (hB.2.2.1 i).mp hi
    obtain ⟨b, rfl⟩ := List.mem_iff_get.mp hx
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hix⟩
  rw [← hu, Finset.prod_biUnion (fun _ _ _ _ hbc => photons_disjoint hB hbc)]

/-- An integrable monomial expansion can be integrated term by term in a piece. -/
private theorem value_eq_sum (x : Piece) (m : ℕ) (a : Fin m → ℝ → ℝ)
    (σ : Fin m → Equiv.Perm (Fin (lineCount x.v))) (S : Fin m → Finset (Fin (lineCount x.v)))
    (d : ℝ) (t : Times)
    (hexpand : ∀ s, traceMoment x.v d x.F x.pr x.ki t 1 s = ∑ j, a j d *
        pairingMonomial x.v (σ j) (S j) t s)
    (hi : ∀ j, IntegrableOn (fun s => gaussianWeight x.v d t 1 s *
        pairingMonomial x.v (σ j) (S j) t s)
      (orth (Fin (lineCount x.v)))) :
    x.value d t = (∏ i ∈ x.photons, t i) * ∑ j, ((-1 : ℝ) ^ lineCount x.v * a j d) *
      ∫ s in orth (Fin (lineCount x.v)), gaussianWeight x.v d t 1 s *
          pairingMonomial x.v (σ j) (S j) t s := by
  let F := fun j s => gaussianWeight x.v d t 1 s * pairingMonomial x.v (σ j) (S j) t s
  have hintegral : (∫ s in orth (Fin (lineCount x.v)), gaussianWeight x.v d t 1 s *
      traceMoment x.v d x.F x.pr x.ki t 1 s) =
      ∫ s in orth (Fin (lineCount x.v)), ∑ j, a j d * F j s := by
    apply setIntegral_congr_fun measurableSet_orth
    intro s _
    change gaussianWeight x.v d t 1 s * traceMoment x.v d x.F x.pr x.ki t 1 s = ∑ j, a j d * F j s
    rw [hexpand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [F]; ring
  unfold Piece.value wordIntegral
  rw [hintegral, integral_finsetSum _ (fun j _ => (hi j).const_mul (a j d)), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring

/-- Fubini and the logarithmic variables turn one choice of terms into a kernel integral. -/
private theorem prod_integral_eq_kernel
    (B : List Piece) (L : Layout)
    (e : (Σ b : Fin B.length, Fin (lineCount (B.get b).v)) ≃ Fin L.gapCount)
    (hB : IsWordProduct Finset.univ 1 B) (hplace : IsPlacement B L e)
    (σ : ∀ b : Fin B.length, Equiv.Perm (Fin (lineCount (B.get b).v)))
    (S : ∀ b : Fin B.length, Finset (Fin (lineCount (B.get b).v))) (w : L.WickTerm)
    (hw : ∀ t ∈ orth Photon, ∀ u ∈ orth (Fin L.gapCount),
      L.moment w t u = ∏ b, pairingMonomial (B.get b).v (σ b) (S b) t (fun g => u (e ⟨b, g⟩)))
    (d : ℝ) (t : Times) (ht : t ∈ orth Photon) :
    (((∏ i, t i) * ∏ b, ∫ s in orth (Fin (lineCount (B.get b).v)),
      gaussianWeight (B.get b).v d t 1 s * pairingMonomial (B.get b).v (σ b) (S b) t s : ℝ) : ℂ) =
      ∫ z, L.kernel w d t z := by
  let F := fun (u : L.GapVars) =>
    (L.gram t u).det ^ (-d / 2) * Real.exp (-L.exponent t u) * L.moment w t u
  unfold Layout.kernel
  rw [integral_complex_ofReal]
  congr 1
  rw [prod_setIntegral e (fun b s => gaussianWeight (B.get b).v d t 1 s *
      pairingMonomial (B.get b).v (σ b) (S b) t s)]
  have hpoint (u : L.GapVars) (hu : u ∈ orth (Fin L.gapCount)) :
      (∏ b, gaussianWeight (B.get b).v d t 1 (fun g => u (e ⟨b, g⟩)) *
          pairingMonomial (B.get b).v (σ b) (S b) t (fun g => u (e ⟨b, g⟩))) = F u := by
    obtain ⟨hdet, hQ, _⟩ := hplace.gaussian_data hB ht hu
    have hpos (b : Fin B.length) :
        0 ≤ (gram (B.get b).v t (fun g => u (e ⟨b, g⟩))).det :=
      (gram_posDef _ ht (fun g => (mem_orth.mp hu _).le)).det_pos.le
    dsimp [F]
    rw [hdet, hQ, hw t ht u hu, Finset.prod_mul_distrib]
    simp only [gaussianWeight_one]
    have hpow := Real.finsetProd_rpow Finset.univ
      (fun b : Fin B.length => (gram B[b.val].v t (fun g => u (e ⟨b, g⟩))).det)
      (fun b _ => hpos b) (-d / 2)
    rw [Finset.prod_mul_distrib, hpow,
      ← Real.exp_sum, ← Finset.sum_neg_distrib]
    rfl
  rw [setIntegral_congr_fun measurableSet_orth hpoint, setIntegral_gapTimes L ht F,
      ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp [F]
  ring

/-- **A product of words is a finite sum of kernel integrals of one layout**, with polynomials in
the dimension as coefficients. -/
theorem exists_prod_value_eq_sum {B : List Piece} (hB : IsWordProduct Finset.univ 1 B) :
    ∃ m : ℕ, ∃ L : Layout, ∃ w : Fin m → L.WickTerm, ∃ a : Fin m → Polynomial ℝ,
      ∀ d, 4 ≤ d → ∀ t ∈ orth Photon,
        (((B.map fun x => x.value d t).prod : ℝ) : ℂ) =
          ∑ i, (((a i).eval d : ℝ) : ℂ) * ∫ z, L.kernel (w i) d t z := by
  obtain ⟨L, e, hplace⟩ := exists_isPlacement hB
  choose m a σ S hdata hexpand using fun b : Fin B.length =>
    exists_traceMoment_eq_sum (hB.1 _ (List.get_mem _ _)).2.2.2
  let J := ∀ b : Fin B.length, Fin (m b)
  let E := (Fintype.equivFin J).symm
  let c (b : Fin B.length) (j : Fin (m b)) (d : ℝ) :=
    (-1 : ℝ) ^ lineCount (B.get b).v * (a b j).eval d
  choose w hw using fun j : J => exists_wickTerm hB hplace
    (fun b => σ b (j b)) (fun b => S b (j b)) (fun b => hdata b (j b))
  refine ⟨Fintype.card J, L, w ∘ E, fun i => ∏ b, Polynomial.C ((-1) ^ lineCount (B.get b).v) *
    a b (E i b), ?_⟩
  intro d hd t ht
  let v (b : Fin B.length) (j : Fin (m b)) : ℝ :=
    ∫ s in orth (Fin (lineCount (B.get b).v)),
      gaussianWeight (B.get b).v d t 1 s * pairingMonomial (B.get b).v (σ b j) (S b j) t s
  have hx (b : Fin B.length) :
      (B.get b).value d t = (∏ i ∈ (B.get b).photons, t i) * ∑ j, c b j d * v b j := by
    refine value_eq_sum _ _ (fun j d => (a b j).eval d) _ _ _ _ (hexpand b d t) (fun j => ?_)
    exact integrableOn_monomial (hB.1 _ (List.get_mem _ _)) hd ht (σ b j) (S b j)
  have hprod : (B.map fun x => x.value d t).prod =
      (∏ i, t i) * ∑ j : J, (∏ b, c b (j b) d) * ∏ b, v b (j b) := by
    rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
    change (∏ b : Fin B.length, (B.get b).value d t) = _
    simp_rw [hx]
    rw [Finset.prod_mul_distrib, prod_photons_eq hB, Fintype.prod_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.prod_mul_distrib
  rw [hprod, Finset.mul_sum, Complex.ofReal_sum]
  refine (E.sum_comp _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Function.comp_apply]
  change (((∏ k, t k) * ((∏ b, c b (E i b) d) * ∏ b, v b (E i b)) : ℝ) : ℂ) =
    ((∏ b, c b (E i b) d : ℝ) : ℂ) * ∫ z, L.kernel (w (E i)) d t z
  rw [mul_left_comm, Complex.ofReal_mul,
    prod_integral_eq_kernel B L e hB hplace _ _ (w (E i)) (hw (E i)) d t ht]

/-- Finitely many rational coefficients have a common denominator. -/
private theorem exists_common_denominator {n : ℕ} {a : Fin n → ℝ → ℝ}
    (ha : ∀ i, IsRationalCoefficient (a i)) :
    ∃ N : ℕ, ∃ p : Fin n → Polynomial ℝ,
      ∀ i d, 4 ≤ d → ((d - 1) * (d - 2)) ^ N * a i d = (p i).eval d := by
  choose N p hp using ha
  refine ⟨Finset.univ.sup N, fun i =>
    ((Polynomial.X - 1) * (Polynomial.X - 2)) ^ (Finset.univ.sup N - N i) * p i, fun i d hd => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [← hp i d hd, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]

/-- **The renormalized moment with the words by Wick's rule is a finite sum of Gaussian loop
integrals in every dimension from `4` on**, for each choice of the sides of the photons. The
coefficients are rational functions of the dimension. -/
theorem isRationalGaussianSum_renormalizedMoment (c : Sides) :
    IsRationalGaussianSum fun d t => renormalizedMoment wickWords d t c Finset.univ := by
  obtain ⟨n, a, B, hB, hfull⟩ := isWordSum_renormalizedMoment c
  obtain ⟨N, p, hp⟩ := exists_common_denominator fun i => (hB i).1
  choose m L w b he using fun i => exists_prod_value_eq_sum (hB i).2
  let e := (finSigmaFinEquiv : (Σ i : Fin n, Fin (m i)) ≃ Fin (∑ i, m i)).symm
  refine ⟨N, ∑ i, m i, fun i => L (e i).1, fun i => w (e i).1 (e i).2,
    fun i => p (e i).1 * b (e i).1 (e i).2, fun d hd t ht => ?_⟩
  let term (x : Σ i : Fin n, Fin (m i)) : ℂ :=
    (((p x.1 * b x.1 x.2).eval d : ℝ) : ℂ) * ∫ z, (L x.1).kernel (w x.1 x.2) d t z
  refine Eq.trans ?_ (e.sum_comp term).symm
  rw [hfull d hd t ht, Complex.ofReal_sum, Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul, he i d hd t ht, ← mul_assoc, ← Complex.ofReal_mul, hp i d hd,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [term, Polynomial.eval_mul, Complex.ofReal_mul, mul_assoc]

/-- **The renormalized moment is a finite sum of Gaussian loop integrals** on the band of dimensions
above four, for each choice of the sides of the photons. -/
theorem isGaussianSum_renormalizedMoment (c : Sides) :
    IsGaussianSum fun d t => renormalizedMoment wickWords d t c Finset.univ :=
  (isRationalGaussianSum_renormalizedMoment c).isGaussianSum

end

end QED.FourLoop.GroupV.Word

end
