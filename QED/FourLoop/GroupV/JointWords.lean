/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.LoopTrace
public import QED.FourLoop.GroupV.WordMomenta
public import QED.DimReg.FormalTraceTwo
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Several words in one Gaussian integral

Several words share the photons if each photon belongs to exactly one of them (`SharePhotons`). Then
the quadratic form of all momenta splits into blocks. With the product of the traces as numerator,
the insertions into the common Gaussian give the product of the numerators of the words
(`sum_insPow_prod_loopTrace`), and the Gaussian is the product of their weights
(`gauss_eq_prod_gaussianWeight`).
-/

@[expose] public section

open Matrix MeasureTheory MvPolynomial QED.DimReg QED.DimReg.F3cJet QED.DimReg.FormalTrace
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

section Several

variable {n m : ℕ} (v : Fin m → List (Point n))

/-- Each photon belongs to exactly one word. -/
def SharePhotons : Prop := (∀ i, ∃ a, Point.photon i ∈ v a) ∧ ∀ a b i, Point.photon i ∈ v a →
    Point.photon i ∈ v b → a = b

/-- The quadratic form of all momenta. For one word it is `momentumForm`. -/
def jointForm (t : Fin n → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) : Matrix (Fin (n + 1)) (Fin (n +
    1)) ℝ :=
  ∑ i, t i • Matrix.single i.castSucc i.castSucc 1 +
    ∑ a, ∑ e, s a e • Matrix.vecMulVec (lineCoefficients (v a) e) (lineCoefficients (v a) e)

end Several

/-! ### Photon blocks and product measure -/

/-- The photon indices of one word. -/
private abbrev WordPhoton {L : ℕ} (w : List (Point L)) := {i : Fin L // Point.photon i ∈ w}

/-- The form using only the photon times of the word. -/
private def activeForm {L : ℕ} (w : List (Point L)) (t : Fin L → ℝ) (s : Fin (lineCount w) → ℝ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  (∑ i, (if Point.photon i ∈ w then t i else 0) • Matrix.single i.castSucc i.castSucc 1) +
    ∑ e, s e • vecMulVec (lineCoefficients w e) (lineCoefficients w e)

/-- The unit quadratic form on the absent photons. -/
private def absentForm {L : ℕ} (w : List (Point L)) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  ∑ i, (if Point.photon i ∈ w then 0 else 1 : ℝ) • Matrix.single i.castSucc i.castSucc 1

/-- A single-word form includes one unit term per absent photon. -/
private theorem momentumForm_eq_active_add_absent {L : ℕ} (w : List (Point L)) (t : Fin L → ℝ)
    (s : Fin (lineCount w) → ℝ) : momentumForm w t s = activeForm w t s + absentForm w := by
  rw [momentumForm, activeForm, absentForm, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Point.photon i ∈ w <;> simp [photonTime, hi]

/-- In the shared form each photon time is included by exactly one word. -/
private theorem jointForm_eq_sum_active {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) :
    jointForm v t s = ∑ a, activeForm (v a) t (s a) := by
  simp only [jointForm, activeForm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a i =>
    (if Point.photon i ∈ v a then t i else 0) • Matrix.single i.castSucc i.castSucc 1)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a, ha⟩ := hv.1 i
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · intro b _ hb
    simp [show Point.photon i ∉ v b from fun h => hb (hv.2 _ _ _ h ha)]
  · simp

/-- Reorder the integration coordinates by their word, with one block per word. -/
private def wordCoordsEquiv {L m N : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v) :
    (Σ a : Fin m, WordPhoton (v a) × Fin N) ≃ Fin L × Fin N :=
  Equiv.ofBijective (fun p => (p.2.1.val, p.2.2)) (by
    constructor
    · rintro ⟨a, i, μ⟩ ⟨b, j, ν⟩ h
      have hij : i.val = j.val := congrArg Prod.fst h
      have hab : a = b := hv.2 a b i.val i.property (hij.symm ▸ j.property)
      subst b
      have hsub : i = j := Subtype.ext hij
      cases hsub
      have hμν : μ = ν := congrArg Prod.snd h
      cases hμν
      rfl
    · rintro ⟨i, μ⟩
      obtain ⟨a, ha⟩ := hv.1 i
      exact ⟨⟨a, ⟨⟨i, ha⟩, μ⟩⟩, rfl⟩)

/-- Restrict a momentum configuration to the coordinates of a word. -/
private def wordCoords {L N : ℕ} (w : List (Point L)) (x : Fin L × Fin N → ℝ) :
    WordPhoton w × Fin N → ℝ := fun i => x (i.1.val, i.2)

/-- Extend a block of momentum coordinates by zero on the absent photons. -/
private def fullCoords {L N : ℕ} (w : List (Point L)) (x : WordPhoton w × Fin N → ℝ) :
    Fin L × Fin N → ℝ :=
  fun i => if h : Point.photon i.1 ∈ w then x (⟨i.1, h⟩, i.2) else 0

/-- Restriction followed by zero extension preserves the coordinates in the word. -/
private theorem fullCoords_wordCoords {L N : ℕ} {w : List (Point L)} (x : Fin L × Fin N → ℝ)
    {i : Fin L} (hi : Point.photon i ∈ w) (μ : Fin N) :
    fullCoords w (wordCoords w x) (i, μ) = x (i, μ) := by
  simp [fullCoords, wordCoords, hi]

/-- Flattening a finite family of Euclidean coordinate blocks preserves product volume. -/
private theorem volume_preserving_uncurry {ι : Type} [Fintype ι] {J : ι → Type}
    [∀ i, Fintype (J i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : J i) => ℝ)).symm := by
  let e := (MeasurableEquiv.piCurry (fun (i : ι) (_ : J i) => ℝ)).symm
  refine ⟨e.measurable, ?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hS)]
  have hPre : e ⁻¹' Set.univ.pi S =
      Set.univ.pi (fun i => Set.univ.pi (fun j => S ⟨i, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h p => h p.1 p.2⟩
  rw [hPre, volume_pi_pi, Fintype.prod_sigma]
  simp only [volume_pi_pi]

/-- Fubini for functions of disjoint word coordinates. -/
private theorem integral_word_blocks {L m N : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (f : ∀ a, (WordPhoton (v a) × Fin N → ℝ) → ℂ) :
    (∫ x : Fin L × Fin N → ℝ, ∏ a, f a (wordCoords (v a) x)) =
      ∏ a, ∫ x, f a x := by
  let e := wordCoordsEquiv (N := N) hv
  let r := MeasurableEquiv.piCongrLeft (fun _ : Fin L × Fin N => ℝ) e
  let c := (MeasurableEquiv.piCurry (fun (a : Fin m) (_ : WordPhoton (v a) × Fin N) => ℝ)).symm
  have hr : MeasurePreserving r := volume_measurePreserving_piCongrLeft _ e
  have hc : MeasurePreserving c := volume_preserving_uncurry
  have hpt : MeasurePreserving (c.trans r) := hr.comp hc
  rw [← hpt.integral_comp' (fun x => ∏ a, f a (wordCoords (v a) x))]
  convert integral_fintype_prod_volume_eq_prod f using 2
  funext x
  refine Finset.prod_congr rfl fun a _ => congrArg (f a) ?_
  funext i
  change r (c x) (e ⟨a, i⟩) = x a i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-! ### The shared loop matrix -/

/-- The unique word that contains a given photon. -/
private def photonWord {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v) (i : Fin L) :
    Fin m :=
  (hv.1 i).choose

/-- Membership in a word identifies the owner of the photon. -/
private theorem photonWord_eq_iff {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (i : Fin L) (a : Fin m) : photonWord hv i = a ↔ Point.photon i ∈ v a :=
  ⟨fun h => h ▸ (hv.1 i).choose_spec, fun h => hv.2 _ _ _ (hv.1 i).choose_spec h⟩

/-- Entries of the loop block of the shared quadratic form. -/
private theorem shared_loop_entry {L m : ℕ} (v : Fin m → List (Point L))
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) (i j : Fin L) :
    loopBlock (jointForm v t s) i j =
      (if i = j then t i else 0) + ∑ a, ∑ e, s a e * (lineVector (v a) e i *
          lineVector (v a) e j) := by
  simp only [loopBlock, Matrix.submatrix_apply, jointForm, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, lineCoefficients, Fin.snoc_castSucc, smul_eq_mul]
  congr 1
  by_cases hij : i = j
  · subst j
    simp [Matrix.single, Fin.castSucc_inj, eq_comm]
  · rw [ite_eq_right hij, Finset.sum_eq_zero]
    intro k _
    rw [Matrix.single_apply_of_ne, mul_zero]
    exact fun hk => hij (Fin.castSucc_inj.mp (hk.1.symm.trans hk.2))

/-- The row of the shared loop matrix at a photon equals its row in the word matrix. -/
private theorem shared_loop_row {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) {a : Fin m} {i j : Fin L}
    (hi : Point.photon i ∈ v a) :
    loopBlock (jointForm v t s) i j = gram (v a) t (s a) i j := by
  rw [shared_loop_entry, gram]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, photonTime, hi, ite_true]
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    have hbi : Point.photon i ∉ v b := fun h => hb (hv.2 _ _ _ h hi)
    simp [lineVector_eq_zero_of_absent _ _ hbi]
  · simp

/-- The shared loop matrix has no entries between different photon blocks. -/
private theorem shared_loop_off {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) {i j : Fin L}
    (hij : photonWord hv i ≠ photonWord hv j) : loopBlock (jointForm v t s) i j = 0 := by
  rw [shared_loop_entry, ite_eq_right (fun h => hij (congrArg (photonWord hv) h)), zero_add]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hi : Point.photon i ∈ v a
  · have hj : Point.photon j ∉ v a := fun hj =>
      hij (((photonWord_eq_iff hv i a).2 hi).trans ((photonWord_eq_iff hv j a).2 hj).symm)
    simp [lineVector_eq_zero_of_absent _ _ hj]
  · simp [lineVector_eq_zero_of_absent _ _ hi]

/-- Retain the photon coordinates of a word in a vector on the host. -/
private def maskWord {L : ℕ} (w : List (Point L)) (x : Fin L → ℝ) : Fin L → ℝ :=
  fun i => if Point.photon i ∈ w then x i else 0

/-- Multiplying by the shared matrix in one block uses the coordinates of that block alone. -/
private theorem shared_mulVec {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) (x : Fin L → ℝ) {a : Fin m} {i : Fin L}
    (hi : Point.photon i ∈ v a) :
    (loopBlock (jointForm v t s) *ᵥ x) i = (gram (v a) t (s a) *ᵥ maskWord (v a) x) i := by
  change (∑ j, loopBlock (jointForm v t s) i j * x j) =
    ∑ j, gram (v a) t (s a) i j * maskWord (v a) x j
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : Point.photon j ∈ v a
  · rw [shared_loop_row hv t s hi, maskWord, ite_eq_left hj]
  · have ho : photonWord hv i ≠ photonWord hv j := fun he =>
      hj ((photonWord_eq_iff hv j a).1 (he.symm.trans ((photonWord_eq_iff hv i a).2 hi)))
    rw [shared_loop_off hv t s ho, maskWord, ite_eq_right hj, zero_mul, mul_zero]

/-- The quadratic form is the sum of the quadratic forms on the photon blocks. -/
private theorem shared_dotProduct {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) (x : Fin L → ℝ) :
    x ⬝ᵥ loopBlock (jointForm v t s) *ᵥ x =
      ∑ a, maskWord (v a) x ⬝ᵥ gram (v a) t (s a) *ᵥ maskWord (v a) x := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a, ha⟩ := hv.1 i
  rw [Finset.sum_eq_single a]
  · rw [shared_mulVec hv t s x ha, maskWord, ite_eq_left ha]
  · intro b _ hb
    simp [maskWord, show Point.photon i ∉ v b from fun h => hb (hv.2 _ _ _ h ha)]
  · simp

/-- The shared loop matrix is positive definite if all of the word matrices are. -/
private theorem shared_loop_posDef {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) (hA : ∀ a, (gram (v a) t (s a)).PosDef) :
    (loopBlock (jointForm v t s)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [transpose_apply, shared_loop_entry]
    rw [show (if j = i then t j else 0) = (if i = j then t i else 0) from by
      split_ifs with h h' <;> simp_all [eq_comm]]
    simp only [mul_comm (lineVector _ _ j) (lineVector _ _ i)]
  · simp only [star_trivial, shared_dotProduct hv]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨a, ha⟩ := hv.1 i
    have hz : maskWord (v a) x ≠ 0 := by
      intro h
      exact hi (by simpa [maskWord, ha] using congrFun h i)
    let f (b : Fin m) := maskWord (v b) x ⬝ᵥ gram (v b) t (s b) *ᵥ maskWord (v b) x
    have hf (b : Fin m) : 0 ≤ f b := by
      simpa [f] using (hA b).posSemidef.dotProduct_mulVec_nonneg (maskWord (v b) x)
    have hfa : 0 < f a := by simpa [f] using (hA a).dotProduct_mulVec_pos hz
    exact hfa.trans_le (Finset.single_le_sum (fun b _ => hf b) (Finset.mem_univ a))

/-! ### Trace insertions on the shared contour -/

/-- The momentum trace on the real loop contour with external square `-1`. -/
private def contourTrace {L N : ℕ} (μ : Fin N) (w : List (Point L)) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (x : Fin L × Fin N → ℝ) : ℂ :=
  let z := fun i => (x i : ℂ)
  wordTrace (N : ℂ) (fun a b => dot (momentumVector μ z a) (momentumVector μ z b)) 1
    (F.map liftFactor ++ loopFactors w pr ki)

/-- The exponential of a form on the loop contour, without its scalar mass factor. -/
private def contourKernel {L N : ℕ} (μ : Fin N) (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (x : Fin L × Fin N → ℝ) : ℂ :=
  Complex.exp (-formValue (momentumGram μ x) M)

/-- A momentum vector ignores coordinates at which its coefficient is zero. -/
private theorem momentumVector_congr {L N : ℕ} {μ : Fin N} {w : List (Point L)}
    {x x' : Fin L × Fin N → ℝ}
    (hx : ∀ i, Point.photon i ∈ w → ∀ j, x (i, j) = x' (i, j))
    {u : Fin (L + 1) → ℝ} (hu : ∀ i, Point.photon i ∉ w → u i.castSucc = 0) :
    momentumVector μ (fun i => (x i : ℂ)) u = momentumVector μ (fun i => (x' i : ℂ)) u := by
  funext j
  unfold momentumVector
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Point.photon i ∈ w
    · simp [complexMomentumCoordinates, hx i hi j]
    · simp [hu i hi]
  · simp [complexMomentumCoordinates]

/-- The lifted external factors and the line factors use only coordinates of their word. -/
private theorem factors_supported {L : ℕ} (w : List (Point L)) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) :
    HasF (fun u : Fin (L + 1) → ℝ => ∀ i, Point.photon i ∉ w → u i.castSucc = 0)
      (F.map liftFactor ++ loopFactors w pr ki) := by
  let P (u : Fin (L + 1) → ℝ) := ∀ i, Point.photon i ∉ w → u i.castSucc = 0
  let factorOK : Factor (Fin (L + 1) → ℝ) → Prop
    | .site (.idx _) => True
    | .site (.vec u) => P u
    | .prop u => P u
  have hUp (f : Factor ℝ) : factorOK (liftFactor f) := by
    rcases f with (q | r) | r <;> simp [liftFactor, factorOK, P, Fin.castSucc_ne_last]
  have hAll (f : Factor (Fin (L + 1) → ℝ)) (hf : f ∈ F.map liftFactor ++ loopFactors w pr ki) :
      factorOK f := by
    obtain hf | hf := List.mem_append.mp hf
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
      exact hUp g
    · simp only [loopFactors, List.mem_flatten, List.mem_reverse, List.mem_ofFn] at hf
      obtain ⟨l, ⟨e, rfl⟩, hf⟩ := hf
      obtain hf | hf := List.mem_append.mp hf
      · by_cases he : e.val < lineCount w
        · simp only [dite_eq_left he, List.mem_singleton] at hf
          subst f
          exact fun i hi => by
            simpa [lineCoefficients] using lineVector_eq_zero_of_absent _ e.val hi
        · simp [he] at hf
      · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
        exact hUp g
  exact ⟨fun u hu => hAll (.site (.vec u)) hu, fun u hu => hAll (.prop u) hu⟩

/-- The trace on the contour depends only on the coordinates of the word. -/
private theorem contourTrace_congr {L N : ℕ} (μ : Fin N) (w : List (Point L)) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) {x x' : Fin L × Fin N → ℝ}
    (hx : ∀ i, Point.photon i ∈ w → ∀ j, x (i, j) = x' (i, j)) :
    contourTrace μ w F pr ki x = contourTrace μ w F pr ki x' := by
  simp only [contourTrace, wordTrace_eq_ev]
  refine ev_congr_has (factors_supported w F pr ki) fun l _ hl => ?_
  have h := letterTrace_on (N : ℂ) (B := fun u v =>
    dot (momentumVector μ (fun i => (x i : ℂ)) u) (momentumVector μ (fun i => (x i : ℂ)) v))
    (B' := fun u v =>
    dot (momentumVector μ (fun i => (x' i : ℂ)) u) (momentumVector μ (fun i => (x' i : ℂ)) v))
    id l (fun u v hu hv => by
      simp only [id_eq]
      rw [momentumVector_congr (μ := μ) hx (hl _ hu), momentumVector_congr (μ := μ) hx (hl _ hv)])
  simpa only [show Letter.on (id : (Fin (L + 1) → ℝ) → _) = id from by
    funext a; cases a <;> rfl, List.map_id] using h

/-- The active part of a Gaussian has the same coordinate support as its word. -/
private theorem contourKernel_active_congr {L N : ℕ} (μ : Fin N) (w : List (Point L))
    (t : Fin L → ℝ) (s : Fin (lineCount w) → ℝ) {x x' : Fin L × Fin N → ℝ}
    (hx : ∀ i, Point.photon i ∈ w → ∀ j, x (i, j) = x' (i, j)) :
    contourKernel μ (activeForm w t s) x = contourKernel μ (activeForm w t s) x' := by
  have hGram (i : Fin L) (hi : Point.photon i ∈ w) :
      momentumGram μ x i.castSucc i.castSucc = momentumGram μ x' i.castSucc i.castSucc := by
    simp [momentumGram, complexMomentumGram, complexMomentumCoordinates, hx i hi]
  have hLine (z : Fin L × Fin N → ℝ) (u : Fin (L + 1) → ℝ) :
      formValue (momentumGram μ z) (vecMulVec u u) =
        dot (momentumVector μ (fun i => (z i : ℂ)) u) (momentumVector μ (fun i => (z i : ℂ)) u) :=
            by
    rw [← momentumVector_dot]
    rfl
  simp only [contourKernel, activeForm, map_add, map_sum, map_smul, formValue_single, hLine]
  congr 3
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Point.photon i ∈ w
    · rw [hGram i hi]
    · simp [hi]
  · refine Finset.sum_congr rfl fun e _ => ?_
    have he := momentumVector_congr (μ := μ) hx
      (u := lineCoefficients w e) (fun i hi =>
          by simpa [lineCoefficients] using lineVector_eq_zero_of_absent _ e.val hi)
    rw [he]

/-- The contour kernel turns sums of forms into products. -/
private theorem contourKernel_sum {L N : ℕ} {ι : Type} (μ : Fin N) (u : Finset ι)
    (M : ι → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (x : Fin L × Fin N → ℝ) :
    contourKernel μ (∑ a ∈ u, M a) x = ∏ a ∈ u, contourKernel μ (M a) x := by
  simp only [contourKernel, map_sum, ← Finset.sum_neg_distrib, Complex.exp_sum]

/-- The host Laplace kernel is its quadratic contour kernel times a scalar. -/
private theorem exp_eq_contourKernel {L K N : ℕ} (E : GaussForm L K) (μ : Fin N) (y : Fin K → ℝ)
    (x : Fin L × Fin N → ℝ) :
    clap (hostLine E μ) y x =
      contourKernel μ (E.Q y) x * Complex.exp (-((∑ b, y b * E.m b : ℝ) : ℂ)) := by
  simp only [clap, hostLine, complexHostLine, momentumGram, contourKernel, GaussForm.Q,
    map_sum, map_smul, Complex.real_smul, mul_add, Finset.sum_add_distrib, Complex.ofReal_sum,
    Complex.ofReal_mul, neg_add, Complex.exp_add]

/-- Evaluating a host trace gives the momentum trace on the contour. -/
private theorem eval_loopTrace_contour {L K N : ℕ} (E : GaussForm L K) {D} (hD : IsDotTable E D)
    (μ : Fin N) (w : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (x : Fin L × Fin N → ℝ) :
    aeval (fun b => hostLine E μ b x) (loopTrace D (N : ℝ) w F pr ki) =
        contourTrace μ w F pr ki x := by
  simpa [hostLine, contourTrace] using
    eval_loopTrace_momenta E hD μ (fun i => (x i : ℂ)) (N : ℝ) w F pr ki

/-- A symmetric form is the last variable of a host containing all scalar products. -/
private def contourHost {L : ℕ} (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    GaussForm L ((L + 1) * (L + 1) + 1) where
  B := Fin.snoc (fun b =>
    symProd (Pi.single (finProdFinEquiv.symm b).1 1) (Pi.single (finProdFinEquiv.symm b).2 1)) M
  m := 0

/-- Every pair of momentum coordinates has its own variable in the auxiliary host. -/
private theorem contourHost_dots {L : ℕ} (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    IsDotTable (contourHost M) (fun i j => X (finProdFinEquiv (i, j)).castSucc) := by
  intro i j
  let b := (finProdFinEquiv (i, j)).castSucc
  refine ⟨Pi.single b 1, 0, ?_, ?_⟩
  · rw [Finset.sum_eq_single b]
    · simp only [Pi.single_eq_same, one_smul, zero_smul, add_zero, b, contourHost,
        Fin.snoc_castSucc, Equiv.symm_apply_apply]
    · intro c _ hc
      simp [hc]
    · simp
  · simp [Pi.single_apply, apply_ite C, ite_mul, b, contourHost]

/-- The one-word contour integral gives its Wick moment times the scalar integral. -/
private theorem integral_contourWord {L k : ℕ} (μ : Fin (2 * k)) (w : List (Point L)) (F :
    List (Factor ℝ))
    (pr ki : Letter ℝ) (hw : HasPairedIndices w F pr ki) (t : Fin L → ℝ) (s : Fin (lineCount w) → ℝ)
    (hA : (gram w t s).PosDef) :
    (∫ x, contourTrace μ w F pr ki x * contourKernel μ (momentumForm w t s) x) =
      (∫ x, contourKernel μ (momentumForm w t s) x) * (traceMoment w (2 * (k : ℝ)) F pr ki t 1 s :
          ℂ) ∧
      (∫ x, contourKernel μ (momentumForm w t s) x) ≠ 0 := by
  let M := momentumForm w t s
  let E := contourHost M
  let D := fun i j : Fin (L + 1) => X (R := ℝ) (finProdFinEquiv (i, j)).castSucc
  let y : Fin ((L + 1) * (L + 1) + 1) → ℝ := Pi.single (Fin.last _) 1
  have hQ : E.Q y = M := by
    simp [E, y, QED.DimReg.GaussForm.Q, Pi.single_apply, ite_smul, contourHost]
  have hy : (loopBlock (E.Q y)).PosDef := by rw [hQ, loopBlock_momentumForm]; exact hA
  have hM : M.IsSymm := by
    simp [M, momentumForm, IsSymm, transpose_sum, transpose_smul, transpose_vecMulVec]
  have hE (b) : (E.B b).IsSymm := by
    induction b using Fin.lastCases <;> simp [E, contourHost, hM, isSymm_symProd]
  have hD : IsDotTable E D := contourHost_dots _
  have hExp (x : Fin L × Fin (2 * k) → ℝ) :
      clap (hostLine E μ) y x = contourKernel μ M x := by
    rw [exp_eq_contourKernel, hQ]
    simp [E, contourHost]
  have hScalar := integral_exp_host E hE k μ y hy
  simp_rw [hExp] at hScalar
  refine ⟨?_, ?_⟩
  · let P := loopTrace D (2 * (k : ℝ)) w F pr ki
    have hIns := integral_host_insPoly E hE k μ y hy P
    have hCenter := integral_host_insPoly_centered E hE k μ y hy P
    have hNorm := centered_normalization E hE k μ y hy
    have hInt := centeredWord_integral hw t s hA μ
    rw [hQ, loopBlock_momentumForm] at hCenter hNorm
    simp only [P, eval_loopTrace_momenta E hD, ← centeredDensity_eq_quadratic,
      Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] at hCenter hInt
    rw [hInt, mul_right_comm, hNorm] at hCenter
    have hTrace (x : Fin L × Fin (2 * k) → ℝ) :
        aeval (fun b => hostLine E μ b x) P = contourTrace μ w F pr ki x := by
      simpa only [P, Nat.cast_mul, Nat.cast_ofNat] using eval_loopTrace_contour E hD μ w F pr ki x
    simp_rw [hTrace, hExp] at hIns
    exact hIns.symm.trans (hCenter.trans (by rw [hScalar]))
  · rw [hScalar]
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (Real.sqrt_pos.2 Real.pi_pos).ne')
    · apply Complex.ofReal_ne_zero.2
      rw [GaussForm.gauss]
      exact (mul_pos (Real.rpow_pos_of_pos hy.det_pos _) (Real.exp_pos _)).ne'

/-- The unit form for the absent photons is a sum of unit forms on the other words. -/
private theorem absentForm_eq_sum_other {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (a : Fin m) :
    absentForm (v a) =
      ∑ b ∈ Finset.univ.erase a, activeForm (v b) (fun _ => 1) (fun _ => 0) := by
  simp only [absentForm, activeForm, zero_smul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨b, hb⟩ := hv.1 i
  by_cases hba : b = a
  · subst b
    simp only [hb, ite_true, zero_smul]
    symm
    refine Finset.sum_eq_zero fun b hb' => ?_
    have hne := (Finset.mem_erase.mp hb').1
    simp [show Point.photon i ∉ v b from fun h => hne (hv.2 _ _ _ h hb)]
  · have hia : Point.photon i ∉ v a := fun h => hba (hv.2 _ _ _ hb h)
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)]
    · simp [hia, hb]
    · intro c _ hc
      simp [show Point.photon i ∉ v c from fun h => hc (hv.2 _ _ _ h hb)]

/-- Extra unit coordinates on a one-word host contribute a common scalar factor. -/
private theorem integral_absent_factor {L m N : ℕ} {v : Fin m → List (Point L)} (hv :
    SharePhotons v)
    (μ : Fin N) (a : Fin m) (f : (WordPhoton (v a) × Fin N → ℝ) → ℂ) :
    (∫ x : Fin L × Fin N → ℝ, f (wordCoords (v a) x) * contourKernel μ (absentForm (v a)) x) =
      (∫ z, f z) * ∏ b ∈ Finset.univ.erase a, ∫ z : WordPhoton (v b) × Fin N → ℝ,
        contourKernel μ (activeForm (v b) (fun _ => 1) (fun _ => 0)) (fullCoords (v b) z) := by
  let u (b : Fin m) (z : WordPhoton (v b) × Fin N → ℝ) :=
    contourKernel μ (activeForm (v b) (fun _ => 1) (fun _ => 0)) (fullCoords (v b) z)
  let g := Function.update u a f
  have hsplit (x : Fin L × Fin N → ℝ) :
      f (wordCoords (v a) x) * contourKernel μ (absentForm (v a)) x =
        ∏ b, g b (wordCoords (v b) x) := by
    rw [absentForm_eq_sum_other hv, contourKernel_sum,
      ← Finset.mul_prod_erase Finset.univ (fun b => g b (wordCoords (v b) x)) (Finset.mem_univ a)]
    simp only [g, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
    exact contourKernel_active_congr μ (v b) _ _ (fun i hi j =>
      (fullCoords_wordCoords x hi j).symm)
  simp_rw [hsplit]
  rw [integral_word_blocks hv,
    ← Finset.mul_prod_erase Finset.univ (fun b => ∫ z, g b z) (Finset.mem_univ a)]
  simp only [g, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]

/-- The scalar and trace integrals on the shared contour factor by word. -/
private theorem integral_shared_trace {L m k : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (μ : Fin (2 * k)) (F : Fin m → List (Factor ℝ)) (pr ki : Fin m → Letter ℝ)
    (hc : ∀ a, HasPairedIndices (v a) (F a) (pr a) (ki a)) (t : Fin L → ℝ)
    (s : ∀ a, Fin (lineCount (v a)) → ℝ) (hA : ∀ a, (gram (v a) t (s a)).PosDef) :
    (∫ x, (∏ a, contourTrace μ (v a) (F a) (pr a) (ki a) x) *
        contourKernel μ (jointForm v t s) x) =
      (∫ x, contourKernel μ (jointForm v t s) x) *
        ∏ a, (traceMoment (v a) (2 * (k : ℝ)) (F a) (pr a) (ki a) t 1 (s a) : ℂ) := by
  let g (a : Fin m) (z : WordPhoton (v a) × Fin (2 * k) → ℝ) :=
    contourKernel μ (activeForm (v a) t (s a)) (fullCoords (v a) z)
  let f (a : Fin m) (z : WordPhoton (v a) × Fin (2 * k) → ℝ) :=
    contourTrace μ (v a) (F a) (pr a) (ki a) (fullCoords (v a) z) * g a z
  have hg (a : Fin m) (x : Fin L × Fin (2 * k) → ℝ) :
      contourKernel μ (activeForm (v a) t (s a)) x = g a (wordCoords (v a) x) :=
    contourKernel_active_congr μ (v a) t (s a) (fun _ hi j => (fullCoords_wordCoords x hi j).symm)
  have ht (a : Fin m) (x : Fin L × Fin (2 * k) → ℝ) :
      contourTrace μ (v a) (F a) (pr a) (ki a) x =
        contourTrace μ (v a) (F a) (pr a) (ki a) (fullCoords (v a) (wordCoords (v a) x)) :=
    contourTrace_congr μ (v a) (F a) (pr a) (ki a) (fun _ hi j =>
        (fullCoords_wordCoords x hi j).symm)
  have ha (a : Fin m) : (∫ z, f a z) =
      (∫ z, g a z) * (traceMoment (v a) (2 * (k : ℝ)) (F a) (pr a) (ki a) t 1 (s a) : ℂ) := by
    obtain ⟨hInt, hNonzero⟩ :=
        integral_contourWord μ (v a) (F a) (pr a) (ki a) (hc a) t (s a) (hA a)
    have hk (x : Fin L × Fin (2 * k) → ℝ) :
        contourKernel μ (momentumForm (v a) t (s a)) x =
          g a (wordCoords (v a) x) * contourKernel μ (absentForm (v a)) x := by
      rw [momentumForm_eq_active_add_absent, contourKernel, map_add, neg_add, Complex.exp_add]
      exact congrArg (fun z => z * contourKernel μ (absentForm (v a)) x) (hg a x)
    have hf (x : Fin L × Fin (2 * k) → ℝ) :
        contourTrace μ (v a) (F a) (pr a) (ki a) x *
            contourKernel μ (momentumForm (v a) t (s a)) x =
          f a (wordCoords (v a) x) * contourKernel μ (absentForm (v a)) x := by
      rw [hk, ht, mul_assoc]
    simp_rw [hf, hk, integral_absent_factor hv] at hInt
    simp_rw [hk, integral_absent_factor hv] at hNonzero
    have hFactor := right_ne_zero_of_mul hNonzero
    rw [mul_right_comm (∫ z, g a z)] at hInt
    exact mul_right_cancel₀ hFactor hInt
  have hScalar (x : Fin L × Fin (2 * k) → ℝ) :
      contourKernel μ (jointForm v t s) x = ∏ a, g a (wordCoords (v a) x) := by
    rw [jointForm_eq_sum_active hv, contourKernel_sum]
    exact Finset.prod_congr rfl fun a _ => hg a x
  have hTrace (x : Fin L × Fin (2 * k) → ℝ) :
      (∏ a, contourTrace μ (v a) (F a) (pr a) (ki a) x) * contourKernel μ (jointForm v t s) x =
        ∏ a, f a (wordCoords (v a) x) := by
    rw [hScalar, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [ht]
  simp_rw [hTrace, hScalar, integral_word_blocks hv, ha, Finset.prod_mul_distrib]

/-- In a positive even dimension, polynomial insertions are the shared contour integral. -/
private theorem shared_ins_even {L K m : ℕ} (E : GaussForm L K) {D}
    (hE : ∀ b, (E.B b).IsSymm) (hD : IsDotTable E D) {v : Fin m → List (Point L)} (hv :
        SharePhotons v)
    (F : Fin m → List (Factor ℝ)) (pr ki : Fin m → Letter ℝ)
    (hc : ∀ a, HasPairedIndices (v a) (F a) (pr a) (ki a)) {k : ℕ} (hk : 0 < k)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) (y : Fin K → ℝ)
    (hQ : E.Q y = jointForm v t s) (hA : ∀ a, (gram (v a) t (s a)).PosDef) :
    insPoly (fun z => (E.gauss (2 * (k : ℝ)) (-1) z : ℂ)) y
        (∏ a, loopTrace D (2 * (k : ℝ)) (v a) (F a) (pr a) (ki a)) =
      ((E.gauss (2 * (k : ℝ)) (-1) y *
        ∏ a, traceMoment (v a) (2 * (k : ℝ)) (F a) (pr a) (ki a) t 1 (s a) : ℝ) : ℂ) := by
  let μ : Fin (2 * k) := ⟨0, by omega⟩
  have hy : (loopBlock (E.Q y)).PosDef := by rw [hQ]; exact shared_loop_posDef hv t s hA
  let r : ℂ := ((Real.sqrt Real.pi) ^ (L * (2 * k)) : ℝ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero _ (Real.sqrt_pos.2 Real.pi_pos).ne')
  let P := ∏ a, loopTrace D (2 * (k : ℝ)) (v a) (F a) (pr a) (ki a)
  have hP (x : Fin L × Fin (2 * k) → ℝ) :
      aeval (fun b => hostLine E μ b x) P = ∏ a, contourTrace μ (v a) (F a) (pr a) (ki a) x := by
    have hd : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
    unfold P
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hd, eval_loopTrace_contour E hD]
  have hScalar := integral_exp_host E hE k μ y hy
  have hIns := integral_host_insPoly E hE k μ y hy P
  simp_rw [exp_eq_contourKernel, hQ, integral_mul_const] at hScalar
  simp_rw [hP, exp_eq_contourKernel, hQ] at hIns
  conv_rhs at hIns =>
    arg 2
    intro x
    rw [← mul_assoc]
  rw [integral_mul_const, integral_shared_trace hv μ F pr ki hc t s hA,
    mul_right_comm (∫ x, contourKernel μ (jointForm v t s) x), hScalar] at hIns
  apply mul_left_cancel₀ hr
  push_cast
  rw [← mul_assoc]
  exact hIns

/-- **Insertions into the Gaussian give Wick's rule for each word separately**, if each photon
belongs
to exactly one word. For one word it is `sum_insPow_loopTrace`. -/
theorem sum_insPow_prod_loopTrace {L K m : ℕ} (E : GaussForm L K)
    (D : Fin (L + 1) → Fin (L + 1) → MvPolynomial (Fin K) ℝ) (hE : ∀ b, (E.B b).IsSymm)
    (hD : IsDotTable E D) (v : Fin m → List (Point L)) (F : Fin m → List (Factor ℝ))
    (pr ki : Fin m → Letter ℝ) (hv : SharePhotons v) (hc : ∀ a,
        HasPairedIndices (v a) (F a) (pr a) (ki a)) (d : ℝ)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) (y : Fin K → ℝ) (hQ : E.Q y =
        jointForm v t s)
    (hA : ∀ a, (gram (v a) t (s a)).PosDef) :
    let P := ∏ a, loopTrace D d (v a) (F a) (pr a) (ki a)
    ∑ α ∈ P.support, (P.coeff α : ℂ) *
        insPow (fun b => α b) (fun y => (E.gauss d (-1) y : ℂ)) y =
      ((E.gauss d (-1) y * ∏ a, traceMoment (v a) d (F a) (pr a) (ki a) t 1 (s a) : ℝ) : ℂ) := by
  have hPos : (loopBlock (E.Q y)).PosDef := by rw [hQ]; exact shared_loop_posDef hv t s hA
  have hy : 0 < eval y E.polyU := by rw [E.eval_polyU]; exact hPos.det_pos
  have hg (x : ℝ) : E.gauss x (-1) y ≠ 0 := by
    rw [GaussForm.gauss]
    exact (mul_pos (Real.rpow_pos_of_pos hPos.det_pos _) (Real.exp_pos _)).ne'
  let P := ∏ a, loopTraceInDim D (v a) (F a) (pr a) (ki a)
  let q := ∏ a, momentInDim (v a) (F a) (pr a) (ki a) t (s a)
  obtain ⟨p, hpt⟩ := exists_dim_insPoly E hE P y hy
  have hP (x : ℝ) : GaussForm.evT x P = ∏ a, loopTrace D x (v a) (F a) (pr a) (ki a) := by
    simp [P, eval_loopTraceInDim]
  have hMoment (x : ℝ) : q.eval x = ∏ a, traceMoment (v a) x (F a) (pr a) (ki a) t 1 (s a) := by
    change Polynomial.evalRingHom x (∏ a, _) = _
    simp only [map_prod, Polynomial.coe_evalRingHom, eval_momentInDim]
  simp only [hP] at hpt
  have hRoot (k : ℕ) : p.eval (2 * ((k + 1 : ℕ) : ℝ)) = q.eval (2 * ((k + 1 : ℕ) : ℝ)) := by
    have he := shared_ins_even E hE hD hv F pr ki hc (Nat.succ_pos k) t s y hQ hA
    rw [← hMoment] at he
    exact mul_left_cancel₀ (hg _) (Complex.ofReal_injective ((hpt _).symm.trans he))
  have hInf : Set.Infinite (Set.range fun k : ℕ => (2 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    apply Set.infinite_range_of_injective
    intro a b hab
    have hab' : ((a + 1 : ℕ) : ℝ) = (b + 1 : ℕ) := by linarith
    exact Nat.succ_inj.mp (Nat.cast_injective hab')
  have hpq : p = q := Polynomial.eq_of_infinite_eval_eq p q (hInf.mono (by
    rintro x ⟨k, rfl⟩
    exact hRoot k))
  simpa [insPoly_apply, hpq, hMoment] using hpt d

/-! ### Gaussian weights -/

/-- The source of a word is zero on an absent photon. -/
private theorem source_of_absent {L : ℕ} {w : List (Point L)} {i : Fin L} (hi : Point.photon i ∉ w)
    (s : Fin (lineCount w) → ℝ) : source w s i = 0 := by
  simp [source, Finset.sum_apply, lineVector_eq_zero_of_absent _ _ hi]

/-- The determinant of a word ignores the identity on the absent photons. -/
private theorem det_gram_eq_block {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) (a : Fin m) :
    (gram (v a) t (s a)).det =
        ((loopBlock (jointForm v t s)).toSquareBlock (photonWord hv) a).det := by
  let present := fun i => photonWord hv i = a
  have hId : (gram (v a) t (s a)).toSquareBlockProp (fun i => ¬ present i) = 1 := by
    ext i j
    have hi : Point.photon i.val ∉ v a := fun h => i.property ((photonWord_eq_iff hv _ _).2 h)
    change gram (v a) t (s a) i.val j.val = (1 : Matrix _ _ ℝ) i j
    rw [gram_of_absent _ _ _ (.inl hi)]
    simp only [Matrix.one_apply, Subtype.ext_iff]
  have hOff (i : Fin L) (hi : ¬ present i) (j : Fin L) (hj : present j) :
      gram (v a) t (s a) i j = 0 := by
    have hij : i ≠ j := by
      intro h
      subst j
      exact hi hj
    rw [gram_of_absent _ _ _ (.inl fun h => hi ((photonWord_eq_iff hv i a).2 h)),
      Matrix.one_apply_ne hij]
  rw [Matrix.twoBlockTriangular_det (gram (v a) t (s a)) present hOff, hId, det_one, mul_one]
  congr 1
  ext i j
  exact (shared_loop_row hv t s ((photonWord_eq_iff hv _ _).1 i.property)).symm

/-- The shared determinant is the product of the word determinants. -/
private theorem shared_loop_det {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) :
    (loopBlock (jointForm v t s)).det = ∏ a, (gram (v a) t (s a)).det := by
  have hTri : (loopBlock (jointForm v t s)).BlockTriangular (photonWord hv) :=
    fun _ _ h => shared_loop_off hv t s (ne_of_gt h)
  rw [hTri.det_fintype]
  exact Finset.prod_congr rfl fun a _ => (det_gram_eq_block hv t s a).symm

/-- Each line contributes its length to the external diagonal entry. -/
private theorem shared_form_last {L m : ℕ} (v : Fin m → List (Point L))
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) :
    jointForm v t s (Fin.last L) (Fin.last L) = ∑ a, ∑ e, s a e := by
  simp [jointForm, Matrix.sum_apply, Matrix.vecMulVec_apply, lineCoefficients, Matrix.single,
    Fin.castSucc_ne_last, eq_comm]

/-- The external column on a given photon equals the source of its word. -/
private theorem shared_form_src {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) {i : Fin L} {a : Fin m}
    (hi : Point.photon i ∈ v a) :
    jointForm v t s i.castSucc (Fin.last L) = source (v a) (s a) i := by
  have he : jointForm v t s i.castSucc (Fin.last L) = ∑ b, source (v b) (s b) i := by
    simp [jointForm, Matrix.sum_apply, Matrix.vecMulVec_apply, lineCoefficients, Matrix.single,
      Fin.castSucc_ne_last, eq_comm, source, Finset.sum_apply]
  rw [he, Finset.sum_eq_single a]
  · intro b _ hb
    exact source_of_absent (fun h => hb (hv.2 _ _ _ h hi)) _
  · simp

/-- The solution of the one-word linear system is zero on every absent photon. -/
private theorem solution_of_absent {L : ℕ} {w : List (Point L)} {i : Fin L} (hi :
    Point.photon i ∉ w)
    (t : Fin L → ℝ) (s : Fin (lineCount w) → ℝ) {u : Fin L → ℝ}
    (hu : gram w t s *ᵥ u = source w s) : u i = 0 := by
  have he : (gram w t s *ᵥ u) i = u i := by
    simp only [mulVec, dotProduct, gram_of_absent w t s (.inl hi), Matrix.one_apply, ite_mul,
      one_mul, zero_mul]
    simp
  rw [hu, source_of_absent hi] at he
  exact he.symm

/-- Solving the shared system and contracting with the source gives the sum of the word exponents.
-/
private theorem shared_source_pair {L m : ℕ} {v : Fin m → List (Point L)} (hv : SharePhotons v)
    (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) (hA : ∀ a, (gram (v a) t (s a)).PosDef) :
    let c := fun i : Fin L => jointForm v t s i.castSucc (Fin.last L)
    c ⬝ᵥ (loopBlock (jointForm v t s))⁻¹ *ᵥ c = ∑ a, exponent (v a) t (s a) := by
  let G := loopBlock (jointForm v t s)
  let c (i : Fin L) := jointForm v t s i.castSucc (Fin.last L)
  let u (a : Fin m) := (gram (v a) t (s a))⁻¹ *ᵥ source (v a) (s a)
  let z (i : Fin L) := u (photonWord hv i) i
  have hu (a : Fin m) : gram (v a) t (s a) *ᵥ u a = source (v a) (s a) := by
    dsimp only [u]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hA a).det_pos.ne'), one_mulVec]
  have hz (a : Fin m) : maskWord (v a) z = u a := by
    funext i
    by_cases h : Point.photon i ∈ v a
    · simp [maskWord, z, h, (photonWord_eq_iff hv i a).2 h]
    · simp [maskWord, h, solution_of_absent h t (s a) (hu a)]
  have hGc : G *ᵥ z = c := by
    funext i
    obtain ⟨a, ha⟩ := hv.1 i
    change (loopBlock (jointForm v t s) *ᵥ z) i = jointForm v t s i.castSucc (Fin.last L)
    rw [shared_mulVec hv t s z ha, hz a, hu a, shared_form_src hv t s ha]
  have hInv : G⁻¹ *ᵥ c = z := by
    rw [← hGc, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (shared_loop_posDef hv t s hA).det_pos.ne'), one_mulVec]
  change c ⬝ᵥ G⁻¹ *ᵥ c = _
  rw [hInv]
  change (∑ i, c i * z i) = ∑ a, ∑ i, source (v a) (s a) i * u a i
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a, ha⟩ := hv.1 i
  rw [Finset.sum_eq_single a]
  · simp [c, shared_form_src hv t s ha, z, (photonWord_eq_iff hv i a).2 ha]
  · intro b _ hb
    rw [source_of_absent (fun h => hb (hv.2 _ _ _ h ha)), zero_mul]
  · simp

/-- **The Gaussian of the host is the product of the weights of the words.** -/
theorem gauss_eq_prod_gaussianWeight {L K m : ℕ} (E : GaussForm L K) (v : Fin m → List (Point L))
    (hv : SharePhotons v) (d : ℝ) (t : Fin L → ℝ) (s : ∀ a, Fin (lineCount (v a)) → ℝ) (y : Fin K →
        ℝ)
    (hQ : E.Q y = jointForm v t s) (hMass : ∑ b, y b * E.m b = ∑ a, ∑ e, s a e)
    (hA : ∀ a, (gram (v a) t (s a)).PosDef) :
    E.gauss d (-1) y = ∏ a, gaussianWeight (v a) d t 1 (s a) := by
  have hSchur : schur (jointForm v t s) = (∑ a, ∑ e, s a e) - ∑ a, exponent (v a) t (s a) := by
    unfold schur
    rw [shared_form_last, shared_source_pair hv t s hA]
  rw [GaussForm.gauss, hQ, hMass, shared_loop_det hv, hSchur]
  simp only [gaussianWeight, one_pow, sub_self, mul_zero, one_mul, zero_add,
      Finset.prod_mul_distrib]
  rw [Real.finsetProd_rpow Finset.univ _ (fun a _ => (hA a).det_pos.le), ← Real.exp_sum,
    Finset.sum_neg_distrib]
  congr 2
  ring

end

end QED.FourLoop.GroupV.Word

end
