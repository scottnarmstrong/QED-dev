/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.JointWords
public import QED.FourLoop.GroupV.HostWord
public import QED.FourLoop.GroupV.ReadingFactors

/-!
# Several words on one host

If the words share the photons and their lines are the electron lines of a host (`LiveTogether`),
the integral of the host at fixed photon parameters, with the product of the readings of the words
as numerator, is the product of the readings (`LiveTogether.projected_prod_readingPoly`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal
open QED.DimReg.F3cJet (insPow)
open QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical
open QED.DimReg.ThreeLoop

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- **The words `v a` live together on the host `h`.** For one word it is
`LivesOn`. -/
structure LiveTogether (h : Host) {m : ℕ} (v : Fin m → List (Point h.L)) (c : ∀ a,
    Fin (lineCount (v a)) → Fin h.q) : Prop where
  share : SharePhotons v
  both : ∀ a i, (v a).count (.photon i) = 0 ∨ (v a).count (.photon i) = 2
  covered : ∀ a, ∀ e < lineCount (v a), (photonsOver (v a) e).Nonempty
  onto : ∀ j, ∃ a e, c a e = j
  line : ∀ a e, h.u (h.keep (Fin.natAdd h.L (c a e))) = lineCoefficients (v a) e
  power : ∀ j, h.ν (h.H (h.keep (Fin.natAdd h.L j))) = ∑ a, ((Finset.univ.filter fun e => c a e =
      j).card : ℤ)
  photon : ∀ i : Fin h.L, h.ν (h.H (h.keep (Fin.castAdd h.q i))) = 1

/-- The fibre count over all lines is the sum of the counts in the words. -/
private theorem fibreSize_sigma {ι : Type*} {κ : ι → Type*} [Fintype ι] [∀ a, Fintype (κ a)]
    {q : ℕ} (c : (a : ι) → κ a → Fin q) (j : Fin q) :
    fibreSize (Sigma.uncurry c) j = ∑ a, (Finset.univ.filter fun e => c a e = j).card := by
  simp_rw [fibreSize, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_sigma]
  rfl

/-- Enumerating an index type preserves fibre counts. -/
private theorem fibreSize_comp {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℕ}
    (c : ι → Fin q) (e : κ ≃ ι) (j : Fin q) :
    fibreSize (c ∘ e) j = fibreSize c j := by
  simp only [fibreSize, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact e.sum_comp (fun a => if c a = j then (1 : ℕ) else 0)

/-- The length-collapse formula applies after any enumeration of the lines. -/
private theorem integral_collapseLengths {ι : Type*} [Fintype ι] {q : ℕ}
    (c : ι → Fin q) (hc : Function.Surjective c) (f : (Fin q → ℝ) → ℂ) (hf : Measurable f) :
    (∫ s in orth ι, f (collapseLengths c s)) =
      ∫ u in orth (Fin q), lengthFactor c u * f u := by
  let e := (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hpt : MeasurePreserving E (Measure.pi fun _ : Fin (Fintype.card ι) => positiveVolume)
      (Measure.pi fun _ : ι => positiveVolume) :=
    measurePreserving_piCongrLeft (fun _ : ι => positiveVolume) e
  calc
    _ = ∫ s in orth (Fin (Fintype.card ι)), f (collapseLengths (c ∘ e) s) := by
      rw [restrict_orth, restrict_orth, ← hpt.integral_comp']
      congr 1
      funext s
      congr 1
      funext j
      simp only [collapseLengths, Finset.sum_filter, Function.comp_apply, E,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      simpa using (e.sum_comp (fun a => if c a = j then s (e.symm a) else 0)).symm
    _ = ∫ u in orth (Fin q), lengthFactor (c ∘ e) u * f u :=
      integral_grouped_lengths (hc.comp e.surjective) hf
    _ = _ := by simp only [lengthFactor, fibreSize_comp]

/-- The integral of a product in separate groups of positive lengths factors by group. -/
private theorem integral_sigma {ι : Type*} {κ : ι → Type*} [Fintype ι] [∀ a, Fintype (κ a)]
    (f : (a : ι) → (κ a → ℝ) → ℝ) :
    (∫ s in orth (Sigma κ), ∏ a, f a (fun e => s ⟨a, e⟩)) =
      ∏ a, ∫ s in orth (κ a), f a s := by
  simp_rw [restrict_orth]
  calc
    _ = ∫ s : (a : ι) → κ a → ℝ, (∏ a, f a (s a))
        ∂(Measure.pi fun a => Measure.pi fun _ : κ a => positiveVolume) :=
      (measurePreserving_lengthCurry (κ := κ)).integral_comp' _
    _ = _ := integral_fintype_prod_eq_prod f

/-- At the grouped lengths, the host form is the combined form of the words. -/
private theorem hostPoint_form {h : Host} {m : ℕ} {v : Fin m → List (Point h.L)}
    {c : (a : Fin m) → Fin (lineCount (v a)) → Fin h.q} (hv : LiveTogether h v c)
    (t : Fin h.L → ℝ) (s : (Σ a : Fin m, Fin (lineCount (v a))) → ℝ) :
    h.E.Q (hostPoint h t (collapseLengths (Sigma.uncurry c) s)) =
      jointForm v t (fun a e => s ⟨a, e⟩) := by
  rw [hostPoint, GaussForm.Q_extend, Fin.sum_univ_add, jointForm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.append_left, Host.active, Function.Embedding.trans_apply, h.line, h.photon,
      vecMulVec_single_one]
  · simp only [Fin.append_right, Host.active, Function.Embedding.trans_apply, h.line]
    rw [sum_collapseLengths, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by
      simpa only [Sigma.uncurry] using
        congrArg (fun u => s ⟨a, e⟩ • Matrix.vecMulVec u u) (hv.line a e)

/-- Only the electron lines contribute to the mass in the exponent. -/
private theorem hostPoint_mass {h : Host} {m : ℕ} {v : Fin m → List (Point h.L)}
    (c : (a : Fin m) → Fin (lineCount (v a)) → Fin h.q) (t : Fin h.L → ℝ)
    (s : (Σ a : Fin m, Fin (lineCount (v a))) → ℝ) :
    ∑ b, hostPoint h t (collapseLengths (Sigma.uncurry c) s) b * h.E.m b =
      ∑ a, ∑ e : Fin (lineCount (v a)), s ⟨a, e⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map h.active)) (fun b _ hb => by
    rw [hostPoint, mellinZeroExtend_off _ _ (by simpa using hb), zero_mul]), Finset.sum_map]
  simp only [hostPoint, mellinZeroExtend_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Host.active, Function.Embedding.trans_apply,
    h.mass, h.photon, h.electron,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm, zero_pow (by decide : 2 ≠ 0),
    one_pow, mul_one, mul_zero, Finset.sum_const_zero, zero_add]
  rw [← Fintype.sum_sigma]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) s

/-- The loop block restricts each line vector to its photon coordinates. -/
private theorem loopBlock_formQs {n m : ℕ} (v : Fin m → List (Point n)) (t : Fin n → ℝ)
    (s : (a : Fin m) → Fin (lineCount (v a)) → ℝ) :
    loopBlock (jointForm v t s) = Matrix.diagonal t +
      ∑ a, ∑ e : Fin (lineCount (v a)),
          s a e • Matrix.vecMulVec (lineVector (v a) e) (lineVector (v a) e) := by
  ext i j
  simp only [loopBlock, Matrix.submatrix_apply, jointForm, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, lineCoefficients, Fin.snoc_castSucc]
  congr 1
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki
    simp [hki]
  · simp

/-- Positive photon times and line lengths give a positive definite combined loop block. -/
private theorem formQs_posDef {n m : ℕ} (v : Fin m → List (Point n)) {t : Fin n → ℝ}
    {s : (a : Fin m) → Fin (lineCount (v a)) → ℝ} (ht : t ∈ orth (Fin n))
    (hs : ∀ a e, 0 < s a e) : (loopBlock (jointForm v t s)).PosDef := by
  rw [loopBlock_formQs]
  refine (Matrix.PosDef.diagonal (mem_orth.mp ht)).add_posSemidef ?_
  refine Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_sum _ fun e _ => ?_
  have hpt : (Matrix.vecMulVec (lineVector (v a) e) (lineVector (v a) e)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (lineVector (v a) e)
  exact hpt.smul (hs a e).le

/-- Each kept electron line is the image of a word and a line in that word. -/
private theorem livesAll_surjective {h : Host} {m : ℕ} {v : Fin m → List (Point h.L)}
    {c : (a : Fin m) → Fin (lineCount (v a)) → Fin h.q} (hv : LiveTogether h v c) :
    Function.Surjective (Sigma.uncurry c) := by
  intro j
  obtain ⟨a, e, he⟩ := hv.onto j
  exact ⟨⟨a, e⟩, he⟩

/-- Positive grouped lengths put the host point in the smooth Gaussian domain. -/
private theorem hostPoint_mem_dom {h : Host} {m : ℕ} {v : Fin m → List (Point h.L)}
    {c : (a : Fin m) → Fin (lineCount (v a)) → Fin h.q} (hv : LiveTogether h v c)
    {t : Fin h.L → ℝ} {u : Fin h.q → ℝ} (ht : t ∈ orth (Fin h.L)) (hu : u ∈ orth (Fin h.q)) :
    hostPoint h t u ∈ h.E.dom := by
  obtain ⟨s, hs, rfl⟩ := collapseLengths_exists (livesAll_surjective hv) hu
  change 0 < (loopBlock (h.E.Q (hostPoint h t (collapseLengths (Sigma.uncurry c) s)))).det
  rw [hostPoint_form hv]
  exact (formQs_posDef v ht (fun a e => mem_orth.mp hs ⟨a, e⟩)).det_pos

/-- The host density has the same gamma factors as collapsing the word lengths. -/
private theorem fibre_eq_density_mul {h : Host} {m : ℕ} {v : Fin m → List (Point h.L)}
    {c : (a : Fin m) → Fin (lineCount (v a)) → Fin h.q} (hv : LiveTogether h v c)
    (d : ℝ) (α : Fin h.K →₀ ℕ) {t : Fin h.L → ℝ} {u : Fin h.q → ℝ}
    (ht : t ∈ orth (Fin h.L)) (hu : u ∈ orth (Fin h.q)) :
    h.fibre d α t u = lengthFactor (Sigma.uncurry c) u * inserted h d α (hostPoint h t u) := by
  have hpower (j : Fin h.q) :
      h.ν (h.H (h.keep (Fin.natAdd h.L j))) = (fibreSize (Sigma.uncurry c) j : ℤ) := by
    rw [hv.power, fibreSize_sigma, Nat.cast_sum]
  rw [Host.fibre, GaussForm.dens, inserted, Set.indicator_of_mem (hostPoint_mem_dom hv ht hu),
      hostPoint]
  congr 1
  simp only [Host.label, ← Int.cast_natCast (R := ℂ), ← Int.cast_add, Int.sub_add_cancel,
    lengthFactor]
  rw [Fin.prod_univ_add]
  simp only [Host.active, Function.Embedding.trans_apply, Fin.append_left, Fin.append_right,
    hv.photon, sub_self, zpow_zero, Int.cast_one, Complex.Gamma_one, inv_one, mul_one,
    Finset.prod_const_one, one_mul, hpower, Int.cast_natCast]
  exact Finset.prod_congr rfl fun j _ => gammaFactor _ (fibreSize_pos (livesAll_surjective hv) j) _

/-- The sum of inserted terms evaluated at the host point. -/
private def projectedIntegrand (h : Host) (d : ℝ) (t : Fin h.L → ℝ)
    (P : MvPolynomial (Fin h.K) ℝ) (u : Fin h.q → ℝ) : ℂ :=
  ∑ α ∈ P.support, (P.coeff α : ℂ) * inserted h d α (hostPoint h t u)

/-- Each term in the projected integrand is measurable. -/
private theorem measurable_projectedIntegrand (h : Host) (d : ℝ) (t : Fin h.L → ℝ)
    (P : MvPolynomial (Fin h.K) ℝ) : Measurable (projectedIntegrand h d t P) :=
  Finset.measurable_sum _ fun α _ =>
    measurable_const.mul ((measurable_inserted h d α).comp (measurable_hostPoint h t))

/-- The host integrability hypothesis permits summing the insertions under the integral. -/
private theorem projected_eq_integral_lengths {h : Host} {m : ℕ} {v : Fin m → List (Point h.L)}
    {c : (a : Fin m) → Fin (lineCount (v a)) → Fin h.q} (hv : LiveTogether h v c)
    {d : ℝ} (hd : d ∈ dimBand) {t : Fin h.L → ℝ} (ht : t ∈ orth (Fin h.L))
    (P : MvPolynomial (Fin h.K) ℝ) :
    h.projected d P t = ∫ u in orth (Fin h.q), lengthFactor (Sigma.uncurry c) u *
      projectedIntegrand h d t P u := by
  simp only [Host.projected, ← integral_const_mul]
  rw [← integral_finsetSum]
  · apply setIntegral_congr_fun
    · exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi
    · intro u hu
      simp only [projectedIntegrand, Finset.mul_sum, fibre_eq_density_mul hv d _ ht hu]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · intro α _
    exact (h.integrableOn_fibre hd α ht).const_mul _

/-- Wick insertion and Gaussian factorization identify the integrand at the individual lengths. -/
private theorem projectedIntegrand_collapseLengths
    {h : Host} {m : ℕ} {v : Fin m → List (Point h.L)}
    {c : (a : Fin m) → Fin (lineCount (v a)) → Fin h.q} (hv : LiveTogether h v c)
    {D : Fin (h.L + 1) → Fin (h.L + 1) → MvPolynomial (Fin h.K) ℝ} (hD : IsDotTable h.E D)
    (F : Fin m → List (Factor ℝ)) (pr ki : Fin m → Letter ℝ)
    (hclosed : ∀ a, HasPairedIndices (v a) (F a) (pr a) (ki a))
    (d : ℝ) {t : Fin h.L → ℝ} (ht : t ∈ orth (Fin h.L))
    (s : (Σ a : Fin m, Fin (lineCount (v a))) → ℝ) (hs : s ∈ orth (Σ a : Fin m,
        Fin (lineCount (v a)))) :
    projectedIntegrand h d t (∏ a, loopTrace D d (v a) (F a) (pr a) (ki a))
        (collapseLengths (Sigma.uncurry c) s) =
      ((∏ a, gaussianWeight (v a) d t 1 (fun e => s ⟨a, e⟩) *
        traceMoment (v a) d (F a) (pr a) (ki a) t 1 (fun e => s ⟨a, e⟩) : ℝ) : ℂ) := by
  have hpos (a : Fin m) : (gram (v a) t (fun e => s ⟨a, e⟩)).PosDef :=
    gram_posDef (v a) ht fun e => (mem_orth.mp hs ⟨a, e⟩).le
  have hQ := hostPoint_form hv t s
  have hdom : hostPoint h t (collapseLengths (Sigma.uncurry c) s) ∈ h.E.dom := by
    change 0 < (loopBlock (h.E.Q (hostPoint h t (collapseLengths (Sigma.uncurry c) s)))).det
    rw [hQ]
    exact (formQs_posDef v ht (fun a e => mem_orth.mp hs ⟨a, e⟩)).det_pos
  have hi := sum_insPow_prod_loopTrace h.E D h.sym hD v F pr ki hv.share hclosed d t (fun a e =>
      s ⟨a, e⟩) _ hQ hpos
  have hw := gauss_eq_prod_gaussianWeight h.E v hv.share d t (fun a e => s ⟨a, e⟩) _ hQ
    (hostPoint_mass c t s) hpos
  simpa only [projectedIntegrand, inserted, Set.indicator_of_mem hdom, hw,
    Finset.prod_mul_distrib] using hi

/-- **Several words on one host**: with the product of their traces as numerator, the integral of
the
host at fixed photon parameters is the product of the integrals of the words, up to the signs of the
lines. -/
theorem LiveTogether.projected_prod_loopTrace {h : Host} {m : ℕ} {v : Fin m → List (Point h.L)}
    {c : ∀ a, Fin (lineCount (v a)) → Fin h.q} (hv : LiveTogether h v c)
    {D : Fin (h.L + 1) → Fin (h.L + 1) → MvPolynomial (Fin h.K) ℝ} (hD : IsDotTable h.E D)
    (F : Fin m → List (Factor ℝ)) (pr ki : Fin m → Letter ℝ)
    (hclosed : ∀ a, HasPairedIndices (v a) (F a) (pr a) (ki a)) {d : ℝ} (hd : d ∈ dimBand) {t :
        Fin h.L → ℝ}
    (ht : t ∈ orth (Fin h.L)) :
    h.projected d (∏ a, loopTrace D d (v a) (F a) (pr a) (ki a)) t =
      ((∏ a, (-1) ^ lineCount (v a) * wordIntegral (v a) d t 1 (F a) (pr a) (ki a) : ℝ) : ℂ) := by
  let P := ∏ a, loopTrace D d (v a) (F a) (pr a) (ki a)
  let f := projectedIntegrand h d t P
  let g (a : Fin m) (s : Fin (lineCount (v a)) → ℝ) :=
    gaussianWeight (v a) d t 1 s * traceMoment (v a) d (F a) (pr a) (ki a) t 1 s
  let ι := Σ a : Fin m, Fin (lineCount (v a))
  calc
    h.projected d P t = ∫ u in orth (Fin h.q), lengthFactor (Sigma.uncurry c) u * f u :=
      projected_eq_integral_lengths hv hd ht P
    _ = ∫ s in orth ι, f (collapseLengths (Sigma.uncurry c) s) :=
      (integral_collapseLengths _ (livesAll_surjective hv) f
        (measurable_projectedIntegrand h d t P)).symm
    _ = ∫ s in orth ι, ((∏ a, g a (fun e => s ⟨a, e⟩) : ℝ) : ℂ) :=
      setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)
        (projectedIntegrand_collapseLengths hv hD F pr ki hclosed d ht)
    _ = ((∏ a, ∫ s in orth (Fin (lineCount (v a))), g a s : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, integral_sigma g]
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro a _
      rw [wordIntegral, ← mul_assoc, ← mul_pow]
      simp [g]

/-- The frames of a reading as a type. -/
private abbrev ReadingFrame (k : ReadingKind) := ↥(readingFrames k).toFinset

/-- Reading the coordinate vectors gives the coefficient of each frame. -/
private def frameWeights (d : ℝ) (k : ReadingKind) : ReadingFrame k → ℝ :=
  applyReading d (fun F pr ki i => if i.val = (F, pr, ki) then 1 else 0) k

/-- The linear map evaluating the coordinates of a reading recovers its value at the frames. -/
private theorem applyReading_eq_sum {X : Type} [AddCommGroup X] [Module ℝ X]
    (d : ℝ) (k : ReadingKind) (f : List (Factor ℝ) → Letter ℝ → Letter ℝ → X) :
    applyReading d f k = ∑ i : ReadingFrame k, frameWeights d k i • f i.val.1 i.val.2.1 i.val.2.2 :=
        by
  let L : (ReadingFrame k → ℝ) →ₗ[ℝ] X :=
    { toFun := fun w => ∑ i : ReadingFrame k, w i • f i.val.1 i.val.2.1 i.val.2.2
      map_add' := by
        intro w z
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r w
        simp [Finset.smul_sum, smul_smul] }
  have heval (x) (hx : x ∈ readingFrames k) :
      L (fun i => if i.val = (x.1, x.2.1, x.2.2) then 1 else 0) = f x.1 x.2.1 x.2.2 := by
    rcases x with ⟨F, pr, ki⟩
    let j : ReadingFrame k := ⟨(F, pr, ki), List.mem_toFinset.mpr hx⟩
    change (∑ i : ReadingFrame k, (if i.val = (F, pr, ki) then (1 : ℝ) else 0) •
      f i.val.1 i.val.2.1 i.val.2.2) = f F pr ki
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hij
      have hi : i.val ≠ (F, pr, ki) := fun h => hij (Subtype.ext h)
      simp [hi]
    · simp
  exact (map_applyReading L d k _ f heval).symm

/-- A product of readings is a sum over choices of one frame for each factor. -/
private theorem prod_applyReading_eq_sum {R : Type} [CommRing R] [Algebra ℝ R]
    {m : ℕ} (d : ℝ) (k : Fin m → ReadingKind)
    (f : Fin m → List (Factor ℝ) → Letter ℝ → Letter ℝ → R) :
    (∏ a, applyReading d (f a) (k a)) =
      ∑ b : (a : Fin m) → ReadingFrame (k a),
        (∏ a, frameWeights d (k a) (b a)) •
          (∏ a, f a (b a).val.1 (b a).val.2.1 (b a).val.2.2) := by
  simp_rw [applyReading_eq_sum, Fintype.prod_sum, Algebra.smul_def, Finset.prod_mul_distrib,
      map_prod]

/-- The projection is a real-linear map. -/
private def projectedLinear (h : Host) (d : ℝ) (t : Fin h.L → ℝ) :
    MvPolynomial (Fin h.K) ℝ →ₗ[ℝ] ℂ where
  toFun P := h.projected d P t
  map_add' := projected_add h d t
  map_smul' r P := by
    simpa only [MvPolynomial.smul_eq_C_mul, RingHom.id_apply, Complex.real_smul] using
      projected_C_mul h d t r P

/-- **The readings of several words on one host.** -/
theorem LiveTogether.projected_prod_readingPoly {h : Host} {m : ℕ} {v : Fin m → List (Point h.L)}
    {c : ∀ a, Fin (lineCount (v a)) → Fin h.q} (hv : LiveTogether h v c)
    {D : Fin (h.L + 1) → Fin (h.L + 1) → MvPolynomial (Fin h.K) ℝ} (hD : IsDotTable h.E D)
    (k : Fin m → ReadingKind) (hfair : ∀ a, IsReadable (k a) (v a)) {d : ℝ} (hd : d ∈ dimBand) {t :
        Fin h.L → ℝ}
    (ht : t ∈ orth (Fin h.L)) :
    h.projected d (∏ a, readingPoly D (v a) (k a) d) t =
      ((∏ a, (-1) ^ lineCount (v a) * readingValue (v a) (k a) d t : ℝ) : ℂ) := by
  let ρ := projectedLinear h d t
  let value (a : Fin m) (F : List (Factor ℝ)) (pr ki : Letter ℝ) : ℝ :=
    (-1) ^ lineCount (v a) * wordIntegral (v a) d t 1 F pr ki
  have hlook (a : Fin m) : applyReading d (value a) (k a) = (-1) ^ lineCount (v a) *
      readingValue (v a) (k a) d t := by
    simpa only [LinearMap.lsmul_apply, smul_eq_mul, readingValue] using
      (map_applyReading (LinearMap.lsmul ℝ ℝ ((-1) ^ lineCount (v a))) d (k a) (wordIntegral (v a) d
          t 1) (value a)
        (fun _ _ => by simp [value, smul_eq_mul])).symm
  change ρ (∏ a, applyReading d (loopTrace D d (v a)) (k a)) =
    ((∏ a, (-1) ^ lineCount (v a) * readingValue (v a) (k a) d t : ℝ) : ℂ)
  simp_rw [← hlook, prod_applyReading_eq_sum, map_sum, map_smul, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hb (a : Fin m) : HasPairedIndices (v a) (b a).val.1 (b a).val.2.1 (b a).val.2.2 :=
    (hasPairedIndices_of_mem_readingFrames (k a) (v a) (hfair a) (b a).val (List.mem_toFinset.mp (b
        a).property)).1
  have hterm :=
    hv.projected_prod_loopTrace hD (fun a => (b a).val.1) (fun a => (b a).val.2.1)
      (fun a => (b a).val.2.2) hb hd ht
  change _ • h.projected d (∏ a, loopTrace D d (v a) (b a).val.1 (b a).val.2.1 (b a).val.2.2) t = _
  rw [hterm]
  simp only [value, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]

end

end QED.FourLoop.GroupV.Word

end
