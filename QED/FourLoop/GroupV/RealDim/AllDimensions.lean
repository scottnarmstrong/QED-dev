/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RealDim.Faces
public import QED.FourLoop.GroupV.RealDim.NewtonLimit
public import QED.FourLoop.ProperTime.KernelIntegral
import QED.FourLoop.GroupV.RealDim.PowerQuotient
import QED.FourLoop.ProperTime.Jets

/-!
# Limits at the faces in the even dimensions give limits in every real dimension

In the dimensions `4, 6, 8, ...` the integrals of the words are integrals over momenta with ordinary
matrices. `vanishesAtFaces_of_even`: if the renormalized moment vanishes at the hard or soft faces
in these dimensions, it does so in every real dimension from `4` on.

In a chart the scale of the face is one ratio, and the limit says that the derivatives in this ratio
vanish at the face. Each derivative is a finite sum of integrals of monomials. The dimension enters
a monomial only by a power of the ratio of the product of the photon parameters to the determinant,
which is between zero and one, and the monomials have an integrable bound for all dimensions. So the
limit for real exponents follows from the one for integer exponents.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop.ProperTime QED.DimReg.DilVal
open MeasureTheory Set Filter Topology Layout
open scoped Classical

namespace QED.FourLoop.GroupV.RealDim

noncomputable section

section Kernels

variable {L : Layout} {C : Chart}

/-! ### The dependence of a monomial on the dimension -/

/-- The product of the photon parameters divided by the determinant of the Gaussian form. The
dimension enters a monomial only by a power of this number, which is between zero and one. -/
private def dimensionRatio (L : Layout) (C : Chart) (r : Times) (z : L.GapVars) : ℝ :=
  (∏ i, C.times r i) / (L.gram (C.times r) (L.gapTimes (C.times r) z)).det

/-- The product of the photon parameters is positive and at most the determinant. -/
private theorem prod_times_bounds {r : Times} (hr : r ∈ positiveCube) (z : L.GapVars) :
    0 < ∏ i, C.times r i ∧
      ∏ i, C.times r i ≤ (L.gram (C.times r) (L.gapTimes (C.times r) z)).det := by
  have ht : C.times r ∈ orth Photon := mem_orth.mpr (times_pos C hr)
  exact ⟨Finset.prod_pos fun i _ => mem_orth.mp ht i,
      prod_le_det_gram L ht (gapTimes_mem_orth L ht z)⟩

/-- The ratio is between zero and one. -/
private theorem dimensionRatio_mem_Icc {r : Times} (hr : r ∈ positiveCube) (z : L.GapVars) :
    dimensionRatio L C r z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := prod_times_bounds (C := C) hr z
  exact ⟨(div_pos h0 (h0.trans_le h1)).le, (div_le_one (h0.trans_le h1)).mpr h1⟩

/-- The ratio is a measurable function of the variables of the gaps. -/
private theorem measurable_dimensionRatio (r : Times) : Measurable (dimensionRatio L C r) := by
  have h : Continuous fun z : L.GapVars => (L.gram (C.times r) (L.gapTimes (C.times r) z)).det :=
    ((continuous_gram_gapTimes L).comp (continuous_const.prodMk continuous_id)).matrix_det
  exact measurable_const.div h.measurable

/-- **The change of a monomial with the dimension** is a power of the ratio. -/
private theorem monomial_eq_rpow_mul (a : L.Cell) (d : ℝ) {r : Times} (hr : r ∈ positiveCube)
    (z : L.GapVars) :
    L.monomial a C d z r = dimensionRatio L C r z ^ ((d - 4) / 2) * L.monomial a C 4 z r := by
  obtain ⟨h0, h1⟩ := prod_times_bounds (C := C) hr z
  let q := (L.gram (C.times r) (L.gapTimes (C.times r) z)).det / ∏ i, C.times r i
  have hq : 0 < q := div_pos (h0.trans_le h1) h0
  have hpow : dimensionRatio L C r z ^ ((d - 4) / 2) * q ^ (-(4 : ℝ) / 2) = q ^ (-d / 2) := by
    rw [show dimensionRatio L C r z = q⁻¹ from (inv_div _ _).symm, ← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_add hq]
    congr 1
    ring
  unfold Layout.monomial
  dsimp only
  rw [← hpow]
  dsimp only [q]
  ac_rfl

/-- A monomial is continuous in the variables of the gaps. -/
private theorem continuous_monomial (a : L.Cell) (d : ℝ) {r : Times} (hr : r ∈ positiveCube) :
    Continuous fun z => L.monomial a C d z r := by
  have h : Continuous fun z => extendedMonomial a C d (z, r) :=
    continuousOn_univ.mp ((contDiffOn_extendedMonomial a C d).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun z _ => chartDet_pos C hr.1 z)
  simpa only [extendedMonomial_eq a C d hr] using h

/-! ### The derivatives in one ratio -/

/-- A list that repeats one ratio has all powers in this ratio. -/
private theorem prod_replicate_count {R : Type*} [CommMonoid R] (q : Photon → R) (i : Photon)
    (k : ℕ) : (∏ j, q j ^ (List.replicate k i).count j) = q i ^ k := by
  rw [Finset.prod_eq_single i _ (by simp)]
  · simp
  · intro j _ hj
    simp [List.count_replicate, Ne.symm hj]

/-- The derivatives in one ratio up to its order are allowed. -/
private theorem isAllowed_replicate {i : Photon} {k : ℕ} (hk : k ≤ C.maxOrder i) :
    C.IsAllowed (List.replicate k i) := by
  intro j
  by_cases hj : j = i
  · simpa [hj] using hk
  · simp [List.count_replicate, Ne.symm hj]

/-- On the open cube the functions `U l` are the iterated partial derivatives. -/
private theorem eq_iteratedPartial {U : List Photon → Times → ℂ} {M : ℝ} (hU : C.HasJets U M)
    {f : Times → ℂ} (h : EqOn (U []) f positiveCube) {l : List Photon} (hl : C.IsAllowed l) :
    EqOn (U l) (iteratedPartial l f) openCube := by
  induction l with
  | nil => exact h.mono fun _ => openCube_inside
  | cons i l ih =>
    have hl' : C.IsAllowed l := fun j => List.count_le_count_cons.trans (hl j)
    intro r hr
    have hri : r i ∈ Ioo (0 : ℝ) 1 := hr i (mem_univ i)
    have hd := (((hU l hl').2 r (openCube_inside hr).1).2 i hl).hasDerivAt
      (Icc_mem_nhds hri.1 hri.2)
    have hc : Continuous (Function.update r i) := continuous_const.update i continuous_id
    have hev : ∀ᶠ x in 𝓝 (r i), Function.update r i x ∈ openCube :=
      hc.continuousAt (isOpen_openCube.mem_nhds (by simpa only [Function.update_eq_self] using hr))
    exact (hd.congr_of_eventuallyEq (hev.mono fun _ hx => (ih hl' hx).symm)).deriv.symm

/-- **The derivatives are determined by the function**, up to the closed cube. -/
private theorem eqOn_cube_of_hasJets {U U' : List Photon → Times → ℂ} {M M' : ℝ}
    (hU : C.HasJets U M) (hU' : C.HasJets U' M') (h : EqOn (U []) (U' []) positiveCube)
    {l : List Photon} (hl : C.IsAllowed l) : EqOn (U l) (U' l) cube := by
  have ho : EqOn (U l) (U' l) openCube := fun r hr =>
    (eq_iteratedPartial hU h hl hr).trans (eq_iteratedPartial hU' (eqOn_refl _ _) hl hr).symm
  exact ho.of_subset_closure (hU l hl).1 (hU' l hl).1 (fun _ hr => (openCube_inside hr).1)
    closure_openCube.ge

/-- **The derivatives of a cleared kernel in one ratio** are finite sums of monomials divided by the
power of the ratio. The coefficients are polynomials in the dimension. The formula holds also where
other ratios are equal to one. -/
private theorem exists_replicate_eq_sum (w : L.WickTerm) {i : Photon} {k : ℕ}
    (hk : k ≤ C.maxOrder i) :
    ∃ n : ℕ, ∃ a : Fin n → L.Cell, ∃ b : Fin n → Polynomial ℝ,
      (∀ m j, ((List.replicate k i).count j : ℤ) ≤ L.degree (a m) C j) ∧
      ∀ (d : ℝ) (z : L.GapVars) (U : List Photon → Times → ℂ) (M : ℝ), C.HasJets U M →
        EqOn (U []) (C.cleared d fun t => L.kernel w d t z) positiveCube → ∀ r ∈ positiveCube,
          U (List.replicate k i) r =
            ∑ m, (((b m).eval d * (L.monomial (a m) C d z r / r i ^ k) : ℝ) : ℂ) := by
  have hl := isAllowed_replicate hk
  obtain ⟨n, a, b, ha, he⟩ := L.iteratedPartial_cleared_kernel w C (List.replicate k i)
  refine ⟨n, a, b, ha, fun d z U M hU h r hr => ?_⟩
  let f (r : Times) : ℂ := (r i : ℂ) ^ k * U (List.replicate k i) r
  let g (r : Times) : ℂ := ∑ m, (((b m).eval d * extendedMonomial (a m) C d (z, r) : ℝ) : ℂ)
  have hopen : EqOn f g openCube := by
    intro r hr
    have hr' := openCube_inside hr
    have h1 := he d z r hr' fun j => (hr j (mem_univ j)).2
    rw [prod_replicate_count, ← eq_iteratedPartial hU h hl hr] at h1
    simpa only [f, g, extendedMonomial_eq _ C d hr' z] using h1
  have hf : ContinuousOn f cube :=
    (Continuous.continuousOn (by fun_prop)).mul (hU _ hl).1
  have hg : ContinuousOn g cube := by
    refine continuousOn_finsetSum _ fun m _ => Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul ((contDiffOn_extendedMonomial (a m) C d).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun r hr => chartDet_pos C hr z))
  have hfg : f r = g r := hopen.of_subset_closure hf hg (fun _ hr => (openCube_inside hr).1)
    closure_openCube.ge hr.1
  have hne : (r i : ℂ) ^ k ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mem_orth.mp hr.2 i).ne')
  apply mul_left_cancel₀ hne
  refine hfg.trans ?_
  simp only [g, extendedMonomial_eq _ C d hr z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  field_simp

/-- Divided by the power of the ratio, the monomials keep an integrable bound. -/
private theorem abs_monomial_div_pow_le (a : L.Cell) {i : Photon} {k : ℕ} (hk : k ≤ C.maxOrder i)
    (ha : ∀ j, ((List.replicate k i).count j : ℤ) ≤ L.degree a C j) :
    ∃ M > 0, ∀ d : ℝ, 4 ≤ d → ∀ z, ∀ r ∈ positiveCube,
      |L.monomial a C d z r / r i ^ k| ≤ M * gapTail z := by
  obtain ⟨M, hM, hmono⟩ := L.abs_monomial_le a
  refine ⟨M, hM, fun d hd z r hr => ?_⟩
  have hp := pow_pos (mem_orth.mp hr.2 i) k
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, ← prod_replicate_count r i k]
  exact hmono C _ (isAllowed_replicate hk) ha d hd z r hr

end Kernels

/-! ### Sums of kernel integrals -/

section Sums

variable {n : ℕ} {L : Fin n → Layout} {w : (j : Fin n) → (L j).WickTerm} {A : Fin n → Polynomial ℝ}
  {G : ℝ → Times → ℂ} {C : Chart}

/-- **A sum of kernel integrals has derivatives in each chart**, in every dimension from `4` on.
They are the sums of the integrals of the derivatives of the kernels. -/
private theorem exists_jets (hG : ∀ d, 4 ≤ d → ∀ t ∈ orth Photon,
      G d t = ∑ j, (((A j).eval d : ℝ) : ℂ) * ∫ z, (L j).kernel (w j) d t z)
    (C : Chart) {d : ℝ} (hd : 4 ≤ d) :
    ∃ (U : (j : Fin n) → (L j).GapVars → List Photon → Times → ℂ) (B : Fin n → ℝ) (M : ℝ),
      (∀ j z, C.HasJets (U j z) (B j * gapTail z) ∧
        EqOn (U j z []) (C.cleared d fun t => (L j).kernel (w j) d t z) positiveCube) ∧
      C.HasJets (fun l r => ∑ j, (((A j).eval d : ℝ) : ℂ) * ∫ z, U j z l r) M ∧
      EqOn (fun r => ∑ j, (((A j).eval d : ℝ) : ℂ) * ∫ z, U j z [] r) (C.cleared d (G d))
        positiveCube := by
  choose B _ hjet using fun j => (L j).exists_uniform_jets (w j) d
  choose U hm hU using fun j => hjet j C d (right_mem_Icc.mpr hd)
  refine ⟨U, B, _, hU, sum_jets C (fun j l r => ∫ z, U j z l r) _ _ fun j =>
    integrate_jets C (U j) ((integrable_gapTail (L j).gapCount).const_mul (B j)) (hm j)
      fun z => (hU j z).1, fun r hr => ?_⟩
  dsimp only
  rw [Chart.cleared, hG d hd _ (mem_orth.mpr (times_pos C hr)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (z : (L j).GapVars) := (hU j z).2 r hr
  simp only [h, Chart.cleared, integral_const_mul]
  ring

/-- **The step from the even dimensions for one derivative.** If the derivative of order `k` in the
ratio `i` tends to zero with this ratio in the dimensions `4, 6, 8, ...`, it does so in every
dimension from `4` on. -/
private theorem tendsto_replicate_of_even (hG : ∀ d, 4 ≤ d → ∀ t ∈ orth Photon,
      G d t = ∑ j, (((A j).eval d : ℝ) : ℂ) * ∫ z, (L j).kernel (w j) d t z)
    {V : ℝ → List Photon → Times → ℂ} {M : ℝ → ℝ} (hV : ∀ d, 4 ≤ d → C.HasJets (V d) (M d))
    (hV0 : ∀ d, 4 ≤ d → EqOn (V d []) (C.cleared d (G d)) positiveCube)
    {r : Times} (hr : r ∈ positiveCube) {i : Photon} {k : ℕ} (hk : k ≤ C.maxOrder i)
    (he : ∀ m : ℕ, Tendsto (fun x => V (4 + 2 * (m : ℝ)) (List.replicate k i)
      (Function.update r i x)) (𝓝[>] 0) (𝓝 0)) {d : ℝ} (hd : 4 ≤ d) :
    Tendsto (fun x => V d (List.replicate k i) (Function.update r i x)) (𝓝[>] 0) (𝓝 0) := by
  choose N a b ha hsum using fun j => exists_replicate_eq_sum (C := C) (w j) hk
  choose B hB hbound using fun j m => abs_monomial_div_pow_le (a j m) hk (ha j m)
  let R (x : ℝ) := Function.update r i x
  have hR (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : R x ∈ positiveCube := update_mem_positiveCube hr i hx
  let J := Σ j : Fin n, Fin (N j)
  let X (p : J) (x : ℝ) (z : (L p.1).GapVars) := dimensionRatio (L p.1) C (R x) z
  let W (p : J) (x : ℝ) (z : (L p.1).GapVars) : ℂ :=
    (((L p.1).monomial (a p.1 p.2) C 4 z (R x) / R x i ^ k : ℝ) : ℂ)
  have hmeas (j : Fin n) (m : Fin (N j)) (d x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      Continuous fun z => (((L j).monomial (a j m) C d z (R x) / R x i ^ k : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_monomial (a j m) d (hR x hx)).div_const _)
  have hint (j : Fin n) (m : Fin (N j)) {d : ℝ} (hd : 4 ≤ d) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      Integrable fun z => (((L j).monomial (a j m) C d z (R x) / R x i ^ k : ℝ) : ℂ) :=
    ((integrable_gapTail _).const_mul (B j m)).mono' (hmeas j m d x hx).aestronglyMeasurable
      (ae_of_all _ fun z => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hbound j m d hd z _ (hR x hx))
  have hformula {d : ℝ} (hd : 4 ≤ d) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      V d (List.replicate k i) (R x) = ∑ p : J, (((A p.1 * b p.1 p.2).eval d : ℝ) : ℂ) *
        ∫ z, ((X p x z ^ ((d - 4) / 2) : ℝ) : ℂ) * W p x z := by
    obtain ⟨U, _, M', hU, hjets, hbase⟩ := exists_jets hG C hd
    rw [eqOn_cube_of_hasJets (hV d hd) hjets ((hV0 d hd).trans hbase.symm)
      (isAllowed_replicate hk) (hR x hx).1]
    dsimp only
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h (z : (L j).GapVars) := hsum j d z (U j z) _ (hU j z).1 (hU j z).2 (R x) (hR x hx)
    simp only [h, Complex.ofReal_mul]
    rw [integral_finsetSum _ fun m _ => (hint j m hd x hx).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, Polynomial.eval_mul, Complex.ofReal_mul, mul_assoc]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [X, W, ← Complex.ofReal_mul, ← mul_div_assoc,
      ← monomial_eq_rpow_mul (a j m) d (hR x hx) z]
  have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  refine (tendsto_sum_integral_rpow (μ := fun _ : J => volume) (x := X) (w := W)
    (a := fun p => A p.1 * b p.1 p.2) (g := fun p z => B p.1 p.2 * gapTail z)
    (fun p => (integrable_gapTail _).const_mul _) (fun p x hx =>
        ⟨(hmeas p.1 p.2 4 x hx).aestronglyMeasurable,
      fun z => ?_, measurable_dimensionRatio _, dimensionRatio_mem_Icc (hR x hx)⟩)
    (fun m => (he m).congr' (hnear.mono fun x hx => ?_)) hd).congr'
      (hnear.mono fun x hx => (hformula hd x hx).symm)
  · simpa only [W, Complex.norm_real, Real.norm_eq_abs] using
      hbound p.1 p.2 4 le_rfl z _ (hR x hx)
  · have h := hformula (d := 4 + 2 * (m : ℝ)) (le_add_of_nonneg_right (by positivity)) x hx
    simpa only [show ((4 + 2 * (m : ℝ)) - 4) / 2 = (m : ℝ) by ring, Real.rpow_natCast] using h

/-- **The step from the even dimensions at one face of a chart.** The quotient of the cleared
function by the power of the ratio tends to zero if and only if the derivatives in this ratio vanish
at the face; so the step can be made for each derivative. -/
private theorem tendsto_cleared_div_pow_of_even (hG : ∀ d, 4 ≤ d → ∀ t ∈ orth Photon,
      G d t = ∑ j, (((A j).eval d : ℝ) : ℂ) * ∫ z, (L j).kernel (w j) d t z)
    {r : Times} (hr : r ∈ positiveCube) {i : Photon}
    (he : ∀ m : ℕ, Tendsto (fun x : ℝ => C.cleared (4 + 2 * (m : ℝ)) (G (4 + 2 * (m : ℝ)))
      (Function.update r i x) / (x : ℂ) ^ (C.maxOrder i - 1)) (𝓝[>] 0) (𝓝 0))
    {d : ℝ} (hd : 4 ≤ d) :
    Tendsto (fun x : ℝ => C.cleared d (G d) (Function.update r i x) /
      (x : ℂ) ^ (C.maxOrder i - 1)) (𝓝[>] 0) (𝓝 0) := by
  have hex (d : ℝ) : ∃ V M, 4 ≤ d →
      C.HasJets V M ∧ EqOn (V []) (C.cleared d (G d)) positiveCube := by
    by_cases hd : 4 ≤ d
    · obtain ⟨U, _, M, _, h1, h2⟩ := exists_jets hG C hd
      exact ⟨_, M, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, 0, fun h => absurd h hd⟩
  choose V M hV using hex
  have hcube (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Function.update r i x ∈ cube :=
    update_mem_cube hr.1 i hx
  have hpos : 0 < C.maxOrder i := by unfold Chart.maxOrder; split_ifs <;> decide
  have hcont {d : ℝ} (hd : 4 ≤ d) (k : ℕ) (hk : k ≤ C.maxOrder i) : ContinuousOn
      (fun x => V d (List.replicate k i) (Function.update r i x)) (Icc 0 1) :=
    ((hV d hd).1 _ (isAllowed_replicate hk)).1.comp
      (show Continuous (Function.update r i) from
        continuous_const.update i continuous_id).continuousOn hcube
  have hiff {d : ℝ} (hd : 4 ≤ d) : Tendsto (fun x : ℝ => C.cleared d (G d) (Function.update r i x) /
      (x : ℂ) ^ (C.maxOrder i - 1)) (𝓝[>] 0) (𝓝 0) ↔
      ∀ k ≤ C.maxOrder i - 1, V d (List.replicate k i) (Function.update r i 0) = 0 := by
    rw [← tendsto_div_pow_iff (U := fun k x => V d (List.replicate k i) (Function.update r i x))
      (fun k hk x hx => ?_) (hcont hd _ (Nat.sub_le _ _) 0 ⟨le_rfl, zero_le_one⟩)]
    · refine tendsto_congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
      rw [← (hV d hd).2 (update_mem_positiveCube hr i hx), List.replicate_zero]
    · have h := (((hV d hd).1 _ (isAllowed_replicate (by omega))).2 _ (hcube x hx)).2 i
        (isAllowed_replicate (i := i) (k := k + 1) (by omega))
      simpa only [Function.update_self, Function.update_idem, List.replicate_succ] using h
  have hlim {d : ℝ} (hd : 4 ≤ d) (k : ℕ) (hk : k ≤ C.maxOrder i) : Tendsto
      (fun x => V d (List.replicate k i) (Function.update r i x)) (𝓝[>] 0)
        (𝓝 (V d (List.replicate k i) (Function.update r i 0))) :=
    (hcont hd k hk 0 ⟨le_rfl, zero_le_one⟩).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  refine (hiff hd).mpr fun k hk => tendsto_nhds_unique (hlim hd k (by omega)) ?_
  refine tendsto_replicate_of_even hG (fun d hd => (hV d hd).1) (fun d hd => (hV d hd).2) hr
    (by omega) (fun m => ?_) hd
  have hm : (4 : ℝ) ≤ 4 + 2 * (m : ℝ) := le_add_of_nonneg_right (by positivity)
  exact (hiff hm).mp (he m) k hk ▸ hlim hm k (by omega)

end Sums

/-- **It is enough to know the limits at the faces in the dimensions `4, 6, 8, ...`**: if the
renormalized moment is a finite sum of Gaussian loop integrals with rational coefficients and
vanishes at the hard, or soft, faces in these dimensions, then it does so in every real dimension
from `4` on. -/
theorem vanishesAtFaces_of_even {W : WordValues} {c : Sides}
    (hW : ProperTime.IsRationalGaussianSum fun d t => renormalizedMoment W d t c Finset.univ)
    {hard : Bool} (he : ∀ m : ℕ, VanishesAtFaces W c hard (4 + 2 * (m : ℝ))) {d : ℝ} (hd : 4 ≤ d) :
    VanishesAtFaces W c hard d := by
  obtain ⟨N, n, L, w, A, hA⟩ := hW
  intro t ht S hS
  obtain ⟨C, i, r, ρ, ε, hρ, hε, hr, hgroup, hh, hchart⟩ := exists_chart_rescaledTimes hard ht hS
  let G (d : ℝ) (t : Times) : ℂ :=
    (((d - 1) * (d - 2)) ^ N : ℝ) * renormalizedMoment W d t c Finset.univ
  have hiff {d : ℝ} (hd : 4 ≤ d) : Tendsto (fun x : ℝ => C.cleared d (G d) (Function.update r i x) /
      (x : ℂ) ^ (C.maxOrder i - 1)) (𝓝[>] 0) (𝓝 0) ↔ Tendsto (fun τ =>
        rescaledSeries hard d t S (fun u => renormalizedMoment W d u c) τ Finset.univ)
          (𝓝[>] 0) (𝓝 0) := by
    have hne : ((((d - 1) * (d - 2)) ^ N : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by linarith) (by linarith)))
    rw [tendsto_cleared_div_pow_iff hρ hε hr hgroup hh (fun τ hτ => (hchart τ hτ).2) d (G d)]
    simp only [G, rescaledSeries, mul_left_comm _ ((((d - 1) * (d - 2)) ^ N : ℝ) : ℂ)]
    simpa only [smul_eq_mul, mul_zero] using tendsto_const_smul_iff₀ (a := (0 : ℂ)) hne
  refine (hiff hd).mp (tendsto_cleared_div_pow_of_even hA hr (fun m => ?_) hd)
  exact (hiff (le_add_of_nonneg_right (by positivity))).mpr (he m t ht S hS)

end

end QED.FourLoop.GroupV.RealDim

end
